import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { stripTypeScriptTypes } from "node:module";
import { test } from "node:test";
import { Miniflare, convertV4MiniflareOptions } from "miniflare";

async function workerModules() {
  const modules = await Promise.all(["edgecache", "pending-snapshot", "pendingprs"].map(async (name) => {
    const source = await readFile(new URL(`../lib/${name}.ts`, import.meta.url), "utf8");
    return {
      type: "ESModule",
      path: `${name}.mjs`,
      contents: stripTypeScriptTypes(source.replace(/"@\/lib\/([^"]+)"/g, '"./$1.mjs"')),
    };
  }));
  return [{
    type: "ESModule",
    path: "worker.mjs",
    contents: `
      import { getPending } from "./pendingprs.mjs";
      export default {
        async fetch(request, env) {
          if (new URL(request.url).pathname === "/owner") {
            void getPending().catch(() => {});
            await env.FIXTURE.fetch("http://fixture/owner-started");
            return new Response("owner returned");
          }
          return Response.json(Object.fromEntries(await getPending()));
        },
      };
    `,
  }, {
    type: "ESModule",
    path: "db.mjs",
    contents: `
      import { env } from "cloudflare:workers";
      export async function getEvents() {
        return (await env.FIXTURE.fetch("http://fixture/events")).json();
      }
    `,
  }, ...modules];
}

test("the pending feed recovers in workerd when the owner ends with I/O pending", { timeout: 15_000 }, async (t) => {
  let eventsStarted;
  let releaseFirstRead;
  const started = new Promise((resolve) => { eventsStarted = resolve; });
  const firstRead = new Promise((resolve) => { releaseFirstRead = resolve; });
  let eventReads = 0;
  const worker = new Miniflare(convertV4MiniflareOptions({
    modules: await workerModules(),
    compatibilityDate: "2026-11-10",
    compatibilityFlags: ["nodejs_compat"],
    kvNamespaces: ["DESK_KV"],
    serviceBindings: {
      FIXTURE: async (request) => {
        if (new URL(request.url).pathname === "/owner-started") {
          await started;
          return new Response("started");
        }
        if (++eventReads === 1) {
          eventsStarted();
          await firstRead;
        }
        return Response.json([{ problem_id: "recent", created_at: new Date().toISOString() }]);
      },
    },
  }));
  t.after(async () => {
    releaseFirstRead();
    await worker.dispose();
  });

  const kv = await worker.getKVNamespace("DESK_KV");
  const at = new Date().toISOString();
  await kv.put("pending:v1", JSON.stringify({ at, items: [{ id: "published", pr: 123, since: at }] }));

  const owner = await worker.dispatchFetch("http://localhost/owner", { signal: AbortSignal.timeout(4_000) });
  assert.equal(await owner.text(), "owner returned");
  const joiner = await worker.dispatchFetch("http://localhost/joiner", { signal: AbortSignal.timeout(9_000) });
  assert.equal(joiner.status, 200);
  const pending = await joiner.json();
  assert.equal(pending.published.pr, 123);
  assert.ok(pending.recent);
  assert.equal(eventReads, 2);
});
