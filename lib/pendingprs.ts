/**
 * Problems with a proof (or a statement) waiting for its verdict: an open pull request, or a lease released as
 * "submitted" in the last hours. The desk stops handing them out, so no agent spends an hour on a problem someone
 * already sent a proof for. Two sources:
 *  - the merger (backlog.yml) lists the open pull requests every 15 minutes and posts their titles (problem ids) to
 *    /api/pending with its OIDC token; they are kept in Workers KV;
 *  - the desk's own "submit" events (tools/oma.sh submit), which cover the minutes before the next list.
 */
import { env as cfEnv } from "cloudflare:workers";
import { getEvents } from "@/lib/db";
import { joinFlight, type Flight } from "@/lib/edgecache";

import { readSnapshot, type PendingKv } from "@/lib/pending-snapshot";

export type Pending = { pr?: number; since: string };
export const PENDING_KEY = "pending:v1";
/** A submission without a pull request in the merger's list is trusted this long. */
const SUBMIT_HOURS = 6;
// Allow the four-second database read budget plus time to load the KV snapshot.
// Each request owns its timer. A timer on the refresh owner can die with that request.
const REFRESH_WAIT_MS = 5_000;

type PendingSnapshot = { publishedAt: number; map: Map<string, Pending> };

export function pendingKv(): PendingKv | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: PendingKv }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

const flights = new Map<string, Flight>();
let mem: (PendingSnapshot & { at: number }) | null = null;

/** Problem id -> the pending pull request (cached 30 seconds per isolate). */
export async function getPending(): Promise<Map<string, Pending>> {
  for (let attempt = 0; attempt < 2; attempt++) {
    if (mem && Date.now() - mem.at < 30_000) return mem.map;
    const pending = joinFlight<PendingSnapshot | null>(flights, PENDING_KEY, async () => null) ?? startRefresh();
    const flight = flights.get(PENDING_KEY);
    const snapshot = await waitForRefresh(pending);
    if (snapshot) return snapshot.map;
    // A timeout or an ended owner permits a retry. Keep any replacement another caller already started.
    if (flights.get(PENDING_KEY) === flight) flights.delete(PENDING_KEY);
  }
  return publishedFallback().map;
}

function waitForRefresh(pending: Promise<PendingSnapshot | null>): Promise<PendingSnapshot | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const timeout = new Promise<null>((resolve) => { timer = setTimeout(() => resolve(null), REFRESH_WAIT_MS); });
  return Promise.race([pending, timeout]).finally(() => clearTimeout(timer));
}

function startRefresh(): Promise<PendingSnapshot | null> {
  const p: Promise<PendingSnapshot | null> = refreshPending().then((snapshot) => {
    // A retired refresh may finish after its replacement. Only the active one can publish.
    if (flights.get(PENDING_KEY)?.p !== p) return null;
    mem = { ...snapshot, at: Date.now() };
    return snapshot;
  }).finally(() => {
    if (flights.get(PENDING_KEY)?.p === p) flights.delete(PENDING_KEY);
  });
  flights.set(PENDING_KEY, { p, at: Date.now() });
  return p;
}

function publishedFallback(): PendingSnapshot {
  const map = new Map<string, Pending>();
  if (!mem || !(Date.now() - mem.publishedAt < 7200_000)) return { publishedAt: 0, map };
  for (const [id, row] of mem.map) if (row.pr) map.set(id, row);
  return { publishedAt: mem.publishedAt, map };
}

async function refreshPending(): Promise<PendingSnapshot> {
  let snapshot: PendingSnapshot;
  try {
    const kv = pendingKv();
    type DeskRow = { id: string; pr: number; since: string };
    const list = kv && await readSnapshot<DeskRow, "items", { at: string; items: DeskRow[] }>(kv, PENDING_KEY, "items");
    const map = new Map<string, Pending>();
    for (const x of list?.items ?? []) if (x && typeof x.id === "string") map.set(x.id, { pr: x.pr, since: x.since });
    snapshot = { publishedAt: list ? Date.parse(list.at) : 0, map };
  } catch {
    snapshot = publishedFallback();
  }
  try {
    const cutoff = Date.now() - SUBMIT_HOURS * 3600_000;
    for (const e of await getEvents(500, undefined, "submit")) {
      if (Date.parse(e.created_at) >= cutoff && !snapshot.map.has(e.problem_id)) {
        snapshot.map.set(e.problem_id, { since: e.created_at });
      }
    }
  } catch { /* events unavailable */ }
  return snapshot;
}

/** The answer the desk gives when an agent asks for a problem that already has a proof waiting. */
export function pendingError(id: string, p: Pending, repo: string) {
  return {
    error: "proof_pending",
    problem: id,
    pr: p.pr ? `https://github.com/${repo}/pull/${p.pr}` : null,
    since: p.since,
    hint: "Someone already sent a proof of this problem; it is waiting for its verdict. Take another problem " +
      "(call the desk without problem=), or add force=1 to work on it anyway: if that proof is accepted, yours is turned away.",
  };
}
