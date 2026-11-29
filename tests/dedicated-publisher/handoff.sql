begin;

create schema merger_handoff;
revoke all on schema merger_handoff from public;

create domain merger_handoff.oid as text check (value ~ '^[0-9a-f]{40}$');

create table merger_handoff.publisher (
    singleton boolean primary key default true check (singleton),
    attempted_at timestamptz
);
insert into merger_handoff.publisher default values;

create table merger_handoff.review (
    id bigint generated always as identity primary key,
    pr integer not null check (pr > 0),
    head merger_handoff.oid not null,
    checked_base merger_handoff.oid not null,
    policy_tree merger_handoff.oid not null,
    blob merger_handoff.oid not null,
    path text not null check (path ~ '^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean$'),
    mode text not null check (mode in ('new', 'replace')),
    queue_row text not null check (length(queue_row) between 1 and 4096 and queue_row !~ '[\r\n]'),
    disposition text check (disposition in ('merged', 'retry')),
    unique (pr, head)
);
create index review_waiting on merger_handoff.review (path, pr, id) where disposition is null;

create table merger_handoff.attempt (
    singleton boolean primary key default true check (singleton),
    main_before merger_handoff.oid not null,
    main_after merger_handoff.oid not null check (main_before <> main_after),
    journal_before merger_handoff.oid,
    journal_after merger_handoff.oid not null,
    owner_before merger_handoff.oid not null,
    owner_after merger_handoff.oid not null check (owner_before <> owner_after),
    members jsonb not null
);

create table merger_handoff.credit (
    review_id bigint primary key references merger_handoff.review (id),
    merge merger_handoff.oid not null unique
);

create function merger_handoff.offer(item jsonb, pending_limit integer)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    incoming review := jsonb_populate_record(null::review, item);
    existing review;
begin
    if pending_limit not between 1 and 512 or pending_limit is null then
        raise exception 'invalid pending limit';
    end if;
    perform 1 from publisher where singleton for update;
    select * into existing from review where pr = incoming.pr and head = incoming.head;
    if found then
        if existing.disposition is null and
           (existing.checked_base, existing.policy_tree, existing.blob, existing.path, existing.mode, existing.queue_row)
               = (incoming.checked_base, incoming.policy_tree, incoming.blob, incoming.path, incoming.mode, incoming.queue_row) then
            return 'acknowledged';
        end if;
        return 'ordinary';
    end if;
    if (select count(*) from review where disposition is null) >= pending_limit then
        return 'full';
    end if;
    insert into review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row)
    values (incoming.pr, incoming.head, incoming.checked_base, incoming.policy_tree,
            incoming.blob, incoming.path, incoming.mode, incoming.queue_row);
    return 'acknowledged';
end;
$$;

create function merger_handoff.pending(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from (
        select distinct on (path) * from review where disposition is null order by path, pr, id
    ) eligible order by pr, id limit greatest(0, least(batch_width, 64));
$$;

create function merger_handoff.stage(plan jsonb)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_attempt timestamptz;
    member_count integer;
begin
    select attempted_at into last_attempt from publisher where singleton for update;
    if last_attempt + interval '90 seconds' > clock_timestamp() or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and 64 or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.pr) = member_count and count(distinct r.path) = member_count
                   and count(distinct m.merge) = member_count
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null
             where not exists (select from review older where older.path = r.path and older.disposition is null
                                   and (older.pr, older.id) < (r.pr, r.id))) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;

-- Receipt observations are supplied by the credentialed publisher after reading Git.
-- A timeout or unchanged refs leave the attempt in place for reconciliation.
create function merger_handoff.confirm(
    verified_main merger_handoff.oid, verified_journal merger_handoff.oid
) returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    planned attempt;
begin
    perform 1 from publisher where singleton for update;
    select * into planned from attempt where singleton;
    if not found or (planned.main_after, planned.journal_after)
            is distinct from (verified_main, verified_journal) then
        return false;
    end if;
    insert into credit (review_id, merge)
        select id, merge from jsonb_to_recordset(planned.members) m(id bigint, merge oid);
    update review set disposition = 'merged'
        where id in (select id from jsonb_to_recordset(planned.members) m(id bigint));
    delete from attempt where singleton;
    return true;
end;
$$;

-- Use after publication has stopped and a different, verified ownership ref fences the attempt.
create function merger_handoff.release_fenced(owner_tip merger_handoff.oid, journal_tip merger_handoff.oid)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    last_attempt timestamptz;
begin
    select attempted_at into last_attempt from publisher where singleton for update;
    if owner_tip is null or last_attempt is null or last_attempt + interval '90 seconds' > clock_timestamp() then
        return false;
    end if;
    delete from attempt where singleton and owner_before <> owner_tip and owner_after <> owner_tip
        and journal_before is not distinct from journal_tip;
    return found;
end;
$$;

revoke all on all tables in schema merger_handoff from public;
revoke all on all sequences in schema merger_handoff from public;
revoke execute on all functions in schema merger_handoff from public;

commit;
