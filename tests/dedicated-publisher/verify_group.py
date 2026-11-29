"""Final eligibility check for a prepared group of up to 64 durable reviews."""
from subprocess import SubprocessError
from types import SimpleNamespace


def verify_group(repo, main, policy_tree, rows, read, held, ordinary_turn_clear, verified_blob, validate):
    if (not 1 <= len(rows) <= 64 or len({row['pr'] for row in rows}) != len(rows)
            or len({row['path'] for row in rows}) != len(rows)):
        return False
    try:
        for row in rows:
            if (row['policy_tree'] != policy_tree or row['pr'] in held
                    or not ordinary_turn_clear(row) or verified_blob(row) != row['blob']):
                return False
        for start in range(0, len(rows), 32):
            members = [SimpleNamespace(pr=row['pr'], head=row['head']) for row in rows[start:start + 32]]
            result = validate(repo, read(members), members)
            if result is None or result.main != main or len(result.current) != len(members):
                return False
    except (OSError, SubprocessError, ValueError):
        return False
    return True
