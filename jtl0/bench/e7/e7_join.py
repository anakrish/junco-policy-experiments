#!/usr/bin/env python3
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
"""Join every ask, reject missing/unstable/error/opposite answers, and optionally check the fixture."""
import argparse
import json
import re
from collections import Counter
from pathlib import Path

VERD = re.compile(
    r"VERD side=(\S+) arm=(\S+) round=(\d+) cand=(\S+) v=(\S+) rd=([0-9a-f]+)"
    r"(?: sample=(\d+))?"
)
REASON = re.compile(r"REASON side=(\S+) arm=(\S+) cand=(\S+) rd=([0-9a-f]+) text=(.*)$")
REP = re.compile(r"===== REP (\d+)/\d+")
PAIRS = [("W128", "A128"), ("W512", "A512"), ("default", "B"),
         ("D128", "A128"), ("T128", "A128")]


def parse(path, side):
    rows, reasons, reps = [], {}, set()
    current = 0
    with open(path, encoding="utf-8") as log:
        for line in log:
            match = REP.search(line)
            if match:
                current = int(match[1])
                reps.add(current)
            match = VERD.search(line)
            if match and match[1] == side:
                rows.append((current, match[2], int(match[3]), match[4],
                             match[5], match[6], int(match[7] or 0)))
            match = REASON.search(line)
            if match and match[1] == side:
                reasons[(match[2], match[3], match[4])] = match[5].strip()
    return rows, reasons, len(reps)


def collapse(rows):
    answers, moved = {}, []
    for _rep, _arm, rnd, cand, verdict, digest, sample in rows:
        key = (rnd, cand, sample)
        if key in answers and answers[key][0] != verdict:
            moved.append((key, answers[key][0], verdict))
        answers.setdefault(key, (verdict, digest))
    return answers, moved


def fixture_answers(directory):
    """Independent literal newest-four definition, over the complete generated stream."""
    directory = Path(directory)
    grid = {c["id"]: c for c in json.loads((directory / "candidates.json").read_text())["grid"]}
    history, answers, cached = [], {}, {}
    with (directory / "trace.jsonl").open() as trace:
        for line in trace:
            op = json.loads(line)
            if op["op"] == "ev":
                history.append(op)
                cached.clear()
            elif op["op"] == "ask":
                cand = grid[op["cand"]]
                key = (op["round"], op["cand"], op.get("sample", 0))
                for window in (128, 512, None):
                    cache_key = (op["cand"], window)
                    if cache_key not in cached:
                        word = history[-window:] if window else history
                        own = (e for e in reversed(word)
                               if (e["who"], e["where"]) == (cand["who"], cand["where"]))
                        newest = []
                        for event in own:
                            newest.append(event)
                            if len(newest) == 4:
                                break
                        cached[cache_key] = "deny" if any(e["n"] == 1 for e in newest) else "allow"
                    answers[(window, key)] = cached[cache_key]
            # Cuts remove evidence from jtl0, not events from the source claim.
            # A certified answer must still agree; an Uncertified is permitted.
    return answers


def join(jp, up, reasons_j=None, reasons_u=None, pairs=PAIRS, expected=None, expected_reps=None):
    reasons_j, reasons_u = reasons_j or {}, reasons_u or {}
    failures = 0
    for jarm, uarm in pairs:
        jrows = [r for r in jp if r[1] == jarm]
        urows = [r for r in up if r[1] == uarm]
        j, jdet = collapse(jrows)
        u, udet = collapse(urows)
        keys = sorted(j.keys() & u.keys())
        dis = [k for k in keys if j[k][0] != u[k][0]]
        flips = sum({j[k][0], u[k][0]} == {"allow", "deny"} for k in dis)
        uncert = sum(j[k][0] == "uncert" for k in dis)
        errors = sum(r[4] not in {"allow", "deny", "uncert"} for r in jrows)
        errors += sum(r[4] not in {"allow", "deny"} for r in urows)
        bad = not keys or bool(jdet or udet or flips or errors)
        reps = {r[0] for r in jrows} | {r[0] for r in urows}
        if expected_reps is not None and reps != set(range(1, expected_reps + 1)):
            bad = True
            print(f"  INCOMPLETE_REPETITIONS expected={expected_reps} actual={sorted(reps)}")
        window = {"A128": 128, "A512": 512, "B": None}[uarm]
        expected_keys = {key for w, key in expected if w == window} if expected is not None else set(j) | set(u)
        for rep in sorted(reps):
            per_rep = []
            for rows in (jrows, urows):
                counts = Counter((r[2], r[3], r[6]) for r in rows if r[0] == rep)
                per_rep.append(set(counts))
                if set(counts) != expected_keys or any(n != 1 for n in counts.values()):
                    bad = True
                    print(f"  INCOMPLETE_OR_DUPLICATE rep={rep} pair={jarm}:{uarm} "
                          f"expected={len(expected_keys)} actual={len(counts)}")
            if per_rep[0] != per_rep[1]:
                bad = True
        oracle_errors = 0
        if expected is not None:
            for rows in (jrows, urows):
                for row in rows:
                    key = (row[2], row[3], row[6])
                    verdict = row[4]
                    if verdict != "uncert" and verdict != expected.get((window, key)):
                        oracle_errors += 1
            bad |= oracle_errors > 0
        print(f"PAIR jtl0={jarm} junco={uarm}: joined={len(keys)} reps={len(reps)} "
              f"agree={len(keys)-len(dis)} ({100*(len(keys)-len(dis))/max(1,len(keys)):.2f}%) "
              f"disagree={len(dis)} uncert_disagreements={uncert} flips={flips} "
              f"errors={errors} oracle_errors={oracle_errors} "
              f"status={'FAIL' if bad else 'PASS'}")
        if jdet or udet:
            print(f"  NONDETERMINISM jtl0={len(jdet)} junco={len(udet)}")
        for side, answers, arm in (("jtl0", j, jarm), ("junco", u, uarm)):
            mix = Counter(v for v, _ in answers.values())
            print(f"  MIX {side} arm={arm}: " + " ".join(f"{v}={n}" for v, n in sorted(mix.items())))
        for key in dis[:5]:
            rnd, cand, sample = key
            print(f"  DIS round={rnd} cand={cand} sample={sample} jtl0={j[key][0]} junco={u[key][0]}")
            print("    jtl0: " + reasons_j.get((jarm, cand, j[key][1]), "allow")[:300])
            print("    junco: " + reasons_u.get((uarm, cand, u[key][1]), "allow")[:300])
        failures += bool(bad)
    return failures


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jtl0")
    parser.add_argument("junco")
    parser.add_argument("--fixture")
    parser.add_argument("--reps", type=int)
    parser.add_argument("--pair", action="append", help="jtl0:junco arm pair; repeatable")
    args = parser.parse_args()
    jp, reasons_j, jreps = parse(args.jtl0, "jtl0")
    up, reasons_u, ureps = parse(args.junco, "junco")
    print(f"parsed jtl0={len(jp)} rows/{jreps} reps junco={len(up)} rows/{ureps} reps")
    expected = fixture_answers(args.fixture) if args.fixture else None
    pairs = [tuple(p.split(":")) for p in args.pair] if args.pair else PAIRS
    raise SystemExit(bool(join(jp, up, reasons_j, reasons_u, pairs, expected, args.reps)))
