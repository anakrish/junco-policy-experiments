#!/usr/bin/env python3
"""Reproduce the pinned findings, checking outcomes rather than machine timings."""
import argparse
import re
import resource
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpus", help="optional Linux taskset CPU list, e.g. 2-5")
    args = parser.parse_args()
    prefix = ["taskset", "-c", args.cpus] if args.cpus else []
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    def run(binary, arguments, patterns, *, counted=False):
        target = "target/counters/release" if counted else "target/release"
        command = prefix + [str(ROOT / target / binary), *arguments.split()]
        print(f"\n### {binary} {arguments}", flush=True)
        result = subprocess.run(
            command, cwd=ROOT, capture_output=True, text=True, timeout=180
        )
        output = result.stdout + result.stderr
        print(output, end="", flush=True)
        result.check_returncode()
        for pattern in patterns:
            if not re.search(pattern, output):
                raise AssertionError(f"{binary} {arguments}: missing {pattern!r}")

    run("cache_ab", "ab", [r"n=\s*32000 cache_on=", r"working set = 20"])
    run(
        "count", "4000",
        [
            r"1 binding key\).*late=\s*1\.0",
            r"15 binding keys\).*late=\s*15\.0",
            r"17 binding keys\).*late=\s*3499\.5",
            r"cursor cache disabled.*late=\s*3499\.5",
        ],
        counted=True,
    )
    run("cache_ab", "witness 32000", [r"gap_from_end=\s*31982", r"denials=680"])
    run("trace", "fanout", [r"rules=\s*64.*denials=0/400", r"keys=\s*1.*denials=0/20"])
    run("validation", "timings", [r"width=768 len=20000.*actual_wrapper_us="])
    run("validation", "limits", [r"width=48.*decide=Err\(GraphBudget"])
    run("more", "band 44 3000", [r"no failure in 3000"])
    run("more", "band 45 3000", [r"fine for 1 events, then fails: GraphBudget"])
    run("mem", "rules", [r"accepted=\s*1024", r"accepted=\s*6.*MemoryLimitExceeded"])
    run("trace", "rules 1024 0", [r"rules=\s*1024.*B/rule"])
    run("shapes", "rss star-union 1536 16", [r"rules=\s*16.*B/rule"])
    run("trace", "intern", [r"rounds=\s*20000 fresh=\s*true"])
    run("validation", "payload", [r"unused_bytes=65536 engine_only_ns="])
    run("more", "poison 32 50000", [r"ArenaExhausted", r"ok=\s*500", r"err=100000/100000"])
    run("more", "coord 4096 40000", [r"history-push errs=.*first=#255", r"candidate errs=.*first=#255"])
    run("more", "ints 300000", [r"first=#116508 ArenaExhausted"])
    run(
        "validation", "sharing",
        [r"new_value=Err\(ArenaExhausted\)", r"existing_value=Ok\(\(\)\)"],
    )
    for kind in ["not", "star", "union", "concat", "intersect"]:
        run("validation", f"deep {kind} 80000", [r"result=ACCEPTED", r"stage done"])
    run("validation", "deep not 80000 128", [r"ResourceLimitExceeded", r"stage done"])
    run(
        "validation", "presence",
        [
            r"matching: trace=Ok\(Deny",
            r"different_same_type: trace=Ok\(Grant\) wrapper=None",
            r"absent: trace=Ok\(Grant\) wrapper=None",
            r"wrong_type: trace=Err\(FieldType",
        ],
    )
    run("oracle", "auditx 4096 800", [r"enforced_denials_returned=\s*545"])
    run("oracle", "auditx 8 6000", [r"enforced_denials_returned=\s*0"])
    run("oracle", "multi", [r"only the first diagnostic", r"rules=8 DENY"])
    run("oracle", "exh 1 5", [r"checked=88704 mismatches=0 wrapper_divergences=0"])
    run("oracle", "exh 1 6 long", [r"checked=44352 mismatches=0 wrapper_divergences=0"])
    run("oracle", "exh 1 6 wrap", [r"checked=88704 mismatches=0 wrapper_divergences=0"])
    print("\nAll pinned outcome checks passed; timings are observations, not assertions.")


if __name__ == "__main__":
    main()
