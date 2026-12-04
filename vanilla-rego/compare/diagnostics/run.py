#!/usr/bin/env python3
"""Build bounded Linux x86_64 probes against the exact release-library artifacts."""

import argparse
import json
import os
from pathlib import Path
import platform
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", choices=("memory", "latency"))
    parser.add_argument("--unlimited", action="store_true",
                        help="disable memory/timer budgets and the instruction ceiling for latency")
    parser.add_argument("--system-allocator", action="store_true",
                        help="compile out mimalloc and tracking; requires latency --unlimited")
    parser.add_argument("--serialized-keys", action="store_true",
                        help="restore json.marshal in the latency probe policy only")
    args = parser.parse_args()
    if args.unlimited and args.probe != "latency":
        parser.error("--unlimited applies only to the latency probe")
    if args.system_allocator and (args.probe != "latency" or not args.unlimited):
        parser.error("--system-allocator requires latency --unlimited")
    if args.serialized_keys and args.probe != "latency":
        parser.error("--serialized-keys applies only to the latency probe")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("these diagnostics require Linux x86_64")

    crate = Path(__file__).resolve().parents[2]
    target = crate / "target"
    env = os.environ.copy()
    env.setdefault("CARGO_BUILD_JOBS", "2")
    if args.probe == "latency":
        command = [
            "cargo", "+1.98.1", "run", "--locked", "--release",
            "--manifest-path", str(Path(__file__).with_name("Cargo.toml")),
            "--target-dir", str(target / "diagnostics-latency"),
        ]
        if args.system_allocator:
            command.append("--no-default-features")
        command.append("--")
        if args.unlimited:
            command.append("--unlimited")
        if args.serialized_keys:
            command.append("--serialized-keys")
        subprocess.run(command, check=True, cwd=crate.parent, env=env)
        return
    build = subprocess.run(
        ["cargo", "+1.98.1", "build", "--locked", "--release",
         "--manifest-path", str(crate / "Cargo.toml"),
         "--target-dir", str(target), "--message-format=json"],
        check=True, stdout=subprocess.PIPE, text=True, env=env,
    )
    dependencies = {"vanilla_rego", "regorus", "regorus_mimalloc"}
    artifacts = {}
    for line in build.stdout.splitlines():
        message = json.loads(line)
        if message["reason"] != "compiler-artifact":
            continue
        name = message["target"]["name"].replace("-", "_")
        if name in dependencies:
            for filename in message["filenames"]:
                if filename.endswith(".rlib"):
                    artifacts[name] = filename
    missing = dependencies - artifacts.keys()
    if missing:
        raise RuntimeError(f"missing release-library artifacts: {sorted(missing)}")

    executable = target / "diagnostics" / args.probe
    executable.parent.mkdir(parents=True, exist_ok=True)
    command = [
        "rustc", "+1.98.1", "--edition", "2021", "-O", "-D", "warnings",
        str(Path(__file__).with_name(f"{args.probe}.rs")),
        "-L", f"dependency={target / 'release/deps'}", "-o", str(executable),
    ]
    for name, filename in sorted(artifacts.items()):
        command.extend(["--extern", f"{name}={filename}"])
    subprocess.run(command, check=True, env=env)
    arguments = [str(executable)]
    if args.unlimited:
        arguments.append("--unlimited")
    subprocess.run(arguments, check=True, cwd=crate.parent, env=env)


if __name__ == "__main__":
    main()
