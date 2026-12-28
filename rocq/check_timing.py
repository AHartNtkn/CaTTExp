#!/usr/bin/env python3
"""Build the project sources in a fresh directory and check H.7 wall times."""

import math
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from check_project import without_comments

ROOT = Path(__file__).resolve().parent
BUILD_LIMIT = 120
FILE_LIMIT = 10
COMMAND_LIMIT = 2
COMMAND_PROFILE = re.compile(r"Chars (\d+) - (\d+) \[(.*)\] (\d+\.\d*) secs \(\d+\.\d*u,\d+\.\d*s\)")


def timed_compile(command):
    source = Path(command[-1])
    start = time.monotonic()
    result = subprocess.run(command)
    if result.returncode == 0:
        source.with_suffix(".v.wall").write_text(str(time.monotonic() - start), encoding="ascii")
    return result.returncode


def command_times(source, profile):
    body = source.read_bytes()
    end = 0
    for entry in profile.read_text(encoding="utf-8").splitlines():
        match = COMMAND_PROFILE.fullmatch(entry)
        if not match:
            raise ValueError(f"malformed command timing {entry!r}")
        begin = int(match[1])
        next_end = int(match[2])
        if not end <= begin < next_end <= len(body):
            raise ValueError(f"invalid command locations at bytes {begin}–{next_end}")
        if without_comments(body[end:begin].decode("utf-8")).strip():
            raise ValueError(f"missing command timing before byte {begin}")
        line = body.count(b"\n", 0, begin) + 1
        yield float(match[4]), line, match[3]
        end = next_end
    if without_comments(body[end:].decode("utf-8")).strip():
        raise ValueError(f"missing command timing after byte {end}")


def report(build, files, elapsed):
    print(f"Clean library build  {elapsed:.3f}s (limit {BUILD_LIMIT}s)")
    print(f"File wall time (limit {FILE_LIMIT}s) and slowest command (limit {COMMAND_LIMIT}s)")
    print("Rocq floors command times to milliseconds. A report at the command limit is indeterminate.")
    failed = elapsed > BUILD_LIMIT
    for name in files:
        source = build / name
        try:
            wall = float(source.with_suffix(".v.wall").read_text(encoding="ascii"))
            if not math.isfinite(wall) or wall <= 0:
                raise ValueError("invalid file wall time")
            commands = list(command_times(source, source.with_suffix(".v.timing")))
            if not commands:
                raise ValueError("missing command timings")
        except (OSError, ValueError) as error:
            print(f"{name}: {error}")
            failed = True
            continue

        duration, line, command = max(commands)
        excess = " (over file limit)" if wall > FILE_LIMIT else ""
        print(f"{wall:7.3f}s  {name}{excess}  {duration:7.3f}s at line {line} [{command}]")
        failed |= wall > FILE_LIMIT
        for duration, line, command in commands:
            if duration >= COMMAND_LIMIT:
                verdict = "over command limit" if duration > COMMAND_LIMIT else "indeterminate at 1 ms precision"
                print(f"  {name}:{line} reported {duration:.3f}s [{command}] ({verdict})")
                failed = True
    return 1 if failed else 0


def measure(make):
    makeflags = os.environ.get("MAKEFLAGS", "").split()
    if makeflags and not makeflags[0].startswith("-") and "n" in makeflags[0]:
        return 0
    bounded_jobs = any(re.fullmatch(r"(?:-j|--jobs=)[1-9]\d*", flag) for flag in makeflags)
    jobs = [] if bounded_jobs else ["-j4"]
    pins = (ROOT / "cattexp.opam").read_text(encoding="utf-8")
    pin = re.search(r'"rocq-core"\s*\{=\s*"([^"]+)"\}', pins)
    version = subprocess.check_output(["rocq", "--version"], text=True).splitlines()[0]
    if not pin or version != f"The Rocq Prover, version {pin[1]}":
        raise ValueError(f"use the Rocq version pinned in cattexp.opam (found {version})")

    project = (ROOT / "_RocqProject").read_text(encoding="utf-8")
    files = [line for line in map(str.strip, project.splitlines()) if line.endswith(".v")]
    if not files:
        raise ValueError("_RocqProject lists no library sources")
    with tempfile.TemporaryDirectory(prefix="cattexp-timing-") as directory:
        build = Path(directory)
        (build / "_RocqProject").write_text(project, encoding="utf-8")
        for name in files:
            target = build / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)

        start = time.monotonic()
        subprocess.run(["rocq", "makefile", "-f", "_RocqProject", "-o", "Makefile.rocq"], cwd=build, check=True)
        compiler = shlex.join([sys.executable, "-B", str(Path(__file__).resolve()), "--compile"])
        subprocess.run(
            [make, *jobs, "-f", "Makefile.rocq", "all", "TIMING=1", "TIMED=", f"TIMECMD={compiler}"],
            cwd=build, check=True, close_fds=False,
        )
        return report(build, files, time.monotonic() - start)


if __name__ == "__main__":
    try:
        status = timed_compile(sys.argv[2:]) if sys.argv[1] == "--compile" else measure(sys.argv[1])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Timing failed: {error}", file=sys.stderr)
        status = 1
    sys.exit(status)
