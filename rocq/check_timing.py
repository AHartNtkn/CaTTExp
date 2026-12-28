#!/usr/bin/env python3
"""Check H.7 wall times in a fresh directory using four build jobs."""

import math
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from build_stages import library_stages, object_files
from check_project import without_comments

ROOT = Path(__file__).resolve().parent
BUILD_LIMIT = 120
TEST_LIMIT = 120
FILE_LIMIT = 10
COMMAND_LIMIT = 2
COMMAND_PROFILE = re.compile(r"Chars (\d+) - (\d+) \[(.*)\] (\d+\.\d*) secs \(\d+\.\d*u,\d+\.\d*s\)")


def timed_compile(command):
    source = Path(command[-1])
    compile_source = command[1:2] == ["compile"] and source.suffix == ".v"
    if compile_source:
        compiler = shutil.which(command[0])
        verified = os.environ.get("CATTEXP_TIMING_ROCQ")
        if not compiler or str(Path(compiler).resolve()) != verified:
            raise ValueError(f"compiler {command[0]!r} is not the verified Rocq executable")
    start = time.monotonic()
    result = subprocess.run(command)
    if result.returncode == 0 and compile_source:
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


def report(stage, build, files, elapsed):
    print(f"{stage}  {elapsed:.3f}s (limit {BUILD_LIMIT}s)", flush=True)
    if not files:
        return int(elapsed > BUILD_LIMIT)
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
    sys.stdout.flush()
    return 1 if failed else 0


def timing_environment(build):
    # Start from the same toolchain setup as the test wrapper. Neither that
    # setup nor the caller may override the generated Rocq make commands.
    ignored = {
        "MAKEFLAGS", "MFLAGS", "GNUMAKEFLAGS", "MAKEOVERRIDES", "MAKEFILES",
        "MAKELEVEL", "MAKE_RESTARTS", "MAKE", "SHELL", "BASH_ENV", "ENV",
        "TIMING", "TIMED", "TIMECMD", "TIMEFMT", "STDTIME", "OPT", "BEFORE", "AFTER",
        "LIMIT", "OUT",
    }

    def clean(env):
        return {
            key: value for key, value in env.items()
            if key == "OCAMLPATH" or (
                key not in ignored and not key.startswith(("COQ", "ROCQ", "CAML", "OCAML", "BASH_FUNC_"))
            )
        }

    variables = subprocess.check_output(
        ["bash", "-c", 'if [ -f ../env.sh ]; then . ../env.sh >&2; fi; exec env -0'],
        cwd=build / "Tests", env=clean(os.environ),
    )
    return clean(dict(os.fsdecode(entry).split("=", 1) for entry in variables.split(b"\0") if entry))


def library_version(package, env):
    info = subprocess.check_output(
        ["ocamlfind", "query", "-format", "%v\n%d", package], env=env, text=True,
    ).splitlines()
    version, directory = info
    if version != "dev":
        return version

    # Some release builds install an unversioned findlib META file. Read
    # the installed package version from the switch that owns that META.
    for prefix in Path(directory).resolve().parents:
        state = prefix / ".opam-switch" / "switch-state"
        if not state.is_file():
            continue
        installed = re.search(r"^installed:\s*\[(.*?)\]", state.read_text(encoding="utf-8"), re.M | re.S)
        if installed:
            package_version = re.search(rf'"{re.escape(package)}\.([^"]+)"', installed[1])
            if package_version:
                return package_version[1]
        break
    raise ValueError(f"cannot establish the installed version of {package} at {directory}")


def check_pins(build, env):
    manifest = (build / "cattexp.opam").read_text(encoding="utf-8")
    depends = re.search(r"^depends:\s*\[(.*?)\]", manifest, re.M | re.S)
    pin_pattern = r'"([^"]+)"\s*\{\s*=\s*"([^"]+)"\s*\}'
    if not depends or re.sub(pin_pattern, "", depends[1]).strip():
        raise ValueError("cattexp.opam dependencies must use exact versions")
    packages = re.findall(pin_pattern, depends[1])
    pins = dict(packages)
    if len(pins) != len(packages) or not {"rocq-core", "rocq-stdlib"}.issubset(pins):
        raise ValueError("cattexp.opam must pin rocq-core and rocq-stdlib exactly once")
    executable = shutil.which("rocq", path=env.get("PATH"))
    if not executable:
        raise ValueError("Rocq is not available in the benchmark environment")
    version = subprocess.check_output([executable, "--version"], env=env, text=True).splitlines()[0]
    if version != f"The Rocq Prover, version {pins.pop('rocq-core')}":
        raise ValueError(f"use the Rocq version pinned in cattexp.opam (found {version})")
    for package, pinned in pins.items():
        version = library_version(package, env)
        if version != pinned:
            raise ValueError(f"{package} {version} is installed but cattexp.opam pins {pinned}")
    return str(Path(executable).resolve())


def snapshot(build, files, previous, *, testing=False):
    expected = set(object_files(files))
    expected.update(source + suffix for source in files for suffix in (".wall", ".timing"))
    observed = {
        path.relative_to(build).as_posix(): path.stat().st_mtime_ns
        for pattern in ("*.vo", "*.v.wall", "*.v.timing")
        for path in build.rglob(pattern)
    }
    expected.update(file for file in previous if file.startswith("Tests/"))
    if testing:
        # The test wrapper compiles test sources, without profiling them.
        expected.update(file for file in observed if file.startswith("Tests/") and file.endswith(".vo"))
    if expected != set(observed):
        missing = sorted(expected - set(observed))
        unexpected = sorted(set(observed) - expected)
        raise ValueError(f"incorrect stage outputs (missing {missing}, unexpected {unexpected})")
    if rebuilt := sorted(file for file, old in previous.items() if observed[file] != old):
        raise ValueError(f"the stage rebuilt earlier outputs: {', '.join(rebuilt)}")
    return observed


def timed_make(build, env, target, limit, profiling):
    start = time.monotonic()
    with subprocess.Popen(
        ["make", "-j4", "-f", "Makefile", target, *profiling],
        cwd=build, env=env, start_new_session=True,
    ) as process:
        try:
            status = process.wait(timeout=max(0, limit - (time.monotonic() - start)))
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            status = 1
            print(f"{target} exceeded {limit}s", file=sys.stderr)
    return status, time.monotonic() - start


def measure():
    with tempfile.TemporaryDirectory(prefix="cattexp-timing-") as directory:
        build = Path(directory).resolve() / "rocq"
        if build.is_relative_to(ROOT):
            raise ValueError("the timing directory must be outside the Rocq source tree")
        shutil.copytree(ROOT, build, ignore=shutil.ignore_patterns(
            "Makefile.rocq", "Makefile.rocq.conf", ".Makefile.rocq.d", "Makefile.rocq.local*",
            "_build", "_opam", ".coq-native", "__pycache__", ".lia.cache",
            "*.vo", "*.vos", "*.vok", "*.glob", ".*.aux", "*.v.timing", "*.v.wall",
            "*.cmi", "*.cmo", "*.cmx", "*.o",
        ))

        env = timing_environment(build)
        env["CATTEXP_TIMING_ROCQ"] = check_pins(build, env)
        stages = library_stages((build / "_RocqProject").read_text(encoding="utf-8"))
        compiler = shlex.join([sys.executable, "-B", str(build / "check_timing.py"), "--compile"])
        profiling = ["TIMING=1", "TIMED=", f"TIMECMD={compiler}"]
        failed = 0
        compiled = []
        previous = {}
        for target in ("parts-ab", "tests", "parts-cd", "part-e"):
            testing = target == "tests"
            limit = TEST_LIMIT if testing else BUILD_LIMIT
            status, elapsed = timed_make(build, env, target, limit, profiling)
            if status:
                print(f"{target} failed after {elapsed:.3f}s (limit {limit}s)", file=sys.stderr)
                return 1
            if testing:
                previous = snapshot(build, compiled, previous, testing=True)
                print(f"Fast tests  {elapsed:.3f}s (limit {limit}s)", flush=True)
                failed |= elapsed > limit
            else:
                files = stages[target]
                compiled.extend(files)
                previous = snapshot(build, compiled, previous)
                failed |= report(target, build, files, elapsed)
        return int(bool(failed))


if __name__ == "__main__":
    try:
        status = timed_compile(sys.argv[2:]) if sys.argv[1:2] == ["--compile"] else measure()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Timing failed: {error}", file=sys.stderr)
        status = 1
    sys.exit(status)
