"""Time one build command. Keep startup small for the per-file make hook."""

import os
import shutil
import subprocess
import sys
import time


def timed_compile(command):
    source = command[-1]
    compiler = None
    compile_source = command[1:2] == ["compile"] and source.endswith(".v")
    if compile_source:
        compiler = shutil.which(command[0])
        verified = os.environ.get("CATTEXP_TIMING_ROCQ")
        if not compiler or os.path.realpath(compiler) != verified:
            raise ValueError(f"compiler {command[0]!r} is not the verified Rocq executable")
    start = time.monotonic()
    status = subprocess.run(command, executable=compiler).returncode
    elapsed = time.monotonic() - start
    if status == 0 and compile_source:
        with open(source + ".wall", "w", encoding="ascii") as output:
            output.write(str(elapsed))
    return status


if __name__ == "__main__":
    try:
        sys.exit(timed_compile(sys.argv[1:]))
    except (OSError, ValueError) as error:
        sys.exit(f"Timing failed: {error}")
