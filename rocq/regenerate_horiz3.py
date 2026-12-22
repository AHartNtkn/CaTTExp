"""Regenerate the Horiz3 query 2 answer and certificate without Agda."""
import argparse
from pathlib import Path
import pickle
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parents[1] / "tools"


def generate(directory, limit):
    # The producer and emitter share the repository's CaTT term format.
    sys.path.insert(0, str(TOOLS))
    import rc_query2

    sys.setrecursionlimit(1_000_000)
    answer = directory / "answer.pkl"
    if not answer.exists():
        witness = rc_query2.full(limit, str(directory / "descent-cache.pkl"))
        if witness is None:
            raise SystemExit("the Horiz3 query 2 producer returned no answer")
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode="wb", dir=directory, delete=False) as output:
                temporary = Path(output.name)
                pickle.dump(witness, output, protocol=pickle.HIGHEST_PROTOCOL)
            temporary.replace(answer)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)

    subprocess.run([sys.executable, str(TOOLS / "dag_horiz3_q2.py"), str(answer), str(directory)],
                   check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--oracle-limit", type=int, default=120)
    args = parser.parse_args()
    if args.oracle_limit <= 0:
        parser.error("--oracle-limit must be positive")
    args.directory.mkdir(parents=True, exist_ok=True)
    generate(args.directory, args.oracle_limit)
