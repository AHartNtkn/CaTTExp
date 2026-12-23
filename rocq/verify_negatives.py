"""Verify the bad cone claims and their controls with the CaTT DAG checker."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dag_query import (
    binding, item_words, order_actions, read_bucket, read_claims,
    rocq_action, rocq_item, rocq_list, rocq_ref, rocq_ty, stream_chunks,
    unpack_stream,
)


GENERATED = Path(__file__).resolve().parents[1] / "archive/agda/src/CaTTExp/Generated"


def cone_data(name):
    path = GENERATED / f"{name}Data.agda"
    text = path.read_text(encoding="utf-8")

    def stream(key):
        return unpack_stream(stream_chunks(path, text, key))

    return text, list(item_words(stream("coneRS"))), stream


def node_claim(name, node):
    text, items, stream = cone_data(name)
    words = iter(stream("coneXS"))
    rows = dict((key, row) for bucket in words for key, row in read_bucket(bucket, words))
    ctx = int(binding(text, "coneG")[0])
    row = rows[node]
    term = row[4]
    ty = [rows[endpoint][4] for endpoint in row[9:]]
    return [ctx, term, *ty], items, None


def oracle_claims(name):
    _, items, stream = cone_data(name)
    actions = list(order_actions(items, read_claims(stream("coneJS"))))
    entries = iter(stream("coneES"))
    for ctx in entries:
        dim = next(entries)
        ty = [next(entries) for _ in range(2 * dim)]
        t, u, witness = (next(entries) for _ in range(3))
        yield [ctx, witness, *ty, t, u], items, actions


def cases():
    yield "node_control", True, node_claim("ConeRunMult", 13)
    yield "node_wrong_type", False, node_claim("ConeRunBad", 13)
    original, = oracle_claims("ConeRunMultTab")
    good, bad = oracle_claims("ConeRunBadOracle")
    yield "oracle_control", True, original
    yield "oracle_correct_entry", True, good
    yield "oracle_wrong_entry", False, bad


def verify_executable(exe):
    with tempfile.TemporaryDirectory() as directory:
        for name, expected, (query, items, actions) in cases():
            path = Path(directory) / f"{name}.txt"
            with path.open("w", encoding="utf-8") as file:
                print(*query, file=file)
                for item in items:
                    print(*item, file=file)
                if actions is not None:
                    print("actions", file=file)
                    for action in actions:
                        print(*action, file=file)
            result = subprocess.run([exe, "--catt", path], capture_output=True, text=True)
            status = 0 if expected else 1
            if result.returncode != status:
                raise SystemExit(f"{name}: expected exit {status}, got {result.returncode}\n"
                                 + result.stdout + result.stderr)
            print(f"{name} {result.stdout.strip()}")


def emit_rocq():
    print("From Stdlib Require Import PArith.BinPos Lists.List.")
    print("From CaTTExp Require Import DagTable DagSchedule DagCatt Pure CattSide.")
    print("Import ListNotations.")
    for name, expected, ((ctx, term, *ty), items, actions) in cases():
        rocq_list(f"{name}_items", "item", map(rocq_item, items))
        query = f"(Build_query {rocq_ref(ctx)} {rocq_ref(term)} {rocq_ty(ty)})"
        if actions is None:
            checker = f"check_query pure catt_side {name}_items"
        else:
            rocq_list(f"{name}_actions", "action", map(rocq_action, actions))
            checker = f"check_scheduled_catt {name}_items {name}_actions"
        print(f"Example {name} : {checker} {query} = {str(expected).lower()}.")
        print("Proof. vm_compute. reflexivity. Qed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--exe", type=Path)
    mode.add_argument("--rocq", action="store_true")
    args = parser.parse_args()
    if args.rocq:
        emit_rocq()
    else:
        verify_executable(args.exe.resolve())
