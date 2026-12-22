"""Read the item table and root query from an Agda *Data.agda export.

This adapter projects out the query for the reference checker. The Agda
typing, marks, and free-variable claims are not input to that checker.
"""
import argparse
from pathlib import Path
import re

BUCKET_SIZE = 16
WORD_BASE = 1 << 24


def binding(text, name):
    match = re.search(rf"^{re.escape(name)} = *([^\n]*)", text, re.MULTILINE)
    if not match:
        raise ValueError(f"missing {name} in certificate")
    return match[1], match.end()


def item_chunks(path, text):
    body, end = binding(text, "itemsS")
    if not body:
        block = text[end:].split("  []", 1)[0]
        yield from re.findall(r'^  "([^"]*)" ∷$', block, re.MULTILINE)
        return

    imports = re.findall(r"^open import (\w+)$", text, re.MULTILINE)
    for name in body.split(" ++ "):
        if not re.fullmatch(r"itemsS[0-9]+", name):
            raise ValueError(f"unexpected item stream component: {name}")
        module = f"{path.stem}I{name.removeprefix('itemsS')}"
        if module not in imports:
            raise ValueError(f"missing item stream import {module}")
        part = path.with_name(f"{module}.agda").read_text(encoding="utf-8")
        part_body, part_end = binding(part, name)
        if part_body:
            raise ValueError(f"unexpected inline item stream {name}")
        block = part[part_end:].split("  []", 1)[0]
        yield from re.findall(r'^  "([^"]*)" ∷$', block, re.MULTILINE)


def unpack_stream(chunks):
    acc = 0
    pending = False
    for chunk in chunks:
        for char in chunk:
            code = ord(char)
            if 93 <= code <= 124:
                acc = acc * 32 + code - 93
                pending = True
            elif 48 <= code <= 79:
                yield acc * 32 + code - 48
                acc = 0
                pending = False
            else:
                raise ValueError("invalid packed digit")
    if pending:
        raise ValueError("truncated packed digit")


def item_words(values):
    values = iter(values)
    next_id = 0
    for bucket in values:
        for slot in range(BUCKET_SIZE):
            value = next(values, None)
            if value is None:
                raise ValueError("incomplete item bucket")
            if value == 0:
                continue
            if bucket * BUCKET_SIZE + slot != next_id:
                raise ValueError("item IDs are duplicated, out of order or missing")
            next_id += 1
            item = []
            while value:
                value, digit = divmod(value, WORD_BASE)
                if not digit:
                    raise ValueError("invalid packed item")
                item.append(digit - 1)
            yield item


def read_query(text):
    ctx = int(binding(text, "rootCtx")[0])
    term = int(binding(text, "rootTm")[0])
    words = binding(text, "rootTy")[0].split(" ∷ ")
    if words.pop() != "[]":
        raise ValueError("root type lacks a list terminator")
    dim, *ends = map(int, words)
    if dim < 0 or len(ends) != 2 * dim or min([ctx, term, *ends]) < 0:
        raise ValueError("invalid root query")
    return [ctx, term, *ends]


def rocq_ref(n):
    return f"{n + 1}%positive"


def rocq_ty(words):
    if len(words) % 2:
        raise ValueError("incomplete type boundary")
    ty = "rstar"
    for source, target in zip(words[::2], words[1::2]):
        ty = f"(rarr {ty} {rocq_ref(source)} {rocq_ref(target)})"
    return ty


def rocq_item(words):
    match words:
        case [0, i]:
            return f"item_var {i}"
        case [1, head, *args]:
            return f"item_coh {rocq_ref(head)} [{'; '.join(map(rocq_ref, args))}]"
        case [2]:
            return "item_empty"
        case [3, ctx, *ty]:
            return f"item_extend {rocq_ref(ctx)} {rocq_ty(ty)}"
        case [4, ctx, *ty]:
            return f"item_head {rocq_ref(ctx)} {rocq_ty(ty)}"
        case _:
            raise ValueError(f"invalid item {words}")


def emit_rocq(query, items):
    ctx, term, *ty = query
    print("From Stdlib Require Import PArith.BinPos Lists.List.")
    print("From CaTTExp Require Import DagTable Pure CattSide.")
    print("Import ListNotations.")
    print("Definition sample : list item := [")
    print(";\n".join(f"  {rocq_item(words)}" for words in items))
    print("].")
    print(f"Definition root := Build_query {rocq_ref(ctx)} {rocq_ref(term)} {rocq_ty(ty)}.")
    print("Example accepted : check_query pure catt_side sample root = true.")
    print("Proof. vm_compute. reflexivity. Qed.")
    print("Example wrong_type :")
    print("  check_query pure catt_side sample (Build_query (query_ctx root) (query_term root) rstar) = false.")
    print("Proof. vm_compute. reflexivity. Qed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Agda *Data.agda export")
    parser.add_argument("--rocq", action="store_true", help="emit evaluation checks for a positive-dimensional root")
    args = parser.parse_args()
    text = args.source.read_text(encoding="utf-8")
    query = read_query(text)
    items = item_words(unpack_stream(item_chunks(args.source, text)))
    if args.rocq:
        if len(query) == 2:
            parser.error("--rocq expects a positive-dimensional root")
        emit_rocq(query, items)
    else:
        print(*query)
        for words in items:
            print(*words)


if __name__ == "__main__":
    main()
