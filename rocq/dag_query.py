"""Read an Agda *Data.agda export for the Rocq reference or scheduled checker."""
import argparse
from itertools import islice
from pathlib import Path
import re

BUCKET_SIZE = 16
WORD_BASE = 1 << 24


def binding(text, name):
    match = re.search(rf"^{re.escape(name)} = *([^\n]*)", text, re.MULTILINE)
    if not match:
        raise ValueError(f"missing {name} in certificate")
    return match[1], match.end()


def stream_chunks(path, text, stream):
    body, end = binding(text, stream)
    if not body:
        block = text[end:].split("  []", 1)[0]
        yield from re.findall(r'^  "([^"]*)" ∷$', block, re.MULTILINE)
        return

    imports = {module.rsplit(".", 1)[-1]
               for module in re.findall(r"^open import ([\w.]+)$", text, re.MULTILINE)}
    for name in body.split(" ++ "):
        if not re.fullmatch(re.escape(stream) + r"[0-9]+", name):
            raise ValueError(f"unexpected stream component: {name}")
        module = f"{path.stem}{stream[0].upper()}{name.removeprefix(stream)}"
        if module not in imports:
            raise ValueError(f"missing stream import {module}")
        part = path.with_name(f"{module}.agda").read_text(encoding="utf-8")
        part_body, part_end = binding(part, name)
        if part_body:
            raise ValueError(f"unexpected inline stream {name}")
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


def unpack_item(value):
    item = []
    while value:
        value, digit = divmod(value, WORD_BASE)
        if not digit:
            raise ValueError("invalid packed item")
        item.append(digit - 1)
    return item


def read_bucket(bucket, values):
    for slot in range(BUCKET_SIZE):
        value = next(values, None)
        if value is None:
            raise ValueError("incomplete bucket")
        if value:
            yield bucket * BUCKET_SIZE + slot, unpack_item(value)


def item_words(values):
    values = iter(values)
    next_id = 0
    for bucket in values:
        for id_, item in read_bucket(bucket, values):
            if id_ != next_id:
                raise ValueError("item IDs are duplicated, out of order or missing")
            next_id += 1
            yield item


def read_claims(values):
    values = iter(values)
    seen = set()
    for ctx in values:
        buckets = next(values, None)
        if buckets is None:
            raise ValueError("missing claim bucket count")
        for _ in range(buckets):
            bucket = next(values, None)
            if bucket is None:
                raise ValueError("incomplete claim block")
            for term, claim in read_bucket(bucket, values):
                if not claim or claim[0] != 1 or (len(claim) - 1) % 2:
                    raise ValueError("invalid typing claim")
                if (ctx, term) in seen:
                    raise ValueError("duplicate typing claim")
                seen.add((ctx, term))
                yield ctx, term, claim[1:]


def order_actions(items, claims):
    # Dependencies of contexts and heads have smaller maximum IDs.
    # Claims in a new context can also depend on earlier terms there.
    typing = iter(sorted(claims, key=lambda claim: (max(claim[:2]), claim[1])))
    claim = next(typing, None)
    for id_, words in enumerate(items):
        if words[0] in (2, 3):
            yield [0, id_]
        elif words[0] == 4:
            yield [1, id_]
        while claim is not None and max(claim[:2]) == id_:
            ctx, term, ty = claim
            yield [2, ctx, term, *ty]
            claim = next(typing, None)
    if claim is not None:
        raise ValueError("claim points outside the item table")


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


def read_external(path):
    text = path.read_text(encoding="utf-8")
    ctx = int(binding(text, "qCtx")[0])
    words = binding(text, "qTy")[0].split(" ∷ ")
    if words.pop() != "[]":
        raise ValueError("external query type lacks a list terminator")
    dim, *ends = map(int, words)
    if dim < 0 or len(ends) != 2 * dim or min([ctx, *ends]) < 0:
        raise ValueError("invalid external query")
    items = list(item_words(unpack_stream(stream_chunks(path, text, "queryS"))))
    return [ctx, *ends], items


def align_tables(root, entries, query, query_entries):
    """Suggest an alignment. Rocq checks every pair and the two roots."""
    pending = [(query[0], root[0])]
    pending.extend(zip(query[1:], root[2:], strict=True))
    aligned = {}
    while pending:
        q, r = pending.pop()
        if q in aligned:
            if aligned[q] != r:
                raise ValueError("query node maps to two certificate IDs")
            continue
        aligned[q] = r
        a, b = query_entries[q], entries[r]
        if a[0] != b[0] or len(a) != len(b):
            raise ValueError("query and certificate shapes differ")
        if a[0] == 0:
            if a != b:
                raise ValueError("query and certificate variables differ")
        else:
            pending.extend(zip(a[1:], b[1:], strict=True))
    return sorted(aligned.items())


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


def rocq_action(words):
    match words:
        case [0, ctx]:
            return f"check_context {rocq_ref(ctx)}"
        case [1, head]:
            return f"check_coherence_head {rocq_ref(head)}"
        case [2, ctx, term, *ty]:
            return f"check_term_claim {rocq_ref(ctx)} {rocq_ref(term)} {rocq_ty(ty)}"
        case _:
            raise ValueError(f"invalid verification action {words}")


def rocq_list(name, ty, elements):
    # Bound the depth of each parsed list. The final list is right-associated
    # so computing it traverses each chunk only once.
    chunk_size = 256
    elements = iter(elements)
    first = list(islice(elements, chunk_size))

    def emit_chunk(label, chunk):
        print(f"Definition {label} : list {ty} := [")
        print(";\n".join(f"  {element}" for element in chunk))
        print("].")

    if len(first) < chunk_size:
        emit_chunk(name, first)
        return

    parts = []
    chunk = first
    while chunk:
        part = f"{name}_{len(parts)}"
        emit_chunk(part, chunk)
        parts.append(part)
        chunk = list(islice(elements, chunk_size))
    print(f"Definition {name} : list {ty} := {' ++ '.join(parts)}.")


def emit_rocq(query, items, actions=None, external=None):
    ctx, term, *ty = query
    print("From Stdlib Require Import PArith.BinPos Lists.List.")
    print("From CaTTExp Require Import DagTable DagSchedule DagQueryEq DagCatt Pure CattSide.")
    print("Import ListNotations.")
    rocq_list("sample", "item", map(rocq_item, items))
    print(f"Definition root := Build_query {rocq_ref(ctx)} {rocq_ref(term)} {rocq_ty(ty)}.")
    if actions is None:
        print("Definition verify := check_query pure catt_side sample.")
    else:
        rocq_list("schedule", "action", map(rocq_action, actions))
        if external is None:
            print("Definition verify := check_scheduled_catt sample schedule.")
        else:
            target, query_items, alignment = external
            rocq_list("query_items", "item", map(rocq_item, query_items))
            rocq_list("alignment", "(reference * reference)%type",
                      (f"({rocq_ref(q)}, {rocq_ref(r)})" for q, r in alignment))
            print(f"Definition expected := Build_external_query query_items "
                  f"{rocq_ref(target[0])} {rocq_ty(target[1:])} alignment.")
            print("Definition verify q := check_external_catt sample schedule q expected.")
    print("Example accepted : verify root = true.")
    print("Proof. vm_compute. reflexivity. Qed.")
    print("Example wrong_type :")
    print("  verify (Build_query (query_ctx root) (query_term root) rstar) = false.")
    print("Proof. vm_compute. reflexivity. Qed.")


def emit_marks(path, text):
    stem = path.stem.removesuffix("Data")
    query = path.with_name(stem + "Query.agda").read_text(encoding="utf-8")
    body, _ = binding(query, "queryMarks")
    row = re.compile(r"\(([0-9]+) , (minv|mps|\((mgrpd|mtrunc) ([0-9]+)\))\)")
    marks = []
    parts = body.split(" ∷ ")
    if parts.pop() != "[]":
        raise ValueError("mark list lacks a terminator")
    for part in parts:
        parsed = row.fullmatch(part)
        if not parsed:
            raise ValueError(f"invalid mark annotation: {part}")
        level, atom, graded, grade = parsed.groups()
        marks.append([level, {"minv": 0, "mps": 1, "mgrpd": 2, "mtrunc": 3}[graded or atom], grade or 0])
    check = path.with_name(stem + "Check.agda").read_text(encoding="utf-8")
    expected = re.search(r"^markedOK : .* \(ip (true|false) (true|false)\) ≡ true$", check, re.MULTILINE)
    if not expected:
        raise ValueError("missing expected root mark verdict")
    print(*(int(bit == "true") for bit in expected.groups()))
    print(len(marks))
    for mark in marks:
        print(*mark)
    values = iter(unpack_stream(stream_chunks(path, text, "marksS")))
    for bucket in values:
        for id_, words in read_bucket(bucket, values):
            if words not in ([0], [1], [2], [3]):
                raise ValueError(f"invalid mark bits {words}")
            print(id_, words[0] >> 1, words[0] & 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Agda *Data.agda export")
    mode = parser.add_mutually_exclusive_group()
    parser.add_argument("--rocq", action="store_true", help="emit Rocq checks for a positive-dimensional CaTT root")
    mode.add_argument("--marks", action="store_true", help="emit annotations and mark claims")
    mode.add_argument("--scheduled", action="store_true", help="emit the typing claims in dependency order")
    parser.add_argument("--query-table", type=Path, help="independent Agda *QTable.agda query")
    args = parser.parse_args()
    if args.rocq and args.marks:
        parser.error("--rocq and --marks cannot be used together")
    if args.query_table and not args.scheduled:
        parser.error("--query-table requires --scheduled")
    text = args.source.read_text(encoding="utf-8")
    if args.marks:
        emit_marks(args.source, text)
        return
    query = read_query(text)
    items = item_words(unpack_stream(stream_chunks(args.source, text, "itemsS")))
    actions = None
    external = None
    if args.scheduled:
        items = list(items)
        stream = unpack_stream(stream_chunks(args.source, text, "claimsS"))
        actions = order_actions(items, read_claims(stream))
    if args.query_table:
        target, query_items = read_external(args.query_table)
        external = target, query_items, align_tables(query, items, target, query_items)
    if args.rocq:
        if len(query) == 2:
            parser.error("--rocq expects a positive-dimensional root")
        emit_rocq(query, items, actions, external)
        return
    print(*query)
    for words in items:
        print(*words)
    if actions is not None:
        print("actions")
        for action in actions:
            print(*action)
    if external is not None:
        target, query_items, alignment = external
        print("query")
        print(*target)
        for words in query_items:
            print(*words)
        print("alignment")
        for pair in alignment:
            print(*pair)


if __name__ == "__main__":
    main()
