"""Read an Agda *Data.agda export for the Rocq reference or scheduled checker."""
import argparse
from itertools import islice
from pathlib import Path
import re
import sys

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


def packed_rows(name, elements):
    def encode(number):
        if not 0 <= number < (1 << 63):
            raise ValueError("certificate field exceeds Uint63")
        digits = [chr(48 + (number & 31))]
        number >>= 5
        while number:
            digits.append(chr(93 + (number & 31)))
            number >>= 5
        return "".join(reversed(digits))

    print(f"Definition {name} : list PrimString.string := [")
    block, size = [], 0
    for row in elements:
        record = "".join(map(encode, row)) + "!"
        if len(record) > 250_000:
            raise ValueError("certificate record exceeds packed block size")
        if size + len(record) > 250_000:
            print(f'  "{"".join(block)}"%pstring;')
            block, size = [], 0
        block.append(record)
        size += len(record)
    if block:
        print(f'  "{"".join(block)}"%pstring')
    print("].")


def emit_rocq(query, items, actions=None, external=None, *, theory="catt", packed=False,
              mark_data=None, native=False):
    ctx, term, *ty = query
    module, side = {"catt": ("CattSide", "catt_side"),
                    "gray": ("GraySupport", "gray_side"),
                    "symbolic": ("GraySymbolicRule", "symbolic_side")}[theory]
    scheduled = f"check_scheduled_{theory}"
    against = f"check_external_{theory}"
    hint = f"{theory}_hint"
    print("From Stdlib Require Import PArith.BinPos Lists.List.")
    print(f"From CaTTExp Require Import DagTable DagSchedule DagQueryEq DagCatt DagGray Pure {module}.")
    if packed:
        print("From Stdlib Require Import PrimString Uint63.")
        print("From CaTTExp Require Import DagPacked.")
    if mark_data is not None:
        print("From CaTTExp Require Import Syntax DagMarks GrayMarks.")
    print("Import ListNotations.")
    if packed:
        items = list(items) if not isinstance(items, list) else items
        size = max(len(items), len(external[1]) if external is not None else 0)
        print(f"Definition shared_references := packed_references {size}%uint63.")

    def table(name, rows, ty, term_of, parser):
        if packed:
            packed_rows(f"{name}_data", rows)
            print(f"Definition {name} refs := decode_packed ({parser} refs) {name}_data.")
        else:
            rocq_list(name, ty, map(term_of, rows))

    table("sample", items, "item", rocq_item, "packed_item")
    print(f"Definition root := Build_query {rocq_ref(ctx)} {rocq_ref(term)} {rocq_ty(ty)}.")
    params = ["sample"]
    if actions is None:
        check = f"check_query pure {side} sample q"
    else:
        table("schedule", actions, "action", rocq_action, "packed_action")
        params.append("schedule")
        if external is None:
            check = f"{scheduled} sample schedule q"
        else:
            target, query_items, alignment = external
            table("query_items", query_items, "item", rocq_item, "packed_item")
            table("alignment", alignment, "(reference * reference)%type",
                  lambda pair: f"({rocq_ref(pair[0])}, {rocq_ref(pair[1])})", "packed_pair")
            print(f"Definition expected query_items alignment := Build_external_query query_items "
                  f"{rocq_ref(target[0])} {rocq_ty(target[1:])} alignment.")
            check = f"{against} sample schedule q (expected query_items alignment)"
            if packed:
                print("Definition target_query refs := match query_items refs, alignment refs with")
                print("  | Some q, Some pairs => Some (expected q pairs)")
                print("  | _, _ => None end.")
                check = (f"packed_external_check pure {side} {hint} (sample shared_references) "
                         "(schedule shared_references) q (target_query shared_references)")
    # Mark exports share the numbered item table with the typing claims.
    if mark_data is not None:
        annotations, claims, verdict = mark_data
        atoms = {0: "inv", 1: "ps_mark", 2: "grpd"}
        rocq_list("annotations", "(nat * mark)%type",
                  (f"({i}, {atoms[kind]}{f' {value}' if kind >= 2 else ''})"
                   for i, kind, value in annotations))
        rocq_list("mark_claims", "(reference * verdict)%type",
                  (f"({rocq_ref(i)}, Build_verdict {str(bool(inv)).lower()} {str(bool(ps)).lower()})"
                   for i, inv, ps in claims))
        flags = " ".join(str(bool(bit)).lower() for bit in verdict)
        mark_check = f"check_marks_on_query pure sample q annotations mark_claims (Build_verdict {flags})"
        if packed and external is not None:
            print(f"Definition typing_ok q := {check}.")
            print(f"Definition marks_ok q := match sample shared_references with "
                  f"Some sample => {mark_check} | None => false end.")
            check, mark_check = "typing_ok q", "marks_ok q"
        check = f"andb ({check}) ({mark_check})"

    if packed and external is None:
        print("Definition verify q :=")
        print(f"  match {', '.join(f'{name} shared_references' for name in params)} with")
        print(f"  | {', '.join(f'Some {name}' for name in params)} => {check}")
        print(f"  | {', '.join('_' for _ in params)} => false")
        print("  end.")
    else:
        print(f"Definition verify q := {check}.")
    compute = "native_compute" if native else "vm_compute"
    print("Example accepted : verify root = true.")
    if packed:
        # Qed checks the conversion through the selected evaluator. Avoid
        # evaluating the large certificate once in a tactic and again at Qed.
        cast = "native_cast_no_check" if native else "vm_cast_no_check"
        print(f"Proof. {cast} (eq_refl true). Qed.")
    else:
        print(f"Proof. {compute}. reflexivity. Qed.")
    if packed and external is not None:
        sound = f"{theory}_hint_sound"
        proof = "accepted" if mark_data is None else (
            "(proj1 (proj1 (Bool.andb_true_iff (typing_ok root) (marks_ok root)) accepted))")
        print("Opaque shared_references sample schedule root target_query.")
        print(f"Definition answer := packed_external_sound pure {side} {hint} (sample shared_references) "
              f"(schedule shared_references) root (target_query shared_references) {sound} {proof}.")
    if not packed and ty:
        print("Example wrong_type :")
        print("  verify (Build_query (query_ctx root) (query_term root) rstar) = false.")
        print(f"Proof. {compute}. reflexivity. Qed.")


MARK_NAMES = {"minv": "inv", "mps": "ps", "mgrpd": "grpd", "mtrunc": "trunc"}


def mark_code(kind, grade):
    # The kernel has no trunc mark. kcheck writes trunc n as n + 2, and on an
    # object it entails the same groupoid marks as grpd (max 1 (n + 1)).
    if kind == "trunc":
        return 2, max(1, grade - 1)
    return {"inv": 0, "ps": 1, "grpd": 2}[kind], grade


def read_marks(path, text):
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
        marks.append([level, *mark_code(MARK_NAMES.get(graded or atom, graded or atom), int(grade or 0))])
    check = path.with_name(stem + "Check.agda").read_text(encoding="utf-8")
    expected = re.search(r"^markedOK : .* \(ip (true|false) (true|false)\) ≡ true$", check, re.MULTILINE)
    if not expected:
        raise ValueError("missing expected root mark verdict")
    verdict = [int(bit == "true") for bit in expected.groups()]
    values = iter(unpack_stream(stream_chunks(path, text, "marksS")))
    claims = []
    for bucket in values:
        for id_, words in read_bucket(bucket, values):
            if words not in ([0], [1], [2], [3]):
                raise ValueError(f"invalid mark bits {words}")
            claims.append([id_, words[0] >> 1, words[0] & 1])
    return marks, claims, verdict


def native_problem(path, index):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checker"))
    import dag_export

    problems = dag_export.load(path)
    if not 0 <= index < len(problems):
        raise ValueError(f"problem {index} is outside the export's {len(problems)} problems")
    _, ctx, ty, witness, marked = problems[index]
    cert = dag_export.dag_cert
    table, g, n, a = cert.build(ctx, ty, witness)
    query = [g, n, *cert.flat(a)]
    items = [cert.item_list(item) for item in table.items]
    actions = order_actions(items, ((c, t, cert.flat(T)) for (c, t), T in table.J.items()))

    target_table = cert.Cert()
    target = [target_table.ctx(ctx), *cert.flat(target_table.ty(ty))]
    target_items = [cert.item_list(item) for item in target_table.items]
    external = target, target_items, align_tables(query, items, target, target_items)

    marks = None
    if marked is not None:
        annotations, native_claims, root_mark = marked
        claims = {table.tm_memo[id(t)][1]: code - 1 for t, code in native_claims}
        marks = ([(i, *mark_code(kind, grade)) for i, kind, grade in annotations],
                 [(i, code >> 1, code & 1) for i, code in sorted(claims.items())],
                 [(root_mark - 1) >> 1, (root_mark - 1) & 1])
    return query, items, actions, external, marks


def emit_mark_stream(mark_data):
    annotations, claims, verdict = mark_data
    print(*verdict)
    print(len(annotations))
    for rows in (annotations, claims):
        for row in rows:
            print(*row)


def emit_certificate_stream(query, items, actions, external):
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Agda *Data.agda or kcheck --dagjson export")
    mode = parser.add_mutually_exclusive_group()
    parser.add_argument("--rocq", action="store_true", help="emit Rocq checks for a positive-dimensional CaTT root")
    mode.add_argument("--marks", action="store_true", help="emit annotations and mark claims")
    mode.add_argument("--scheduled", action="store_true", help="emit the typing claims in dependency order")
    parser.add_argument("--query-table", type=Path, help="independent Agda *QTable.agda query")
    parser.add_argument("--theory", choices=["catt", "gray", "symbolic"],
                        help="side condition for the Rocq module")
    parser.add_argument("--packed", action="store_true", help="emit packed primitive strings in Rocq")
    parser.add_argument("--with-marks", action="store_true", help="check the exported mark claims in Rocq")
    parser.add_argument("--problem", type=int, help="zero-based problem index in a JSON export")
    parser.add_argument("--native", action="store_true", help="evaluate using native_compute")
    args = parser.parse_args()
    if args.rocq and args.marks:
        parser.error("--rocq and --marks cannot be used together")
    if args.query_table and not args.scheduled:
        parser.error("--query-table requires --scheduled")
    if (args.packed or args.with_marks or args.theory or args.native) and not args.rocq:
        parser.error("--packed, --with-marks, --theory and --native require --rocq")
    if args.source.suffix == ".json":
        if args.query_table:
            parser.error("JSON input supplies its own query")
        query, items, actions, external, marks = native_problem(args.source, args.problem or 0)
        if (args.with_marks or args.marks) and marks is None:
            parser.error("this JSON problem has no mark claims")
        if args.marks:
            emit_mark_stream(marks)
        elif args.rocq:
            emit_rocq(query, items, actions, external, theory=args.theory or "gray", packed=args.packed,
                      mark_data=marks, native=args.native)
        else:
            emit_certificate_stream(query, items, actions, external)
        return
    if args.problem is not None:
        parser.error("--problem requires JSON input")
    text = args.source.read_text(encoding="utf-8")
    if args.marks:
        emit_mark_stream(read_marks(args.source, text))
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
        mark_data = read_marks(args.source, text) if args.with_marks else None
        emit_rocq(query, items, actions, external, theory=args.theory or "catt", packed=args.packed,
                  mark_data=mark_data, native=args.native)
        return
    emit_certificate_stream(query, items, actions, external)


if __name__ == "__main__":
    main()
