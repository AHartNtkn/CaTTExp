"""Replay kernel export claims whose dependencies use only CaTT and DES."""
import argparse
from pathlib import Path
import re
import sys

from cross_check import emit_extraction

DECLARATION = re.compile(r"(f[0-9]+[a-z][0-9]+(?:-[\wΘΓ]+)?) : (Tm|Ty|Ctx|Bool)")
NAME = re.compile(r"\bf[0-9]+[a-z][0-9]+(?:-[\wΘΓ]+)?\b")
DES = re.compile(r"bnd \(kd \(des (linvK|rinvK|unitLK|unitRK) ([1-9][0-9]*)\)\) 0 ε ")
MARK_ENTRY = re.compile(r"▸\[ (.*?) \] ")
KIND = dict(linvK="left_inverse", rinvK="right_inverse",
            unitLK="left_cancel", unitRK="right_cancel")
TOKENS = {"ε": "E", "⋆": "Oty", "⟨⟩": "ES", "▸": "++ty", ",ₛ": "++tm"}

PREAMBLE = """From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax CheckWith GrayMarks DesHeads
  Kernel.Marks Kernel.Typing Kernel.Names.
Import ListNotations.
Local Notation "'E'" := (@empty kernel_name).
Local Notation "'Oty'" := (@star kernel_name).
Local Notation "'ES'" := (@sub_empty kernel_name).
Local Infix "++ty" := extend (at level 50, left associativity).
Local Infix "++tm" := sub_extend (at level 50, left associativity).
"""


def name_in_rocq(name):
    return name.replace("-", "_").replace("Θ", "ctx").replace("Γ", "ctx")


def translated(body):
    def application(match):
        kind, dimension = match.groups()
        return f"apply_des primitive (Build_des_name {KIND[kind]} {int(dimension) - 1}) "

    body = DES.sub(application, body)
    if re.search(r"\b(?:bnd|bvar|cst)\b", body):
        return None
    marks = []
    for i, clause in enumerate(MARK_ENTRY.findall(body)):
        entries = clause.split(" ∷ ")
        if entries.pop() != "[]":
            raise ValueError(f"invalid mark list: {clause}")
        for mark in entries:
            if mark == "minv":
                rocq_mark = "inv"
            elif mark == "mps":
                rocq_mark = "ps_mark"
            elif re.fullmatch(r"mgrpd [0-9]+", mark):
                rocq_mark = "grpd " + mark.split()[1]
            else:
                return None
            marks.append(f"({i}, {rocq_mark})")
    body = MARK_ENTRY.sub("▸ ", body)
    for before, after in TOKENS.items():
        body = body.replace(before, after)
    return NAME.sub(lambda match: name_in_rocq(match[0]), body), marks


def bool_claim(body):
    negative = body.startswith("not (")
    if negative:
        body = body.removeprefix("not (").removesuffix(")")
    if body.startswith("checks "):
        _, ctx, term, ty = body.split()
        ctx, term, ty = map(name_in_rocq, (ctx, term, ty))
        expect = str(not negative).lower()
        return "typing", f"type_matches kernel_names (infer_term 1 no_definitions {ctx}_ms {ctx} {term}) {ty} = {expect}"
    match = re.fullmatch(r"mark (\S+) minv (.+) ==B (true|false)", body)
    if match and not negative:
        ctx, term, expect = match.groups()
        ctx = name_in_rocq(ctx)
        term, _ = translated(term)
        return "invertibility", f"jinv (judge_term no_definitions {ctx}_ms {ctx} {term}) = {expect}"
    raise ValueError(f"unsupported claim: {body[:100]}")


def replay(lines, extract=False):
    print(PREAMBLE)
    counts = {}
    checks = []
    available = set()
    indexed = iter(enumerate(lines, 1))
    for number, line in indexed:
        declaration = DECLARATION.fullmatch(line)
        if not declaration:
            continue
        name, kind = declaration.groups()
        _, definition = next(indexed)
        prefix = name + " = "
        if not definition.startswith(prefix):
            raise ValueError(f"line {number}: missing body of {name}")
        body = definition.removeprefix(prefix)
        if not set(NAME.findall(body)) <= available:
            continue
        value = translated(body)
        if value is None:
            continue
        identifier = name_in_rocq(name)
        available.add(name)
        text, marks = value
        if kind == "Bool":
            category, claim = bool_claim(body)
            verdict = category if not body.startswith("not (") else "rejection"
            counts[verdict] = counts.get(verdict, 0) + 1
            if extract:
                actual, expected = claim.rsplit(" = ", 1)
                print(f"Definition {identifier} := Bool.eqb ({actual}) ({expected}).")
                checks.append(identifier)
            else:
                print(f"Example {identifier} : {claim}.\nProof. vm_compute. reflexivity. Qed.")
        else:
            print(f"Definition {identifier} : {kind} kernel_name := {text}.")
            if kind == "Ctx":
                print(f"Definition {identifier}_ms : marks := [{'; '.join(marks)}].")
    if extract:
        emit_extraction(checks, sys.stdout)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--extract", action="store_true", help="extract the checker verdict comparisons")
    args = parser.parse_args()
    counts = replay(args.source.read_text(encoding="utf-8").splitlines(), args.extract)
    print(", ".join(f"{value} {key} checks" for key, value in counts.items()), file=sys.stderr)
