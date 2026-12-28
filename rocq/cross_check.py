"""Translate kcheck's generated KcheckCross.agda into Rocq evaluation checks."""
import argparse
from pathlib import Path
import re
import sys


PREAMBLE = """From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax CheckWith GraySupport GrayMarks Pure.
Import ListNotations.
Local Notation "'E'" := (@empty Empty_set).
Local Notation "'Oty'" := (@star Empty_set).
Local Notation "'ES'" := (@sub_empty Empty_set).
Local Infix "++ty" := extend (at level 50, left associativity).
Local Infix "++tm" := sub_extend (at level 50, left associativity).
Definition is_some {A : Type} (x : option A) :=
  match x with Some _ => true | None => false end.
(* kcheck writes trunc n as n + 2. On an object it says what this mark says. *)
Definition truncated offset := grpd (Nat.max 1 (offset - 1)).
"""

DECLARATION = re.compile(r"(f[0-9]+[hc][0-9]+-[ΘAΓ]|f[0-9]+c[0-9]+-ms) : (Ctx|Ty|MG\.Marks)")
REFERENCE = re.compile(r"\bf[0-9]+[hc][0-9]+-(?:[ΘAΓ]|ms)\b")
RENAMES = {
    "ε": "E", "⋆": "Oty", "⟨⟩": "ES", "▸": "++ty", ",ₛ": "++tm", "∷": "::",
    "SV.sideG": "gray_side", "is-just": "is_some", "V.infer": "infer_pure",
    "MG.judge": "judge pure", "MG.ip": "Build_verdict",
    "MG.minv": "inv", "MG.mps": "ps_mark", "MG.mgrpd": "grpd", "MG.mtrunc": "truncated",
    "≡": "=",
}
TOKENS = re.compile("|".join(map(re.escape, RENAMES)))
TYPES = {"Ctx": "Ctx Empty_set", "Ty": "Ty Empty_set", "MG.Marks": "marks"}


def identifier(name):
    return name.replace("-", "_").replace("Θ", "ctx").replace("Γ", "ctx")


def translate(expression):
    expression = REFERENCE.sub(lambda match: identifier(match[0]), expression)
    return TOKENS.sub(lambda match: RENAMES[match[0]], expression)


def emit_extraction(names, out):
    print("From Corelib Require Import Extraction.", file=out)
    print("From Stdlib Require Import extraction.ExtrOcamlBasic.", file=out)
    print("Definition parity_verdicts := [" + "; ".join(names) + "].", file=out)
    print("Extraction Language OCaml.", file=out)
    print('Set Extraction Output Directory ".".', file=out)
    print('Extraction "cross_runner.ml" parity_verdicts.', file=out)


def generate(lines, out, symbolic=False, extract=False):
    """Consume only the definition and refl forms written by the exporter."""
    print(PREAMBLE, file=out)
    if symbolic:
        print("From CaTTExp Require Import GraySymbolicRule.", file=out)
        print("Definition infer_symbolic := infer pure symbolic_side.", file=out)
    if extract:
        print("""From Stdlib Require Import Bool.Bool.
Definition same_verdict a b := Bool.eqb (jinv a) (jinv b) && Bool.eqb (jps a) (jps b).
""", file=out)
    indexed = iter(enumerate(lines, 1))
    names = []
    counts = {"side": 0, "infer": 0, "mark": 0}
    for n, source in indexed:
        if not source or source.startswith(("--", "module ", "open import ", "import ")):
            continue
        declaration = DECLARATION.fullmatch(source)
        if declaration:
            name, ty = declaration.groups()
            _, body = next(indexed, (n, ""))
            prefix = name + " = "
            if not body.startswith(prefix):
                raise ValueError(f"line {n}: missing body of {name}")
            expr = translate(body.removeprefix(prefix))
            print(f"Definition {identifier(name)} : {TYPES[ty]} := {expr}.", file=out)
            continue

        claim = source.removeprefix("_ : ")
        forms = (("SV.sideG ", "side"), ("is-just (V.infer ", "infer"), ("MG.judge ", "mark"))
        kind = next((key for start, key in forms if claim.startswith(start)), None)
        if not source.startswith("_ : ") or kind is None:
            raise ValueError(f"line {n}: unexpected exporter form: {source[:70]}")
        _, proof = next(indexed, (n, ""))
        if proof != "_ = refl":
            raise ValueError(f"line {n}: expected an Agda refl proof")
        counts[kind] += 1
        expression = translate(claim)
        if symbolic:
            expression = expression.replace("gray_side ", "symbolic_side ").replace("infer_pure ", "infer_symbolic ")
        name = f"{kind}_{n}"
        if extract:
            actual, expected = expression.rsplit(" = ", 1)
            compare = "same_verdict" if kind == "mark" else "Bool.eqb"
            print(f"Definition {name} := {compare} ({actual}) ({expected}).", file=out)
            names.append(name)
        else:
            print(f"Example {name} : {expression}.\nProof. vm_compute. reflexivity. Qed.", file=out)
    if not all(counts.values()):
        raise ValueError(f"missing expected exporter claims: {counts}")
    if extract:
        emit_extraction(names, out)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="KcheckCross.agda emitted by kcheck --agda")
    parser.add_argument("--symbolic", action="store_true", help="check the symbolic Gray side condition")
    parser.add_argument("--extract", action="store_true", help="extract the verdict comparisons to OCaml")
    args = parser.parse_args()
    counts = generate(args.source.read_text(encoding="utf-8").splitlines(), sys.stdout, args.symbolic, args.extract)
    print(", ".join(f"{n} {kind} checks" for kind, n in counts.items()), file=sys.stderr)


if __name__ == "__main__":
    main()
