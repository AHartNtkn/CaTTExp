#!/usr/bin/env python3
"""Put the coherence rule for invertible cells into the spec (ledger S105).

The new text of chapter 3 and of sheet section 4 is in the two drafts beside this
file. The smaller edits, in the other chapters and in the two tables, are below.

    python3 notes/drafts/switch_invertible_cells.py          check that every edit still applies
    python3 notes/drafts/switch_invertible_cells.py --apply  make the edits in this checkout

Not here, because it goes with the fibration types: chapter 3 section 3.9, sheet
section 7, (tr-cc), and the entries of the tables that belong to them.
Chapter 8 is not here either. Its new text is PR 2843 (branch
claude/spec8-one-rule-1797990351). Merge that branch first.
"By (ind)" and "by (CYL-ind)" stay in the text: both are derived rules now.

After --apply:
  1. python3 tools/check_derived_rules.py. It names the entries that use (CONN),
     which this script removes. They rest on the fibration types and go with them.
  2. compare each changed rule with its proof, then
     python3 tools/check_rule_conditions.py --accept NAME ...
  3. delete notes/drafts/spec-03-*, sheet-04-* and this file.
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CH = {n: f"spec/{f}" for n, f in {
    0: "00-principles.md", 1: "01-core-syntax.md", 2: "02-lax-core.md", 3: "03-invertibility-markings.md",
    4: "04-context-checking.md", 6: "06-limits-representables.md", 7: "07-free-objects.md",
    9: "09-ordinary-math.md"}.items()}
SHEET = "spec/kernel-summary.md"
DERIVED = "notes/derived-rules.toml"
CONDITIONS = "notes/rule-conditions.toml"


def part(name, start, end):
    """The text of a draft from `start` up to `end`."""
    text = (HERE / name).read_text(encoding="utf-8")
    i = text.index(start)
    return text[i:text.index(end, i)]


D3, D4 = "spec-03-invertible-cells.md", "sheet-04-invertible-cells.md"

# (file, first words of the old text, first words after it, new text).
# The two are equal where the new text is inserted.
SECTIONS = [
    (CH[3], "The lax core makes every interchanger", "## 3.1 Notation", part(D3, "The lax core makes every interchanger", "## 3.1 Notation")),
    (CH[3], "## 3.2 The type", "### Objects with data", part(D3, "## 3.2 The type", "### Objects with data")),
    (CH[3], "## 3.3 What is derived", "- **Inverses.** For e", part(D3, "## 3.3 What is derived", "*(The rest of §3.3")),
    (SHEET, "## 4. Invertible cells", "**Notation for data.**", part(D4, "## 4. Invertible cells", "**Notation for data.**")),
    (CH[1], "**Invertible cells, and the binder (ind)**", "**Fibration types, and certificates", """**Invertible cells** (chapter 3, §3.2). The type t ≡ u stands beside t → u. Its rule is the coherence rule, and it binds nothing new.
```
Types   A, B ::= ⋆ | t →_A u | t ≡_B u | Q            Q a fibration type
Terms   t, u ::= … | coh_{Δ, A; Θ, A₀, ρ}[σ] | cohβ_{Δ, A; Θ, A₀, ρ}[γ] | eqv(t; s, s′; l, r) | eqv°(t; s, s′; l, r)
```
The index of coh also lists the cells of Δ that are contracted. refl, (ind), comp and (CYL-ind) are derived.

"""),
    (CH[1], "| refl_a | a |", "| f ∘ ⟪L, g, R⟫ |", """| coh_{Δ, A; Θ, A₀, ρ}[σ], cohβ_{…}[γ] | Δ with the cells to contract, A, Θ, A₀, ρ; σ : Δ, or γ : Γ₀ | the context Γ₀ and κ are computed from Δ and the list of cells |
| eqv, eqv° | t, s, s′, l, r | t is written with its type a → b, and l and r with theirs |
"""),
    (CONDITIONS, '[[rule]]\nname = "refl"', '[[rule]]\nname = "no coinduction into ≡"', """[[rule]]
name = "coh′"
proof = "notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md"
proves = "## S2. (E): Δ → Γ₀ is an equivalence"
where = ["with y a variable that u does not mention"]
conditions = [
  { proof = "no variable in the support of u, or in that of B, depends on y.", rule = "with y a variable that u does not mention" },
  { proof = "have the value of an identity", rule = "a term of type ≡ and its arrow |c| have the value of an identity in 𝔉(Θ₀)" },
  { proof = "a coherence over a mixed context has the value of its contraction", rule = "A coherence over a context with cells of type ≡ has the value of its contraction." },
  { proof = "SC reads syntax, but only of the pattern A₀ over Θ, never of A over Δ.", rule = "(coh′) does not occur inside a pattern." },
  { proof = "so ⋆ is excluded here too", rule = "Δ ⊢ A a type of cells" },
]

[[rule]]
name = "coh-β"
proof = "notes/canonicity-one-coherence-rule.md"
proves = "Both sides have literally the same type, since A[κ] = A₀[ρ]."
none = "It has the premises of (coh′)."

[[rule]]
name = "eqv"
proof = "notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md"
proves = "(eqv) is sound in complete models."
where = ["a and b are objects, arrows, or parallel multimaps"]
conditions = [
  { proof = "give (eqv) the arity with two inverses", rule = "l : s ; t ≡ 1_b,   r : t ; s′ ≡ 1_a" },
  { proof = "The witness `data` is stated for arrows in the last gap only.", in = "notes/gaps-and-invertible-cells.md", rule = "with t in the last gap" },
]

[[rule]]
name = "ind"
proof = "notes/canonicity-one-coherence-rule.md"
proves = "> **Proposition 2.**"
conditions = [
  { proof = "Let A be a cell type over Γ, y : B, c : a ≡ y, of dimension n, with any formers in it.", rule = "A a type of cells or a multimap type" },
]

"""),
    (DERIVED, '[[rule]]\nname = "DES-inv"', '[[rule]]\nname = "DES-inv"', """[[rule]]
name = "ind"
proof = "notes/canonicity-one-coherence-rule.md"
[rule.uses]
"coh′" = "Then ind(d) is one instance of (coh)"
"coh-β" = "comp(d) is (coh-β) followed by one plain coherence"

"""),
]

# (CONN) goes: no wanted result uses min and max (notes/core-and-points-operations.md section 3).
SECTIONS += [
    (CONDITIONS, '[[rule]]\nname = "CONN"', '[[rule]]\n', ""),
    (DERIVED, '[[rule]]\nname = "(CONN) from (GLB) on the right"', '[[rule]]\n', ""),
]

# (file, old words, new words, how often the old words occur). Made first.
REPEATED = [
    (CONDITIONS, "Index contexts, positive contexts and pasting contexts have no variables of type ≡ and none of a fibration type.",
                 "Index contexts and positive contexts have no variables of type ≡, and these and the contexts of coherences have none of a fibration type.", 2),
    (CONDITIONS, "Index contexts, positive contexts and pasting contexts have no variables of type ≡",
                 "Index contexts and positive contexts have no variables of type ≡", 3),
]

# (file, old words, new words). The old words occur exactly once.
EDITS = [
    # ---- chapter 0
    (CH[0], "side condition computed on its own pasting context (Finster–Mimram);",
            "side condition computed on its own pasting context (Finster–Mimram). The context may also contain invertible cells, which are contracted first, as in Brunerie's rule for weak ω-groupoids (chapter 3, §3.2);"),
    (CH[0], "with its elements refl and path (chapter 3, §3.2). Its elements are cells,",
            "whose elements come from the coherence rule and from (eqv), for an arrow with an inverse (chapter 3, §3.2). Its elements are cells,"),
    (CH[0], "of which there are five: BREP", "of which there are four: BREP"),
    (CH[0], "(ind), induction on an invertible cell (chapter 3, §3.2); and (fib)", "and (fib)"),
    (CH[0], "(ind) becomes a case of the coherence rule, and FULL", "and FULL"),
    # ---- chapter 1
    (CH[1], "They are invertible with the witness `cmp` (chapter 3, §3.2), which gives their inverses,",
            "They have type ≡ (chapter 3, §3.2), which gives their inverses,"),
    (CH[1], "The formers of the type ≡ (refl, ind, comp, path, path°) are excluded like every other former, and no type ≡ occurs in Δ or in t →_A u.",
            "Of chapter 3, types t ≡ u and coherences over contexts with cells of type ≡ may occur, and such cells are contracted first (§3.2). (eqv), (coh-β) and coherences of the second form are excluded like every other former."),
    (CH[1], "So no term or type of chapter 3, no operation symbol", "So no operation symbol"),
    (CH[1], "In the present kernel they are derived terms with ind in them, so they are excluded, and nothing is lost: an invertible term over Δ is built from coherences of the coherence case, so its inverse is joined to a composite of reversed coherences, which may occur.",
            "In the present kernel the inverse of an invertible cell is itself a coherence, so it may occur."),
    (CH[1], "and five binding formers: BREP", "and four binding formers: BREP"),
    (CH[1], "(§6.10, sections over a groupoid), (ind) (§3.2, induction on an invertible cell) and (fib)", "(§6.10, sections over a groupoid) and (fib)"),
    (CH[1], "The kernel has five: BREP", "The kernel has four: BREP"),
    (CH[1], "(ind) (chapter 3, §3.2), which binds an end and an invertible cell in its motive, and (fib)", "and (fib)"),
    # ---- chapter 4
    (CH[4], "- The context of a **coherence** must be a pasting context.",
            "- The context of a **coherence** must be a pasting context, once its cells of type ≡ are contracted (chapter 3, §3.2)."),
    # ---- chapter 6
    (CH[6], "ε_h : ι ∘ ⟨h; π⟩ ⇒ h,  with the witness cmp", "ε_h : ι ∘ ⟨h; π⟩ ≡ h"),
    (CH[6], "E_α : ι·ᾱ ⇒ α  with the witness cmp      (no premise; ᾱ inv when α is, by LIFT-inv)",
            "E_α : ι·ᾱ ≡ α      (no premise; the same with ≡ in place of the arrow α, and then ᾱ : u ≡ u′)"),
    (CH[6], "That is (Core), the soundness of (ind) at a former in the motive", "That is (Core), the soundness of the coherence rule at a former in the type"),
    # ---- chapter 7
    (CH[7], """ a cell v : u → u′ of X,  and an invertible cell  R v ≅ θ  in Y
```
""", """ a cell v : u → u′ of X,  and an invertible cell  R v ≅ θ  in Y

 u, u′ parallel k-cells of X,   θ : R u ≡ R u′  in Y
──────────────────────────────────────────────    (LIFT≡_{k+1})
 a cell v : u ≡ u′ of X,  and an invertible cell  R v ≅ θ  in Y
```
The invertible cells have type ≡. The third form says that R reflects invertible cells. With it, the lift of an invertible θ is invertible.

"""),
    (CH[7], "The lift of an invertible θ is invertible, by the witness `lift` (chapter 3, §§3.2, 3.3).", "The lift of an invertible θ is invertible, by (LIFT≡) (chapter 3, §3.3)."),
    (CH[7], "the soundness of the witnesses of (path)", "the soundness of (LIFT≡)"),
    (CH[7], "Every β is `inv` by the witness `cmp`,", "Every β has type ≡,"),
    # ---- chapter 9
    (CH[9], "it is a clause on DESC's operations, with the witness `cmp`.", "it is a clause on DESC's operations, and gives an element of Inv."),
    (CH[9], "so the elements come from the witnesses `lift` and `data` of (path),", "so the elements come from (LIFT≡) and (eqv),"),
    (CH[9], "its comparison by the witness `cmp`, and Lemma C finishes", "its comparison has type ≡, and Lemma C finishes"),
    (CH[9], "BREP's comparison cells β and cone are arrows, `inv` by (path) with the witness `cmp`.", "BREP's comparison cells β and cone have type ≡."),
    # ---- chapter 3, outside the replaced sections
    (CH[3], "all built from e by (ind). They depend on e.", "all of them coherences over the entries of e. They depend on e."),
    (CH[3], "- **Lifts.** The witness `lift(i)` is what was called (LIFT-inv), and (LAM-inv) at BREP.", "- **Lifts.** (LIFT≡) of chapter 7, §7.1, is what was called (LIFT-inv), and (LAM-inv) at BREP. It gives the lift of an invertible cell θ as an invertible cell."),
    (CH[3], "it is a tuple, and i gives an element for every component, naturality components included. *Lifts of ≡-cells* are derived: the lift of c is path(lift |c|; lift(c, refl)).",
            "it is a tuple, with a cell of type ≡ for every component, naturality components included."),
    (CH[3], "- *What it gives.* The term is (path) with the witness `data`, at the inverse", "- *What it gives.* The term is (eqv), at the inverse"),
    (CH[3], "The kernel has none (§3.2, *No coinduction*).", "The kernel has none (§3.2, *No infinite towers*)."),
    (CH[3], "the conclusion of (INV-pt) already follows by (LIFT) with the witness `lift`", "the conclusion of (INV-pt) already follows by (LIFT≡)"),
    (CH[3], "As a primitive it is the type ≡.\n", """As a primitive it is the type ≡.
- *The type ≡ with its own rules* (the kernel of 2026-12-23, ledger S101): reflexivity, induction with a comparison cell, and cells from a list of five witnesses. That is seven pieces where the coherence rule and (eqv) are two, and the list grew with every former. A composite with several invertible cells needed one induction for each, and is now one coherence. The first form of the rule, with (ind) and comp added, proves the same as the rule with (coh-β) (`notes/canonicity-one-coherence-rule.md` Prop. 3).
"""),
    (CH[3], "Then refl, ind and comp are path induction, and (path) at a witness is sound because the cell t is genuinely invertible.",
            "Then contracting an invertible cell is restriction along an equivalence, since a based path space is contractible. SC is sound over what is left, as in chapter 2. (eqv) is sound because the models are complete (`notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`). The first two references are about the rules of ledger S101, which the present ones derive."),
    (CH[3], "- **Canonicity: argued, independently checked** (`notes/canonicity-without-marks.md`; `notes/reviews/canonicity-without-marks-check-2026-12-23.md`).",
            "- **Canonicity: argued, not checked yet** (`notes/canonicity-one-coherence-rule.md`; for the rules of ledger S101, `notes/canonicity-without-marks.md` was checked)."),
    (CH[3], "The core rules, (coh) at arrows, refl, (ind) with comp, (path) with the witnesses `coh` and `data`, are encoded in `rocq/Equiv/`",
            "The rules of ledger S101, that is, (coh) at arrows, refl, (ind) with comp, (path) with the witnesses `coh` and `data`, are encoded in `rocq/Equiv/`"),
    # ---- sheet
    (SHEET, "       | refl_a | ind(A; d; b, q, c) | comp(A; d) | path(t; w) | path°(t; w)               invertible cells (§4)",
            "       | coh_{Δ,A;Θ,A₀,ρ}[σ] | cohβ_{Δ,A;Θ,A₀,ρ}[γ] | eqv(t; s, s′; l, r) | eqv°(t; s, s′; l, r)     invertible cells (§4)"),
    (SHEET, "coh_{Π,A}[σ; i]                                       planar", "coh_{Π,A}[σ]                                          planar"),
    (SHEET, "path names its arrow and its witness, and a projection", "eqv carries its arrow with the inverse data, and a projection"),
    (SHEET, "and no term or type of §4 or §7. Every variable of Δ is an object or an arrow. Anything may occur in σ.",
            "no term or type of §7, and none of (coh′), (coh-β) and (eqv) of §4. If Δ has cells of type ≡, they are contracted first (§4), and Δ ⊢ps is asked of what is left. Anything may occur in σ."),
    (SHEET, "Coherence-case cells are invertible, by the witness `coh` (§4).", "In the coherence case the type may be t ≡ u (§4)."),
    (SHEET, "| `inv` | cell variables of a planar pasting context (§8) | an element of Inv(x[σ]) for each, in every instance |\n", ""),
    (SHEET, "Index contexts, positive contexts and pasting contexts have no variables of type ≡ and none of a fibration type.",
            "Index contexts and positive contexts have no variables of type ≡, and these and the contexts of coherences have none of a fibration type."),
    (SHEET, "             ⟹  lift θ in X  (for k ≥ 1, lift θ : u → u′),    cmp θ : R(lift θ) ≅ θ\n",
            "             ⟹  lift θ in X  (for k ≥ 1, lift θ : u → u′),    cmp θ : R(lift θ) ≡ θ\n"
            "             The same with ≡ : for k ≥ 1 and θ : R u ≡ R u′, lift θ : u ≡ u′\n"),
    (SHEET, "At every row, for k ≥ 1, the lift of an invertible θ is invertible, by the witness `lift` (§4).",
            "So at every row, for k ≥ 1, the lift of an invertible θ is invertible. If θ is a tuple, θ : R u ≡ R u′ has a cell of type ≡ for each component. Every cell written ≅ in the conclusion of a rule is of type ≡."),
    (SHEET, "in the free planar multicategory on Π,  σ : Π,  i : Inv(x[σ]) for each variable x of Π labelled `inv`\n             ⟹  coh_{Π,A}[σ; i] : A[σ]",
            "in the free planar multicategory on Π,  σ : Π\n             ⟹  coh_{Π,A}[σ] : A[σ]"),
    (SHEET, "A planar pasting context has objects, single-output multimaps, and cells of two kinds.\n- *Cells labelled `inv`*, with every cell between multimaps in their boundary labelled too. The labelled cells over the multimaps of one hom form a pasting context, which is collapsed to one node. The condition then asks for equal forests after collapsing, with every class and every object on both sides.",
            "A planar pasting context has objects, single-output multimaps, and cells of two kinds.\n- *Cells of type ≡* between multimaps or cells, never between objects. They are contracted first (§4). The condition then asks for equal forests, with every node and every object on both sides. A term of type ≡, and |c| at any gap, has the value of an identity and does not count as a directed cell."),
    (SHEET, "- *Directed cells*, in last slots of the last tree, in a linear context, that is, one where each vertex and each wire is used once (the object variables on the forest's edges are distinct), a vertex being a hom's multimaps with all the cells between them. Trees and spine are read off this multigraph, not off the order of the context.",
            "- *Directed cells.* After contraction, one may sit only at a vertex with no input of the composite to its right, in a linear context, that is, one where each vertex and each wire is used once (the object variables on the forest's edges are distinct), a vertex being a hom's multimaps with all the cells between them. Trees and their order are read off this multigraph, not off the order of the context."),
    (CONDITIONS, 'rule = "in last slots of the last tree" }', 'rule = "one may sit only at a vertex with no input of the composite to its right" }'),
    (SHEET, "All arrows in Π and in the type of (SLOT-coh) are in the last gap, and so is its result. In addition, the identity 1_a of a multimap a is a term in every gap. The type a ≡ b has no gap, so |c| exists in every gap, and invertible cells are central (§11).",
            "All arrows in Π and in the type of (SLOT-coh) are in the last gap, and so is its result, with one exception: after contraction, Π may be the cells of a single multimap, all in one gap g, with the type in the same gap. So the identity 1_a of a multimap a, and |c|, are terms in every gap. The type a ≡ b has no gap, so invertible cells are central (§11)."),
    (SHEET, "**Invertible canonical maps** (witness `const`).", "**Invertible canonical maps.** Each is an operation that gives an element of Inv of its map."),
    (SHEET, "\n(CONN)   □_min and □_max are invertible,                                     min, max : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧) the two connections", ""),
    (SHEET, "min and max are the maps of free objects that send the generating square to an identity, with (0, –) and (–, 0) at 0 for min, (1, –) and (–, 1) at 1 for max, and the other two sides the identity.\n\n", "\n"),
    (SHEET, "| §8: (A1), (C1′), (CONN) |", "| §8: (A1), (C1′) |"),
    (SHEET, " (a label `mix` that has the apex as a block needs it nonempty, or the unit as its one input)", ""),
    # ---- the marked residual is a residual out of a product, so its label goes
    (SHEET, "A\\ᵐC := the same with e mix(A|Φ)", "A\\ᵐC := ∀().(e : (A × Φ ▸ C))"),
    (SHEET, "| `mix(A\\|Φ)` | the entry of the cone target of A\\ᵐC (§6) | Inv(□_e) at the apex |\n", ""),
    (CONDITIONS, """, "| `mix(A\\\\|Φ)` | the entry of the cone target"]""", "]"),
    (SHEET, "| §4: refl, (ind), (path) | in the new kernel `rocq/Core/`, without the other formers yet; (path) at inverse data and at coherences. (ind) without the list Q of fibration types and without multimap motives; no closed constants in a coherence | no |",
            "| §4: (coh′), (coh-β), (eqv) | no. The rules before them, refl, (ind) and (path), are in `rocq/Core/`, without the other formers | no |"),
    (SHEET, "**Closure.** From (refl), (ind) and (path):\n```\n",
            "**Closure.** From the rules of §4:\n```\n"
            "(ind)       c : a ≡_B b,   A a type of cells or a multimap type over y : B, c : a ≡ y,   d : A[a, refl_a]\n"
            "            ⟹  ind(A; d; b, c) : A[b, c],   comp(A; d) : ind(A; d; a, refl_a) ≡ d.   One instance of (coh′), and of (coh-β)\n"),
    (SHEET, "are Λ-terms, so the elements come from the witnesses `lift` and `data`.", "are Λ-terms, so the elements come from (LIFT) at ≡ and from (eqv)."),
    # ---- the table of derived rules: what each proof uses
    (DERIVED, '"refl" = "takes ≡, refl, ind with comp **as a cell**, and (inv) as section variables"\n"path" = "takes ≡, refl, ind with comp **as a cell**, and (inv) as section variables"\n', ""),
    (DERIVED, '"path" = "| 3.4 | Inv(t) holds iff t has finite inverse data |"', '"eqv" = "| 3.4 | Inv(t) holds iff t has finite inverse data |"'),
    (DERIVED, '"path" = "So (coh≡) joins them, and g is invertible there."\n', ""),
    (DERIVED, '"path" = "(coh≡) joins the coherence to a composite of whiskered top generators"\n', ""),
    (DERIVED, '"path" = "the elements come from the witnesses `lift` and `data`"', '"eqv" = "the elements come from the witnesses `lift` and `data`"'),
    (DERIVED, '"path" = "So (coh≡) over the pasting context Dᵈ joins q(g) to the top cell"\n', ""),
    (DERIVED, '"path" = "joins them by a cell, invertible by the witness `lift`"\n', ""),
    (DERIVED, '"path" = "It is `inv` if its restrictions to 0, 1 and e are, by (LIFT-inv) for the cotensor."', '"LIFT" = "It is `inv` if its restrictions to 0, 1 and e are, by (LIFT-inv) for the cotensor."'),
    (DERIVED, '"refl" = "Both are degenerate, so they are `inv` by (COH-inv)."\n', ""),
    (DERIVED, '"identities at every gap" = "the identity 1_a of a multimap a is a term in every gap"', '"identities at every gap" = "So the identity 1_a of a multimap a, and |c|, are terms in every gap"'),
    (DERIVED, '"path" = "gives a cell (p, c ∘ f) ⇒ (p, 1), which is `inv` by (LIFT-inv)"', '"LIFT" = "gives a cell (p, c ∘ f) ⇒ (p, 1), which is `inv` by (LIFT-inv)"'),
    (DERIVED, '"path" = "implicit: the mark is inv-intro evidence"', '"eqv" = "implicit: the mark is inv-intro evidence"'),
    # ---- the table of conditions
    (CONDITIONS, 'rule = "ind may occur in the substitution of a coherence, but not in its context or type (§2)"', 'rule = "and none of (coh′), (coh-β) and (eqv) of §4"'),
    (CONDITIONS, 'rule = "Every variable of Δ is an object or an arrow."', 'rule = "If Δ has cells of type ≡, they are contracted first (§4)"'),
    (CONDITIONS, 'where = ["- No rule concludes a ≡ b from a certificate"]', 'where = ["- No rule concludes a ≡ b from infinitely many cells."]'),
    (CONDITIONS, 'rule = "No rule concludes a ≡ b from a certificate" }', 'rule = "No rule concludes a ≡ b from infinitely many cells." }'),
    (CONDITIONS, 'rule = "no rule presents the walking ≡-cell by an infinite tower" }', 'rule = "No rule concludes a ≡ b from infinitely many cells." }'),
    (CONDITIONS, 'rule = "The labelled cells over the multimaps of one hom form a pasting context, which is collapsed to one node" }', 'rule = "They are contracted first (§4)." }'),
    (CONDITIONS, 'rule = "The condition then asks for equal forests after collapsing, with every class and every object on both sides" }', 'rule = "The condition then asks for equal forests, with every node and every object on both sides" }'),
    (CONDITIONS, '  { proof = "with objects and nodes unmarked", rule = "`inv` | cell variables of a planar pasting context" },\n', ""),
    (CONDITIONS, 'where = ["the identity 1_a of a multimap a is a term in every gap"]\nnone = "It is about any multimap, and it is derivable from the unit row and (ind)."', 'where = ["So the identity 1_a of a multimap a, and |c|, are terms in every gap"]\nnone = "It is about any multimap, and it is joined to a term built from the unit row."'),
]


# Uses of (path) with the witness `lift` in the table of derived rules. They are (LIFT) at ≡ now.
EDITS += [(DERIVED, f'"path" = {quote}', f'"LIFT" = {quote}') for quote in (
    '"(LAM-inv) makes κ_C `inv`"',
    '"(b ⇒ c): (LAM-inv) for the pullback."',
    '"a cell of a pullback is `inv` iff both of its legs are"',
    '"So η is `inv`, as a cell of a pullback with `inv` legs."',
    '"is an `inv` cell ē : f ⇒ g over e, by (LIFT-inv) for the pullback"',
    '"So ã ; α is `inv` by (LIFT-inv), and ã lifts to J by step 1."',
    '"It is a lift out of a pushout, so (LIFT-inv) at BREP applies."',
    '"So it is `inv` in C, and in K by (LIFT-inv). Use (GRPD-intro)."',
    '"By (LIFT-inv) it is enough to have two things."',
    '"a cell into a product with `inv` components is `inv` by (LAM-inv)"',
    '"DESC₂, with (LIFT-inv), gives `inv` cells"',
    '"The tuple is `inv` by (LIFT-inv) for the product"',
    '"an invertible cell gives an identification of its two sides"',
)]


def main():
    texts, failures = {}, []
    for name in {edit[0] for edit in SECTIONS + REPEATED + EDITS}:
        texts[name] = (ROOT / name).read_text(encoding="utf-8")
    for name, old, new, times in REPEATED + [(*edit, 1) for edit in EDITS]:
        if texts[name].count(old) != times:
            failures.append(f"{name}: {texts[name].count(old)} times: {old[:90]!r}")
        texts[name] = texts[name].replace(old, new)
    for name, start, end, new in SECTIONS:
        i = texts[name].find(start)
        j = i if start == end else texts[name].find(end, i + 1)
        if min(i, j) < 0:
            failures.append(f"{name}: no section from {start!r} to {end!r}")
            continue
        texts[name] = texts[name][:i] + new + texts[name][j:]
    print("\n".join(failures + [f"{len(SECTIONS) + len(REPEATED) + len(EDITS)} edits, {len(failures)} do not apply"]))
    if failures:
        sys.exit(1)
    if "--apply" in sys.argv:
        for name, text in texts.items():
            (ROOT / name).write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
