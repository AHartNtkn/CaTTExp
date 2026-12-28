# Honesty review: R3 Λ on cells at a general Φ, fuel ranks, `brep_phi` in Names.v (2026-12-22)

Scope: `git diff 00c96b65 r3-beta -- rocq`, the commits db6df962 (Λ on cells), 30f89654 (fuel ranks,
`upto`), 9ea2b8e4 (Names.v), and the ledger rows S86 (`notes/open-issues.md`) and R3
(`notes/archive/port-scope.md`). β itself (89451aac, 6a348e96) was reviewed in
`rocq-r3-brep-phi-beta-honesty-2026-12-22.md`. Spec: `spec/09-ordinary-math.md` §9.3; handoff table
`rocq-handoff/brep-general-diagrams.md` §1, row "Λ on cells (higher)".

**Verdict: FAIL.** One soundness defect in the mark judgment (F1). The fix is one token and I
checked that it builds. Once F1 is applied and the wording fixes F2–F5 are made, the work passes.

## What was run

- A full build at r3-beta (all `.vo` files up to date). A scratch file outside the repo with `Print Assumptions`
  for `phi_natural`, `phi_results_typed`, `phi_ranked`, `Names.kernel_ranked`,
  `Names.kernel_typed_decided`, `Names.primitive_natural`, `kernel_top`, `kernel_to_top`,
  `lam_cell_typed`. Every one is *Closed under the global context*. There is no `Admitted`, `admit`,
  `Axiom` or `Parameter` in `Kernel/BrepPhi*.v` or `Kernel/Names.v`.
- A separate tree at db6df962 (before `upto` and the `g_j = len Θ` name), built up to
  `BrepPhiExamples.vo`, with the same scratch probe run on both trees (item 4).
- A copy of r3-beta with F1 and F3 applied, built in full (`make` exit 0), and the probe rerun on it.

## 1. Assumptions: PASS

No axioms. `kernel_typed_decided` (Names.v:248) and `kernel_ranked` (Names.v:226) now cover
`brep_phi` through `phi_ranked` (Names.v:232). `primitive_natural` covers it through `phi_natural`
(Names.v:118).

## 2. Λ on cells: the typing rule matches the spec; the mark does not (F1)

Typing (`Kernel/BrepPhi.v:276-298`). The index is P, E, Θ, θ, v, W, f, g, then the cells a and the fillers.
The premises are: P well formed; U = ∀ at v is a type over P; W : ⋆, f, g : W → U, all items over
P (Γ alone); and a `has_sub` of `a` from D = P with Δ instantiated (Γ, Δ) into `cell_ext`,
which is D followed by n cells. Cell t has the type of the cylinder entry of the cone context
(`t_cell2`, BrepPhi.v:198). Its minus end is `t_minus` with L at level n+2, which is f;π. Its plus end is
`t_minus_at (4n+3)`, which is g;π, since `lam_cell_args` (BrepPhi.v:226) puts g at level 4n+3. The n
unused slots 2n+3… (β's cone) are filled with W, and `t_cyl_sub_with` never reads them: only levels
0..n+2, the legs, the plus end and 3n+3+t occur. The result is `arr (arr star W U) f g` over P. This
is the row of the handoff table: parallel u, u′ : W → ∀Δ.Φ, a cell of cones α : u;π ⇒ u′;π over Γ, Δ,
with one component per entry of Θ, gives Λα : u ⇒ u′. I tested it beyond the shipped examples. With
P = (A, B, W, u, u′ : W → A×B, a₀ : u∗fst ⇒ u′∗fst, a₁ : u∗snd ⇒ u′∗snd), Λ(a₀, a₁) is accepted
at u ⇒ u′, where u ≠ u′. The components swapped are refused, and so is a single component.

**F1 (soundness, marks).** The rule is built with `plain_rule … no_verdict true`
(BrepPhi.v:292), so `is_lift = true`. In `Kernel/Marks.v:104` a former with `is_lift` is `inv` when
every `has_item … true` premise is `inv`. Λ on cells at a general Φ has no such premise: α is
checked by a `has_sub`, and items 1 and 2 have `lifted = false`. The `forallb` is therefore vacuous, and
**every Λα is marked `inv`, whatever α is**. The probe above, with a₀ and a₁ unmarked variables, gives
`kernel_judge … (Λ(a₀,a₁)) = {| jinv := true; … |}`. A variable of the same type
u ⇒ u′ gets `jinv := false`, and `a₀` itself gets `jinv := false`. The spec (§9.3, and the
handoff table's Mark column) says that Λα is `inv` only when α is (LAM-inv). Brep.v's Λ on cells at
X_i gets this right, because its α is a `has_item … true` (Brep.v:228). No theorem catches the defect, since the mark
obligations are about stability, not meaning. Nothing in the comments or the ledger claims a mark
for Λα, but the kernel now derives `inv` marks it must not derive.

## 3. The comparison cell: PASS

The comparison Λα ▹ π ⇛ α is absent, and that is stated in three places: the BrepPhi.v header (lines 30-33), "Not
here yet: … Λ on cells' comparison Λα ▹ π ⇛ α (a cylinder of a cylinder)"; S86, "its comparison
Λα ▹ π ⇛ α (a cylinder of the cylinder) is open, owner this thread"; and port-scope R3, "Next: … Λ
on cells' comparison". The spec derives η and (C1) from that comparison (§9.3 lines 404-406), and
nothing here claims η or (C1) at a general Φ.

## 4. Padding: PASS (identical acceptance on every example and probe)

`upto j f n` (BrepPhi.v:221) puts `var 0` at entries ≥ j. Leg j's type is cone entry n+1+j of the
cone context, which reads only Θ, the apex and components < j. β_j's type reads legs ≤ j and the
cells < j. So in both cases the result type is syntactically the old one. β's `has_ctx` premise now
checks only the first S j cells (`beta_ext … (S j)`) instead of all n. This drops premises. It does not
change acceptance whenever the cone is a cone, and the premise `has_tm L` checks that the full cone is
one, through Λ's `has_sub`. This is argued, not proved. To check it, I ran the same probe at db6df962 and at r3-beta:
β at the product (j = 0..2), at the arrow limit (0..3), at Δ nonempty (0..3), legs at the arrow and the product, β at a
swapped cone, β at the bad cone `Pbad`, `lamid`, `lamswap`, Λ on cells with u ≠ u′, swapped, and with one
component, plus the full types of the arrow β's. The output files are byte-identical. Λ on cells uses
`upto n`, which is no padding.

## 5. `g_j = len Θ` in Λ on cells' name: honest, documented in only one place (F4)

The rank must be a function of the name (`phi_rank`, BrepPhiFuel.v:10). Λ on cells reads all n legs,
of ranks 1..n, so its rank is 2 + g_j and the rule demands `Nat.eqb j n` (BrepPhi.v:287). A name
with another g_j has no rule: the probe with g_j = 0 and g_j = 3 at n = 2 is untyped. This adds no
instances and only fixes a redundant field. It is documented only in the BrepPhiFuel.v header (lines
6-9) and in S86 ("Λ on cells 2 + n"). BrepPhi.v, where a user builds the name, says nothing. The
examples changed from g_j = 0 to `len Θ` (BrepPhiExamples.v:253).

## 6. Kernel examples: PASS, with one wording fix (F3)

`kernel_top` and `kernel_to_top` (BrepPhiExamples.v:272-281) call `Names.infer_term … Names.no_definitions`,
the kernel's checker over `kernel_formers`, with `Names.brep_phi`. They do not use the local `kit`. `kernel_top` uses
`Names.kernel_fuel`. `kernel_to_top` uses a fixed fuel of 40, but the comment (line 270) says "with the fuel
computed from the term". `kernel_fuel` there is 2 and gives the same answer (checked).

## 7. Statements

- F2. S86 (open-issues.md:178) still lists "Λ on cells" under **Open, owner this thread**, next to
  the later paragraph that gives it. It also says "`natural` and `result_typed`" for Λ on cells but is silent about
  its mark, which after F1 should be stated as a restriction.
- F5. The `BrepPhiNatural.v` header (lines 6-8) still says "for any table that defines no name of
  BrepPhi.v". The hypothesis (line 13) is now the weaker one: names that have a rule are not defined.
- Both the header and port-scope say "dimension ≤ 1" for Θ, but neither says that Λ on cells is
  given only at the first level (2-cells between maps W → ∀). The handoff's W ⊗ Dᵏ form is not
  here. Include this in F2/F4.
- Minor, optional: BrepPhi.v:18-19 says "Every head carries the cone context it uses as a has_ctx
  premise". Λ on cells and β carry it only indirectly, through `has_tm U` and `has_tm L`.
- The Λ-on-cells example comment (BrepPhiExamples.v:250-251) honestly says f = g with identity cells,
  but that example is degenerate. See the optional examples below.

## Fixes

1. **F1 (required).** BrepPhi.v:292: change `no_verdict true)` to `no_verdict false)`. Λα is then never
   `inv` by lifting, which is a sound restriction. Add a line to the header (after line 33) and to S86:
   "(LAM-inv) at a general Φ is not here: Λ on cells is never `inv` (α is a `has_sub`, and lifts read
   only `has_item` premises)." I applied this in a copy: the full build passes, and the probe then gives `jinv := false`,
   both unmarked and with a₀, a₁ marked `inv`. Recommended: add an example `lam_cell_not_inv` with
   `jinv (kernel_judge … lamid) = false`, or with the u ≠ u′ probe.
2. **F2.** open-issues.md:178: in "**Open, owner this thread:** … β above dimension 1, Λ on cells,
   Φ(h), u and w", replace "Λ on cells" with "Λ on cells above dimension 1, at higher levels (W ⊗ Dᵏ),
   its comparison and its (LAM-inv) mark".
3. **F3.** BrepPhiExamples.v:279: replace `Names.infer_term 40` with
   `Names.infer_term (Names.kernel_fuel P (to_top_tm Names.brep_phi P [] (var 0)))`. This is checked and builds.
   Alternatively, change the comment at line 270.
4. **F4.** BrepPhi.v, at the `g_lam_cell` case (line 276) or at `phi_name`: add "g_j must be len Θ
   (checked), so that the rank, a function of the name, exceeds every leg's (BrepPhiFuel.v)".
5. **F5.** BrepPhiNatural.v:6-8: replace "for any table that defines no name of BrepPhi.v" with "for
   any table that defines no BrepPhi name that has a rule (the kernel's `plain`)".

Optional: add the u ≠ u′ probe as an example, with a₀, a₁ variable cells (the scratch definitions `P`, `lc`
above), and also one at the arrow limit, where the minus end has the assoc component.

Scratch files were kept under `/tmp/rvscratch`, `/tmp/rvold` and `/tmp/rvnew`, outside the repo. Nothing in the repo was edited except this note,
which is not committed.

## Fixes applied (by the author, 2026-12-22)

- F1: Λ on cells is no longer a lift (`no_verdict false`), so it is never `inv`; example `lam_cell_not_inv`. The header of BrepPhi.v and S86 say that (LAM-inv) at a general Φ is not encoded.
- F2: S86's open list now names Λ on cells above dimension 1, at higher levels, its comparison and its (LAM-inv) mark.
- F3: `kernel_to_top` uses `kernel_fuel`.
- F4: the g_j = len Θ requirement is documented at the rule.
- F5: BrepPhiNatural.v's header states the weakened hypothesis.
- Optional: the header now says β and Λ on cells carry the cone through Λ's or ∀'s typing premise. The u ≠ u′ example is not added.
