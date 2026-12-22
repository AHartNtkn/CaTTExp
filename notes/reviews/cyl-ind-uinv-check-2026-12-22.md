# (CYL-ind) with the mark `uinv`: soundness check (2026-12-22, ledger S66)

*Checked: `cylinder-induction.md` §1 (PR 2191), the mark `inv°` of `cyl-ind-recheck-2026-12-22.md` §1 (the same proposal; I write `uinv` for both), and what `s-forall-nat-draft.md` §5 takes from them. By hand, argument level; nothing is machine-checked. The derivations in `cylinder-induction.md` §§2–4 are used but not checked. Continues `cyl-ind-check-2026-12-22.md`.*

## Verdict

- **Coinductive model: sound.** There every `inv` cell is an equivalence, so `uinv` means the same as `inv`. The mark is harmless and does no work.
- **C: not sound as stated.** C is the only reason to have the mark, and there are two ways round it:
  1. *Laundering (§2).* The proposed definition excludes clocks, cyclic fixE and plain `inv` variables. It doesn't exclude other marks that can rest on a tower. With those allowed, any `inv` cell can be made `uinv`.
  2. *Plain `inv` entries in Π (§3).* Even with (1) repaired, a telescope with an entry (a : x → y)^inv gives a false `uinv` cell in C.
- **Iteration is repaired.** With c marked `uinv` in A, ind can be used at the generic cylinder. That settles points 1 and 3 of §0 of the first check.
- **Recommendation: don't add the mark.** Repaired for C, the rule loses telescopes with `inv` entries, which clause contexts and opaque arities have. The plain-`inv` rule is sound in the coinductive model.

## 1. The rules the mark needs

Neither text lists them. Reading `uinv` as "equivalence in the model" and plain `inv` as "has an Inv-tower", which is how C has to read it (`marks-soundness.md` §12 (3)), each clause that concludes `inv` falls into one of three groups.

| Source of `inv` | `uinv`? |
|---|---|
| variable marked `uinv` | yes |
| (COH-inv), (S-coh′) | yes |
| (OP-inv), (INV-fac), (INV-obj), `can` | yes, if the premises they read are `uinv` |
| (DES), (DES-inv), dinv, dλ, dρ | yes, at a `uinv` cell |
| inv(t; s, s′, l, r; …) | yes, if l and r are `uinv`: the evidence is finite, so the bi-inverse lemma applies in C |
| conj along a `uinv` cylinder; closure certificates without a cycle | yes, with `uinv` inputs |
| (LAM-inv) and the other (LIFT-inv) clauses | yes, if the cell lifted is `uinv` |
| β, ε, η and the other comparison cells; κ_d | yes |
| ind(A; d; δ′, c) | yes, exactly when d is |
| (opq-mark) | yes, if the interface says `uinv` and the body has it over the parameters |
| clock, cyclic fixE, entailment certificates into Inv | **no** |
| variable marked `inv` | **no** |
| (PS-fac), through a `ps` premise | **no** (§2) |
| (OBJ-k), (OBJ-seg), rel(p; e), through an object mark | **no** (§2) |
| Inv-marked projections and instances of a user scheme, at a hypothesis | **no** (§2) |
| gap marks | **no** (§2) |
| (FULL-mark), SUB's mark, (BREP-mark), marked cells of a colimit or localisation | **no** (§2) |

With this table:
- *Sound in C, clause by clause.* Each "yes" preserves equivalences.
- *Stable under substitution.* By induction on the evidence. The only hypothesis leaves are `uinv` variables, and a substitution must give those `uinv` evidence.
- *Stable under unfolding.* The leaf o[σ] becomes the body's evidence over parameters that σ fills with `uinv` cells.
- *Decidable.* It is the recursion for `inv` with fewer clauses.
- *What ind gives.* (CYL-ind-inv) in its unconditional form is right, since ind(d) is a transport of d along a path. The action t[c] and the N_n and κ_n of `cylinder-induction.md` are `uinv`, because their base points are built from coherences, (DES), lids and earlier κ's. κ_d should be stated as `uinv`, not `inv`, since Lemma 2 uses it so.

## 2. Laundering

**Through a universal cell.** Let Δ := (X : ⋆, x, y : ⊤ → X, (f : x → y)^inv). In μΔ the generic f is `inv` by (BREP-mark). Its evidence has no variable, no clock, no fixE and no opaque name, so by the proposed definition it is `uinv`. Now let t : a → b in A be `inv` by (INV-clock).
1. σ := (A, a, b, t) is a model of Δ, since evidence is accepted for the mark on f.
2. rec_σ applied to f is `uinv`, by whiskering.
3. β joins it to t by a comparison cylinder. So t is a composite of `uinv` cells, and hence `uinv`.

Every `inv` cell becomes `uinv` this way. The same works with FULL at `inv` (lift t's name, then use (FULL-mark) and ε), with SUB, and with the marked cells of a colimit or localisation. In general, if a former accepts plain `inv` evidence going in, the mark it gives coming out must not be `uinv`. One could add `uinv` versions of these entry marks. That would double the mark in every former.

**Through `ps`.** Let y be a variable marked `ps` and x a cell of positive hom-dimension before it. Then x ⊗ y is `inv` by (PS-fac), and no leaf is an `inv` variable. Substitute for y a tower-sourced cell t with hd(t) ≥ 1, which is `ps` by (INV⇒PS). Then x ⊗ t rests on the tower, and for a generic x it is an equivalence only if t is (spec §3.7, Ara–Maltsiniotis). So the mark isn't stable.

**Object marks, user schemes and gap marks** leak in the same way. The datum of `grpd_k` contains an `inv` cell that may be given by evidence. A user scheme's Inv-marked clause may be filled by a cyclic certificate. A gap mark can be introduced from `inv` evidence.

## 3. Telescopes with an `inv` entry

The rule asks for no comparison at property schemes, and Inv is one. That is right in the coinductive model, where towers on a cell are unique up to contractible choice. In C two towers on one cell need not be joined by an equivalence.

**Counterexample in C.** Let s : x → x and l : s ⇒ 1_x be such that l is `inv` by a tower only, and s is not equivalent to 1_x in C.
- Π := (a : x → x)^inv, and δ := 1_x with the evidence `!`.
- δ′ := 1_x with the evidence e′ := inv(1_x; s, s, l′, r′; …), where l′ and r′ are l corrected by unitors.
- c is the reflexivity cylinder. Its cells are coherences, so it is `uinv`, and no comparison is asked for.
- A(a′, c) := ((1_x)⁻ˡ ⇒ a′⁻ˡ), and d := the identity, which is `uinv`.

By spec §3.7, a′⁻ˡ at the evidence e′ is linv(e′) = s. So ind gives a `uinv` cell (1_x)⁻ˡ ⇒ s, and (1_x)⁻ˡ is joined to 1_x by a `uinv` cell. So 1_x and s would be equivalent in C, which is false.

Such s and l exist whenever Lemma T ⇒ fails one dimension up, with ends that are not equivalent. The standard source is an ω-category with duals in every dimension, such as cobordisms. There every cell has a tower (E. Cheng, *An ω-category with all duals is an ω-groupoid*; cited from memory), while in C a closed manifold is not equivalent to the empty one.

**Repairs.**
- Allow only `uinv` cell marks on the entries of Π. This excludes clause contexts and opaque arities with `inv`, `ps` or `grpd_k` parameters, at least until each is given a comparison.
- Or compare the evidence at `inv` entries as well. Inv is cyclic through itself, so the recursive Cmp does not end.

With the plain rule in the coinductive model, neither is needed.

## 4. Smaller points in `cylinder-induction.md` §1

1. *The cells of Cmp_Q must be `uinv`.* The text says "an `inv` cell between the two projections". The recheck's §2 item 1 asks for the same.
2. *Cmp_Q needs an introduction rule at its ∀-clauses.* Lemma 6 builds the comparison at a generic cylinder of parameters and then uses it as Cmp-evidence. But ∀-clauses of schemes have no introduction in general (spec §3.9). The rule "from a comparison at the generic cylinder, conclude the clause" is sound here, since a term over a generic cylinder is natural. It has to be stated. With it, Lemma 6 answers my earlier objection that the reflexive comparison can't be formed, for schemes that are not cyclic. The primitive comparison judgment (first check, §2 (iii)) also covers the cyclic ones, which `cylinder-induction.md` leaves open as S89(e).
3. *Other marks.* The mark clause should cover `ps` and the scheme marks too.

## 5. The mark in the gluing

`uinv` fails column (d) of `kernel-soundness.md` §39.4, transport along D. D contains tower-sourced cells (§39.6). If t is `uinv` and θ ∈ D joins it to t′, then t′ is `inv` but need not be `uinv`. The span argument needs transport for every mark that a term mentions. So C5⁺ for a kernel with `uinv` needs a new argument, or D restricted. Plain `inv` has (d).

## 6. With the mark or without it

| | With `uinv` | Plain `inv` (R1 dropped) |
|---|---|---|
| Coinductive model | sound | sound |
| C | sound after §§1–3, with no plain marks in Π | sound for the kernel without tower sources |
| Derivations (C1)–(C5) | well formed | well formed |
| Clause contexts and opaque arities with `inv` entries | excluded, if C is to be a model | allowed |
| Covers `inv` hypotheses, so (DES) and (S-conj) become derivable | no | yes |
| C5⁺ | (d) fails | (d) holds; the step of the first check, §3, is owed |
| New rules | a mark, its clause table, and an interface flag | none |

The two rows on C differ less than they seem to. The kernel's tower sources already have no sound absolute reading as equivalences in C, so the mark doesn't make C a model of the full kernel. It only keeps this one rule from being a further reason. `cylinder-induction.md` §6 says that dropping the restriction needs a model in which tower-sourced cells are paths. The coinductive model is one. For the gluing, the localised syntax E_D is one (§39.6, step 2).

## 7. Open items

| Item | Owner |
|---|---|
| Choose between the mark and plain `inv`, with §§2, 3 and 5 as input | the comparison under way; then "Settle what the surface may identify" (S66) |
| If the mark is kept: the table of §1, §3's restriction on Π, and `uinv` cells in Cmp_Q | "Find unbiased rules for the kernel" |
| Introduction for Cmp_Q at ∀-clauses, or the primitive comparison | "Find unbiased rules for the kernel" |
| Gluing of ind at plain `inv` | "Prove the whole kernel sound" |
| A second reading of §§2–3 | the coordinator to assign |
