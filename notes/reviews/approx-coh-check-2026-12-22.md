# Check: (≈-coh) (draft §5.1, PR 2209) against (S-coh₁) and Theorem 9 (`cylinder-induction.md` §5, PR 2218)

*2026-12-22. Argued, by hand. Read: `s-forall-nat-draft.md` §5; `cylinder-induction.md` §5; `mark-schemes.md` §9.1; `conservativity-reduction.md` §9 (round 1, the erased-boundaries round, and the design after the fourth answer). The lemmas of `cylinder-induction.md` §§1–4 are being checked elsewhere ("Build comparison cells for closed binders"), so here they are taken as given. This check is about the conservativity side.*

## Verdict

**Take (S-coh₁) and Theorem 9. Do not adopt (≈-coh).**
- (≈-coh) is sound at the level it is stated, but only for schemes without ∀-clauses. Its ∀-clause argument rests on a misreading of (S-coh′) (§1).
- It needs further rules before conversion can use it: a version at every level, and a law for its clause cells (§2).
- Theorem 9 holds at argument level, with one overstatement in item 3 (§3).
- With Theorem 9, every counterexample filed so far stays blocked (§4), and nothing on the conservativity side needs (S-coh′) as it is stated now (§5).

## 1. (≈-coh) at ∀-clauses: the premise is false

The draft says the ∀-argument "holds only if the generic check builds every clause cell, ∀-instances included, as a coherence of a pasting context. That is how (S-coh′) is stated." It is not. `mark-schemes.md` §9.1, "What it covers", says: "∀-clauses are not covered. Ps uses its own rules." The generic check builds cohs over Dⁿ⁻¹ only. So cohS exists only for schemes without ∀-clauses, and the ∀-part of (≈-coh) is vacuous today.

**If (S-coh′) is ever extended to ∀-clauses, (≈-coh) becomes unsound at parameter telescopes that are not pasting.**
- *Counterexample (sketch).* Take Q(t : u → v) := ∀ α, β : 1_v ⇒ 1_v. ∃ m : t ▹ (α·β) ⇛ t ▹ (β·α). Over Dⁿ⁻¹ + (α, β), which is not a pasting context, there are two coherence-built choices for m: the Eckmann–Hilton cell that moves α right, and the inverse of the one that moves β left, at swapped arguments. One choice can be made at a₀ and the other at a₁.
- *Why it breaks.* The comparison that (≈-coh) gives, read at the identity parameter cylinder, joins the two cells by an `inv` cell. In the fundamental ∞-groupoid of S², at α = β = the generator of π₂, the two cells differ by the double braiding. That is the Whitehead square [ι₂, ι₂] = ±2η ≠ 0 in π₃(S²) (standard; stated from memory).
- So the "one contractible family" holds only where every instance context Dⁿ⁻¹ + Π is a pasting context and the instance type is in the coherence case there. Then each fibre is a space of coherences over a pasting context, which is contractible, and natural sections of a family with contractible fibres form a contractible space.

Under (S-coh₁) this obstruction does not arise. Theorem 9 compares one term F with itself, and never appeals to the contractibility of choices. That is a further reason to prefer it.

## 2. (≈-coh) is not enough on its own

I agree with `cylinder-induction.md` §5.1.
- *Higher levels.* For conversion cylinders of dimension k, and for the compatibility of composite and identity conversions, the rule is needed at every level, with its faces generated as in fix C. My own reading reached the same point independently.
- *Clause cells.* (CYL-ind) derives a cell between πᵢ(cohS(κ)) and πᵢ(cohS(κ′)) from (≈-coh), and a coherence also joins them. No rule relates the two. The model with 3-cells ℤ (§5.1 there) shows they can differ, which is the chosen-cell-without-law defect of `comparison-triangles.md`.

So adopting (≈-coh) means a family of rules plus a law. (S-coh₁) adds nothing.

## 3. Theorem 9

**Item 1: holds.** A coherence-case coh κ is `inv` by (COH-inv), so c_κ : 1_p ⇝ κ is an `inv` cylinder, and conj applies. coh₁(p) is coh₁(u) with the disk substituted, so it is evidence at any p, in any ambient context.

**Item 2: holds, given (CYL-ind) and Theorem 5.**
- Π = (u, v, x : u ⇒ v), with x marked `inv`, has no proof-relevant entry, so E_δ needs no comparison data.
- A cylinder of coherences is an `inv` cylinder of Π, by (COH-inv) at every cell. Its sides are conversions of p and q, which are coherences.
- cohS(κ) = F(p, q, κ) holds literally, so the comparisons are ind-outputs of a single family. That is why (C1)–(C5) come for free, where (≈-coh) needed laws.

**Item 3: overstated.** The lid of conj(c_κ; –) is "built from coherences, κ and an inverse of κ". The inverse of κ that conj uses is a (DES) head (κ⁻ˡ or κ⁻ʳ), not a coherence. It is joined to the coherence of reversed type by an `inv` cell made of (DES) cells and coherences, which is uniqueness of inverses, not by a coherence. So item 3 should read: "joined by an `inv` cell built from coherences and (DES) heads, at every level".
- This is enough for every use below, since conversion needs only `inv` cells.
- Nothing needs the clause cells of cohS(κ) to be coherence-case terms syntactically. Coherence-case acceptance in L reads types, not the substitution, so a coh whose arguments include these lids is accepted exactly as before.

**Models.** I agree. Every conj used by (S-coh₁) is along a cylinder of coherences, whose evidence uses no tower. So C itself is kept for this part.

**Scope.** (S-coh₁) has the same scope as (S-coh′): it covers disks and schemes without ∀-clauses, and in two-tier L it is checked at n = 2. Item 2 rests on (CYL-ind), whose gluing step and (Core) rows are still owed. (≈-coh) instead rested on a contractibility argument of its own. So Theorem 9 moves the burden onto a rule the design needs anyway. That is a net saving, but it ties this case to (CYL-ind)'s open items.

## 4. The researcher counterexamples

| Counterexample | With (S-coh₁) and Theorem 9 |
|---|---|
| Round 1 (neutral instances; `conservativity-reduction.md` §9) | **blocked.** a₀ : d ⇒ d and a₁ = 1_d carry F(d, d, a₀) and F(d, d, 1_d). Clause (ii) gives a cylinder of coherences, Theorem 9.2 compares them, and (S-∀-nat) gives Z₀ ≅ Z₁ in T. The labelled reading of Proposition 8 gives both the same label, so it no longer separates them. |
| Proposition 8's labelled model | no longer a counterexample to conversion, for the same reason |
| Rounds 2–4 (erased boundaries, unnamed schemes, specialization) | removed by unfolding, and untouched here. (D) still holds: cohS(κ) displays κ through c_κ, and its scheme |
| Draft §1, Q := ∃ Z : ⋆ (⊤ at one end, μ(X) at the other) | out of scope: an object clause is not a coh, so Q fails the generic check and has no cohS |
| ⊤ → 0 (a Q whose only clause is a ∀ over a proof-relevant mark) | out of scope: neither (S-coh′) nor (S-coh₁) covers ∀-clauses |
| §1 above (Eckmann–Hilton), if ∀-clauses are ever admitted | would refute (≈-coh). Under (S-coh₁) it can only make the generic check fail, never give a false comparison |

I found no new separation. The only evidence forms that conversion relates are listed in §5.2's table of `cylinder-induction.md`, and each row reduces to refl plus (CYL-ind). I checked that the table is complete against `conservativity-reduction.md` §9's table of neutral sources. ≈ is a congruence on evidence, and the only generators that change evidence are on cells: A, U, D₀ and clause (ii).

## 4a. The conditions of draft §5.8

The draft (merged while I wrote this) states (S-coh₁) as its plan in §5.8, with two conditions.
- **Item 2: Inv stays primitive.** Agreed. c_κ is `inv` by (COH-inv) and can, so if Inv's own coherence evidence were a transport, the definition would be circular. Ps is outside (S-coh′)'s scope anyway, because it has a ∀-clause and uses its own rules. So the change is to user schemes without ∀-clauses only.
- **Item 3: narrower scope.** It is real, but only nominal for the models the kernel uses.
  - Every conj introduced by (S-coh₁) is along a cylinder `inv` by (COH-inv) and can, with no tower, which is (S-conj)'s scope "C without tower sources".
  - What is lost is soundness in models where an equivalence of coherence cells is not a path, such as non-complete models. No soundness argument of the kernel uses such a model: C, the coinductively complete model and the marked gluing are all complete for these cells.
  - State it as "(S-coh₁) has (S-conj)'s scope, and its conj steps are tower-free".

## 5. Does the conservativity argument need (S-coh′) as it is now?

**No.** Every place that cites it:
- *Round 1 and the design after the fourth answer.* These need only "both evidences are compared along a cylinder of coherences", which Theorem 9.2 gives.
- *The canonicity lists* (C1 of the faithfulness check; draft §5.3). "At (S-coh′) evidence, inst and π are computed" becomes "at conj evidence": the projection is the transported lid (§3.9, (S-conj), *Projections*). It is computed, and nothing reduces.
- *The collapse lemma.* It uses contractibility of coherences over the unifier's pasting context, not (S-coh′). Its item (b), conj(κ[σ]; e) ≅ e when κ[σ] ≅ 1, is ind over the 2-cylinder, as before.
- *The erased-boundaries round* explicitly does not need (S-coh′) (its §4.1).
- *(S-proj)'s definition "at (S-coh′) evidence, the projection is the recipe's clause cell"* now holds only at coh₁(u). At cohS(κ) it is the conj lid. This is an edit to spec §3.9's text, not a change to any argument.

**Owed edits outside conservativity:**
- spec §3.9's (S-coh′) bullet and its (S-proj) wording;
- `Gray/MarkSchemes.agda`'s `cohS`, where the clause cells are cohs at every coherence, and the Rocq encoding ("Settle the kernel mark judgment"). Both should define cohS by conj at κ, keeping coh₁ as the only primitive.

## Open items

| Item | Owner |
|---|---|
| Replace (≈-coh) in draft §5.1 with (S-coh₁) and Theorem 9; record the ∀ (Eckmann–Hilton) caveat in case ∀-clauses are ever admitted to the generic check | "Settle what the surface may identify" (S66) |
| Theorem 9 item 3 wording (an `inv` cell through (DES) heads, not a coherence) | author of `cylinder-induction.md` |
| Spec §3.9 (S-coh′)/(S-proj) text; the Agda `cohS`; the Rocq encoding | "Prove the whole kernel sound"; Agda owner of `Gray/MarkSchemes`; "Settle the kernel mark judgment" |
