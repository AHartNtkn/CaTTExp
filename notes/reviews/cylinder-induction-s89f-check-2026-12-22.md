# Check of `cylinder-induction.md`: new Lemma 3, Lemma 6 and §5 (ledger S89(f))

*Thread "Build comparison cells for closed binders", 2026-12-22. Version checked: main after PR 2218. Follows `cylinder-induction-derivations-check-2026-12-22.md`. Argument level, like the note.*

**Verdict: CORRECT WITH FIXES.**
- Lemma 3 and Lemma 6 hold.
- Theorem 9(1) and 9(2) hold. Its key step survives the attack: the evidence is one term F over the telescope Π, and every cylinder of coherences is a cylinder of Π. That step depends on one condition, which should be stated: `inv` entries carry no comparison (T2).
- Theorem 9(3) claims too much: the cells are joined by `inv` cells, not by coherences (T1).
- Proposition 8 holds.

## 1. Lemma 3

**Holds**, and it repairs F1 and F2.
- *(1)* builds γ entry by entry, from the reflexivity cylinder at p, by Lemma 1(1).
- *(2): extension.*
  - Let q be the point of Ψ over Γ, Θ. Lemma 2 makes q act along γ, which gives (γ, q[γ]) : (p, q[p]) ⇝ (θ, q).
  - Composing with (1_θ, γ_Ψ) gives (p, q[p]) ⇝ (θ, ψ). That composite is a composite of cylinders in a dependent telescope, whose second component is whiskered along 1_θ. This is the spec's §5.3.1 composite, so no literal step is hidden.
- *(3): retract.*
  - Lemma 2 makes r act along γ[s] : p ⇝ s(θ′), which gives r(p) ⇝ r(s(θ′)).
  - Composing with ε gives r(p) ⇝ θ′.
  - Lemma 2 is stated for a single term t, so for the tuple r it is used entry by entry, as in (1). Say so in one phrase.
- *(4)* is F1's repair, verbatim.

## 2. Lemma 6

**Holds.**
- *The first claim* is (CYL-ind) on the telescope of cylinders a ⇝ a with fixed ends, based at 1, at the entry C with its cell k. The type is e ≈_{C′} e, and the base is refl_e.
- *The second claim* is comp at an evidence type. §5.2 of `s-forall-nat-draft.md` says this comp is a comparison ≈₁.
- Nothing recurses on Q's clauses. So cyclic Q is covered, and S89(e) is closed for Theorem 7, given the owed checks of the restated rule.

## 3. Proposition 8

**Holds at argument level.** The labelled reading is a model of the rules listed: refl, (CYL-ind) with its mark clause (E_δ stays contractible, since the label at the far end is determined), conj, substitution, and ∀-sections that read labels (natural, since labels are constant along paths). In that model, cohS(κ) ≈_c cohS(κ′) is empty when the heads differ. The round-1 instance separates ⊤ from μ(X), as claimed. Under (S-coh₁) every cohS carries the label of coh₁, so the reading no longer separates them, consistent with §5.2's "Round 1".

## 4. Theorem 9: the attack on (2)

The claimed step: the evidence is one term F(u, v, x) := conj(c_x; coh₁(u)) over Π = (u, v, x : u ⇒ v `inv`), and every cylinder of coherences is a cylinder of Π.

**What holds.**
- **F is one term.** The cylinder c_x : (u, 1_u) ⇝ (v, x) lies in the telescope (v, y : u ⇒ v) based at (u, 1_u). Its cells are x, which is an `inv` variable and is allowed now that any evidence is allowed, and a unitor, which is a coherence over Π. So conj(c_x; coh₁(u)) is a well-formed term over Π. The y entry of that telescope is unmarked, so conj is not circular.
- **cohS(κ) = F(∂p, p, q, κ) holds literally.** Here Π includes the boundary of the disk Dⁿ⁻¹, which the note leaves implicit. The equality holds because c_κ and coh₁(p) are defined as substitution instances.
- **cohS is literally stable under substitution:** cohS(κ)[σ] = cohS(κ[σ]). This is the property that makes F's action the comparison wanted, and the note should state it.
- **A cylinder of coherences from κ : p ⇒ q to κ′ : p′ ⇒ q′ is a cylinder of Π.** Its components are cylinders on the boundary, p ⇝ p′, q ⇝ q′, and a top cell between whiskered κ and κ′. All are coherences, so all are `inv` by (COH-inv), and the ends are `inv`. (CYL-ind) over Π, with A the comparison and refl at the base, gives the comparison. Theorem 5 at F gives (C1)–(C5).
- **The statement is in fact stronger.** F acts along *every* `inv` cylinder of Π, not only along cylinders of coherences, so the comparison exists along conversion cylinders built from other `inv` cells too. Nothing breaks: the comparison along c is ind along c, a function of c and not a chosen cell. So §5.1's ℤ-model objection to (≈-coh) does not arise.

**T2 (condition to state).** E_δ asks for a comparison q at each proof-relevant entry of Π. Π has one marked entry, x, marked `inv`.
- *If `inv` evidence counts as proof-relevant:* a cylinder of Π must also carry a comparison of the (COH-inv) evidence of κ and κ′. That is the same problem, two coherences with different heads, for the scheme `inv`, and Theorem 9 does not cover it.
- *As things stand:* the proposed repair in `s-forall-nat-draft.md` §5.7 ("exempt only the built-in marks") makes `inv` exempt. Then the step holds.
- *Fix:* say in Theorem 9's proof that it uses this exemption, and make §5.7's repair a dependency of Theorem 9.

**T1 (claims too much): 9(3).** "The inverse of a coherence is joined to a coherence … two such cells are joined by a coherence" fails in two places.
- **The projection is ind, not a lid.** The projection of conj(c_κ; –) is ind at the projected type. comp joins it to the lid of §9.6 by an `inv` cell, but it is not literally that lid.
- **The lid is not built from coherences.** It uses an inverse of κ. If that is the (DES) inverse, its cancellation cells are (DES) heads, not coherences.

So the clause cells of cohS(κ) are joined to the coherence that (S-coh′) chooses by `inv` cells built from comp, (DES) and coherences, not by a coherence. A coherence needs both ends to be terms over a pasting context, and ind and (DES) terms are not.

This weakens (3) but leaves (1) and (2) intact. The joining cells are derived, not chosen, so §5.1's law problem does not come back.
*Fix:* in (3), replace "joined by coherences" with "joined by derived `inv` cells".

**Edge cases checked.**
- n = 1: the coherence-case 1-cells are identities, and u is an object.
- Operation-case composites have no cohS, so they never need a comparison.
- Evidence of different forms is related only where the surface writes cohS at both ends, which is §5.2's table.

## 5. For the ledger

S89(f): done, CORRECT WITH FIXES. The author owes:
- T1, the wording of 9(3);
- T2, the dependency on exempting built-in marks;
- the entry-wise use of Lemma 2 in Lemma 3(3).
