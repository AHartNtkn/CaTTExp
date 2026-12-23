# Check of Theorem 5.1 (`kernel-without-marks-rules.md` §5): marks against ≡

*2026-12-23, "Verify the repaired inner interchange proof". Read as on main after PR 2605. By hand, argument level.*

**Verdict: the method is right and both translations work, under two more assumptions (C1, C2).** With them, (P) and (M_e) prove the same plain statements. (P) → (M) follows, so the type ≡ proves nothing new about unmarked cells. The other direction from (M) as it stands is `../marks-to-equiv.md`: proved except for nested binders whose reasons disagree.

## 1. F : (P) → (M_e)

Checked rule by rule. These hold: variables, refl, path with each witness, path° (at t it is the comparison K(t) : ind(a → b; 1_a; b, t) → t, whose base case is comp), comp, (ind) at arrow types, at types t ≡ u (the cell, and the clause "ind carries the marks of d" for its evidence), at entries B = (t ≡ u) (an entry b^{inv} with its own evidence, which (CYL-ind) allows), (LIFT) with `lift(i)`, and FULL at lists of Inv.

**C1. Motives with a labelled diagram.** (P) puts no condition on gap marks in the motive of (ind). (CYL-ind) does: no part of A that depends on b or c may be a gap mark. Everywhere else the gap mark has become data, but the label `mix` on the diagram of A\ᵐC is still one. So a motive that mentions A(b)\ᵐC(b), for instance [⟦D¹⟧, E(b)]^♮ with E(b) an object that depends on the entry, is allowed in (P) and refused in (M_e). F has no value there. This is the one place found where (P) may prove more.
*Repair, either of:*
- add the condition to (ind) in (P), for labels only. It is decidable and stable. Theorem 5.1 then holds as argued;
- or drop it in (M) as well. `object-mark-certificates.md` §5 already suggests this for gap marks that have a datum. The label has none, so the reason must be that the diagram of marked cones is invariant under equivalence. This is (Core) for labelled diagrams, and it needs a line in the soundness argument.

*(Later the same day: the soundness line is written and checked, `core-at-label-mix-check-2026-12-23.md`. So the second repair is available, and C1 goes.)* I recommend the second if the soundness line is written, because uses with `cocart` over a varying base want it. Until then the first is the safe reading.

**C2. Variables of a fibration type at a term.** (P) allows an entry e : Cocart(t) for any term t. (M_e) marks variables only. One can send e to a marked variable p′ with an invertible cell p′ → t, but then F does not commute with substitution on the nose: conj(1; e′) is not e′. *Repair:* in contexts, bound ones included, a fibration type is about a variable declared before it. All uses have this form (Fib(X), and the ∀-clauses at a generic χ). For Inv there is no such problem, since c and d are both entries.

**From (M_e) to (M).** Forgetting evidence and computing projections commute with substitution, and they only identify terms. Correct.

## 2. G : (M_e) → (P)

Every evidence form goes to one term with parameters, so G is strict. It needs §3 of `kernel-without-marks.md` in its repaired form (work over the generator's own context, then substitute).
- *Entries of an `inv` cylinder with a mark.* (b, Inv(b), c, Inv(c)) contracts for `inv`. For `ps` the same holds with Inv(□_b).
- *(SLOT-coh) with labels.* The instance keeps its type, so the earlier difficulty with |c| in types is gone.
- *FULL-mark* accepts bracketings and skips identities. G moves pr along the unit and associativity cells, which is a uniform term.
- *The second assumption* (no destructor in the type of a coherence) can be weakened. If the type mentions destructors of terms over Δ, and no head in it is itself such a coherence, the inverse data form a contractible telescope over Δ. It has a pure point: a term that is `inv` over Δ has an identity as its value, so the reversed coherence exists, with its cancellation coherences. At that point the type is pure and (coh) applies. Move the cell along the contraction. No use in the spec needs this.

## 3. The two round trips

On plain statements F and G are the identity, because arrow terms are the same in both kernels. Over marks, the substitution c := x, d := K(x) is right, and A mentions neither.

A plain statement has no marked entry in *bound* contexts either (signatures of initial models, BREP). This has to stay in the definition: G replaces one marked entry by three, which changes the object.

## 4. What this gives

1. *Nothing new about unmarked cells:* (P) → (M_e) → (M), given C1 and C2. Example: the reverse interchanger is not a term of (P), since (M) does not have it.
2. *Nothing lost against displayed evidence:* (M_e) → (P).
3. *Nothing lost against (M) as it stands,* for derivations without nested binders whose reasons disagree (`../marks-to-equiv.md`, unchecked).
