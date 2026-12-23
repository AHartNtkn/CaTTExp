# Check of `invertible-cells-by-coherence.md`, §§2 and 4

*2026-12-23, by "Decide whether the kernel needs marks", at the coordinator's request. The version checked is the one of PR 2813, with step (E) as the only contraction and the operation (eqv). Argument level, except where a script is named. §6 (soundness) is checked in `invertible-cells-by-coherence-s6-check-2026-12-23.md`.*

## 0. Verdict

**The rule is right, and simpler than what it replaces. The induction rule follows from it in every dimension.** I found no way to fool the acceptance condition. Two things are missing before it can replace §4 of the sheet:

- **R1.** Arrows between multimaps in an *inner* gap are not covered. One more accepted shape repairs this.
- **R2.** Moving elements of the fibration types is not covered, as the note says. So the present (ind) can only go together with those types, or has to stay for them alone.

R3–R7 are wording and smaller points.

## 1. The rule (§2)

**Contraction.** Contracting (y, c : u ≡ y) is sound when u does not depend on y. Dependence can be read off the term: if u mentions a variable whose type mentions y, then y also occurs in u, because the arguments of a coherence or a former include everything their types need. The checker takes the transitive closure, which is the same.

**Can the acceptance condition be fooled by the choice of Θ, A₀ and ρ?** No. The general form gives nothing beyond two steps:
1. coh_{Θ,A₀}[ρ] is a term of A₀[ρ] = A[κ] over Γ₀, by the same rule at a pure index;
2. a term of A[κ] over Γ₀ gives one of A over Δ, since contraction is an equivalence.

So a clever choice of Θ can only produce a true A[κ]. What Γ₀ contains beyond Θ does not matter, and entries that cannot be contracted, such as a loop, stay in Γ₀ as unknowns.

*Tried and refused* (by the note's checker):
- a loop c : x ≡ x is refl, directly, through a point, and through the pattern c ≡ c;
- two cells c, d : x ≡ y are joined;
- transport along a loop fixes an arrow f;
- the reverse of a directed 2-cell, directly and through its source;
- f ≡ |c| for an arrow f : x → y beside c : x ≡ y. Here contraction turns f into a loop, and the context is not a pasting context.

*The first version of the rule* had a step (B) for an arrow with inverse data, without the condition that u and y differ. Read literally, it made every automorphism of y the identity. (B) is gone, so this is settled.

**Decidable.** Yes. κ is computed from the displayed entries. Θ, A₀ and ρ are displayed. The comparison is syntactic. The recursion into the indices of A₀ goes to smaller terms.

**(eqv).** Right with one inverse. It only gives an element, and does not claim that the data is a property. Its inverse is the given s, by l alone.

## 2. Induction in every dimension (§4)

The proof is right. Step 2 has to be read as follows, and then it is the same step in every dimension: the comparison e_a is corrected so that at refl it is *joined to a fixed coherence n_a*, and the cell w_a : n_a ≡ e_a[a, refl] is carried along as an argument of the later coherences. Without w_a the later contexts contain loops and do not contract.

> **Claim.** In each dimension i, seven families of coherences are enough. Each of their contexts contracts to the disk Dⁱ, or to the pattern x ≡ x.

*Argument.* For ends of dimension i let the context hold, at each lower level, the two ends a and b, comparisons v : C(a) ≡ a, and w : n(a) ≡ v.
- Contract the w's first: v := n(a). The variables that are left are the ends, so this is the boundary of a disk, with the cell z on top.
- C(z) has type C(a) → C(b). After contraction C(a) has the value of a, since every other factor is an identity. So this is the operation case over a disk.
- n(z) : C(z) ≡ z has equal values on both sides, and both mention the whole disk. So this is the coherence case. The same holds for the other families.
- At a level of type ≡, the upper end is contracted to the lower one. The levels above contract in turn.
- 𝔉 of a disk has no two cells across an object, so the Gray condition and CaTT's condition agree on these contexts. ∎

**Run.** `tools/contractible-contexts/any_dimension.py` builds ind and comp by this recursion, for ends that are unknown heads. It accepts all 27 motives of dimension 1 to 6 (arrows first, then levels of ≡), in seven seconds. When I leave out the correction of e_a, or exchange the two sides of comp, it fails, as it should. The number of distinct terms grows by a few hundred for each motive. Written out without sharing, the terms grow exponentially, so the kernel's checker needs sharing.

**Motives at multimaps.** A multimap m(y) : (X⃗ ▸ Z) is moved by planar substitution, |e_Z| ∘ m ∘ ⟪|e_X⁻¹|, …⟫. That is a term former, so no coherence is needed for it, and comp is a coherence over one vertex. The cells above it work as before if they are in the last gap. For inner gaps see R1. The proposition speaks of cell types only, and should say this about multimap types.

## 3. Repairs

**R1. Inner gaps.** (SLOT-coh) accepts directed cells in the last gap only (sheet §8). Two things that the present kernel has are then missing:
- the identity of a multimap in an inner gap, and so |c| there, which the sheet now states as a separate line;
- moving an arrow d : a → b in an inner gap along c. (ind) does this, and the uses in chapter 8 need it when the motive is such an arrow. In the derivation of §4 the arrow d is a directed variable in an inner gap, so its context is refused.

*Repair:* accept also a Θ₀ that is the disk of cells of one multimap in one gap g, with A₀ over cells in the same gap g. It is sound: there is one vertex, so nothing is interchanged. In the kernel with (ind) it is derivable. It covers both points, and the separate line about identities goes.

**R2. Fibration types.** (ind) at Cocart and the others is used for (EI) and for moving members of certificates. If §4 of the sheet is replaced before those types are, these two uses have no rule. So make the two changes together, or keep (ind) for the five fibration types until they go.

**R3. (eqv) at multimaps.** It is stated for B an object or arrow type. The present witness `data` also covers cells between multimaps in the last gap. Either allow that B, or say that the case follows by currying.

**R4. Lemma E.** Step 3 moves ê along a cell between data. The data with one inverse is not a property, so ê has to take the data with two inverses, as step 2 suggests. Define it there: from r : t ; s′ ≡ 1 and s ≡ s′ one gets t ; s ≡ 1, and then (eqv) applies. With this the lemma holds. The §6 check found the same gap and repairs it by giving (eqv) itself two inverses, which also works. The lemma gives that Inv(t) is a property.

**R5. Premises.** Write out that Θ ⊢ A₀ and that Γ₀ is a context. If a fibration entry e : Cocart(y) comes after y, contraction gives Cocart(u), which the sheet does not allow in a context unless u is a variable. Refuse such a contraction, or allow it in Γ₀.

**R6. Conditions that name ind.** They have to be carried over to coherences whose type contains formers: such a term counts as complete in a certificate (sheet §7), it may occur in the substitution of a pure coherence and not in its type (sheet §2), and in a positive context it may not mention a sort (`ind-without-marks.md` §1.3).

**R7. For the Rocq port.** `rocq/Core/Side.v` has no coherence case between objects (`gray_coherence` is false at ⋆). refl and every cell u ≡ y between objects need it. The sheet's condition is right as written, for x ≡ x over a point.

## 4. Against the requirements

| | |
|---|---|
| S1–S3, S5 | met, S3 with R1 |
| S4, O8 | met, by Lemma E with R4 |
| O1–O5, O7 | met. Each is one coherence |
| O6 | met by (eqv), with R3 for multimaps |
| O9 | met in every dimension (§2), with R1 for inner gaps |
| O10 | not met yet (R2) |
| C1–C4 | met by giving those cells the type ≡ (§5 of the note) |
| C5 | met with R1 |
| N1–N4 | hold. N2 needs the present condition on signatures |

**Is it clear?** Yes: one rule and one sentence of explanation, and the examples can be read without the proofs. The general form with Θ, A₀ and ρ is the hard part. It would help to state the usual case Γ₀ = Θ as the rule and the general case as a second paragraph.
