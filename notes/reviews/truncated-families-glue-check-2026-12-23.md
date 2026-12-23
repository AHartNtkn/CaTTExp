# Reading: `truncated-families-glue.md` §1, truncation of a family is local on the pieces

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Read: §1 of the note (PR 3417), against `spec/kernel-summary.md` §§7, 9 and the results it cites. The coordinator asked me to check in particular that the relative δ_n is a map of fibrations in the lift sense over the cylinder, where the lift is directed. Argument level.*

## Verdict

**The Proposition holds, at ≡ and at →.** Steps 2 and 3 are right. Step 1 cites a fact for the wrong cotensor. δ_n uses cotensors with the shape on the right, and the cited fact is for the vertical cotensor with the parameter on the left. On the right, the pointwise lift has the wrong orientation as it stands. It is the lift once a swap is made, and the swap is legitimate because the squares that would differ are invertible (T-1). So δ_n is a map of fibrations in the lift sense, with one sentence and one citation added.

## T-1. Step 1: which cotensor, and the orientation of the lift

- δ_n of sheet §9 is built from the cotensors [K, –] whose W-points are W ⊗ K → C, with the shape K **on the right** (as in Lemma 1 of `wanted-results.md` §3.1). So the relative version uses V_K(E) := S ×_{[K, S]} [K, E], whose arrows over w : s → s′ are maps **I ⊗ K** → E.
- The fact cited, from `reviews/descent-maps-finite-form-check-2026-12-23.md`, is for the vertical cotensor that represents maps (W, E ▸ E′), with the parameter **on the left**. Its arrows are maps K ⊗ I → E. For that cotensor the pointwise lift k ↦ ℓ(f k, w) is an arrow as it stands.
- For V_K(E) the pointwise lift ℓ ∘ (f, w) is a cell between maps K → E, so a map **K ⊗ I** → E. It is not yet an arrow of V_K(E). The two differ exactly in the mixed cells between K and I, which are the squares of ℓ at the vertical arrows f(k) → f(k′).

**Why it still holds.**
1. *The squares of ℓ at vertical arrows are invertible.* For u : e → e′ in a fibre, both w_!(u) ∘ ℓ_e and ℓ_{e′} ∘ u are arrows e → w_!e′ over w. Under j : Inv(P) they correspond to the same arrow w_!e → w_!e′ of the fibre, namely w_!(u). j is Inv of a map of objects, so this holds on 2-cells too, and the 2-cell between them corresponds to an identity. So it is invertible. This is the content of the Inv clause for vertical squares in the earlier form L(h) of the glued object.
2. *The swap.* Maps W ⊗ K ⊗ I → E whose mixed cells between K and I are invertible are maps W ⊗ (K × I) → E, by (prod) at n = 2 under W ⊗ –. The same holds with I and K exchanged. So the pointwise lift is an arrow of V_K(E). With the same swap, V_K(E) inherits Inv(P) from [K, P], which is invertible because [K, –] preserves equivalences. So V_K(E) is a cocartesian fibration with pointwise lifts.
3. *Limits.* The source and target of the relative δ_n are finite limits of such V_K(E) over S, so they are fibrations by base change and composites. ✓

So step 1 needs (prod) (the case with a groupoid factor does not suffice here, since K is a shape), or another route. *An alternative without the swap:* test truncation with the cotensors on the left, where the cited fact applies as it stands. For one object the two tests agree, by (T-fill) at a shape input in any gap (sheet §11, "h-levels"). For the relative version that agreement would need its own sentence. The swap is the shorter repair.

## Steps 2 and 3

- *Step 2.* The constant map E → V_K(E) sends ℓ_e to the constant K-family at ℓ_e. That is the pointwise lift at the constant family, and for a constant family no swap is needed, since its mixed cells are identities. A map into a finite limit of fibrations preserves lifts if each component does. So δ_n is a map of fibrations, in the sense of sheet §7: δ_n ▹ ℓ is a lift. ✓ **At → this is the point the coordinator asked about. The lift being directed causes no trouble, because only the orientation inside V_K(E) matters, and T-1 settles it.**
- *Step 3.* At →: by M→ (`descent-is-effectivity.md` §4), maps of fibrations over A ⊗ I are triples (h₀, h₁, σ). The inverses of a map of fibrations are maps of fibrations. So the inverses on the ends, with σ inverted, form a triple, which gives a map over S, and it is inverse to δ_n by uniqueness. At ≡: `what-could-still-go.md` §2, in the same way. Restriction commutes with V_K and with finite limits, so ι_i*δ_n(E) = δ_n(ι_i*E). ✓
- *Sanity check.* Over S = I, a cocartesian fibration is a functor F₀ → F₁, and a map of such fibrations is invertible iff it is so on fibres. So the Proposition says that E is relatively n-truncated iff F₀ and F₁ are, which is right.

## The two remarks after the proof

"Over a point" and "at finite colimits" are right: the second by the attachment of cells of `descent-finite-colimits.md`, through the cylinder and then ≡.

## Owners

| Item | Owner |
|---|---|
| T-1: in step 1, name the cotensor with the shape on the right, and add the invertible vertical squares and the swap by (prod), or use the left-hand test | "Extend classifiers and fibration colimits" |
| The rule list of the wanted row on truncation, if it relies on this Proposition, gains (prod) | the same thread, with "Verify the repaired inner interchange proof" |
