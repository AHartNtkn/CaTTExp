# Reading: Theorem R §4.9′, for (universal), (effective) and Fib(X) in the ℓ-form

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Read: `theorem-r-proof.md` §4.9′ and its rows in S.3 (PR 3328), against `spec/kernel-summary.md` §7 as of today. As asked, I looked closely at two things: every place where Inv(P), or a lift being cocartesian, is moved along a renaming or a map, and the canonical maps in the types of the two rules. Argument level.*

## Verdict

**(a) and (b) are right. (c) has one gap, R-1, which can be repaired with the rules at hand.** The other points, R-2 to R-4, say what the text uses without saying it. Each is one or two sentences. Nothing in the section is false.

| Part | Verdict |
|---|---|
| (a) Fib(X) in 𝒱^J | right, with R-3 (the converse direction) |
| (b) (universal) | right, with R-2 (the canonical map has to be a term, or be fixed up to ≡) and R-4 (moving Inv along L(t)_j ≃ L(t_j)) |
| (c) (effective) | **gap R-1**: the transitions of L(h) lie over a ⊗ I, not over S_j, and the Theorem cited is for maps over one base. R-4 again for the third output |
| v = − | right: D acts by postcomposition and is covariant on maps, so J-diagrams go to J-diagrams (§4.12 (c), read) |
| (d) | right |

## R-1. (c): the transitions of L(h) are maps over a ⊗ I (gap, repairable)

The text says that the transition L(h_j) → u*L(h_{j′}) is a map of fibrations "by the Theorem of `descent-comparison-form.md` §3". That Theorem is about maps over one base S = A ⊗ I. It says that a map of fibrations F → F′ **over S** is a triple (h₀, h₁, σ), with h₀ and h₁ maps of fibrations over A. Here the transitions of E₀ and E₁ are maps of fibrations over a_u : A_j → A_{j′}, and the transition of L(h) lies over a_u ⊗ I : S_j → S_{j′}. So the Theorem does not apply as cited.

**Repair.**
1. *Base change of the glued fibration.* Put a := a_u. The fibration (a ⊗ I)*L(h_{j′}) over S_j has ends a*E_{0,j′} and a*E_{1,j′}, because restriction to the ends commutes with pullback. Its transport is a*(tr_c), which is ≡ to a*h_{j′} by the third output of (effective) in 𝒱. So by (universal) in 𝒱 it is L(a*h_{j′}), through its canonical map. This is the step where a cocartesian lift is moved along a map: the transport of the pullback is the pullback of the transport, because base change preserves lifts (sheet §7, "base change … terms built from it").
2. *The vertical part.* A map of fibrations over a is a vertical map of fibrations into the base change. So the transitions of E₀ and E₁ give vertical maps u_k : E_{k,j} → a*E_{k,j′} over A_j, with σ the naturality square of h. The Theorem of §3 applies to (u₀, u₁, σ) over S_j.
3. *It is the transition.* The map that the Theorem gives is Φ(u₀, u₁, σ). The transition of L(h) is L(u₀, u₁, σ). These two are maps L(h_j) → L(a*h_{j′}) over S_j that agree on the generators i₁ and m. On m this is because Φ(u₀, u₁, σ) preserves lifts, and m is the lift of c. By the uniqueness of maps out of a first structure (§3.1 of that note, "at most one map"), they are ≡.
4. *Compose.* The cartesian map (a ⊗ I)*L(h_{j′}) → L(h_{j′}) is a map of fibrations over a ⊗ I. So the transition is one too. At ≡ the argument is the same, with the pushout in place of the cylinder.

Step 1 uses (universal) and (effective) in 𝒱 for the pulled-back data. Both are sound in 𝒱, so the repair adds no input.

## R-2. The canonical map of (universal) should be a term, or fixed up to ≡

The map L(t) → E is the lift of i₁ (the inclusion of the end 1) and of m (the lifts at c). It also needs the inverse data for the squares of m at vertical arrows. The text says "it is pointwise". That is right if the map is a kernel term, with the Inv of those squares given by a derivation (lifts are natural in vertical arrows up to ≡). Then its value at j is the lift for F_j, by the clause for lifts out of first structures. If the wording on the sheet leaves the inverse data free, the claim still holds, because Inv(f) moves along a cell f ≡ f′ by contraction, and the space of choices is contractible. The section should say which of the two it relies on. This matters while the wording of the two rules is being edited. The same holds for the maps E_k → ι_k*L(h) in (effective).

## R-3. (a): the converse needs the comparisons and their coherence

"Conversely, the pointwise transports of a section are natural because the transitions are maps of fibrations." Naturality in 𝒱^J of α asks for a strong square at each transition u, and for coherence over composites in J. The square is the comparison c_u : α_{j′} ∘ T(u) → u ∘ α_j, which is invertible because u is a map of fibrations, and so it gives a cell of type ≡ by (eqv). Naturality of ℓ follows because two lifts of one cell are joined (the entry j). The coherence over composites holds because Fib is a property (`fibrations-by-lifts.md` §2), so the comparisons are unique. One sentence would say this.

## R-4. Where Inv moves along an identification

Three places move an Inv, or a lift, along an equivalence that the text treats as an equality.
- *(a):* "Inv(P) holds in 𝒱^J iff it holds at every j" uses that the value at j of P is the P of (α_j, ℓ_j, o_j, c_j). P is a lift into the last structure Q of a cone, and Q_j ≃ Q(F_j), L_j ≃ L(F_j) are equivalences of last structures. P_j corresponds to P(F_j) under them, by the uniqueness of lifts. ✓ Say so.
- *(b):* "Hence L(t)_j ≃ L(t_j)", then Inv at j by (universal) in 𝒱. This moves Inv along the equivalence, so it needs the triangle with the two maps to E_j. The triangle commutes by uniqueness of maps out of the first structure, since both maps have the same data. ✓ Say so.
- *(c), third output:* the comparison tr_c ⇒ h is built from the fibration structure on L(h) in 𝒱^J. At j, the restriction of that structure is *a* fibration structure on L(h_j), and it need not be the one (effective) in 𝒱 gives. The two are joined, because Fib is a property, and the comparison is natural in the structure. So its invertibility moves along the join. The type of this output also passes through the inverse of E₁ → ι₁*L(h) from the second output, and that inverse is pointwise by the same argument. ✓ Say so.

None of the three fails. Each uses either uniqueness out of a universal structure or contractibility of a property.

## Owners

| Item | Owner |
|---|---|
| R-1 written into §4.9′ (c), and R-2 to R-4 as sentences | "Review the conservativity reduction proof" |
| R-2: which reading of "the canonical map" the sheet adopts | whoever is editing the wording of (universal) and (effective); R-2 holds under either reading |
