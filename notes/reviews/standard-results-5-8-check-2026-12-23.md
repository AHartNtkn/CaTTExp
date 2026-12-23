# Check of `standard-results-written-out.md` §§5–8

*2026-12-23, ledger S106′. "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level. I did not write the text. I did write the theorem that §5 rests on (`wanted-rows-derivations.md` §3), which has its own readers. Not covered: §§1–4.*

## 0. Verdict

**All the statements hold.** One step of Theorem 9 needs a different argument, given in §2. Theorem 12 needs two precisions in its wording.

**The gap named in §7 is not a gap.** The signature with the inverse of transport along w is already a first signature by the sheet. The first version of the text applied the condition "linear", which belongs to last signatures only. Its author found the same and corrected the paragraph (PR 3455) while I was reading. The corrected paragraph is right.

| | Where | What | Status |
|---|---|---|---|
| R-1 | Thm 9, uniqueness | the cell between two sections lies over 1_U: the argument given leaves the same question one level up | replaced, §2 |
| R-2 | §6, truncated E | "n-truncated fibres" should be the relative datum of p | written in |
| R-3 | Lemma 10, step 3 | say why h_F may be used as a map of fibrations | written in |
| R-4 | §7, last paragraph | the source w₁*X is allowed | already corrected by the author, §4 |
| R-5 | Thm 12 | "the arrows (v, 1)" means the whole cell; "fibres are groupoids" means the relative datum | written in |

## 1. §5, limits and colimits

*Colimits.* The hypothesis is that of `wanted-rows-derivations.md` §3 at U := Δ, with l and λ in place of L₀ and η₀. That proof uses nothing about U, so it covers Δ : C → J\C and lax limits.

*Limits, by D.* The rules used there are (cells), (img), (DESC) at ≡, C1′ and lift→, and that a map of fibrations is an equivalence if it is one over the core. The last holds for both variances without descent at → (`equivalences-without-directed-descent.md`, Theorem 1). So the one-sided form of descent at → does not enter, and the image under D is again a derivation. D reverses cells in every dimension, so it keeps the order of the two sides of ⊗, and J\C goes to J\C. J and C are variables in the derivation, so nothing has to be said about duals of given objects.

*Corollary 8.* (a) and (b) hold. For (b), lim over J on Fun(K, C) exists by (a), and both composites are right adjoint to the constant diagrams, up to the exchange J × K ≃ K × J.

## 2. §6, induction

*Existence* holds. s ; p is a morphism η → η, and (nat) at [–] with (unit) makes it 1.

*Uniqueness.* The text joins two cells q, q″ : s ; p ≡ 1 "by uniqueness for the structure on the object of paths of U". That gives a cell between two maps U → Path(U), and one has to know again that its ends are the identity cells. The question has moved up one level. **Existence alone gives the claim.** Let s, s′ be sections with cells q : s ; p ≡ 1 and q′ : s′ ; p ≡ 1 of morphisms. Put

    E₂ := ∀( n : W → U,   k : n ; s ≡ n ; s′,   t : (k ▹ p) · (n ◃ q′) ≡ n ◃ q ).

This is the object of cells s n ≡ s′ n over the identity of n. For a constructor d with target T, the expression T is `lim`, so T(E₂) is the limit of the same shape. The components of s, s′, q and q′ at d give the entries k and t there. So E₂ carries a structure of Δ and its projection to U is a morphism to η. By existence E₂ → U has a section, and that section is a cell s ≡ s′ over 1_U. ∎

This is the usual derivation of uniqueness from induction. It has no tower.

*The other parts.* The ℕ form, the form with parameters (E′ is a cone, with the linear source A × W), monic families and the example 0 + n ≡ n are right. **R-2:** for a signature with a truncation datum, E has to carry that datum. The right condition is that p has it relative to U. For U a groupoid this is the same as truncated fibres.

## 3. §7, Lemma 10 and Theorem 11

*S inverts w and nothing else.* G ⊗ I → G is G ⊗ (I → ⟦J¹⟧) with ⟦J¹⟧ ≃ ⊤. So a map out of the pushout is a map C → Z for which w is invertible as a cell between maps G → Z, with its naturality cells. This is a property.

*Step 1.* A map pr*M → pr*N is m₀, m₁ : M → N with a cell from transport followed by m₁ to m₀ followed by transport. Both transports are 1, so the cell is m₁ ≡ m₀, and the pair is one map. Correct for every object G.

*Step 2.* Correct: a pullback along an equivalence.

*Step 3.* For a general F the transport h_F : w₀*F → w₁*F is a map over G that need not preserve lifts, since w is a lax family. A map of fibrations over G ⊗ I has to preserve them at both ends. **R-3:** here h_F is invertible over G, and an equivalence over G preserves lifts, since a lift is defined by a property. So (h_F, 1) is a map of fibrations and an equivalence, and (DESC) at ≡ applies. This is where the assumption on F is used.

*Theorem 11* follows. A section of F̄ over γx is a section of γ*F̄ ≃ F over x. For X other than ⊤, H_y is the comma γx ↓ γy over X × V.

## 4. The signature that was said to be excluded

**It is allowed.** The sheet (§6, *Signatures*) asks of a first signature only that every target is `lim`. Its sources are any covariant expressions. "Linear" is asked of the sources of *last* signatures, because those have to preserve colimits. For a first signature the targets have to preserve limits, and the sources need only be covariant.

Write p : X → C for the structure map of the sort. The two sources are limits with the carrier in a target,

    w₀*X = ∀(g : W → G, e : W → X, r : e ; p ≡ g ; w₀),      w₁*X = ∀(g : W → G, e : W → X, r : e ; p ≡ g ; w₁),

so they are expressions ∀Δ′. They contain no μ, so they are `lim` as well. Transport along w is a term h : w₀*X → w₁*X over G, made from the fibration data. The entries are the abbreviation "d invertible" of the sheet:

    s, s′ : w₁*X → w₀*X over G,      s ; h ≡ 1,      h ; s′ ≡ 1.

*The base.* X is over C, so the base t has the carrier C, with p = 1. There w₀*C and w₁*C are both G, h is 1, and s and s′ are 1. So t is a structure, and it does not ask that w be invertible in C.

*A precedent.* The entry d of Img(g) has the source (X × X) ×_{L×L} [⟦D¹⟧, L], which is not linear either.

The first structure of the fibration data, a point u over x and these entries is H: these entries are inverse data for h, so a property, and Theorem 11 applies.

**So the rule needs no change.** `reviews/wanted-results-last-rows-check-2026-12-23.md` §5, which the first version cited, raises another point (gluing along G ⊗ I → G) and does not object to the source.

*The longer entries s, a, b, c of the first version.* They were also correct. If h is invertible, (s, a) is unique, since it is a point of the fibre of h over (g, f_! e). Then (b, c) is unique, since h is an equivalence on cells. Conversely f = 1 gives both inverse laws. They are not needed.

## 5. §8, functors into groupoids

*Steps 1 and 2* hold. (v, 1) is the cell from μ to T(a) on T T E. ẑ sends it to c_z followed by the action, where c_z is the comparison cell of z. At f = 1 this is c_z again. So ẑ inverts the cell iff z preserves lifts.

**R-5, first part.** This is a statement about the whole cell over the object of points (e, p v, f), with its naturality cells. "Inverts all these arrows" has to be read that way, as in L-2 of `localisation-of-families.md`: a lax cell with invertible components need not be invertible.

*Step 3.* The family is indexed by V := T T E, which is not a groupoid, so this is the case that used to be open. `localisation-of-families.md` §1 covers it, through (C2)⁻ and so descent at →. Proposition B′ asks that the family is closed under transport, and it is: transport along k takes (v, 1) at f to (v, 1) at f · k. So L is a fibration. Then L and E represent the same maps into every F, and α : L → E is an equivalence.

*The last sentence.* For E → C whose vertical cells are invertible, [I, E] → E ↓ C is an equivalence: an arrow of E is a lift followed by a vertical arrow. So the lifts are all arrows, and (v, 1) runs over the cartesian arrows of T E → E. Inverting them gives the colimit over E of e ↦ p e ↓ C. **R-5, second part:** "the fibres are groupoids" has to be the relative `grpd_1` datum of p, which speaks of vertical cells over any parameter, and not only of the fibres at single objects.

## 6. Items

| Item | Owner |
|---|---|
| R-1 to R-3 and R-5 in the text | written in with this check |
| §§1–4 of the text | read separately (`standard-results-adjunctions-check-2026-12-23.md`) |
