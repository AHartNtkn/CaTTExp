# Check: `descent-one-rule.md` §2 (with P(h), the lifts clause follows)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request.*

**Verdict: right, and not circular.** With the plain pushout P(h), the clause "the arrows e → h(e) are lifts" follows from the other two clauses. So (effective) has the same two clauses at ≡ and at →.

- **Proposition 2 of `descent-is-effectivity.md` does not use the clause.** Its inputs are:
  - Lemma 1 (Π(E, Z) is cartesian), built from transport of E along cells by lift→ and j;
  - (universal) at ≡, derived from last structures.

  It is applied here to G := P(h), and uses of G only the first two clauses: G is a fibration, and its ends are E₀ and E₁. The correspondence it gives is composition with P(t) → G, whose leg is Λ, the lifts of G itself. Λ is not M. So the earlier equivalence of the clause with (universal) at → does not make a circle: here (universal) at → in its P(t) form comes first and on its own.
- **Steps 1–3** ✓.
  - β is an equivalence, because both sides parametrise the F : G → Z with given restrictions z₀, z₁.
  - M ; F = M*(x ; R) = x ; M*(R), because M* preserves composites and is the identity over ι₀. That is, M restricted along ι₀ q is the identity of q*E₀.
  - v is invertible by the Yoneda argument of step 3.
  - *Precision 1.* Step 2 reads an arrow of Π(q*E₀, Z) over c as a map q*E₀ → Z, which is the corrected definition at the identity of S. It also identifies composition over (1_{ι₀}, c) with composition in 𝒞_Z. Say why: both are gluing over A ⊗ ⟦[2]⟧ and restriction to the long edge, and that uses (universal) at ≡, which is derived.
- **Step 4** ✓.
  - *Precision 2.* v lies over the end 1 because R = R_c ; z₁, and R_c lands in G ×_S (A ⊗ I) along ι₁ q, which is q*E₁.
  - So M(a, –, e) is the lift followed by an invertible vertical arrow, and that is a lift.
- **The restrictions determine h without the clause.** The Proposition gives h ≅ t by v. Here t is the transport of G, which G and its ends determine. v is vertical and invertible, so it is a cell of type ≡ by Lemma E (`descent-finite-colimits.md`). So h is fixed up to ≡ by the glued family and its two restrictions.
