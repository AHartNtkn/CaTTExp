# Check: `sketched-rows-written-out.md`, §§1 to 9

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request. By hand, argument level, against the sheet of today.*

**Rows read:** A9, A11, A12, A15, B12, B13, B17, B20, B22, E8, F4 (first batch, §§1 to 5) and C1, C11, C14, E1, G4, H1 (second batch, §§6 to 9). That is every statement numbered 1 to 17. **Rows added to the note later are not covered.**

## Verdict

All 17 hold. Four places needed a line, and one statement needed a condition said. These are written into the note. No step uses a rule that is not on the sheet.

| Place | Result |
|---|---|
| Theorem 8, the second map of squares | **right**, and it is the published argument (§1) |
| Theorem 6 | adjunction **right**. In the part on algebras a map was missing before Lemma M could be used (R-1) |
| Theorem 15, step 3 | **right**. That n respects A was not said (C-1) |
| Proposition 13 | right for a 1-category J, which was not said. For a 2-category J one more equation is needed (J-1, open) |
| Proposition 16 | right. Two lines added (M-1, M-2) |
| Propositions 1 to 5, 7, 9 to 12, 14, 17 | **right** |

## 1. Theorem 8

- *First map.* S(T) → S(T ∪ U) is natural in T and U. S′(1) is the limit of S(1) → S(12) ← S(12), so S(1). S′(12) = S(12). So S′ is a pullback square. ✓
- *Second map.* S(T ∪ {1, 2}) is the push-out of S(T ∪ 1) ← S(T) → S(T ∪ 2) for each T: for T = ∅ by hypothesis, and otherwise because one leg is an identity. The map to ΣS(T) is the push-out of S(T ∪ i) → 0 over S(T) = S(T). So it is natural in T, and so is the map of the three-term diagrams in U. ✓
- *Composite.* It is S(T) → 0 ×_{ΣS(T)} 0, given by the homotopy of the square that defines ΣS(T). That is the unit. ✓
- *Retract.* The composite S → S′ → ΩΣS is invertible at each corner, so S is a retract of S′ as a square, and the comparison map to the pullback is a retract of an invertible one. ✓
- *Dual.* It uses the counit. (c) ⟹ (a) and (b) ⟹ (c) ✓.

*Literature, checked in the text.* Rezk, [arXiv:0812.1324](https://arxiv.org/abs/0812.1324), proof of Lemma 1.1: with n = 2 and F the identity, 𝒳_U(T) ≃ 𝒳(T ∪ U) and the factorisation are the ones here. Lurie, *Higher Algebra*, Proposition 1.4.2.11: if Σ is fully faithful then push-out squares are pullbacks, and if Ω is, then pullback squares are push-outs. So each half needs one half of (a), as in the proof here. The equivalence with (b) is 1.1.3.4.

## 2. Theorem 6

- P S = 1 is naturality of η at g, and S P(h) = h · θ is naturality of η at h : T c → d. Both use only that η is natural and that η_d, η_{T c} and T η_c are invertible. ✓ The converse is the two triangle laws. ✓
- **R-1.** "P and Hom_D(–, x) agree along j, and by Lemma M they agree." Lemma M is about a given map of families over D. The equivalence is only over C, so the map has to be made first. It is the one that belongs to the element of P(j x) for 1_x. At j c it is Hom_D(j c, j x) ≃ Hom_C(c, T x) → Hom_C(c, x), composition with the inverse of η_x. ✓ Written in.

## 3. Theorem 15

- *Step 3.* With φ_{a :: l, l′} = (a ⊗ φ_{l, l′}) · α, the law is φ_{l l′, l″} · (φ_{l, l′} ⊗ 1) = φ_{l, l′ l″} · (1 ⊗ φ_{l′, l″}) · α. For l = [] both sides are φ_{l′, l″} after λ ⊗ 1 and after λ · α, by naturality of λ, so it is Kelly's first law. For a :: l move α past φ ⊗ 1 by naturality, use the case of l, and close with the pentagon. ✓ The right unit law at a :: l is (a ⊗ ρ) · α = ρ, Kelly's second. ✓ These two laws and λ₁ = ρ₁ follow from the pentagon and the triangle in a 1-category. ✓
- **C-1.** A morphism of structures also has to respect A → X. n([a]) is a ⊗ 1, and ρ_a gives a. Written in. "Strictly associative" for List(A) is replaced: the kernel has paths, and they satisfy the two laws.
- The conclusion is about the free structure. In another monoidal category it says that the diagrams that come from the free one commute, as Mac Lane's theorem does.

## 4. The other rows

- **Proposition 2.** (a) An arrow (p, b, q′β) → (β p, b′, q′) is the coend relation. (c) An arrow (p, β) → (p₁, 1_b) is β itself with β p ≡ p₁, so the left adjoint is as said. ✓
- **Propositions 3, 4.** Variances checked with P : A ⇸ B contravariant in A. Hom_B(f –, –) ⊗ Hom_B(–, f –) is Hom_B(f –, f –), a module A ⇸ A, so the unit has the right type. ✓
- **Proposition 5.** (R ε · η R) f · η: the two middle cells move by naturality of η, and then ε f · f η = 1. ✓
- **Proposition 7.** The fibre over y → y′ on the left is the maps z → x′ over y′, and orthogonality compares them with the maps x → x′ over y′. ✓ The groupoid of factorisations is that of universal arrows whose y-part is invertible, contracted along the y-part.
- **Proposition 9.** The definition agrees with *Higher Algebra* 1.2.1.1. "Hom(X, Y) ≃ ⊤" for all X and Y as given is the same as "‖Hom(X, Y)‖₀ ≃ ⊤", by closure under Σ. ✓
- **Proposition 10.** ✓. The places where the sequence has groups are as stated: π_{n+1}(Y) → π_n(F) is a homomorphism for n ≥ 1.
- **Proposition 11.** The two formulas have coev : 1 → x ⊗ x\* and ev : x\* ⊗ x → 1. The equivalence on homs is f ↦ f\*, since both are read off from y\* ⊗ x → y\* ⊗ y → 1. ✓
- **Proposition 12.** I multiplied out both pastings. Side by side, m(τ)b · a′m(σ) becomes r″(b′bε · b′σr · b′ε′l′ar · b′l′η′ar · τar) · η″. ✓ One above the other ✓, with units and counits as in Proposition 3 of `standard-results-written-out.md`.
- **Proposition 13.** Step 1: the section has an object at each point of Core(T), a cell at each arrow, and the equations at identities and pairs. The equation at identities also makes the cells at isomorphisms agree with the paths of Core(T). Step 2 gives the arrows between cones as well, as inserters and equifiers are limits in K. ✓ **J-1:** step 3 takes ∫W for T, and that is a 1-category only if J is.
- **Proposition 14.** φ : t′ f ⇒ f t is the lax direction, G f ∘ α_x ⇒ α_y ∘ F f of `conventions.md` §3.1. For f from (z, 1) it gives t f ⇒ f, an algebra. ✓
- **Proposition 16.** **M-1:** the signature is s : X → S and t : X ×_S P → X, which are last entries of the sheet (§6, X.N). The rule gives the last structure among all objects, while the note asks for a groupoid. M is one: S and P_s are groupoids, so Core(M) is again a coalgebra. **M-2:** "the other composite" goes from Φ(M) to Φ(M). It is Φ of the first one. Both written in.
- **Proposition 17.** Each entry of τ is the free end of a path once the earlier entries are contracted. ✓

*From memory:* the comparison of Propositions 1 to 5, 7, 12, 13 and 14 with the textbooks (Mac Lane, Kelly, Street, Cruttwell and Shulman). They are the usual statements.

## 5. Items

| Item | State | Owner |
|---|---|---|
| R-1, C-1, M-1, M-2 | written into the note | done |
| J-1: Proposition 13 for a 2-category J, with one more equation for each 2-cell | open, in the note's §10 | "List wanted results from the literature" |
