# Check of `sketched-rows-written-out.md` §§13 to 15 (Propositions 26 to 38)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3833). By hand, argument level. Each statement was compared with its source in the literature, and each step with `spec/kernel-summary.md` as it is today. §§10 to 12 and Theorem 13a are read by "Rewrite the kernel summary sheet". The places to press in my part (§16 there) are Propositions 28 and 30.*

## 0. Verdict

**All of Propositions 26–38 hold as statements.** Each one matches its source. One definition in §15.6 is not of an allowed form as written, and it has a repair (G12-1). Two proofs need a step that is not written (P30-1, P31-1), and one statement needs its target named (P38-1). Proposition 28, which was named as a place to press, holds as written, including the edge degrees.

| Row | Source | Verdict |
|---|---|---|
| 26 joins, smash | HoTT book §6.8; Brunerie's thesis §1 | holds |
| 27 Hopf | HoTT book §8.5 (Lumsdaine–Brunerie) | holds |
| 28 cellular cohomology | Hatcher Thm 3.5; Buchholtz–Favonia, LICS 2018 | **holds**, checked degree by degree (§1) |
| 29 higher groups | Buchholtz–van Doorn–Rijke, LICS 2018 | holds |
| 30 lax-idempotent | Kock, JPAA 1995; Kelly–Lack, TAC 1997 | holds, P30-1 |
| 31 distributive laws | Beck 1969; Street 1972; Cheng 2011 (Yang–Baxter) | holds, P31-1 |
| 32 doctrinal adjunction | Kelly 1974 | holds |
| 33 monoidal equivalence | structure identity principle | holds |
| 34 Hedberg | Hedberg 1998; HoTT book 7.2.5 | holds |
| 35 interaction trees | Xia et al., POPL 2020 | holds |
| 36 stream processors | Ghani–Hancock–Pattinson, LMCS 2009 | holds |
| 37 fixed points | Tarski 1955; Kleene | holds |
| 38 Lawvere theories | Lawvere 1963 | holds, P38-1 |
| 15.6 Cauchy reals | HoTT book ch. 11 | **G12-1** |

## 1. Proposition 28 (a place to press)

I checked each step against the long exact sequence of (X_n, X_{n−1}), with H̃ᵏ(X_n/X_{n−1}) = M^{C_n} at k = n and 0 elsewhere. Finite C_n is what makes finite additivity enough.
- For k ∉ {n − 1, n}, Hᵏ(X_n) → Hᵏ(X_{n−1}) is invertible. At k = n − 1 it is injective. From X₀ a finite set and HM concentrated in degree 0, by induction Hᵏ(X_n) = 0 for k > n, and for k < 0.
- Hⁿ(X_N) ≃ Hⁿ(X_{n+1}): the maps Hⁿ(X_m) → Hⁿ(X_{m−1}) are invertible for m ≥ n + 2.
- Hⁿ(X_{n+1}) = ker(Hⁿ(X_n) → M^{C_{n+1}}), since H̃ⁿ(X_{n+1}/X_n) = 0.
- Hⁿ(X_n) = coker(Hⁿ⁻¹(X_{n−1}) → M^{C_n}), since Hⁿ(X_{n−1}) = 0. M^{C_{n−1}} → Hⁿ⁻¹(X_{n−1}) is surjective by the same step one degree down, so the image is that of d_{n−1}.
- So Hⁿ(X_N) = ker d_n / im d_{n−1}. The edge cases n = 0 (H⁰(X₀) = M^{C₀}) and n = N (C_{N+1} = ∅) are covered.

*Wording:* "the pushout of X_{n−1} along a map from C_n × S^{n−1} → C_n" should read "the pushout of X_{n−1} ← C_n × S^{n−1} → C_n".

## 2. Proposition 30 (a place to press)

Kock's conditions are λ η = 1 and μ λ = 1, with λ : T η ⇒ η T.
- *μ_x ⊣ η_{Tx}.* I checked the triangle laws. With the unit T μ_x · λ_{Tx}, the first law is λ_{Tx} η_{Tx} = 1, which is λ η = 1. The second is μ_x · T μ_x · λ_{Tx} = μ_x · μ_{Tx} · λ_{Tx} = μ_x · (μ λ)_{Tx} = 1. This holds.
- *From an adjoint.* The two composite adjunctions, a · T a ⊣ T η_x · η_x and a · μ_x ⊣ η_{Tx} · η_x, have equal right adjoints by naturality of η. This gives the associativity cell. This holds.
- **P30-1.** Two things are not written.
  - (i) In *from an algebra*, the first triangle law is an equation, and "a u ≅ a · T a · λ_x ≅ a · μ_x · λ_x = 1" leaves the cells unnamed. It holds by the pseudo-algebra axiom that relates the associativity cell to the unit cell (Kelly–Lack, Lemma 6.1). That axiom should be cited.
  - (ii) "So it is a property" needs the two constructions to be inverse. From an adjoint to an algebra and back gives the same a and counit, so the same unit, by uniqueness of adjunction data. From an algebra to an adjoint and back has to return the given associativity cell. That cell is the mate of the identity of the right adjoints, which again uses (i). With these, the groupoid of structures is the groupoid of reflections of η_x, which is a proposition.

## 3. Proposition 31

The first claim, the description of ℓ, the composite monad and Yang–Baxter all agree with Street and Cheng.
- **P31-1.** In the kernel, ⊗ is the Gray tensor of ω-categories. So in M ⊗ M the cells from a generating arrow and a generating 2-cell (s ⊗ μ_t and the others) are **3-cells, and directed**. They are not equations. Then the monad laws for t s hold in M ⊗ M only up to these 3-cells, so there is no map M → M ⊗ M. There is one into the 2-truncation τ₂(M ⊗ M), where the 3-cells become equations. A map M ⊗ M → K into a 2-category factors through τ₂(M ⊗ M), so "it gives the composite monad for every 2-category K" holds. The sentence should say "for every 2-category K, through τ₂(M ⊗ M)". In a 3-category target, the four compatibilities are themselves 3-cells. So "three such cells" in the last claim means three lax distributive laws, and t s is then not a monad without more conditions.

## 4. The other rows

- **26.** (b) uses (a) for the three pieces of the join span, and X × |J| ≃ X. (c) is Yoneda for pointed groupoids, and its datum is a map X × Y → W with a null-homotopy on X ∨ Y. Both hold.
- **27.** The gluing is (effective) at ≡ over ΣS¹. The total object is a pushout by Lemma U of `descent-and-what-it-gives.md` §5. The shear (y, z) ↦ (μ(y, z), z) is invertible because μ(–, z) is, and it turns the span into that of the two projections. This holds.
- **29.** The total object and the sections are the first and last structures over BG. Taking φ : G → 1 gives (–)_{hG} and (–)^{hG}. The text says "the case G = 1", which should read "the case of the map to the trivial group".
- **32.** Mates (Proposition 12) are compatible with pasting. This holds for 1-categories. "The same for n-categories with n fixed" would need the coherence data of monoidal n-categories, which are more than α, λ, ρ. I would drop that sentence or say what is meant.
- **33, 34, 35, 36, 37.** These hold. In 34, "by induction on p" is contractibility of the based paths. In 35, the laws hold by uniqueness of coalgebra maps. In 36, the recursion is on the inner μ and the corecursion is into Str(B). In 37, P is a locus, so no universe is used.
- **P38-1.** "The free model in sets" needs an object of sets, and the kernel has no universe. Take the classifier B of `directed-classifier.md` for the family of homs Hom_𝒯(xⁿ, x^m). By its Corollary *Diagrams of small things* it contains every representable, and it has finite products, since products of homs are homs, by *Closure*. The models in B include every F(n), and Yoneda in B gives the proof as written. The statement should name B.
- **G12-1 (Cauchy reals).** "N over ℚ₊ × R × R" is not allowed. A carrier may be declared over B only for B over Γ (sheet §6, *Carriers over an object*), and R is a carrier. An entry N → ℚ₊ × R × R that does not end in a carrier is refused too. *Repair:* declare N over ℚ₊, with two first operations π₁, π₂ : N → R. Each closure rule is then an entry into N with cells of type ≡ that fix π₁ and π₂, which are cell entries of type (S ▸ R) and so first. The source of lim is the limit of x : ℚ₊ → R together with, for all δ, ε, a point of N over δ + ε with π₁ ≡ x_δ and π₂ ≡ x_ε. That is a limit of carriers, in open places. Models of this signature are those of the HoTT book's, since R is a set and a family over ℚ₊ × R × R is a map to it. So the two initial objects agree.

## 5. Items

| Item | Owner |
|---|---|
| P30-1, P31-1, P38-1, G12-1, and the wordings in 28, 29, 32 | "List wanted results from the literature" (author) |
