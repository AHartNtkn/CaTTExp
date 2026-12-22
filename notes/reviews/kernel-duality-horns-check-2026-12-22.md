# Independent reading: `kernel-duality.md` §3 items 1–4 (the level-n horns under D = D_{2,3,…})

2026-12-22, thread "Check kernel derivations and research answers". Done by hand, against `specified-cones.md` §4.3 (R0, RW, RP, RC) and `kernel-duality.md` §1. Item 5 (decorations) was read by "Prove the whole kernel sound" and is not re-read here.

## Verdict: correct, with three wording fixes

D(Horn_n(Γ, γ; c)) ≅ Horn_n^{rev}(DΓ, Dγ; c) holds on generators, boundaries, marks and the images F(w)_g, for pasting Γ. None of the fixes changes a conclusion.

## Item 1, the sign

- **What D is.** On objects, D on 𝒦 is induced by the total dual (–)^∘ of the underlying ω-categories. That dual has ε = −1 in every positive degree of their Steiner complexes. It fixes maps, and it reverses transformations and everything above them.
- **Wording fix W1.** The note says "of the homs". It should say "of the objects (c, L and the shapes)", because Γ ⊗ Dⁿ is a tensor of objects.
- **The total-boundary computation is right.** The cases with k = 0 or dim e = 0 hold trivially, since the corresponding ∂ vanishes.
- **A Steiner complex needs ∂⁻ and ∂⁺ separately, not only ∂ = ∂⁺ − ∂⁻.** That version also holds. In the tensor, ∂^α(x ⊗ y) = ∂^α x ⊗ y + x ⊗ ∂^{(−1)^{|x|}α} y. In DΓ ⊗ D(Dⁿ), every ∂^α is ∂^{−α}, so the right side becomes ∂^{−α}x ⊗ y + x ⊗ ∂^{−(−1)^{|x|}α} y = ∂^{−α}(x ⊗ y). So g ⊗ e ↦ Dg ⊗ De is an isomorphism of augmented directed complexes, not only of chain complexes. It fixes positive cones and bases. This is the sense in which it is D1's id condition.
- **Scope.** This is literal for Γ with a loop-free unital basis, i.e. pasting Γ. For other Γ, Tr_n is defined by generators and the Leibniz boundary, and the same computation applies to that presentation. Item 5 then handles the decorations.

## Item 2, the globe

- **σ : D(Dⁿ) → Dⁿ.** It exchanges e_j^± for j < n and fixes e_n. I checked that it commutes with ∂^α:
  - σ(∂^α_D e_n) = σ(e_{n−1}^{−α}) = e_{n−1}^{α} = ∂^α e_n;
  - for j < n, σ(∂^α_D e_j^β) = e_{j−1}^{α} = ∂^α σ(e_j^β).

  So σ is a basis isomorphism with sign +1, as claimed.
- **The n-cell.** The source face of σ ∘ Dw is the restriction at e_{n−1}^+ of D(Dⁿ), which is Dv. So Dw : Dv ⇒ Du.
- **The sphere.** Faces are exchanged at every level j < n. That includes j = 0, the two maps c → L, which are exchanged as source and target, though D fixes each map. Making this explicit is **W2**. It is what "faces at each level exchanged" must mean for D to fix maps.

## Item 3, the marks

- The claims for `inv`, unmarked generators, (J2) and (UNI-inv) are right.
- **W3.** The item names only `inv`. A generator of Γ can also carry `ps` or a gap mark. Its component is then handled by a FULL step (`kernel-duality.md` §1.4's remark on marked generators), and both marks are invariant by §1: `ps` by D(y ⊗ t) = Dy ⊗ Dt with the factor order kept, and gap and mix marks by 1.2. One sentence saying so makes the item cover every mark.

## Item 4, the images F(w)_g

- **n = 0.** The cells are coherences, and they go to coherences of the reversed type. Correct.
- **n = 1.** By item 1, D(U ⊗ λ_f) = DU ⊗ Dλ_f as a basis element. So the image of the forward interchanger is the forward interchanger of the images, in the same factor order and with reversed boundary. Correct.
- **General n.** D exchanges the copies u⁻ and u⁺, since the cylinder runs the other way by item 2. It reverses ∗_j for j ≥ 1 and keeps ∗₀. I checked inductively that D L(u) has the lift type of Du:
  - D(a_u) = D(u⁻ ∗_{n−1} L(τu)) = D L(τu) ∗ (Du)⁺;
  - in the dual, this is b_{Du}, given D L(σu) = L(Dσu) and τ(Du) = D(σu).

  Under D, each rule goes to the rule in its stated form:
  - R0 and RW go to their stated mirrors ("and its mirror", "mirrored for w ∗_j u");
  - RP goes to RP with asL and asR exchanged, both of which the rule already uses;
  - RC goes to RC over DQ. The dual of a pasting context under D_{2,3,…} is a pasting context, by the same tree argument that `specified-cones.md` gives for O_odd: children reversed at the reversed depths.

  Factor by factor, each image is a coherence or a recursive lift of the matching type. Coherences over a pasting context are fixed by their type. So D(t↑) = (Dt)↑ up to that choice. This is "rules of the same name", made precise as mirrors.
- **Scope.** The rule set is known to suffice for dim Γ ≤ 2 (Theorem 4.4). Dimension ≥ 3 needs Conjecture N for nested whiskerings. Item 4 is relative to whatever rules exist. D sends nested whiskerings to nested whiskerings, so the open case is self-dual and D adds no new obligation.

## Consequence

§3's part (i) holds at sketch level, with items 1–4 read here and item 5 read elsewhere. Nothing in it blocks the adoption of DESC^∘. W1–W3 are wording, owned by "Extend classifiers and fibration colimits".
