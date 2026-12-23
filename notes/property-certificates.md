# Property certificates for user schemes

*2026-12-22, owner "Settle the kernel mark judgment" (marks lane, R6). Ledger S91. Checked (`reviews/property-certificates-check-2026-12-22.md`): idea and core step correct; fixes F1–F3 applied below.*

FULL takes only property schemes (spec §6.8), and (CYL-ind) treats property schemes and proof-relevant schemes differently (spec §3.9). The spec says when a scheme *is* a property only in the intended semantics: its towers are unique up to contractible choice. This note gives a certificate that the kernel can check, stated in the kernel's own terms.

## 1. The doubled context

Let P be a user scheme with subject t : A over parameters Π. Its ∃-clauses are c₁ : C₁, …, c_m : C_m, in order. Each C_i may mention t, Π and c_{<i}. Its clause marks are c_i Q_i, and its ∀-clauses are as in §3.9.

- **Δ_P(e)** is the context Π, t : A, followed by c₁ : C₁, …, c_m : C_m. Each c_i carries its mark Q_i, written as a context mark. This is the generic evidence e, which is the context of (S-proj).
- **The doubled context Δ_P²** is Π, t : A, then the c-block for e, then a second copy c′₁ : C₁[c′_{<i}], …, c′_m for e′. Both blocks carry their marks. Π and t are shared.

## 2. The certificate

A **property certificate** for P is an invertible 1-cylinder of substitutions over Δ_P², in the sense of (S-conj) and the parameter cylinders of (S-∀-nat) and (CYL-ind). It goes from the e-block to the e′-block and is the identity on Π and t. Concretely, it is a list of terms ζ₁, …, ζ_m over Δ_P². Each ζ_i is a cell from c_i to c′_i, conjugated along ζ_{<i}, that is, transported along the earlier cells as the cylinder's typing prescribes. It also carries:

- **(PC-inv)** evidence that every ζ_i is `inv`, as certificate rows, or `!`;
- **(PC-mark)** for each i, the clause mark Q_i must be a property: a base property mark (inv, ps, grpd_k) or a scheme with its own property certificate. A certified property needs **no comparison** of its evidence along ζ_i. Its evidence at c_i and at c′_i are independent in Δ_P², so no comparison term could exist, and none is needed. This needs a matching exemption in spec §3.9, which as written asks for a comparison at every user-scheme entry (fix F1; the exemption is sound whenever the certificate is). A scheme whose clause mark is proof-relevant and uncertified has no certificate;
- **(PC-∀)** for each ∀-clause "∀ δ : Π′, s carries R", R must likewise be a property (base or certified). No comparison is needed.

Every ζ_i, together with its evidence, is a term or a row of the kernel over the finite context Δ_P². So checking a certificate is type checking plus the mark judgment, and it is decidable. Mutually declared schemes, such as cocart and cart, are certified together, with each one's (PC-mark) allowed to cite the other's certificate. The certified set is the **greatest** fixed point over the finite graph of declarations, so a cycle counts as certified when every scheme on it has its uniform ζ (fix F2; a least fixed point would certify no cycle). It is computed by deleting schemes that lack a ζ or cite a deleted one, which terminates, so the check is still decidable. A cycle supplies evidence for marks only, never cells, so it cannot certify a non-property: LInv and LAdj, for example, fail already at the uniform cells. The certificate is part of the declaration of P, and checking it once suffices.

## 3. Why it gives a property

> **Superseded by `certificates-give-properties.md` (2026-12-23, S97 (c)).** That note gives the full argument for every mark on the fixed list, in C, D and Gl. It also lifts the restriction to C below: no evidence tower is read as an invertible cell. The sketch is kept for its explanation of uniformity.

This is a sketch. Fix a model and an object T, and write ℰ := Map(T, Ev_P(t)) for the evidence (∞,ω)-category at a point t. The certificate interprets as a cell ζ : pr₀ ⇒ pr₁ between the two projections ℰ ×_t ℰ → ℰ, and it is invertible.

- Suppose ℰ is non-empty, and fix e₀ in ℰ. Then ζ(e₀, −) : const_{e₀} ⇒ id_ℰ is an invertible cell. So id_ℰ factors through the point up to an invertible cell, and ℰ is equivalent to the point.
- If ℰ is empty, the claim is trivial.

This is for one scheme whose clause marks are already known to be properties. The general case is by induction on the declaration order: when P's clause marks are base properties or schemes certified earlier, their evidence objects are (−1)-truncated by induction, so Ev_P is the object of the ∃-data alone, cut out by subterminal conditions, and the argument above applies to it. For a cycle (F2), every scheme on it has a uniform ζ, so the stagewise homotopies on the finite stages ℰ_n of the towers pass to the limit (fix F3). The scope is the coinductively complete model D and the gluing, and the model C only for certificates without towers (`kernel-soundness.md` §46.1).

So Ev_P is (−1)-truncated, and P is a property in the intended semantics. This is the HoTT argument that isProp gives contractible path spaces, carried out in (∞,ω)-categories. It needs ζ to be *uniform*, a term over the generic pair, and not one cell for each pair of instances. Uniformity is what makes ζ(e₀, −) a natural transformation. Invertibility of ζ is what lets the argument conclude contractibility, not only connectedness.

The certificate does not need ζ to be coherent with itself, for example ζ(e, e) ≅ 1. Contractibility follows without it, just as isProp needs no coherence.

## 4. Examples and non-examples

- **inv**, as a scheme with clauses s, s′, l, r. The certificate compares the two inverse data (s, s′, l, r) and (s̃, s̃′, l̃, r̃): ζ_s : s ⇒ s̃ comes from l̃ and r, and the same holds for s′. ζ_l and ζ_r need the half-adjoint improvement of the data (as in the triangle cell of spec §9.2). inv is a base property already, but the certificate shows the format works on it.
- **Ps and Grpd_k**, in ∀-form, pass trivially. The cotensor datum of **Grpd_k**, the data of **linv_p** and **Trunc_n**, and **mix** have certificates in `object-mark-certificates.md` (unchecked). Trunc_n fails in ∀-form and passes as the finite datum of spec §9.1.
- **cocart and cart.** Two choices of ℓ^♮ are joined by the comparison of left adjoints, which is invertible because both units are invertible. Then η, ε^♮ and τ_ℓ are transported. The hom clauses cite the cart certificate, and the cart certificate cites cocart's, mutually. This is the finite form of "half-adjoint data are contractible" (spec §9.2).
- **A proof-relevant scheme**, such as "∃ Z : ⋆" (the (S-∀-nat) defect (A)), has no certificate. ζ would be a uniform Z ⇒ Z′ between two generic objects, and no such term exists. So FULL and the property branch of (CYL-ind) reject it.

### 4.1 The certificate for `cocart`, written out [2026-12-23, argument level; checked, `reviews/cocart-certificate-check-2026-12-23.md`, with P1–P3 applied]

*By "Verify the repaired inner interchange proof". It settles whether FULL accepts `cocart`: it does, by this certificate. The spec said both.*

Fix p, and put r := r^♮. Let (ℓ, η, ε, τ) and (ℓ′, η′, ε′, τ′) be the ∃-data of two pieces of evidence: η : 1 ⇒ rℓ `inv`, ε : ℓr ⇒ 1 with `inv` naturality cells, τ : εℓ ∘ ℓη ≅ 1 `inv`. The other triangle rε ∘ ηr ≅ 1 is derived from these (spec §9.2, (CF-1)). All interchange cells below are `inv`: they are naturality cells of ε or ε′, which are marked, or they have η or η′ as a factor of dimension ≥ 1, and then they are `inv` by (INV-fac). ζ_ε is built before ζ_η. The order of the ∃-clauses constrains only the types, and the type of ε mentions ℓ alone.
- **ζ_ℓ** := εℓ′ ∘ ℓη′ : ℓ ⇒ ℓ′. Its inverse is ε′ℓ ∘ ℓ′η. In the composite ℓ ⇒ ℓ′ ⇒ ℓ, move ε to the end by its naturality, and then η′ past η. This leaves εℓ ∘ ℓ(rε′ℓ ∘ η′rℓ ∘ η). The derived triangle of the second piece, whiskered with ℓ, reduces the bracket to η, and τ reduces the rest to 1. The other composite is the same with the pieces exchanged.
- **ζ_ε** : ε ≅ ε′ ∘ ζ_ℓ r. By naturality of ε at ε′, the right side is ε ∘ ℓ(rε′ ∘ η′r), which is ε by the derived triangle.
- **ζ_η, ζ_τ.** Let Φ send x : 1 ⇒ rℓ′ to ε′ℓ′ ∘ ℓ′x : ℓ′ ⇒ ℓ′. Its inverse sends y to ry ∘ η′, by the two triangles. So Φ is an `inv` map of hom objects. The transported pair (rζ_ℓ ∘ η, and τ conjugated by ζ_ℓ and ζ_ε) and the pair (η′, τ′) are both points of the fibre of Φ over the identity. The fibre is the pseudo pullback of Φ along the point 1_{ℓ′}. Its map to ⊤ is `inv`, as a pullback of an `inv` map, so any two of its points are joined by an `inv` cell. That gives ζ_η and ζ_τ together, `inv`. Taking the pair at once is what makes this work: τ alone is not determined by ζ_η.
- **(PC-mark).** The marks η `inv`, τ `inv` and the naturality cells of ε are `inv` marks. The hom clause has the mark `cart`, whose certificate is the dual, and cites this one.
- **(CF-wh).** dist-pres is a ∀-clause that concludes `dist`, and `dist` is a ∀-family of `inv` marks on comparisons with the lifts. Both are properties. `dist` read from the two pieces agrees, because ε ≅ ε′ ∘ ζ_ℓ r. So the clause compares as (PC-∀) asks. This follows the two-stage reading of `kernel-soundness.md` §45: first the towers without (CF-wh), then the condition.

So `cocart` and `cart` are certified together. Calling them "proof-relevant" was right before certificates existed. Their evidence has projections that are data, but it is unique up to contractible choice.

**What FULL at `cocart` means.** Full(L; x. c(x) cocart) is the part of L on the points at which the map c(x) is a cocartesian fibration. *Example:* for p : E → B × T and Full(T; t. p_t cocart), it is the part of T over which p_t : E_t → B is a fibration. Its cells are all cells of T. They need not preserve lifts, and nothing in FULL says that they do. In a diagram over J the test is `cocart` evidence over the whole of j/J, which includes preservation of lifts by the transitions (`theorem-r-proof.md` §4.8; `reviews/kernel-soundness-51-52-check-2026-12-22.md` R1). With the test taken at each vertex the rule would not be modelled.

### 4.2 The certificate for `cart` [2026-12-23, argument level; checked (`reviews/inner-gap-and-cart-check-2026-12-23.md`, with C1); the mirror of §4.1]

Fix p, and put r := r′ : [⟦D¹⟧, E]^♮ → (X ↓ p)^♮. A piece of evidence has the ∃-data (ρ, c, u, τ) of a right adjoint (spec §9.2, (CF-1)^−):
- c : rρ ⇒ 1 `inv`;
- u : 1 ⇒ ρr with `inv` naturality cells;
- τ : ρc ∘ uρ ≅ 1_ρ `inv`.

The other triangle cr ∘ ru ≅ 1_r is derived, as the dual of τ_r. Let (ρ′, c′, u′, τ′) be a second piece. Interchange cells are used only at u or u′, or with c or c′ as a factor, so they are `inv`.
- **ζ_ρ** := ρ′c ∘ u′ρ : ρ ⇒ ρ′, with inverse ρc′ ∘ uρ′. In the composite ρ ⇒ ρ′ ⇒ ρ, naturality of u at ρ′c ∘ u′ρ moves u to the front. This leaves ρ(c′ ∘ rρ′c ∘ ru′ρ) ∘ uρ. Naturality of c′ at c turns the bracket into c ∘ (c′r ∘ ru′)ρ, which is c by the derived triangle. Then τ gives 1. The other composite is the same with the pieces exchanged.
- **ζ_u** : u′ ≅ ζ_ρ r ∘ u. The right side is ρ′cr ∘ u′ρr ∘ u. Naturality of u′ at u turns it into ρ′(cr ∘ ru) ∘ u′, which is u′ by the derived triangle.
- **ζ_c, ζ_τ.** Let Φ send x : rρ′ ⇒ 1 to ρ′x ∘ u′ρ′ : ρ′ ⇒ ρ′. Its inverse sends y to c′ ∘ ry:
  - ΦΦ⁻¹y = ρ′c′ ∘ ρ′ry ∘ u′ρ′ ≅ ρ′c′ ∘ u′ρ′ ∘ y ≅ y, by naturality of u′ at y and τ′;
  - Φ⁻¹Φx = c′ ∘ rρ′x ∘ ru′ρ′ ≅ x ∘ c′rρ′ ∘ ru′ρ′ ≅ x, by naturality of c′ at x and the derived triangle.

  So Φ is `inv`. The pair (c ∘ rζ_ρ⁻¹, τ conjugated by ζ_ρ and ζ_u) and the pair (c′, τ′) are points of the fibre of Φ over 1_{ρ′}, so they are joined by an `inv` cell. That is ζ_c with ζ_τ.
- **(PC-mark) and (CF-wh)** are as in §4.1. The hom clause has the mark `cocart` and cites §4.1.

The two certificates cite each other only at the hom clauses, so they are one certificate with two templates, guarded as §2 asks.

## 5. Open

- The spec exemption of F1 in §3.9, for whoever owns §3.9. Trunc_n needs no clause-by-clause comparison (`object-mark-certificates.md` §4).
- Whether the conjugation in §2 gives exactly the typing of an (S-conj) cylinder, at clauses whose types mention earlier clauses through formers. This is (Core) of `reviews/cyl-ind-check-2026-12-22.md` §5.
- The Rocq encoding is owned by this thread. It comes after scheme marks (PR 2247) and former-declared scheme marks, with the Desc.v work.
