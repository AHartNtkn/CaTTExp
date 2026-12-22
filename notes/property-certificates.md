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

## 5. Open

- The spec exemption of F1 in §3.9, for whoever owns §3.9. Trunc_n needs no clause-by-clause comparison (`object-mark-certificates.md` §4).
- Whether the conjugation in §2 gives exactly the typing of an (S-conj) cylinder, at clauses whose types mention earlier clauses through formers. This is (Core) of `reviews/cyl-ind-check-2026-12-22.md` §5.
- The Rocq encoding is owned by this thread. It comes after scheme marks (PR 2247) and former-declared scheme marks, with the Desc.v work.
