# Property certificates for user schemes

*2026-12-22, owner "Settle the kernel mark judgment" (marks lane, R6). Ledger S91. Argued; an independent check is wanted.*

FULL takes only property schemes (spec §6.8), and (CYL-ind) treats property schemes and proof-relevant schemes differently (spec §3.9). The spec says when a scheme *is* a property only in the intended semantics: its towers are unique up to contractible choice. This note gives a certificate that the kernel can check, stated in the kernel's own terms.

## 1. The doubled context

Let P be a user scheme with subject t : A over parameters Π. Its ∃-clauses are c₁ : C₁, …, c_m : C_m, in order. Each C_i may mention t, Π and c_{<i}. Its clause marks are c_i Q_i, and its ∀-clauses are as in §3.9.

- **Δ_P(e)** is the context Π, t : A, followed by c₁ : C₁, …, c_m : C_m. Each c_i carries its mark Q_i, written as a context mark. This is the generic evidence e, which is the context of (S-proj).
- **The doubled context Δ_P²** is Π, t : A, then the c-block for e, then a second copy c′₁ : C₁[c′_{<i}], …, c′_m for e′. Both blocks carry their marks. Π and t are shared.

## 2. The certificate

A **property certificate** for P is an invertible 1-cylinder of substitutions over Δ_P², in the sense of (S-conj) and the parameter cylinders of (S-∀-nat) and (CYL-ind). It goes from the e-block to the e′-block and is the identity on Π and t. Concretely, it is a list of terms ζ₁, …, ζ_m over Δ_P². Each ζ_i is a cell from c_i to c′_i, conjugated along ζ_{<i}, that is, transported along the earlier cells as the cylinder's typing prescribes. It also carries:

- **(PC-inv)** evidence that every ζ_i is `inv`, as certificate rows, or `!`;
- **(PC-mark)** for each i whose clause mark Q_i is not itself certified as a property, a property certificate for Q_i, or the comparison of Q_i-evidence along ζ_i that a parameter cylinder needs. The base cases are the property marks inv, ps and grpd_k, and scheme marks that already carry a property certificate;
- **(PC-∀)** for each ∀-clause "∀ δ : Π′, s carries R", the same comparison for R along ζ. If R is a property, by a certificate or as a base mark, nothing is needed.

Every ζ_i, together with its evidence, is a term or a row of the kernel over the finite context Δ_P². So checking a certificate is type checking plus the mark judgment, and it is decidable. Mutually declared schemes, such as cocart and cart, are certified together, with each one's (PC-mark) allowed to cite the other's certificate. The check is then a least fixed point over a finite graph of declarations, so it is still decidable. The certificate is part of the declaration of P, and checking it once suffices.

## 3. Why it gives a property

This is a sketch. Fix a model and an object T, and write ℰ := Map(T, Ev_P(t)) for the evidence (∞,ω)-category at a point t. The certificate interprets as a cell ζ : pr₀ ⇒ pr₁ between the two projections ℰ ×_t ℰ → ℰ, and it is invertible.

- Suppose ℰ is non-empty, and fix e₀ in ℰ. Then ζ(e₀, −) : const_{e₀} ⇒ id_ℰ is an invertible cell. So id_ℰ factors through the point up to an invertible cell, and ℰ is equivalent to the point.
- If ℰ is empty, the claim is trivial.

So Ev_P is (−1)-truncated, and P is a property in the intended semantics. This is the HoTT argument that isProp gives contractible path spaces, carried out in (∞,ω)-categories. It needs ζ to be *uniform*, a term over the generic pair, and not one cell for each pair of instances. Uniformity is what makes ζ(e₀, −) a natural transformation. Invertibility of ζ is what lets the argument conclude contractibility, not only connectedness.

The certificate does not need ζ to be coherent with itself, for example ζ(e, e) ≅ 1. Contractibility follows without it, just as isProp needs no coherence.

## 4. Examples and non-examples

- **inv**, as a scheme with clauses s, s′, l, r. The certificate is the usual comparison of two inverse data: s ⇒ s′ by l and r, and so on. It is the (DES) uniqueness cells, all `inv`. inv is already a base property, but the certificate shows the format works on it.
- **cocart and cart.** Two choices of ℓ^♮ are joined by the comparison of left adjoints, which is invertible because both units are invertible. Then η, ε^♮ and τ_ℓ are transported. The hom clauses cite the cart certificate, and the cart certificate cites cocart's, mutually. This is the finite form of "half-adjoint data are contractible" (spec §9.2).
- **A proof-relevant scheme**, such as "∃ Z : ⋆" (the (S-∀-nat) defect (A)), has no certificate. ζ would be a uniform Z ⇒ Z′ between two generic objects, and no such term exists. So FULL and the property branch of (CYL-ind) reject it.

## 5. Open

- An independent check of §3. In particular: does the conjugation in §2 give exactly the typing of an (S-conj) cylinder, at clauses whose types mention earlier clauses through formers? This is (Core) of `reviews/cyl-ind-check-2026-12-22.md` §5.
- The Rocq encoding is owned by this thread. It comes after scheme marks (PR 2247) and former-declared scheme marks, with the Desc.v work.
