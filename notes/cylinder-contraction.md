# Contracting a cylinder over an arbitrary finite index, in the kernel

*2026-12-22, thread "Find unbiased rules for the kernel", ledger S66. It carries out the plan of `reviews/hss-quotient-cylinders-2026-12-22.md` §5.2 for cylinders of cells. [argued, unchecked]*

## 0. Result

Let Γ be a finite pure context, loops and scalars allowed, and let S(Γ) be the cylinder on it, with transversals p_x at the objects and `inv` cells Φ_v at the cells v of dimension ≥ 1. Let γ : Γ → Δ, and let W be S(Γ) with its end 1 replaced by Δ along γ. Let r : W → Δ send E_v to γ(v), p_x to 1 and Φ_v to the unit coherence.

> **Theorem K [argued].** There is a lax cylinder h from the identity of W to r, given by terms of W. Its component at E_x is p_x, at E_v it is Φ_v, and at the variables of Δ it is the identity cylinder. All its components in dimension ≥ 1 are `inv`.

> **Corollary.** Let λ be an invertible loop at a cell P : (x, 0) → (y, 1) of W, pure, possibly with inverses of the Φ's. If r(λ) is null in Δ, then λ is null.

*Proof of the corollary.* N at h gives λ ∗ N_h(P) ≅ N_h(P) ∗ (p_x ◃ r(λ)), and N_h(P) is `inv`. ∎

So the direction of Theorem P that §4 there uses holds **with no input from the homotopy theory of enriched ∞-categories**: (E) is not needed for it. Lemma F then gives (G) for data in the cylinder form. (T), the passage to the pullback form, is a separate matter (§3).

## 1. Why there is something to do

h is built by induction on the variables of W. At E_v and p_x the components are given. At Φ_v : S_v ⇒ T_v a cell is needed

    h(Φ_v) : Φ_v ∗ N_h(T_v) ≅ N_h(S_v) ∗ (p_x ◃ r(Φ_v)).

S_v and T_v contain the values P(∂v), so the type contains N_h(P(∂v)). This is computed from the components already chosen, and is not a chosen cell. When ∂v is a compound word over a looped index, no scheme for the whole of ∂v is available, and one cannot fill by coherence. The remedy is to compare the computed value with a standard one, by recursion on the *term*, and to use coherence only over the disk or pasting context of one head at a time.

## 2. The construction

**(Pasting input).** For a pasting context R, two parallel invertible comparisons in the homs of S(R) from end 0 to end 1 are joined, in every dimension, also relative to a boundary. This is (HSS^μ), with its direct proof in `hss-quotient-cylinders` §3, which does not use (E).

**Step 1: standard components over disks.** Over S(Dᵈ) there are cells D_d of the type of h(Φ_d), where the lower components are the D's of the faces. They exist by induction on d: both sides of the type are invertible comparisons with the same ends, so they are joined, by the pasting input at R = Dᵈ. At the end 1, the identity cylinder is the standard component. D_d is a term with Φ_d and its faces as variables. Write D(X) for its value at a cell X of the same shape as Φ_d.

**Step 2: a comparison for every term.** For a pasting context R let R⁺ be S(R) extended, at each variable v of dimension ≥ 1, by

    a_v, a component at Φ_v,     c_v : a_v ≅ D(Φ_v) `inv`, over the c's of the faces,

and by the same kind of pair at the variables of end 1, with the identity cylinder in the place of D. The components a define a cylinder h_a. For each coherence head t = coh_{R,A} there is an `inv` cell over R⁺

    C_t : N_{h_a}(P(t)) ≅ D(P(t)),   with boundary C of the source and target of t.

- *Existence.* The pairs (a_v, c_v) form a telescope of based path spaces. By (CYL-ind), from the end c = 1, it is enough to give C_t at a_v = D(Φ_v) and c_v = 1. There all terms lie over S(R). The two sides, corrected by the boundary, are parallel invertible comparisons there, and the pasting input joins them.
- *For all pure terms.* Define C by structural recursion: C(v) := c_v at a variable, and C(coh_{R,A}[σ]) := C_t[C(σ)]. The boundary of C_t is C of the boundary terms of t, so C(A[σ]) = C(A)[C(σ)] literally, and the recursion is well typed. This is how N itself is defined.

No property of the context that receives σ is used. Two terms that agree after substitution cause no conflict, because C is a function of the term.

**Step 3: h.** Go through the variables v of Γ in order. Suppose h is defined, with comparisons c, for all earlier variables.
- By Step 2, C is defined on the terms P(∂v) and γ(v). For γ(v) it compares N at the identity cylinder with the identity.
- D(Φ_v) has the standard components at its faces. The computed components N_h(P(∂v)) are joined to these by C(∂v).
- Move D(Φ_v) back along the `inv` cylinder C(∂v). This is a lid with a filler (Lemma F of `mark-schemes.md` §9.6, or (CYL-ind)). The lid is h(Φ_v), of the required type, and the filler is c_v, over C(∂v). ∎

*Where a loop could have obstructed.* The plan expected that two candidates at a face differ by a loop at a smaller index, which r kills. In this order no two candidates are compared. The components of the variables are free to be chosen, and Step 3 chooses them with their comparison.

*Inverses.* λ may contain Φ_v⁻ and its cancellation cells. Their components come from h(Φ_v) by mates, and are `inv`.

## 3. What this leaves

- **(E):** not needed for §4 of `hss-quotient-cylinders`. It stays open as a statement about models, for the full equivalence of Theorem P. No step of the reduction uses the other direction.
- **(T), for the pullback form of the descent datum:** E_v is a map B_v ×_{γ(x)} E_x → E_y. Steps 2 and 3 do not depend on the form of the data. N is then taken with the functoriality of B_v ×_{γ(x)} – along p, and h at the pullback is its projection to B_v. What changes is the pasting input, which is a theorem about pure contexts, and the pullback is not a pure former.
  > **(T_R).** For a pasting index R, the pasting input holds for the shape of R in the pullback form, where E_x → γ(x) are variables.

  Only the contexts of single heads are needed, never an arbitrary index. (T_R) holds in the models, by Proposition T there. In the kernel it is open.
- **(H)**, the hom formula for the cartesian collage, is not used here either.

## 4. What a check should look at

1. The pasting input is used relative to a boundary, and only for cells from end 0 to end 1.
2. In Step 2, the claim that N, P and D commute with substitution literally, so that the boundary of C_t is C of the boundary. For P this needs the values P(w) to be defined by structural recursion. If the convention (C) of spec §9.2 allows another choice, compare the two choices first, over the scheme of each head.
3. N at a lax cylinder with these components: the mixed Gray cells it inverts have an `inv` factor (spec §5.0, (H3)).
4. In Step 3, that the boundary of h(Φ_v) contains nothing except components already covered by C.
