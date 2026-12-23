# Contracting a cylinder over an arbitrary finite index, in the kernel

*2026-12-22, thread "Find unbiased rules for the kernel", ledger S66. It carries out the plan of `reviews/hss-quotient-cylinders-2026-12-22.md` §5.2 for cylinders of cells. [argued; checked in `reviews/cylinder-contraction-check-2026-12-22.md`, correct with one gap in Step 2 and two precisions, all applied here. The gap is closed in a different way from the review (Lemma R⁺). That part was read in §5 of the same check and holds; its precisions R-1 to R-3 are in the text. §3.1 is not covered by the check]*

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

**(Pasting input).** For a pasting context R, two parallel invertible comparisons in the homs of S(R) from end 0 to end 1 are joined, in every dimension, also relative to a boundary. This is (HSS^μ), with its direct proof in `hss-quotient-cylinders` §3, which does not use (E). "Comparison" means a term over S(R) that is pure, with inverses of `inv` cells: coherences, the Φ's, lids along the standard components, and inverses of these. Theorem P's direct proof covers these terms, because the invertible cells of the free category are identities once the Φ's are inverted (R-1).

**Step 1: standard components over disks.** Over S(Dᵈ) there are cells D_d of the type of h(Φ_d), where the lower components are the D's of the faces. They exist by induction on d: both sides of the type are invertible comparisons with the same ends, so they are joined, by the pasting input at R = Dᵈ. At the end 1, the identity cylinder is the standard component. D_d is a term with Φ_d and its faces as variables. Write D(X) for its value at a cell X of the same shape as Φ_d.

**Lemma R⁺ (the pasting input with components adjoined) [argued].** Let R⁺ be the context of Step 2 below: S(R) with a pair (a_v, c_v) at each variable v of dimension ≥ 1, where a_v is an `inv` cell and c_v : D(Φ_v) ⇝ a_v is `inv`, over the c's of the faces. Then any pure sphere over R⁺ of invertible comparisons from end 0 to end 1 has a pure `inv` filler. Inverses of the a's and c's may occur in it.

*Proof.* The faces of a variable of a pasting context are variables. So the pairs can be removed one at a time, a v of highest dimension first, since no other declaration mentions a_v or c_v.
- a_v lies over the a's of the faces, and D(Φ_v) over the D's. Let L_v be the lid of D(Φ_v) along the c's of the faces, and l_v : D(Φ_v) ⇝ L_v its filler. Both are pure, and they mention only lower pairs. Let ρ be the substitution a_v ↦ L_v, c_v ↦ l_v, the identity elsewhere.
- There is an `inv` cylinder κ from ρ to the identity. Its component at a_v is l_v⁻ ; c_v, with the cancellation cells c_f⁻ ; c_f ≅ 1 of the faces f of v as pads (Lemma F), so that it lies over the identity at the faces (R-3). At c_v it is the cancellation cell for l_v, and elsewhere it is an identity.
- Given a sphere (s, t), the sphere (ρs, ρt) does not contain the pair v. It has a filler F by induction. Then N_κ(s)⁻ ; F ; N_κ(t), with the pads of the lid, is a filler of (s, t) itself. All of this is pure. At a head coh_{R″,A}[σ] the cell N_κ, like N_{h_a} below, is the standard naturality cell over the cylinder on R″, at κσ. The pasting input at S(R″) fills it. So the input is used at every head context R″ of s and t, not only at R (R-2).
- When no pair is left, the sphere is pure over S(R), and the pasting input fills it. ∎

**Step 2: a comparison for every term.** For a pasting context R let R⁺ be S(R) extended, at each variable v of dimension ≥ 1, by

    a_v, an `inv` component at Φ_v,     c_v : D(Φ_v) ⇝ a_v `inv`, over the c's of the faces,

and by the same kind of pair at the variables of end 1, with the identity cylinder in the place of D. The components a define a cylinder h_a. For each coherence head t = coh_{R,A} there is an `inv` cell over R⁺

    C_t : N_{h_a}(P(t)) ≅ D(P(t)),   with boundary C of the source and target of t.

  (The mark on a_v is needed for N_{h_a}, by (H3) of spec §5.0. Nothing would derive it from c_v.)

- *Existence.* By induction on dimension, the boundary C(∂t) is a pure term over R⁺, since C is defined on ∂t by the recursion below. So C_t exists by Lemma R⁺, and it is pure again.
- *For all pure terms.* Define C by structural recursion: C(v) := c_v at a variable, and C(coh_{R,A}[σ]) := C_t[C(σ)]. The boundary of C_t is C of the boundary terms of t, so C(A[σ]) = C(A)[C(σ)] literally, and the recursion is well typed. This is how N itself is defined.

*Why not contract to the base point first.* An earlier version applied (CYL-ind) from c = 1 and then the pasting input. The check found the gap (K-2): at the base point, C(∂t) is C_{t′} at arguments C(σ′), which are not 1 at compound terms. So it was an ind term, and the pasting input did not apply. The review repairs this by a simultaneous induction that joins C(u) at the base to a pure J(u). When I went through that repair I found one more condition: the joining cell for u must lie over the ones already chosen for ∂u, and the two ways to build it, from ∂u as a term over R or from ∂t′ substituted, are different ind terms. With C_t pure from the start, neither question arises, and Steps 1 to 3 use no (CYL-ind), only the inverses of `inv` cells.

*Which heads (K-3).* If P reads the (NF) form of a word, the recursion runs over the word heads h with their terms Π(h), and C is applied to the (NF) term. Subterms of (NF) words are (NF) words, so it closes.

No property of the context that receives σ is used. Two terms that agree after substitution cause no conflict, because C is a function of the term.

**Step 3: h.** Go through the variables v of Γ in order. Suppose h is defined, with comparisons c, for all earlier variables.
- By Step 2, C is defined on the terms P(∂v) and γ(v). For γ(v) it compares N at the identity cylinder with the identity.
- D(Φ_v) has the standard components at its faces. The computed components N_h(P(∂v)) are joined to these by C(∂v).
- Move D(Φ_v) back along the `inv` cylinder C(∂v). This is a lid with a filler (Lemma F of `mark-schemes.md` §9.6). The lid is h(Φ_v), of the required type, and the filler is c_v, over C(∂v). ∎

*Where a loop could have obstructed.* The plan expected that two candidates at a face differ by a loop at a smaller index, which r kills. In this order no two candidates are compared. The components of the variables are free to be chosen, and Step 3 chooses them with their comparison.

*Inverses.* λ may contain Φ_v⁻ and its cancellation cells. Their components come from h(Φ_v) by mates, and are `inv`.

## 3. What this leaves

> **2026-12-23: nothing that we use waits on this section.** (G) at Desc^μ for every γ now follows by the other route: descent data are read through the cocone, by (tr-lift), and Theorem G (`reviews/desc-cocone-route-check-2026-12-22.md` §§1–4.6) covers the cocone at every diagram γ. That route keeps the pullback form throughout, so it needs neither (T) nor (T_R). The case of several blocks in §3.1 (c) is left open as a question about this route only. Theorem K remains as an independent proof of (G) for data in cylinder form, and as the pattern for the recursion on terms that Theorem G uses.

- **(E):** not needed for §4 of `hss-quotient-cylinders`. It stays open as a statement about models, for the full equivalence of Theorem P. No step of the reduction uses the other direction.
- **(T), for the pullback form of the descent datum:** E_v is a map B_v ×_{γ(x)} E_x → E_y. Steps 2 and 3 do not depend on the form of the data. N is then taken with the functoriality of B_v ×_{γ(x)} – along p, and h at the pullback is its projection to B_v. What changes is the pasting input, which is a theorem about pure contexts, and the pullback is not a pure former.
  > **(T_R).** For a pasting index R, the pasting input holds for the shape of R in the pullback form, where E_x → γ(x) are variables.

  Only the contexts of single heads are needed, never an arbitrary index. (T_R) holds in the models, by Proposition T there. In the kernel it is open; §3.1 gives a route around it.
- **(H)**, the hom formula for the cartesian collage, is not used here either.

### 3.1 A route to the pullback form that does not use (T_R) (2026-12-22)

Steps 1 and 2 do not need two *arbitrary* comparisons to be joined. They need D_d, and the cells C_t between two given terms. That is less than (T_R), and (CYL-ind) reaches part of it directly.

**Observation.** In the pullback form write Q_v := B_v ×_{γ(x)} E_x, with projection π_v : Q_v → B_v. The cell Φ_v : p_y ∘ E_v ≅ γ(v) ∘ π_v lives in 𝒦(Q_v, γ(y)). Its source is not a variable, so (CYL-ind) does not apply to it as it stands. But wherever E_v occurs only through p_y ∘ E_v, one may replace p_y ∘ E_v by a variable a_v. The telescope (a_v, φ_v : a_v ≅ γ(v) ∘ π_v), with the boundary identifications, is then a telescope of based path spaces, for the faces of v as well. (CYL-ind) reduces it to a_v = γ(v) ∘ π_v and φ_v = 1. What remains is a cell of the index, precomposed with π_v. The pullback enters only as the source of a map, and no property of it is used.

**(a) D_d exists in the pullback form, without the pasting input [argued].** The type of D_d contains E_v and its faces only through p_y ∘ E_v, Φ_v and N_h of these, which is Φ_v with units. By the observation it is enough to fill it at φ = 1. There it is the image under – ∘ π_v of a type of unit comparisons over the disk Dᵈ of the index, which is filled by a coherence. So Step 1 holds in the pullback form. In the cylinder form this also replaces the use of (HSS^μ) in Step 1.

**(b) C_t over a one-block scheme R = ΣΘ [sketch].**
- All cells of R of dimension ≥ 1 run from x to y, so every E_v is followed by p_y only. Postcomposition with p_y does not meet the pullback, which acts on the source. So after moving p_y inside by associativity coherences, every E_v occurs through p_y ∘ E_v, and the observation applies to all v ∈ Θ together.
- The boundary C(∂t) is built from the a_v and φ_v by composites, coherences and inverses. As in Lemma R⁺, the pairs (a_v, φ_v) can be removed by conjugation, and the sphere that is left consists of coherences of the index, precomposed with π. A coherence over R fills it.
- What makes this a sketch is the first point: the cylinder that moves p_y inside has to be written, by recursion on terms.

**(c) Several blocks [open].** For R = ΣΘ₁ ∨ … ∨ ΣΘ_m, a cell E_f of an inner block is followed by E_g and not by p.
- One can contract from the outside in: first the last block, with the inner E's as parameters. Its base value γ(g) ∘ π contains p_y ∘ E_f, and then the next block can be contracted. So for a single head, with a boundary already of the form K ∘ π, the argument of (b) goes through block by block.
- What is missing is the step between two contractions. The sphere has to be rewritten so that p_y ∘ E_f appears, and this is a comparison of bracketings in the pullback form, for every head and relative to a boundary.
- *Candidate statement, by cuts [plan].* For a cut k of R let s^{(k)} be the value of s at the mixed diagram whose blocks below k are the E's, whose block k is a family of maps a from E to γ, and whose blocks above k are the γ's. The passage from end 0 to end 1 is then a chain of two kinds of step:
  - φ_k: replace a by a′ along an `inv` cylinder a ≅ a′ in block k alone. Its end a is a free variable, so (CYL-ind) applies, and at the identity cylinder the target is a unit.
  - β_k: move p across the cut, from (p ∘ E_k | γ_{k+1}) to (E_k | γ_{k+1} ∘ p).

  This form is stable under substitution. If a block of R_s goes to several blocks of R, the block that contains the cut is again a family of maps from E to γ, and the others lie on one side.
- *What it would still need.* The β_k are associativity comparisons for composites in the pullback form, with the functoriality of B_v ×_{γ(x)} – inside, and no variable can be contracted in them. They must be shown coherent relative to a boundary. So the remaining content of (T) would be the associativity of pullback-form composition, without transversals.

So **(T_R) can be replaced by the statement in (c)**, about given terms and not about all comparisons. If (c) holds, the pullback form needs neither (T) nor (T_R). The case m = 1 covers indices whose cells are never composed along objects.

## 4. What a check should look at

1. *(The check settled items 1 to 4 and Lemma R⁺. Item 5 is open.)* The pasting input is used relative to a boundary, and only for cells from end 0 to end 1.
2. In Step 2, the claim that N, P and D commute with substitution literally, so that the boundary of C_t is C of the boundary. For P this needs the values P(w) to be defined by structural recursion. If the convention (C) of spec §9.2 allows another choice, compare the two choices first, over the scheme of each head.
3. N at a lax cylinder with these components: the mixed Gray cells it inverts have an `inv` factor (spec §5.0, (H3)).
4. In Step 3, that the boundary of h(Φ_v) contains nothing except components already covered by C.
5. In §3.1, that the type of D_d contains E_v only through p_y ∘ E_v, and in (b) that p_y can be moved inside for every head over ΣΘ.
