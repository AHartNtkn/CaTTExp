# Check of `cylinder-contraction.md` (Theorem K): contracting a cylinder in the kernel

*2026-12-22, thread "Build comparison cells for closed binders", independent reader. Ledger S66. Level: argument.*

## 0. Verdict

**Correct, with one gap to fill (K-2) and two precisions (K-1, K-3).**
- (CYL-ind) is used in a form the rule allows (§1).
- Steps 1 and 3 hold as written.
- Step 2 is right in design. Its existence step is not: at the base point, the boundary of C_t is not pure, so the pasting input does not apply as stated. The repair is a simultaneous induction that joins C at the base to pure terms (§2, K-2). With it, Theorem K and its corollary hold. So input (E) is not needed for §4 of `hss-quotient-cylinders`.

## 1. Is (CYL-ind) used as the rule allows? Yes, given K-1.

- **Telescope.** For a head t over R, the telescope is Π := (a_v)_v, the components at the Φ_v, each typed over the components at its faces. Its base point is δ := (D(Φ_v))_v. The pairs c_v are a cylinder of substitutions of Π between δ and δ′ := (a_v)_v, in the sense of spec §5.1, since each c_v lies over the c's of the faces.
  - The note writes c_v : a_v ≅ D(Φ_v). The rule wants the direction c : δ ⇝ δ′. Since c_v is `inv`, this is only a matter of how it is written. It should be written c_v : D(Φ_v) ⇝ a_v.
  - There is one application of the rule per head, over the whole telescope. That is the rule as stated (§5.2). Proposition 0 also reduces it to one entry at a time, so either reading is admitted.
- **Motive.** A_t is a cell type with the mark `inv`: C_t : N_{h_a}(P(t)) ≅ D(P(t)), with boundary C(∂t). It mentions ind at the telescope's variables, through C(∂t). Both are in the range of A.
- **Side condition.** Every entry of Π is a cell of dimension ≥ 2, so the bare object atom does not occur, and no gap mark occurs.
- **Comparisons q⃗.** The only mark on an entry is `inv`, which is built in, so q⃗ is empty.
- **K-1. The a_v must be declared `inv`.** In R⁺ as written they are bare components. N_{h_a} at a term inverts the mixed Gray cells of the term, and by spec §5.0 (H3) this needs an `inv` factor. That is item 3 of the note's §4. So the entry should read a_v : (type) `inv`. Nothing forces it otherwise: the kernel has no two-out-of-three rule that makes a_v `inv` from c_v and D(Φ_v). With the mark, item 3 holds: every mixed cell of N_{h_a} has a component as a factor, and every component in dimension ≥ 1 is `inv` (p_x at E_x is not needed in dimension 0).

## 2. Step 2, the base point: a gap (K-2) and its repair

**The gap.** At the base, a = D and c = 1, the motive A_t asks for a cell from N_{h_D}(P(t)) to D(P(t)) with boundary C(src t)|_base and C(tgt t)|_base. Write src t = coh_{R′,A′}[σ′]. Then

    C(src t)|_base = C_{t′}[S(σ′), a′ ↦ N_{h_D}(P σ′), c′ ↦ C(σ′)|_base].

- At a variable, C(σ′(v′))|_base is c_v = 1.
- At a compound term, C(σ′(v′))|_base is a real comparison N_{h_D}(P u) ≅ D(P u), because these two terms differ for compound u.
- So C(src t)|_base is C_{t′} at a point of its telescope that is **not** the base, and comp does not apply to it. It is an ind term, not a value of the shape.

The pasting input is HSS^μ, which joins comparisons *between values of Shape(R)*. So it gives no filler with this boundary. It cannot be replaced by the pasting input with a *variable* boundary either: adjoining a free `inv` cell between two cells that are already joined adds a free loop, and the square would then have no filler in the models.

**The repair: a simultaneous induction on dimension.** Along with C_t, prove the following.

> (J) For every pure term u over a pasting context R, there is a pure comparison J(u) : N_{h_D}(P u) ≅ D(P u) over S(R), and an `inv` cell C(u)|_base ≅ J(u).

- At a variable, J(v) := 1, and the cell is the identity.
- At u = coh_{R′,A′}[σ′], J(u) exists by the pasting input. Then:
  1. By (J) for the arguments, there is an `inv` cylinder of Π′-substitutions from (N_{h_D}(Pσ′), J(σ′)) to (N_{h_D}(Pσ′), C(σ′)|_base). Its a-part is the identity, and its c-part is the cells of (J).
  2. The point (N_{h_D}(Pσ′), J(σ′)) is joined to the base (D(Pσ′), 1) by the contraction of the based path space. This contraction is pure in J: its a-part is J and its c-part is a unit filler.
  3. ind along these two cylinders (the action t(c) of spec §5.6), followed by comp at the base, joins C(u)|_base to d_{t′}[S σ′]. That is a value of the shape. The pasting input then joins it to J(u).
- With (J) in lower dimensions, the boundary of A_t at the base is joined to pure terms. Fill there by the pasting input, which holds relative to a pure boundary, and move the filler back along those joins. This uses a lid with a filler, as in Step 3. That gives d_t.

This needs nothing beyond the rule and the pasting input, and the order is well founded: (J) at u uses C_{t′} for heads of lower dimension than t. So the gap is one of exposition, not an obstruction. It should be written into Step 2, since that step is exactly where loops would enter.

## 3. The other points of §4 of the note

- **Item 1.** The pasting input is used only from end 0 to end 1: by Step 1 at the disks, by K-2 at the heads, and nowhere else. Relative to a boundary, it is used only with a **pure** boundary, once K-2 is in place.
- **Item 2, literal commutation with substitution.**
  - D(X) is D_d instanced at X and its faces, so D(P(t)[Sσ]) = D(P(t))[Sσ] holds literally.
  - N is defined by structural recursion, so N_h(X[τ]) is N at X with components h∘τ.
  - For P, structural recursion is what `desc-cocone-route-check` §4.5 states: P(h[args]) = Π(h)[P(args)] for word heads, on (NF) words.
  - **K-3.** If P reads the (NF) form of a word, Step 2 must run over the heads that P recurses on, the word heads h with their Π(h), and C must be applied to the (NF) term itself. Applying C to an arbitrary coh-head term does not work, because NF(t[σ]) ≠ NF(t)[σ] after collapses. C is a function of the term it is given, so this is a choice of input, not a new argument. Subterms of (NF) words are (NF) words, so the recursion closes.
- **Item 3.** Holds, given K-1.
- **Item 4.** Holds. Since N is structural, N_h(S_v) and N_h(T_v) are N at the disk's faces, with components N_h(P(∂v)). So the boundary of h(Φ_v) contains only components at earlier variables, which C(∂v) covers, together with Φ_v itself, which is the given component at E_v.
  - The lid is ind with base D(Φ_v) and telescope the components at the faces of the disk, along C(∂v)⁻¹. It has the required type literally.
- **Corollary.** N_h(λ) : λ ∗ N_h(P) ≅ N_h(P) ∗ (p_x ◃ r(λ)) holds, with N_h(P) `inv`. If r(λ) is null, cancelling N_h(P) makes λ null. Inverses of Φ's have components by mates of the `inv` h(Φ_v). This is right.

## 4. Consequences

- (E) is not used for the direction of Theorem P that `hss-quotient-cylinders` §4 needs. Once K-2 is written in, Lemma F gives (G) for data in the cylinder form, over every finite index, loops and scalars included.
- The note's §3 is right that (T_R), the pasting input in the pullback form, is the remaining kernel input for the pullback form. Only single-head contexts are needed. Nothing here bears on it.
- K-1 and K-3 are wording. K-2 is an addition to Step 2. Owner: "Find unbiased rules for the kernel".
