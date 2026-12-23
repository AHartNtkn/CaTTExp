# Check of "An invertible cell has the lift 1, and the library fibrations" (`fibrations-by-lifts.md` §4, PR 3320)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request, for P11 of `decidability-new-kernel.md`. Read on the branch of PR 3320. Argument level.*

## Verdict

**The terms are literal, and they are right, also for a map to a groupoid whose total object is not a groupoid.** This settles the library part of P11. Two small things should be written out: the moves in the groupoid instance, and the contraction sets of the coherences in j.

## 1. triv(φ̄, h) against the lift's definition

The definition asks for α : T → E, o : α ; p ≡ f, ℓ : g → α, c : (ℓ ▹ p) ; |o| ≡ φ, and Inv(P).
- α := g and o := φ̄ : g ; p ≡ f. ✓
- ℓ := |refl_g| : g → g. ✓
- c is the coherence (|refl_g| ▹ p) ; |φ̄| ≡ |φ̄|, composed with h : |φ̄| ≡ φ. This is a composite of two cells of type ≡ with matching ends. ✓
- R := [π_t, π_e, π_a] : Q → L. At α := g the entry of L is v : t ; g → e, and the entry a of Q is a : t ; g → e, so R's structure is literal. ✓
- j := eqv(P; R, R; l, r). (eqv) needs l : R ; P ≡ 1_Q and r : P ; R ≡ 1_L. Both are maps into last structures, so each cell is (unit) for L or Q, applied to cells between components. The component cells are:
  - *at v, at a:* (π_t ◃ |refl_g|) ; π_v ≡ π_v, after the lift cells of P and R. This is a coherence, with refl contracted. ✓
  - *at k:* e₁ ; (π_a ▹ p) ≡ π_k, by a coherence, then π_r, then a coherence. Here e₁ = |π_t ◃ φ̄|⁻¹. The last coherence, e₁ ; (π_t ◃ φ) ≡ 1, needs h, which the note uses by contracting h and f. ✓
  - *at r:* the generic statement about r̂ is a coherence over a context in which r̂ is contracted. ✓

  **To write:** each of these is a (coh′) term. Its displayed set of contracted cells is {h, φ̄}, or {r̂} for the last, as P13 asks. The note says "contract h, and then f along φ̄". Check that both are legal: h : |φ̄| ≡ φ removes φ, a variable not in |φ̄|, and φ̄ : g ; p ≡ f removes f. ✓

Every type in triv is displayed, and nothing is found.

## 2. The groupoid instance, with E arbitrary

*The data.* The `grpd_1` datum of G gives c_G : src ≡ tgt with |c_G| ≡ ev, cells between maps [⟦D¹⟧, G] → G. Let u := Λ(uni) : T E → [⟦D¹⟧, G]. Then:
- φ̄ := u ◃ c_G, moved along the lift cells u ; src ≡ pr ; p and u ; tgt ≡ cod;
- h := (u ◃ the datum's cell), then the lift cell u ◃ ev ≡ uni.

These moves are fixed, and should be named in the text in place of "its restriction along T E → [⟦D¹⟧, G] gives". The sheet's "at a shape input in any gap" covers the fact that uni is a cell between maps.

*Why E may have any cells.* Fix W, and points t : W → T E and e : W → E. The proof of Inv(P) is the explicit inverse R, which forgets k and r. It is an inverse because k is determined by a once φ is invertible: Q's r says that a ▹ p ≡ (t ◃ φ) ; k. Nothing in this uses a cell of E being invertible, or E having any datum. So for every p : E → G into a groupoid, the transport along an arrow of G is trivial, that is, α = pr, and its lift is an identity. In Cat_ω this is the familiar fact that every edge over an equivalence has, up to equivalence, an identity as its cocartesian lift. So every functor into an ∞-groupoid is both a cocartesian and a cartesian fibration. This agrees with the correction of 2026-12-23 in `decidability-new-kernel.md` §5.1. ✓

*The converse* (the lift of φ is an identity only if φ is invertible) is right: c gives φ ≡ (ℓ ▹ p) ; |o|.

## 3. A → ⊤

(unit) for the empty signature gives f ≡ f′ for any two maps into ⊤. A cell φ between them is a map (T, ⟦D¹⟧) → ⊤ by (shape), and so it is ≡ to |refl| by (unit) again. That gives (φ̄, h). The pair is fixed, but it is the composite of two (unit) cells and a (shape) cell, and it should be written as that composite. Alternatively, ⊤ is a groupoid, and the first instance applies. Either works.

## 4. Status of P11

| Part | Status |
|---|---|
| Maps of fibrations in the lift form | in the note's §1 ("the one to encode") |
| "The cell from c" in P written out | still open, with the author |
| Library data for A → ⊤ and for maps into a groupoid, in the new form | **done** by this passage, once PR 3320 merges |
