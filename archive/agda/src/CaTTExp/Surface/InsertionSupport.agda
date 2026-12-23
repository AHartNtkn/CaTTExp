------------------------------------------------------------------------
-- The support generator gen_Var of Proposition 5.2
-- (notes/surface-conservativity.md §5.5, S19), plain CaTT over ∅.
--
-- For a gap u ⇝ u′ at type C over Γ, gen_Var proposes one candidate:
-- the coherence over the support Δ = Var(u : C), i.e. the variables of
-- u and C in Γ's order, with u, u′, C renumbered over Δ (the renaming
-- ρ sends Γ-level p to its index in the support list; a level outside
-- the support goes to an out-of-range variable, which the checker
-- refuses), and the
-- inclusion ι = (var p₀, …, var p_{k−1}) back to Γ:
--
--   genVar Γ C u u′ = cand (supCtx Γ qs) (C[ρ]) (u[ρ]) (u′[ρ]) ι
--
-- `insert` (CaTTExp.Surface.Insertion) then checks the candidate with
-- the certified checker, so every term it returns is a well-typed
-- kernel term of exactly the requested type (insert-sound), whatever
-- gen_Var proposes. Soundness needs nothing about gen_Var.
--
-- Checked here by evaluation (refl), in the 3-chain Comp₃
-- (context order x y f z g w h): gaps whose support is a proper sub-context, where
-- the self-candidate over all of Comp₃ is refused but gen_Var's
-- candidate is accepted and passes the coherence-case filter:
--   * the unit gap 1_x ; f ⇝ f   (support x, y, f);
--   * the gap (1_y ; g) ; h ⇝ g ; h on the last two arrows
--     (support y, z, g, w, h).
--
-- NOT proved here:
--  * Completeness of gen_Var (Prop. 5.2): that its candidate is
--    accepted for every pair of well-typed parallel u, u′ : C with
--    Γ ∣ u ≈g u′ whose support is a pasting context. This needs:
--    step 1 (equal top chains give Varₙ(u) = Varₙ(u′), via sound-top,
--    and Lemma L, Lemma 5.3); step 2 (downward closure of Var(u : C),
--    the strengthening/renaming lemma Δ ⊢ u[ρ] : C[ρ], and the
--    round-trip t[ρ][ι] ≡ t on terms supported in Δ); step 3 in
--    general (coherence case via coh-not-op; acceptance via checker
--    completeness, as in InsertionComplete.full-gap); step 4 (the
--    support is a sub-pasting diagram, and its restricted order).
--  * genVar is not plugged into InsertionUnit.FromGenerator: no
--    Complete instance, no use of kc-from-gen.
--  * The examples check acceptance only; with a one-element list the
--    emitted term is genVar's head (insert-one-head).
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionSupport where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open import CaTTExp.Surface.Insertion ∅ cattSide
  using (Candidate; cand; selfCand; closes)
open import CaTTExp.Surface.InsertionUnit using (filterCoh)

------------------------------------------------------------------------
-- The support list, renaming, sub-context and inclusion.

-- the variables of u : C, ascending, as Γ-levels
support : Ctx → Ty → Tm → List Nat
support Γ C u = filter (λ i → elem i (fvTmTy u C)) (D.upTo (len Γ))

-- index of p in a list (its Δ-level)
pos : List Nat → Nat → Nat
pos []       p = zero
pos (q ∷ qs) p = if p ==ℕ q then zero else suc (pos qs p)

-- the renaming Γ → Δ as a substitution of length len Γ
ren : Ctx → List Nat → Sub
ren Γ qs = D.renS (len Γ) (pos qs)

-- the sub-context: each support variable's type, renamed
supCtx′ : Ctx → Sub → List Nat → Ctx → Ctx
supCtx′ Γ ρ []       Δ = Δ
supCtx′ Γ ρ (p ∷ qs) Δ with lookup Γ p
... | just B  = supCtx′ Γ ρ qs (Δ ▸ (B [ ρ ]ty))
... | nothing = supCtx′ Γ ρ qs Δ

supCtx : Ctx → List Nat → Ctx
supCtx Γ qs = supCtx′ Γ (ren Γ qs) qs ε

-- the inclusion Γ → Δ: var p for each support level p, in order
incl′ : List Nat → Sub → Sub
incl′ []       ι = ι
incl′ (p ∷ qs) ι = incl′ qs (ι ,ₛ var p)

incl : List Nat → Sub
incl qs = incl′ qs ⟨⟩

genVar : Ctx → Ty → Tm → Tm → Candidate
genVar Γ C u u′ =
  let qs = support Γ C u ; ρ = ren Γ qs in
  cand (supCtx Γ qs) (C [ ρ ]ty) (u [ ρ ]tm) (u′ [ ρ ]tm) (incl qs)

------------------------------------------------------------------------
-- Examples in the 3-chain.

module Examples where
  open import CaTTExp.Examples using (Comp₃; comp; id)

  v : Nat → Tm
  v = var

  -- Comp₃ levels: x=0 y=1 f=2 z=3 g=4 w=5 h=6.

  -- unit gap 1_x ; f ⇝ f, support {x, y, f}
  C₁ : Ty
  C₁ = arr ⋆ (v 0) (v 1)
  1f : Tm
  1f = comp (v 0) (v 0) (id (v 0)) (v 1) (v 2)

  unit-self-refused : closes Comp₃ C₁ 1f (v 2) (selfCand Comp₃ C₁ 1f (v 2) ∷ []) ≡ false
  unit-self-refused = refl

  unit-genVar : closes Comp₃ C₁ 1f (v 2) (filterCoh (genVar Comp₃ C₁ 1f (v 2) ∷ [])) ≡ true
  unit-genVar = refl

  -- unit-and-composite gap on the last two arrows: (1_y ; g) ; h ⇝ g ; h,
  -- support y, z, g, w, h in context order (x and f unused)
  C₂ : Ty
  C₂ = arr ⋆ (v 1) (v 5)
  1g-h gh : Tm
  1g-h = comp (v 1) (v 3) (comp (v 1) (v 1) (id (v 1)) (v 3) (v 4)) (v 5) (v 6)
  gh   = comp (v 1) (v 3) (v 4) (v 5) (v 6)

  gh-self-refused : closes Comp₃ C₂ 1g-h gh (selfCand Comp₃ C₂ 1g-h gh ∷ []) ≡ false
  gh-self-refused = refl

  gh-genVar : closes Comp₃ C₂ 1g-h gh (filterCoh (genVar Comp₃ C₂ 1g-h gh ∷ [])) ≡ true
  gh-genVar = refl
