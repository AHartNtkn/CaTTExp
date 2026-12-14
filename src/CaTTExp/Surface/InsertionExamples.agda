------------------------------------------------------------------------
-- Examples for the one-head insertion step (CaTTExp.Surface.Insertion),
-- computed by evaluation.  See that module's header.
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionExamples where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- Plain CaTT.

module Plain where
  open import CaTTExp.Pure
  open import CaTTExp.Examples using (Comp₂; Comp₃; D₁; comp; id)
  open import CaTTExp.Surface.Insertion ∅ cattSide

  v : Nat → Tm
  v = var

  -- Comp₃ levels: x=0 y=1 f=2 z=3 g=4 w=5 h=6.
  fg gh fg-h f-gh : Tm
  fg   = comp (v 0) (v 1) (v 2) (v 3) (v 4)
  gh   = comp (v 1) (v 3) (v 4) (v 5) (v 6)
  fg-h = comp (v 0) (v 3) fg (v 5) (v 6)
  f-gh = comp (v 0) (v 1) (v 2) (v 5) gh

  -- The associator gap (f;g);h ⇝ f;(g;h) is closed by one head.
  assoc-gap : closes Comp₃ (arr ⋆ (v 0) (v 5)) fg-h f-gh
                (selfCand Comp₃ (arr ⋆ (v 0) (v 5)) fg-h f-gh ∷ []) ≡ true
  assoc-gap = refl

  -- D₁ levels: x=0 y=1 f=2.  The unit gap 1_x ; f ⇝ f.
  1f : Tm
  1f = comp (v 0) (v 0) (id (v 0)) (v 1) (v 2)

  unit-gap : closes D₁ (arr ⋆ (v 0) (v 1)) 1f (v 2)
               (selfCand D₁ (arr ⋆ (v 0) (v 1)) 1f (v 2) ∷ []) ≡ true
  unit-gap = refl

  -- An ill-posed gap is refused: in the 2-chain, f ; g ⇝ f is not a
  -- pair of parallel cells of type x → z (f : x → y).
  bogus-refused : closes Comp₂ (arr ⋆ (v 0) (v 3)) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 2)
                    (selfCand Comp₂ (arr ⋆ (v 0) (v 3)) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 2) ∷ [])
                  ≡ false
  bogus-refused = refl

------------------------------------------------------------------------
-- Two-tier L: directed cells are inserted only in their direction.

module TwoTier where
  open import CaTTExp.Gray.Pure
  open import CaTTExp.Gray.Examples using (HComp; Txz; fg; f'g'; αβ; βα)
  open import CaTTExp.Surface.Insertion ∅ graySide

  C : Ty
  C = arr Txz fg f'g'

  ich-gap : closes HComp C βα αβ (selfCand HComp C βα αβ ∷ []) ≡ true
  ich-gap = refl

  rev-refused : closes HComp C αβ βα (selfCand HComp C αβ βα ∷ []) ≡ false
  rev-refused = refl

  -- No candidate list at all closes the reverse gap: no kernel term has
  -- the reverse interchanger's type.
  open import CaTTExp.Strict.ReverseInterchanger using (no-reverse-interchanger)

  rev-refused-any : ∀ wΓ cs → insert HComp wΓ C αβ βα cs ≡ nothing
  rev-refused-any wΓ cs with insert HComp wΓ C αβ βα cs
  ... | nothing = refl
  ... | just (e , d , _) = ⊥-elim (no-reverse-interchanger e d)
