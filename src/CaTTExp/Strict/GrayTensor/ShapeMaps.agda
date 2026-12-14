------------------------------------------------------------------------
-- Identity and tensor of shape maps (ledger E16, increment 2).
--
-- `idM S` : the identity map of a shape (matrix = unit vectors).
-- `θ ⊗M φ` : ShapeMap (S ⊗S T) (S′ ⊗S T′), the Gray tensor of the
-- underlying maps of complexes (CaTTExp.Strict.GrayTensor.MapTensor:
-- k ⊗ l ↦ θ(k) ⊗ φ(l)); the degree and augmentation checks use the
-- Steiner hypotheses (Shape.H) of the target shapes.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.ShapeMaps where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.Cylinder using (units; lin-units; at-units)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit; augm-unit)
open import CaTTExp.Strict.GrayTensor.MapTensor using (module TensorMap)

private
  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  prj-unit : ∀ {m} (gs : Vec Nat m) k j → k < m → at 0 gs k ≡ j → prj j gs (unit k) ≡ unit k
  prj-unit (g ∷ gs) zero    j _       e rewrite e | ==-refl′ j = cong (1 ∷_) (prj-0 j gs)
  prj-unit (g ∷ gs) (suc k) j (s≤s l) e = cong₂ _∷_ (if-z (g ==ℕ j)) (prj-unit gs k j l e)
    where
    if-z : ∀ b → (if b then 0 else 0) ≡ 0
    if-z true  = refl
    if-z false = refl

idM : (S : Shape) → ShapeMap S S
idM S = record
  { Q  = units N
  ; ch = λ i l →
      trans (cong₂ _+c_ (lin-units (at 0c bplus i))
                        (trans (cong (λ v → lin v bminus) (at-units N i l)) (lin-unit i l bminus)))
        (trans (+c-comm (at 0c bplus i) (at 0c bminus i))
          (sym (cong₂ _+c_ (lin-units (at 0c bminus i))
                           (trans (cong (λ v → lin v bplus) (at-units N i l)) (lin-unit i l bplus)))))
  ; dq = λ i l → trans (cong (prj (at 0 gdeg i) gdeg) (at-units N i l))
                   (trans (prj-unit gdeg i (at 0 gdeg i) l refl) (sym (at-units N i l)))
  ; aq = λ i l → trans (cong (augm gdeg) (at-units N i l)) (augm-unit gdeg i l)
  }
  where
  open Shape S using (N; B)
  open Basis B

infixl 7 _⊗M_
_⊗M_ : ∀ {S S′ T T′} → ShapeMap S S′ → ShapeMap T T′ → ShapeMap (S ⊗S T) (S′ ⊗S T′)
_⊗M_ {S} {S′} {T} {T′} θ φ = record
  { Q  = M.Q⊗
  ; ch = M.ch⊗
  ; dq = M.dq⊗ (Shape.H S′) (Shape.H T′)
  ; aq = M.aq⊗ (Shape.H S′) (Shape.H T′)
  }
  where
  module θ = ShapeMap θ
  module φ = ShapeMap φ
  module M = TensorMap (Shape.B S) (Shape.B S′) (Shape.B T) (Shape.B T′) (Shape.H S) (Shape.H T)
                       θ.Q φ.Q θ.ch θ.dq θ.aq φ.ch φ.dq φ.aq
