------------------------------------------------------------------------
-- Identity and tensor of shape maps (ledger E16, increment 2).
--
-- `idM S` : the identity map of a shape (matrix = unit vectors).
-- `θ ⊗M φ` : ShapeMap (S ⊗S T) (S′ ⊗S T′), the Gray tensor of the
-- underlying maps of complexes (CaTTExp.Strict.GrayTensor.MapTensor:
-- k ⊗ l ↦ θ(k) ⊗ φ(l)); the degree and augmentation checks use the
-- Steiner hypotheses (Shape.H) of the source shapes.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.ShapeMaps where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.Cylinder using (units; lin-units; at-units)
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit; augm-unit)
open import CaTTExp.Strict.GrayTensor.MapTensor using (module TensorMap)

private
  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

-- a unit vector is fixed by the projection onto its own degree
prj-unit : ∀ {m} (gs : Vec Nat m) k j → k < m → at 0 gs k ≡ j → prj j gs (unit k) ≡ unit k
prj-unit (g ∷ gs) zero    j _       e rewrite e | ==-refl′ j = cong (1 ∷_) (prj-0 j gs)
prj-unit (g ∷ gs) (suc k) j (s≤s l) e = cong₂ _∷_ (if-z (g ==ℕ j)) (prj-unit gs k j l e)
  where
  if-z : ∀ b → (if b then 0 else 0) ≡ 0
  if-z true  = refl
  if-z false = refl

module IdM (S : Shape) where
  open Shape S using (N; B)
  open Basis B

  ch : LinHom.ChainQ B B (units N)
  ch i l =
      trans (cong₂ _+c_ (lin-units (at 0c bplus i))
                        (trans (cong (λ v → lin v bminus) (at-units N i l)) (lin-unit i l bminus)))
        (trans (+c-comm (at 0c bplus i) (at 0c bminus i))
          (sym (cong₂ _+c_ (lin-units (at 0c bminus i))
                           (trans (cong (λ v → lin v bplus) (at-units N i l)) (lin-unit i l bplus)))))

  dq : LinHom.DegQ B B (units N)
  dq i l = trans (cong (prj (at 0 gdeg i) gdeg) (at-units N i l))
                 (trans (prj-unit gdeg i (at 0 gdeg i) l refl) (sym (at-units N i l)))

  aq : LinHom.AugQ B B (units N)
  aq i l = trans (cong (augm gdeg) (at-units N i l)) (augm-unit gdeg i l)

-- idM and _⊗M_ are defined by copatterns, so that they do not unfold
-- unless a field is projected (keeps types such as ν(θ ⊗M idM T) small).
idM : (S : Shape) → ShapeMap S S
ShapeMap.Q  (idM S) = units (Shape.N S)
ShapeMap.ch (idM S) = IdM.ch S
ShapeMap.dq (idM S) = IdM.dq S
ShapeMap.aq (idM S) = IdM.aq S

module TensorM {S S′ T T′ : Shape} (θ : ShapeMap S S′) (φ : ShapeMap T T′) =
  TensorMap (Shape.B S) (Shape.B S′) (Shape.B T) (Shape.B T′) (Shape.H S) (Shape.H T)
            (ShapeMap.Q θ) (ShapeMap.Q φ) (ShapeMap.ch θ) (ShapeMap.dq θ) (ShapeMap.aq θ)
            (ShapeMap.ch φ) (ShapeMap.dq φ) (ShapeMap.aq φ)

infixl 7 _⊗M_
_⊗M_ : ∀ {S S′ T T′} → ShapeMap S S′ → ShapeMap T T′ → ShapeMap (S ⊗S T) (S′ ⊗S T′)
ShapeMap.Q  (θ ⊗M φ) = TensorM.Q⊗ θ φ
ShapeMap.ch (θ ⊗M φ) = TensorM.ch⊗ θ φ
ShapeMap.dq (θ ⊗M φ) = TensorM.dq⊗ θ φ
ShapeMap.aq (θ ⊗M φ) = TensorM.aq⊗ θ φ
