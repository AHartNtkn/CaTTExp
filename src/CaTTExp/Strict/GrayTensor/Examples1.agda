------------------------------------------------------------------------
-- Examples for increment 1 of the Gray tensor (ledger E16).
--
--   * `pointS`, `arrowS`: λD⁰ and λD¹ as shapes (from GlobBasis);
--   * `squareS = arrowS ⊗S arrowS`: the tensor is a shape, with 9
--     generators and its Hyp, DegP, DegM obtained by the general closure
--     (no case check); `globeS ⊗S squareS` likewise;
--   * `bang`: the augmentation map λD¹ → λD⁰ (x, f, y ↦ pt, 0, pt), a
--     map of shapes, and ν of it sends the atom ⟨f⟩ to the identity on
--     the point (`bang-f`), through the length change 2 → 1.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Examples1 where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (ωCat; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (unit)
open import CaTTExp.Strict.GlobBasis using (GData; D¹; point; Σg)
open import CaTTExp.Strict.Expr using (Functor)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu

pointS : Shape
pointS = globS point 1 (λ { zero _ → s≤s z≤n ; (suc i) (s≤s ()) })

arrowS : Shape
arrowS = globS D¹ 2 λ { zero _ → s≤s z≤n ; (suc zero) _ → s≤s (s≤s z≤n) ; (suc (suc zero)) _ → s≤s z≤n
                      ; (suc (suc (suc i))) (s≤s (s≤s (s≤s ()))) }

globeS : Shape
globeS = globS (Σg D¹) 3 λ { zero _ → s≤s z≤n ; (suc zero) _ → s≤s (s≤s z≤n) ; (suc (suc zero)) _ → s≤s (s≤s (s≤s z≤n))
                           ; (suc (suc (suc zero))) _ → s≤s (s≤s z≤n) ; (suc (suc (suc (suc zero)))) _ → s≤s z≤n
                           ; (suc (suc (suc (suc (suc i))))) (s≤s (s≤s (s≤s (s≤s (s≤s ()))))) }

squareS : Shape
squareS = arrowS ⊗S arrowS

square-N : Shape.N squareS ≡ 9
square-N = refl

square-len : len squareS ≡ 4
square-len = refl

-- degrees of the square: x⊗x, x⊗f, x⊗y, f⊗y, f⊗f, f⊗x, y⊗x, y⊗f, y⊗y
-- (odd rows reversed in the layout)
square-deg : Basis.gdeg (Shape.B squareS) ≡ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []
square-deg = refl

big : Shape
big = globeS ⊗S squareS

big-N : Shape.N big ≡ 45
big-N = refl

-- The augmentation λD¹ → λD⁰.
bang : ShapeMap arrowS pointS
bang = record { Q = unit 0 ∷ 0c ∷ unit 0 ∷ [] ; ch = ch ; dq = dq ; aq = aq }
  where
  ch : _
  ch zero _ = refl
  ch (suc zero) _ = refl
  ch (suc (suc zero)) _ = refl
  ch (suc (suc (suc i))) (s≤s (s≤s (s≤s ())))
  dq : _
  dq zero _ = refl
  dq (suc zero) _ = refl
  dq (suc (suc zero)) _ = refl
  dq (suc (suc (suc i))) (s≤s (s≤s (s≤s ())))
  aq : _
  aq zero _ = refl
  aq (suc zero) _ = refl
  aq (suc (suc zero)) _ = refl
  aq (suc (suc (suc i))) (s≤s (s≤s (s≤s ())))

-- the atom ⟨f⟩ of ν(λD¹): table (x, y), (f, f), (0, 0)
atom-f : ωCat.C (νω arrowS)
atom-f = ((unit 0 , unit 2) ∷ (unit 1 , unit 1) ∷ (0c , 0c) ∷ []) ,
         ((refl , refl , refl , refl) , ((refl , refl , refl , refl) , (refl , refl , refl , refl) , tt) , refl)

-- goes to the point (as a 1-dimensional identity): table (pt, pt), (0, 0)
bang-f : fst (Functor.F (νMω bang) atom-f) ≡ (unit 0 , unit 0) ∷ (0c , 0c) ∷ []
bang-f = refl
