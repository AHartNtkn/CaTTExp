------------------------------------------------------------------------
-- S52(b4) step 2 at the cone shape used throughout (LimHeadsExamples'
-- coneShape): the shape facts that CaTTExp.Binder.BrepInitTP assumes
-- hold, and rec's type is ∀Δ.X_k → σ_k.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepInitTPCone (b : CBase) where

open CBase b
import CaTTExp.Binder.Syntax K CF as S
open CohConstruction K _==K_ ==K-sound top? coneShape using (shapeOK; ncells; cellTy)

shapeOK-pt : T (shapeOK pt)
shapeOK-pt = tt

ncells-pt : T (0 <ℕ ncells pt)
ncells-pt = tt

-- Cell 0 of the cone over a point, at (X, L): the leg L → X.
cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ S.arr S.⋆ L X
cell0 X L = refl
