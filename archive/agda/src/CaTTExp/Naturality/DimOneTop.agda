------------------------------------------------------------------------
-- The top-reversed component family for coherences, pure syntax.
--
--   K₁T Q B Y  =  coh (Q↑Y) (b_c ⇛ a_c) id          (c = coh Q B id)
--
-- over the cylinder context of CaTTExp.Naturality.DimOne (the variable
-- cylinders forward). It is one coherence, the reverse of C1d's
-- cylinder type. CaTTExp.Naturality.LaxSideExamples shows on a whisker
-- that the lax kernel admits it as an operation (opCaseC) and rejects
-- the forward one. CaTTExp.Binder.CylTop ports it to binder syntax
-- with substitution and scope laws. Meant for components at 1-cells
-- (j = 1); see CylTop's header.
------------------------------------------------------------------------
module CaTTExp.Naturality.DimOneTop where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (idS)
open import CaTTExp.Naturality.Raw using (Sel; Filler; cnt; module Cyl)
open import CaTTExp.Naturality.DimOne using (K₁; clean)

swapP : Ty → Ty
swapP ⋆           = ⋆
swapP (arr A a b) = arr A b a

module CP = Cyl K₁

K₁Traw : Ctx → Ty → Sel → Tm
K₁Traw Q B Y =
  coh (CP.cylCtx Q Y) (swapP (CP.cylTy (CP.gen Y) (CP.cohId Q B) B)) (idS (len (CP.cylCtx Q Y)))

K₁T : Filler
K₁T Q B Y = clean (cnt Y) (K₁Traw Q B Y)

