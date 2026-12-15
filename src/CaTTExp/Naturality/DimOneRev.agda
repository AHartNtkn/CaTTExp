------------------------------------------------------------------------
-- Reverse naturality fillers for the coherences of dimension 1 (ledger
-- S52 (b3), for the boundary corrections of BREP's generic model).
--
-- CaTTExp.Naturality.DimOne builds, over the cylinder context Q↑Y of a
-- chain coherence c, the filler c↑ : a_c → b_c from the edge cylinders
-- e↑ : a_e → b_e and the discreteness fillers fill₁. This module builds
-- the filler in the other direction,
--
--   c↓ : b_c → a_c,
--
-- over the same variables, when every edge cylinder is read reversed,
-- e↓ : b_e → a_e (the vertex cylinders x↑, 1-cells, keep their
-- direction). It is DimOne's construction run backwards:
--
--   H⁻_0     = fill(V_0, U_0)
--   H⁻_{j+1} = fill(V_{j+1}, V_j ▹ e⁺) ; (H⁻_j ▹ e⁺) ; fill(U_j ▹ e⁺, c⁻_j ◃ b_e)
--              ; (c⁻_j ◃ e↓) ; fill(c⁻_j ◃ a_e, U_{j+1})          (e selected)
--   H⁻_{j+1} = fill(V_{j+1}, V_j ▹ e⁺) ; (H⁻_j ▹ e⁺) ; fill(U_j ▹ e⁺, U_{j+1})   (otherwise)
--   c↓       = fill(b_c, V_m) ; H⁻_m ; fill(U_m, a_c)
--
-- fill₁ reads only the 1-cells of the context (their paths), which the
-- reversal does not change, so DimOne's cylinder context is used for
-- the variable layout. No typing proof is given here: the one use
-- (CaTTExp.Binder.BrepInit) is checked by the certified checker on
-- examples (CaTTExp.Binder.BrepInitExamples).
------------------------------------------------------------------------
module CaTTExp.Naturality.DimOneRev where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.DerivedBoundary
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.DimOne using (module Raw1; K₀; chainLen; clean)

module Raw1R (Δ : Ctx) (D : Datum) where
  open Raw1 Δ D

  -- The square c⁻_j ◃ e↓, e↓ : b_e → a_e.
  CER : Nat → Ty
  CER j = arr (arr ⋆ (xm j) (xp (suc j))) (bE j) (aE j)

  SqR : Nat → Tm
  SqR j = lwT 0 1 (cm j) (xm 0) (et j) (CER j)

  stepHR : Nat → Bool → Tm → Tm
  stepHR j true  h =
    vc (suc j) (V (suc j)) (rq j (V j)) (U (suc j)) (fillA (suc j) (V (suc j)) (rq j (V j)))
    (vc (suc j) (rq j (V j)) (rq j (U j)) (U (suc j)) (RW j (V j) (U j) h)
    (vc (suc j) (rq j (U j)) (lq j (bE j)) (U (suc j)) (fillA (suc j) (rq j (U j)) (lq j (bE j)))
    (vc (suc j) (lq j (bE j)) (lq j (aE j)) (U (suc j)) (SqR j)
      (fillA (suc j) (lq j (aE j)) (U (suc j))))))
  stepHR j false h =
    vc (suc j) (V (suc j)) (rq j (V j)) (U (suc j)) (fillA (suc j) (V (suc j)) (rq j (V j)))
    (vc (suc j) (rq j (V j)) (rq j (U j)) (U (suc j)) (RW j (V j) (U j) h)
      (fillA (suc j) (rq j (U j)) (U (suc j))))

  HR : Nat → Tm
  HR zero    = fillA 0 (V 0) (U 0)
  HR (suc j) = stepHR j (es j) (HR j)

  fill1R : Nat → Tm → Tm
  fill1R m c = vc m (bc m c) (V m) (ac m c) (fillA m (bc m c) (V m))
                 (vc m (V m) (U m) (ac m c) (HR m) (fillA m (U m) (ac m c)))

K₁Rraw : Ctx → Ty → Sel → Tm
K₁Rraw Q B Y = Raw1R.fill1R (Cyl.cylCtx K₀ Q Y) (Cyl.gen K₀ Y) (chainLen Q) (Cyl.cohId K₀ Q B)

-- The reverse family (a Filler only in its shape: its terms have type
-- b_c → a_c over the reversed reading of Q↑Y).
K₁R : Filler
K₁R Q B Y = clean (cnt Y) (K₁Rraw Q B Y)
