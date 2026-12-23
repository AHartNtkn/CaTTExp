------------------------------------------------------------------------
-- The unary family (SigP.varOp) in both models, by computation, for
-- cuts 0–2 and one to three variations (S50 (b), step 3). The boundary
-- terms of each operation are parallel in the strict chain reading
-- (FreeChainP4's sound symbolic check) and in the Gray reading
-- (FreeGray.okOp). As for ops5-ok, these test outer parallelism only.
-- The chain check runs with dimension bound 8 (FreeChainP4.schOKM, sound
-- for every bound); the Gray reading of nested tags is GrayTab.tgF.
------------------------------------------------------------------------
module CaTTExp.Uniform.UnaryRaiseModels where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.SigP
import CaTTExp.Uniform.FreeChainP4 as C
import CaTTExp.Uniform.FreeGray as G

varOps : List OpSpec
varOps = go (0 ∷ 1 ∷ 2 ∷ [])
  where
  each : Nat → List OpSpec
  each k = varOp false k 1 ∷ varOp true k 1 ∷ varOp false k 2 ∷ varOp true k 2 ∷
           varOp false k 3 ∷ varOp true k 3 ∷ []
  go : List Nat → List OpSpec
  go []       = []
  go (k ∷ ks) = each k ++ go ks

chain-ok : T (all (λ o → C.schOKM 8 (C.srcSch o) ∧ C.schOKM 8 (C.tgtSch o)) varOps)
chain-ok = tt

gray-ok : T (all G.okOp varOps)
gray-ok = tt
