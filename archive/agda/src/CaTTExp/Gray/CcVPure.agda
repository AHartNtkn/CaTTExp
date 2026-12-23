------------------------------------------------------------------------
-- At the empty signature, CaTTExp.Gray.CcV's clause is
-- CaTTExp.Gray.CohCaseVarSound's.
------------------------------------------------------------------------
module CaTTExp.Gray.CcVPure where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
import CaTTExp.Gray.CcV ∅ as G
import CaTTExp.Gray.CohCaseVarSound as V

ccV-∅ : G.ccV ≡ V.ccV
ccV-∅ = refl
