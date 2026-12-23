------------------------------------------------------------------------
-- Memo fields for CaTTExp.Binder.BrepUniYGen: values read off inferred
-- types (boundaries of BrepCoh cells), computed once by
-- BrepUniYGen.memo and passed back in as a module parameter, so the
-- compiled construction does not re-infer them at every use. They only
-- supply boundaries for the chain bookkeeping; the cell itself is
-- checked as a whole (CaTTExp.Binder.BrepUniYExamples).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohExamples using (base)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

-- The example-base instance of CaTTExp.Binder.BrepUniYMemoG.
module CaTTExp.Binder.BrepUniYMemo where

open import CaTTExp.Binder.BrepUniYMemoG base coneShape public
