------------------------------------------------------------------------
-- Memo fields for CaTTExp.Binder.BrepUniYGen: values read off inferred
-- types (boundaries of BrepCoh cells), computed once by
-- BrepUniYGen.memo and passed back in as a module parameter, so the
-- compiled construction does not re-infer them at every use. They only
-- supply boundaries for the chain bookkeeping; the cell itself is
-- checked as a whole (CaTTExp.Binder.BrepUniYExamples).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYMemo where

open Signature 𝕊
import CaTTExp.Binder.Paste3 𝕊 as P3

record Memo : Set where
  field
    mS3 mS4    : Maybe (Tm × Tm × Tm × Tm)
    mdL mLawR  : P3.C3
    mcYX mcYh′ : P3.C3
    mRL mQL    : List P3.Leaf
    mcb mca    : P3.C3
