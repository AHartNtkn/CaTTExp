------------------------------------------------------------------------
-- Memo fields for CaTTExp.Binder.BrepUniYGenG (any base): values read off inferred
-- types (boundaries of BrepCoh cells), computed once by
-- BrepUniYGenG.memo and passed back in as a module parameter, so the
-- compiled construction does not re-infer them at every use. They only
-- supply boundaries for the chain bookkeeping; the cell itself is
-- checked as a whole (CaTTExp.Binder.BrepUniYExamples).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.BrepCoh using (CBase; cohSig)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYMemoG (b : CBase) (shape : P.Ctx → Maybe P.Ctx) where

𝕊 = cohSig b shape

open Signature 𝕊
import CaTTExp.Binder.Paste3 𝕊 as P3

record Memo : Set where
  field
    mS3 mS4    : Maybe (Tm × Tm × Tm × Tm)
    mdL mLawR  : P3.C3
    mcYX mcYh′ : P3.C3
    mRL mQL    : List P3.Leaf
    mcb mca    : P3.C3
