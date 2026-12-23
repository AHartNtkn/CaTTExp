------------------------------------------------------------------------
-- The Var-shaped coherence clause of the kernel (spec §2.2), over any
-- signature: endpoints right, equal closed supports, and every
-- non-object variable of Θ occurs in both closed supports.
--
-- CaTTExp.Gray.CohCaseVarSound states it over pure syntax (where its
-- soundness theorem lives); at 𝕊 = ∅ the two agree by definition
-- (CaTTExp.Gray.CcVPure). This copy lets binder signatures with base
-- constants (e.g. INIT's ⊤) instantiate the kernel's side condition.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.CcV (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Gray.Support 𝕊 using (TSet; endsOK; sameDownClosure)
open import CaTTExp.Gray.VarFull 𝕊 using (varFull)

ccV : Ctx → Ty → TSet → TSet → Bool
ccV Θ A St Su = endsOK Θ A ∧ (sameDownClosure Θ St Su ∧ (varFull Θ St ∧ varFull Θ Su))
