------------------------------------------------------------------------
-- Gray.DesPresupG over the empty signature: no hypotheses remain.
--
--   tm-ty : Γ ⊢tm t ∶ A → Γ ⊢ty A
--   tm[]  : Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Δ ⊢tm t[σ] ∶ A[σ]
--
-- for the spec's kernel with DES: binder syntax over pure syntax at
-- the variable-form side condition (ccV), with the kernel's marks.
------------------------------------------------------------------------
module CaTTExp.Gray.DesPresupGPure where

open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Presup
import CaTTExp.Gray.DesPresupG P.∅ as DG
open import CaTTExp.Binder.DesPresup P.∅ using (𝕊)
open Signature 𝕊
open import CaTTExp.Binder.Laws 𝕊 using (Closed)

module Kernel = DG.Kernel

private
  module PG = CaTTExp.Binder.Presup 𝕊 DG.sideD DG.mark

  closed : Closed
  closed ()

  sigG : PG.SigOK
  sigG {Γ} {()}

tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
tm[] = DG.tm[] closed

tm-ty : ∀ {Γ t A} → Γ Kernel.⊢tm t ∶ A → Γ Kernel.⊢ty A
tm-ty = DG.tm-ty closed (λ {Γ} {k} → sigG {Γ} {k})
