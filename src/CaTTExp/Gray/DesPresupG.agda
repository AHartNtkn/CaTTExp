------------------------------------------------------------------------
-- Presupposition and substitution for the kernel with the destructors
-- of DES: binder syntax at the variable-form side condition (SupportG's
-- sideG at the Var-shaped clause ccV, Gray.CcV) with the kernel's mark
-- judgment (Gray.MarksBG), over any base signature 𝕊₀.
--
--   tm-ty : Closed → SigOK → Γ ⊢tm t ∶ A → Γ ⊢ty A
--   tm[]  : Closed → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Δ ⊢tm t[σ] ∶ A[σ]
--
-- in `Kernel` = Binder.TypingWith (extend 𝕊₀ desBinders) sideD mark;
-- over the empty signature both hypotheses hold vacuously
-- (`Pure.tm-ty`, `Pure.tm[]`).
--
-- The counterpart of Gray.DesPresupL (full-support side condition,
-- fuelled marks), which needed the mark-free kernel's presupposition
-- first because its mark lemmas did; here MarksBGDes gives MarkRen and
-- MarkSub outright, so the DES presupposition theorem
-- (Binder.DesPresup.Typed.des-tm-ty) applies once the side condition
-- accepts DES's composite and identity heads. Gray.DesSideG proves
-- that over pure syntax (comp-BKG, id-DskG), and Gray.SupportGIota
-- carries the side condition from pure syntax to every signature.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Des
import CaTTExp.Binder.Presup
import CaTTExp.Binder.Pasting
import CaTTExp.Gray.MarksBGDes
import CaTTExp.Gray.SupportG
import CaTTExp.Gray.CcV
open import CaTTExp.GrayCtx.Natural using (dbl; aL)
import CaTTExp.Derived as D
open import CaTTExp.Gray.DesSideG using (comp-BKG; id-DskG)
import CaTTExp.Gray.SupportGIota

module CaTTExp.Gray.DesPresupG (𝕊₀ : Old.Signature) where

open import CaTTExp.Binder.DesPresup 𝕊₀
open Signature 𝕊
open DesConstruction K DesF (λ b → b)
open PS using (tyP; diskP; compP; emb-tyP; emb-diskP; emb-compP)
open import CaTTExp.Binder.DesSideCatt 𝕊₀ using (dbl-dd; tyP-aL; diskP-Dsk; compP-BK)
open import CaTTExp.Binder.Laws 𝕊 using (Closed)

cc = CaTTExp.Gray.CcV.ccV 𝕊₀

open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) (desBinders (Old.Signature.K 𝕊₀)) cellArgD
  using (sideD; dTy; dTm; dCtx; dSub) public
open import CaTTExp.Gray.SupportIota 𝕊₀ using (ιTy; ιTm; ιCtx; ιSub)

private
  module MD = CaTTExp.Gray.MarksBGDes 𝕊₀ cc
  module BP = CaTTExp.Binder.Pasting 𝕊
  module GI = CaTTExp.Gray.SupportGIota 𝕊₀
  module Z  = CaTTExp.Gray.SupportG P.∅ (CaTTExp.Gray.CcV.ccV P.∅)

------------------------------------------------------------------------
-- The side hypotheses, over 𝕊₀.

private
  mutual
    dι-ty : ∀ A → dTy (BP.embTy A) ≡ just (ιTy A)
    dι-ty P.⋆ = refl
    dι-ty (P.arr A t u) rewrite dι-ty A | dι-tm t | dι-tm u = refl

    dι-tm : ∀ t → dTm (BP.embTm t) ≡ just (ιTm t)
    dι-tm (P.var i) = refl
    dι-tm (P.coh Γ A σ) rewrite dι-ctx Γ | dι-ty A | dι-sub σ = refl
    dι-tm (P.cst ())

    dι-ctx : ∀ Γ → dCtx (BP.embCtx Γ) ≡ just (ιCtx Γ)
    dι-ctx P.ε = refl
    dι-ctx (Γ P.▸ A) rewrite dι-ctx Γ | dι-ty A = refl

    dι-sub : ∀ σ → dSub (BP.embSub σ) ≡ just (ιSub σ)
    dι-sub P.⟨⟩ = refl
    dι-sub (σ P.,ₛ t) rewrite dι-sub σ | dι-tm t = refl

side-pure : ∀ Θ A t u → T (Z.sideG Θ A t u) →
            T (sideD (BP.embCtx Θ) (BP.embTy A) (BP.embTm t) (BP.embTm u))
side-pure Θ A t u p rewrite dι-ctx Θ | dι-ty A | dι-tm t | dι-tm u =
  subst T (sym (GI.V.sideG-ι Θ A t u)) p

side-comp : ∀ n → T (sideD (compPC n) (tyD n) (var (n + n)) (var (3 + (n + n))))
side-comp n =
  subst (λ X → T (sideD (fst X) (snd X) (var (n + n)) (var (3 + (n + n)))))
        (cong₂ _,_ (emb-compP n) (emb-tyP n))
        (side-pure (compP n) (tyP n) (P.var (n + n)) (P.var (3 + (n + n))) pure)
  where
  pure : T (Z.sideG (compP n) (tyP n) (P.var (n + n)) (P.var (3 + (n + n))))
  pure rewrite compP-BK n | tyP-aL n =
    subst (λ d → T (Z.sideG (D.BK n 0) (aL n) (P.var d) (P.var (3 + d)))) (dbl-dd n) (comp-BKG n)

side-id : ∀ n → T (sideD (diskD n) (tyD n) (var (n + n)) (var (n + n)))
side-id n =
  subst (λ X → T (sideD (fst X) (snd X) (var (n + n)) (var (n + n))))
        (cong₂ _,_ (emb-diskP n) (emb-tyP n))
        (side-pure (diskP n) (tyP n) (P.var (n + n)) (P.var (n + n)) pure)
  where
  pure : T (Z.sideG (diskP n) (tyP n) (P.var (n + n)) (P.var (n + n)))
  pure rewrite diskP-Dsk n | tyP-aL n =
    subst (λ d → T (Z.sideG (D.Dsk n) (aL n) (P.var d) (P.var d))) (dbl-dd n) (id-DskG n)

------------------------------------------------------------------------
-- Presupposition and substitution.

private
  module TG = Typed sideD MD.mark
  module PG = CaTTExp.Binder.Presup 𝕊 sideD MD.mark
module Kernel = MD.Kernel
open MD public using (mark)

module _ (closed : Closed) where

  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = MD.tm[] closed

  module _ (sigG : PG.SigOK) where

    tm-ty : ∀ {Γ t A} → Γ Kernel.⊢tm t ∶ A → Γ Kernel.⊢ty A
    tm-ty =
      TG.des-tm-ty closed
        (λ {Γ} {Γ′} {ρ} {t} {A} {m} → MD.markRen closed {Γ} {Γ′} {ρ} {t} {A} {m})
        (λ {Γ} {Δ} {σ} {t} {A} {m} → MD.markSub closed {Γ} {Δ} {σ} {t} {A} {m})
        MD.markVar side-comp side-id sigG
