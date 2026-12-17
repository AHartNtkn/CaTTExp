------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 6): the chains e⁻ : π_gen ⇒ id_L and
-- e : id_L ⇒ π_gen of BrepInit's step 3 (L = ∀Δ.X_k, k a sort), as
-- vertical composites of their typed binder steps:
--   e⁻ = η⁻(π_gen) ; Λ(cX) ; Λ(lu) ; η(id),
--   e  = η⁻(id) ; Λ(ru) ; Λ(cXI) ; η(π_gen),
-- for the telescopes BrepInitTPGen covers (binder-free Γ, Δ).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPUniChain
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  (triBF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawEtaLF : Signature.Ctx (cohSig b shape) → Signature.Tm (cohSig b shape))
  (triFF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawBetaLF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTP b shape side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (shapeOK; ncells; cellTy)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInitTPCoh b shape side mark as TC
import CaTTExp.Binder.BrepInitTPEta b shape side mark as TE
import CaTTExp.Binder.BrepInitTPLamCell b shape side mark as TL
import CaTTExp.Binder.BrepInitTPGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TG
import CaTTExp.Binder.BrepInitTPEtaGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TEG
import CaTTExp.Binder.BrepInitTPLamCone b shape side mark triBF lawEtaLF triFF lawBetaLF as TLC
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI

module Chains (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ Δ : Ctx} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true)
         (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
         (ents : ∀ i {A} → lookup Δ i ≡ just A → TG.Ent Γ Δ i) (nm : T (TG.noMarks Δ))
         {k : Nat} (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆)
         -- ==Tm reflexivity of the bodies (by computation at each concrete telescope)
         (eg : (BI.πg Δ k ==Tm BI.πg Δ k) ≡ true) (egX : (BI.gX Δ k ==Tm BI.gX Δ k) ≡ true)
         (eπ : (BI.πX Δ k ==Tm BI.πX Δ k) ≡ true)
         (ec : (BI.cX Δ k ==Tm BI.cX Δ k) ≡ true) (ecI : (BI.cXI Δ k ==Tm BI.cXI Δ k) ≡ true) where

  private
    L : Tm
    L = allXt Δ k
    wΓ : Γ ⊢ctx
    wΓ = prefix-wf Γ (openTel (len Γ) Δ) wf
    dL : Γ ⊢tm L ∶ ⋆
    dL = allX-wf {Γ} {Δ} {k} sc lc wf sh pos km ks lk
    module G0 = TG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents ε wΓ
    module EG = TEG.AtGen closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents nm {k} km ks lk eg
    module LC = TLC.ConeBody closed sp mren selfm cell0 {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh nc pos ents nm km ks lk

    dπg : Γ ⊢tm BI.πg Δ k ∶ arr ⋆ L L
    dπg = G0.πgen-wf nm km ks lk
    did : Γ ⊢tm BI.idT L ∶ arr ⋆ L L
    did = TC.idT-wf sp dL
    dΛg : Γ ⊢tm BI.lamMap Δ k (BI.gX Δ k) ∶ arr ⋆ L L
    dΛg = EG.lamGen-wf
    dΛπ : Γ ⊢tm BI.lamMap Δ k (BI.πX Δ k) ∶ arr ⋆ L L
    dΛπ = TL.lamπ-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk
    dΛi : Γ ⊢tm BI.lamMap Δ k (BI.iX Δ k) ∶ arr ⋆ L L
    dΛi = TE.lamIdπ-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk

  -- e⁻ : π_gen ⇒ id_L.
  eI-wf : Γ ⊢tm BI.e⁻ Δ k ∶ arr (arr ⋆ L L) (BI.πg Δ k) (BI.idT L)
  eI-wf = TC.vcL-wf sp dL dL dπg
    (TC.step EG.etaIGen-wf dΛg
    (TC.step (LC.lamCone-wf egX eπ ec) dΛπ
    (TC.step (TL.lamLu-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk) dΛi
    (TC.step (TE.etaId-wf closed sp mren nΓ nΔ e sc lc wf sh pos km ks lk) did
     TC.done))))

  -- e : id_L ⇒ π_gen.
  e-wf : Γ ⊢tm BI.e Δ k ∶ arr (arr ⋆ L L) (BI.idT L) (BI.πg Δ k)
  e-wf = TC.vcL-wf sp dL dL did
    (TC.step (TE.etaIId-wf closed sp mren nΓ nΔ e sc lc wf sh pos km ks lk) dΛi
    (TC.step (TL.lamRu-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk) dΛπ
    (TC.step (LC.lamConeI-wf eπ egX ecI) dΛg
    (TC.step EG.etaGen-wf dπg
     TC.done))))
