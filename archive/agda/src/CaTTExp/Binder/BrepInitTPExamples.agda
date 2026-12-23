------------------------------------------------------------------------
-- S52(b4) step 2 on an example: CaTTExp.Binder.BrepInitTP's lemmas at
-- ℕ = (X : ⋆, z : ⊤ → X, s : X → X) over BREP with BrepCoh at
-- coneShape, with the certified checker's side condition and marks.
-- The opened telescope's well-formedness comes from the certified
-- checker (`ctx?`); everything else is the lemmas.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (pt; BF; kCone)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.InitExamples using (⊤c)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (base; 𝕊)

module CaTTExp.Binder.BrepInitTPExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide; varMark)
open import CaTTExp.Binder.TypingWith 𝕊 cattSide varMark
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark using (ctx?)
open import CaTTExp.Binder.BrepInitTP base coneShape cattSide varMark

fromJust : {A : Set} (m : Maybe A) → T (is-just m) → A
fromJust (just a) _ = a

Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ (cst ⊤c) (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)

wfℕ : (ε ⧺ openTel 0 Δℕ) ⊢ctx
wfℕ = fromJust (ctx? (ε ⧺ openTel 0 Δℕ)) tt

-- μ: ∀ℕ.X : ⋆.
μℕ : ε ⊢tm allXt Δℕ 0 ∶ ⋆
μℕ = allX-wf tt tt wfℕ tt tt tt tt refl

-- η at z : ⊤ → X: Λz : ⊤ → ∀ℕ.X.
ηz : ε ⊢tm lamOpK Δℕ 1 0 ⊤c ∶ opTy 0 ⟨⟩ (arr ⋆ (cst ⊤c) (allXt Δℕ 0))
ηz = lamOpK-wf tt tt wfℕ tt refl tt tt tt tt refl refl refl tt refl

-- It is BrepInit's lamOp at z.
-- The triangle and law arguments are placeholders: lamOp does not use them.
open AtBrepInitLam (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound (CBase.top? base) coneShape CF _==CF_ ==CF-sound old
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as BI
lamOp-z : BI.lamOp Δℕ 1 ≡ lamOpK Δℕ 1 0 ⊤c
lamOp-z = lamOpK≡ Δℕ 1 0 ⊤c refl refl

------------------------------------------------------------------------
-- η at a sort source (BrepInitTPLam): ℕ's s : X → X, Λ(π_X ; s) :
-- ∀ℕ.X → ∀ℕ.X, with the hypotheses discharged for this base: closed
-- constant types, cattSide accepts pure CaTT's (PureSide), varMark's
-- two mark facts, coneShape's cell 0.

open import CaTTExp.Binder.PureSide 𝕊 using (cattSide-pure)
import CaTTExp.Binder.BrepInitTPRen 𝕊 cattSide varMark as R
open import CaTTExp.Binder.BrepInitTPCone base using (cell0)
open import CaTTExp.Binder.BrepInitTPLam base coneShape cattSide varMark

ηs : ε ⊢tm lamOpS Δℕ 2 0 0 ∶ opTy 0 ⟨⟩ (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0))
ηs = lamOpS-wf (λ _ → tt) (λ Q A s u p → subst T (sym (cattSide-pure Q A s u)) p)
       (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
       tt tt refl tt tt wfℕ tt refl tt tt tt tt tt tt refl refl refl

open AtBrepInitLamS (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0)
lamOp-s : BI.lamOp Δℕ 2 ≡ lamOpS Δℕ 2 0 0
lamOp-s = lamOpS≡ Δℕ 2 0 0 refl refl refl

------------------------------------------------------------------------
-- rec_y (BrepInitTPBeta): β at z and at s, at the model
-- σ = (A, a, f) of ℕ in Γℕ = (A : ⋆, a : ⊤ → A, f : A → A).

open import CaTTExp.Binder.BrepInitTPBeta base coneShape cattSide varMark

Γℕ : Ctx
Γℕ = ε ▸ ⋆ ▸ arr ⋆ (cst ⊤c) (var 0) ▸ arr ⋆ (var 0) (var 0)

σℕ : Sub
σℕ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2

wfΓℕ : Γℕ ⊢ctx
wfΓℕ = fromJust (ctx? Γℕ) tt

wfΓℕΔ : (Γℕ ⧺ openTel 3 Δℕ) ⊢ctx
wfΓℕΔ = fromJust (ctx? (Γℕ ⧺ openTel 3 Δℕ)) tt

argsℕ : Γℕ ⊢args σℕ ∶ Δℕ
argsℕ = ,-a (,-a (,-a (⟨⟩-a wfΓℕ) (var-wf wfΓℕ refl) tt) (var-wf wfΓℕ refl) tt) (var-wf wfΓℕ refl) tt

βz : Γℕ ⊢tm betaOn (lamTelK Δℕ 1 0 ⊤c) σℕ ∶ opTy 0 σℕ (betaTy Δℕ 0 (cst ⊤c) (lamOpK Δℕ 1 0 ⊤c) (bvar 0 1))
βz = betaK-wf tt tt wfΓℕΔ tt refl tt tt tt tt refl refl refl tt refl argsℕ

βs : Γℕ ⊢tm betaOn (lamTelS Δℕ 2 0 0) σℕ ∶ opTy 0 σℕ (betaTy Δℕ 0 (allXt Δℕ 0) (lamOpS Δℕ 2 0 0) (lamBodyS Δℕ 2 0 0))
βs = betaS-wf (λ _ → tt) (λ Q A s u p → subst T (sym (cattSide-pure Q A s u)) p)
       (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
       tt tt refl tt tt wfΓℕΔ tt refl tt tt tt tt tt tt refl refl refl argsℕ

-- These are BrepInit's rec_y images j1Op at z and s.
j1Op-z : BI.j1Op Δℕ 1 σℕ ≡ betaOn (lamTelK Δℕ 1 0 ⊤c) σℕ
j1Op-z = refl

j1Op-s : BI.j1Op Δℕ 2 σℕ ≡ betaOn (lamTelS Δℕ 2 0 0) σℕ
j1Op-s = refl

------------------------------------------------------------------------
-- rec_y's TP case (BrepInitTPRecY) at ℕ's z and s: the translated INIT
-- term bnd recY y Δℕ tsℕ has the translated INIT type, at the model
-- (A, a, f). The INIT base βℕ has base's fields, so its translated
-- BREP base is `base` itself (record η) and the signature is 𝕊.

open import CaTTExp.Binder.Init using (Base; Former; recY; module Construction)
import CaTTExp.Binder.Syntax (CBase.K base) Former as IS
import CaTTExp.Binder.InitExamples as IE

βℕ : Base
βℕ = record
  { K = CBase.K base ; _==K_ = CBase._==K_ base ; ==K-sound = CBase.==K-sound base
  ; ty = λ _ → IS.⋆ ; Valid = CBase.Valid base ; valid? = CBase.valid? base ; top? = CBase.top? base }

import CaTTExp.Binder.BrepInitTPRecY βℕ coneShape
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) (λ _ _ _ → var 0) as RY
open RY.RecYCase cattSide varMark using (recY-tp-K; recY-tp-S)
open BI.Translation (λ _ _ _ → var 0) using (trTy; trTm)
module IC = Construction (CBase.K base) Former (λ b → b) (CBase.top? base)

tsℕ : IS.Sub
tsℕ = IS.⟨⟩ IS.,ₛ IS.var 0 IS.,ₛ IS.var 1 IS.,ₛ IS.var 2

recYz : Γℕ ⊢tm trTm (IS.bnd recY 1 IE.Δℕ tsℕ) ∶ trTy (IS.opTy 0 tsℕ (IC.res recY 1 IE.Δℕ))
recYz = recY-tp-K {Γℕ} {IE.Δℕ} {tsℕ} {1} {0} {⊤c} tt tt tt wfΓℕΔ tt refl tt tt tt tt refl refl refl refl tt refl argsℕ

recYs : Γℕ ⊢tm trTm (IS.bnd recY 2 IE.Δℕ tsℕ) ∶ trTy (IS.opTy 0 tsℕ (IC.res recY 2 IE.Δℕ))
recYs = recY-tp-S (λ _ → tt) (λ Q A s u p → subst T (sym (cattSide-pure Q A s u)) p)
          (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
          {Γℕ} {IE.Δℕ} {tsℕ} {2} {0} {0}
          tt tt tt tt refl tt wfΓℕΔ tt refl tt tt tt tt tt tt refl refl refl refl argsℕ

------------------------------------------------------------------------
-- J2's glue (BrepInitTPCoh) in Γℕ: the composite of the unitor chain
-- f ⇒ id ; f ⇒ f at f : A → A.

import CaTTExp.Binder.BrepInitTPCoh base coneShape cattSide varMark as TC

private
  spℕ : _
  spℕ = λ Q A s u p → subst T (sym (cattSide-pure Q A s u)) p
  dA : Γℕ ⊢tm var 0 ∶ ⋆
  dA = var-wf wfΓℕ refl
  df : Γℕ ⊢tm var 2 ∶ arr ⋆ (var 0) (var 0)
  df = var-wf wfΓℕ refl

unitChain : Γℕ ⊢tm BI.vcL (var 0) (var 0) (var 2)
              ((BI.lu (var 0) (var 0) (var 2) , BI.idComp (var 0) (var 0) (var 2))
               ∷ (BI.ru (var 0) (var 0) (var 2) , var 2) ∷ [])
            ∶ arr (arr ⋆ (var 0) (var 0)) (var 2) (var 2)
unitChain = TC.vcL-wf spℕ dA dA df
  (TC.step (TC.lu-wf spℕ dA dA df) (TC.idComp-wf spℕ dA dA df)
    (TC.step (TC.ru-wf spℕ dA dA df) df TC.done))

------------------------------------------------------------------------
-- η, η⁻ at id_L and Λ(id_L ; π_X) for ℕ's sort X (BrepInitTPEta): the
-- binder steps of BrepInit's e and e⁻ at the identity.

import CaTTExp.Binder.BrepInitTPEta base coneShape cattSide varMark as TE

ηidX : ε ⊢tm TE.etaOn (TE.etaTelId Δℕ 0) ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TE.lamIdπ Δℕ 0) (TE.idL Δℕ 0)
ηidX = TE.etaId-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) tt tt refl tt tt wfℕ tt tt tt tt refl

ηIidX : ε ⊢tm TE.etaIOn (TE.etaTelId Δℕ 0) ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TE.idL Δℕ 0) (TE.lamIdπ Δℕ 0)
ηIidX = TE.etaIId-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) tt tt refl tt tt wfℕ tt tt tt tt refl

lamIdπX : ε ⊢tm TE.lamIdπ Δℕ 0 ∶ arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)
lamIdπX = TE.lamIdπ-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0 tt tt refl tt tt wfℕ tt refl tt tt tt refl

------------------------------------------------------------------------
-- Λ(π_X), Λ(ru), Λ(lu) for ℕ's sort X (BrepInitTPLamCell).

import CaTTExp.Binder.BrepInitTPLamCell base coneShape cattSide varMark as TL

lamπX : ε ⊢tm TL.lamOn Δℕ 0 (TL.lamπTel Δℕ 0) ∶ arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)
lamπX = TL.lamπ-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
          tt tt refl tt tt wfℕ tt refl tt tt tt refl

lamRuX : ε ⊢tm TL.lamOn Δℕ 0 (TL.lamRuTel Δℕ 0)
           ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TL.Λ Δℕ 0 (TL.iX Δℕ 0)) (TL.Λ Δℕ 0 (TL.πX Δℕ 0))
lamRuX = TL.lamRu-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
           tt tt refl tt tt wfℕ tt refl tt tt tt refl

lamLuX : ε ⊢tm TL.lamOn Δℕ 0 (TL.lamLuTel Δℕ 0)
           ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TL.Λ Δℕ 0 (TL.πX Δℕ 0)) (TL.Λ Δℕ 0 (TL.iX Δℕ 0))
lamLuX = TL.lamLu-wf (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
           tt tt refl tt tt wfℕ tt refl tt tt tt refl

------------------------------------------------------------------------
-- The generic model ηL of ℕ (BrepInitTPGen) as arguments for Δℕ, and
-- π_gen = π_X at ηL : ∀ℕ.X → ∀ℕ.X.

import CaTTExp.Binder.BrepInitTPGen base coneShape cattSide varMark
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as TG

entsℕ : ∀ i {A} → lookup Δℕ i ≡ just A → TG.Ent ε Δℕ i
entsℕ zero                refl = TG.eSort refl tt
entsℕ (suc zero)          refl = TG.eCst 0 ⊤c refl tt tt refl refl refl tt refl
entsℕ (suc (suc zero))    refl = TG.eSrt 0 0 refl tt tt tt tt refl refl refl
entsℕ (suc (suc (suc i))) ()

module GenX = TG.At (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {ε} {Δℕ} tt tt refl tt tt wfℕ tt refl tt entsℕ ε ε-wf

genModelX : ε ⊢args BI.genModel Δℕ ∶ Δℕ
genModelX = GenX.genModel-args tt

πgenX : ε ⊢tm legXt Δℕ 0 (BI.genModel Δℕ) ∶ arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)
πgenX = GenX.πgen-wf tt tt tt refl

------------------------------------------------------------------------
-- η, η⁻ at π_gen and Λ(π_gen ; π_X) for ℕ (BrepInitTPEtaGen).

import CaTTExp.Binder.BrepInitTPEtaGen base coneShape cattSide varMark
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as TEG

module EtaGenX = TEG.AtGen (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {ε} {Δℕ} tt tt refl tt tt wfℕ tt refl tt entsℕ tt {0} tt tt refl refl

ηgenX : ε ⊢tm BI.etaAt Δℕ 0 (BI.πg Δℕ 0) ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (BI.lamMap Δℕ 0 (BI.gX Δℕ 0)) (BI.πg Δℕ 0)
ηgenX = EtaGenX.etaGen-wf

ηIgenX : ε ⊢tm BI.etaIAt Δℕ 0 (BI.πg Δℕ 0) ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (BI.πg Δℕ 0) (BI.lamMap Δℕ 0 (BI.gX Δℕ 0))
ηIgenX = EtaGenX.etaIGen-wf

lamGenX : ε ⊢tm BI.lamMap Δℕ 0 (BI.gX Δℕ 0) ∶ arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)
lamGenX = EtaGenX.lamGen-wf

------------------------------------------------------------------------
-- The cone rule's side condition at ℕ's θ_X (BrepInitTPConeAt; the
-- arguments, generic model ++ variable model ++ J1's components, are
-- the next step).

import CaTTExp.Binder.BrepInitTPConeAt base coneShape cattSide varMark as TCA

coneSideX : T (bside (old (BF.brep kCone pt)) 0 (TCA.θ Δℕ 0))
coneSideX = TCA.cone-side Δℕ 0 tt tt tt tt tt

------------------------------------------------------------------------
-- The cone at the generic model of ℕ and the model (X, z, s) of Γℕ
-- (BrepInitTPConeArgs): the arguments genModel ++ σℕ ++ J1(σℕ) are typed
-- (J1's components: π_X at σℕ, β at z's and at s's η telescopes), and
-- coneAt 0 genModel σℕ J1(σℕ) : π_gen ; π_{σ,X} ⇒ π_σ.

import CaTTExp.Binder.BrepInitTPConeArgs base coneShape cattSide varMark
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as TCG

module ConeGenX = TCG.At (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {ε} {Δℕ} tt tt refl tt tt wfℕ tt refl tt entsℕ tt Γℕ wfΓℕ argsℕ

coneArgsX : Γℕ ⊢args (BI.genModel Δℕ ++ₛ σℕ ++ₛ BI.j1CompsC Δℕ σℕ) ∶ TCA.coneArgs Δℕ
coneArgsX = ConeGenX.coneArgs-wf

coneGenX : Γℕ ⊢tm BI.coneAt Δℕ 0 (BI.genModel Δℕ) σℕ (BI.j1CompsC Δℕ σℕ)
             ∶ arr (arr ⋆ (allXt Δℕ 0) (var 0))
                   (CohConstruction.comp K _==K_ ==K-sound (CBase.top? base) coneShape
                      (legXt Δℕ 0 (BI.genModel Δℕ)) (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (var 0) (legXt Δℕ 0 σℕ))
                   (legXt Δℕ 0 σℕ)
coneGenX = ConeGenX.coneGen-wf tt tt refl

coneIGenX : Γℕ ⊢tm BI.coneIAt Δℕ 0 (BI.genModel Δℕ) σℕ (BI.j1CompsC Δℕ σℕ)
              ∶ arr (arr ⋆ (allXt Δℕ 0) (var 0))
                    (legXt Δℕ 0 σℕ)
                    (CohConstruction.comp K _==K_ ==K-sound (CBase.top? base) coneShape
                       (legXt Δℕ 0 (BI.genModel Δℕ)) (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (var 0) (legXt Δℕ 0 σℕ))
coneIGenX = ConeGenX.coneIGen-wf tt tt refl

------------------------------------------------------------------------
-- Λ on the cone bodies for ℕ (BrepInitTPLamCone): e's and e⁻'s middle
-- steps  Λ(π_gen ; π_X) ⇒ Λ(π_X)  and  Λ(π_X) ⇒ Λ(π_gen ; π_X),
-- BrepInit's lamCell gX πX cX and lamCell πX gX cXI.

import CaTTExp.Binder.BrepInitTPLamCone base coneShape cattSide varMark
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as TLC

module LamConeX = TLC.ConeBody (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {ε} {Δℕ} {0} tt tt refl tt tt wfℕ tt refl tt entsℕ tt tt tt refl

lamConeX : ε ⊢tm BI.lamCell Δℕ 0 (BI.gX Δℕ 0) (BI.πX Δℕ 0) (BI.cX Δℕ 0)
             ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TLC.Λ Δℕ 0 (BI.gX Δℕ 0)) (TLC.Λ Δℕ 0 (BI.πX Δℕ 0))
lamConeX = LamConeX.lamCone-wf refl refl refl

lamConeIX : ε ⊢tm BI.lamCell Δℕ 0 (BI.πX Δℕ 0) (BI.gX Δℕ 0) (BI.cXI Δℕ 0)
              ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (TLC.Λ Δℕ 0 (BI.πX Δℕ 0)) (TLC.Λ Δℕ 0 (BI.gX Δℕ 0))
lamConeIX = LamConeX.lamConeI-wf refl refl refl

------------------------------------------------------------------------
-- uni's chains for ℕ's sort X (BrepInitTPUniChain):
-- e⁻ : π_gen ⇒ id_L and e : id_L ⇒ π_gen.

import CaTTExp.Binder.BrepInitTPUniChain base coneShape cattSide varMark
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as TUC

module UniChainX = TUC.Chains (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {ε} {Δℕ} tt tt refl tt tt wfℕ tt refl tt entsℕ tt {0} tt tt refl refl refl refl refl refl

eIX : ε ⊢tm BI.e⁻ Δℕ 0 ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (BI.πg Δℕ 0) (BI.idT (allXt Δℕ 0))
eIX = UniChainX.eI-wf

eX : ε ⊢tm BI.e Δℕ 0 ∶ arr (arr ⋆ (allXt Δℕ 0) (allXt Δℕ 0)) (BI.idT (allXt Δℕ 0)) (BI.πg Δℕ 0)
eX = UniChainX.e-wf

-- J2 at ℕ's sort X (BrepInitTPUniChain.J2At) in Γℕ, at σ = (X, z, s) and
-- h = h′ = J1(σ) (a morphism from the generic model to σ, coneArgsX):
-- BrepInit's j2 (the image of uni_X) : h_X ⇒ h′_X.

entsΓℕ : ∀ i {A} → lookup Δℕ i ≡ just A → TG.Ent Γℕ Δℕ i
entsΓℕ zero                refl = TG.eSort refl tt
entsΓℕ (suc zero)          refl = TG.eCst 0 ⊤c refl tt tt refl refl refl tt refl
entsΓℕ (suc (suc zero))    refl = TG.eSrt 0 0 refl tt tt tt tt refl refl refl
entsΓℕ (suc (suc (suc i))) ()

module UniChainΓX = TUC.Chains (λ _ → tt) spℕ (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
  {Γℕ} {Δℕ} tt tt refl tt tt wfΓℕΔ tt refl tt entsΓℕ tt {0} tt tt refl refl refl refl refl refl

πσX : Γℕ ⊢tm legXt Δℕ 0 σℕ ∶ arr ⋆ (allXt Δℕ 0) (var 0)
πσX = legX-wf {Γℕ} {Δℕ} {0} {σℕ} tt tt wfΓℕΔ tt tt tt tt tt refl argsℕ

module J2X = UniChainΓX.J2At {σℕ} {BI.j1CompsC Δℕ σℕ} {BI.j1CompsC Δℕ σℕ} argsℕ refl refl coneArgsX coneArgsX πσX πσX

j2X : Γℕ ⊢tm BI.j2 Δℕ 0 (σℕ ++ₛ BI.j1CompsC Δℕ σℕ ++ₛ BI.j1CompsC Δℕ σℕ)
        ∶ arr (arr ⋆ (allXt Δℕ 0) (var 0)) (legXt Δℕ 0 σℕ) (legXt Δℕ 0 σℕ)
j2X = J2X.j2-wf
