------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 7): INIT's model-morphism telescope
-- morTel Δ o, translated, against BREP's cone telescope morPre2 Δ |Δ|
-- (CohConstruction), entry by entry, for map-only Δ.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; recY; module Construction)
open import CaTTExp.Binder.Brep using (brep; kBeta; pt)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPUniArgs
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  where

open Base β
module I = Syntax K Former
open Syntax K CF
open import CaTTExp.Binder.SyntaxLemmas K CF using (<suc-≢; <-trans; ==→≡; T→≡; opTel-lc; opSub-lc; lcTel-suc)
import CaTTExp.Binder.SyntaxLemmas K Former as IL
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open BI.Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY using (cbase; op-sub; pickOr-tr)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY using (len-tr; lookup-tr; sorts-tr; mapM; module BC; bfTy; bfTm; bfCtx; bfSub)
open import CaTTExp.Binder.BrepInitTPRecY β shape triBF lawEtaLF triFF lawBetaLF uY using (pick-ηPre; pick-bvPre; tr-bvPre; genOp-K; genOp-C; genOp-S)
open import CaTTExp.Binder.BrepInitTP cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true)
  using (allXt; lamOpK; lamOpC; lamTelK; lamTelC; module AtBrepInitLam)
open import CaTTExp.Binder.BrepInitTPLam cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true)
  using (lamOpS; lamBodyS; lamTelS; module AtBrepInitLamS; lc-bvPre)
open import CaTTExp.Binder.BrepInitTPBeta cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true)
  using (betaTy)
module IC = Construction K Former (λ b → b) top?
open import CaTTExp.Binder.BrepInitSubst K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (genOp-map; j1Cell-map)
open AtBrepInitLam triBF lawEtaLF triFF lawBetaLF using (lamOp≡; lamOpK≡)
open AtBrepInitLamS triBF lawEtaLF triFF lawBetaLF using (lamOpS≡)

------------------------------------------------------------------------
-- The two prefixes of rec_y's cylinder datum.


open CohConstruction K _==K_ ==K-sound top? shape using (comp)

-- INIT's morphism entry at a sort, translated.
tr-mor0 : ∀ Δ o i → I.lookup Δ i ≡ just I.⋆ → T (i <ℕ IC.sorts Δ) → T (i <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i) ≡ arr ⋆ (allXt (trCtx Δ) i) (bvar 0 i)
tr-mor0 Δ o i e s il rewrite e | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-bvPre (I.len Δ) i (I.bvar 0 i) il | T→≡ s = refl

tr-morK : ∀ Δ o i k κ → I.lookup Δ i ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → (i <ℕ IC.sorts Δ) ≡ false → T (i <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i)
          ≡ arr (arr ⋆ (cst κ) (bvar 0 k))
                (comp (lamOpK (trCtx Δ) i k κ) (arr ⋆ (cst κ) (allXt (trCtx Δ) k)) (bvar 0 k) (bvar 0 (o + k)))
                (bvar 0 i)
tr-morK Δ o i k κ e ks ins il kl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | ins | T→≡ ks | genOp-K Δ i k κ e ks | tr-bvPre (I.len Δ) = refl

tr-morC : ∀ Δ o i k c → I.lookup Δ i ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → (i <ℕ IC.sorts Δ) ≡ false → T (i <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i)
          ≡ arr (arr ⋆ (var c) (bvar 0 k))
                (comp (lamOpC (trCtx Δ) i k c) (arr ⋆ (var c) (allXt (trCtx Δ) k)) (bvar 0 k) (bvar 0 (o + k)))
                (bvar 0 i)
tr-morC Δ o i k c e ks ins il kl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | ins | T→≡ ks | genOp-C Δ i k c e ks | tr-bvPre (I.len Δ) = refl

tr-morS : ∀ Δ o i k j → I.lookup Δ i ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) → (i <ℕ IC.sorts Δ) ≡ false →
          T (i <ℕ I.len Δ) → T (k <ℕ I.len Δ) → T (j <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i)
          ≡ arr (arr ⋆ (allXt (trCtx Δ) j) (bvar 0 k))
                (comp (lamOpS (trCtx Δ) i k j) (arr ⋆ (allXt (trCtx Δ) j) (allXt (trCtx Δ) k)) (bvar 0 k) (bvar 0 (o + k)))
                (comp (bvar 0 (o + j)) (arr ⋆ (allXt (trCtx Δ) j) (bvar 0 j)) (bvar 0 k) (bvar 0 i))
tr-morS Δ o i k j e ks js ins il kl jl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-ηPre Δ (I.len Δ) j (I.bvar 0 j) jl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | pick-bvPre (I.len Δ) j (I.bvar 0 j) jl
        | ins | T→≡ ks | T→≡ js | genOp-S Δ i k j e ks js | tr-bvPre (I.len Δ) | len-tr Δ = refl
