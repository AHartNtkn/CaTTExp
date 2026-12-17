------------------------------------------------------------------------
-- S52(b4), step 2, rec_y: the translation of INIT's rec_y type is the
-- type of BREP's β cell, and the rec_y case of type preservation.
--
-- INIT types bnd recY y Δ ts by θTy Δ y (recTh Δ) opened at ts, the
-- 1-dimensional cylinder of the datum (μ-prefix, bvar-prefix, rec
-- components) at y : S → X_k. BrepInit translates bnd recY y Δ ts to
-- j1Cell (tr Δ) y (tr ts), which at an operation is β on η's telescope
-- (BrepInitSubst.j1Cell-map); BrepInitTPBeta types that β by betaTy.
--
--   recY-K / recY-C / recY-S: tr (θTy Δ y (recTh Δ)) ≡ betaTy (tr Δ) …
--     at an operation from a constant, a parameter, a sort (any Δ,
--     binders allowed: the equation is computation plus the prefix
--     lemmas pick-ηPre, pick-bvPre, tr-bvPre and genOp = lamOp).
--   recY-K-op / recY-C-op / recY-S-op: the same opened at ts
--     (Δ binder-free and locally closed at depth 1).
--   j1-K / j1-C / j1-S: tr (bnd recY y Δ ts) is β on lamTel? (tr Δ).
--   RecYCase.recY-tp-K / -C / -S: given Γ′ ⊢ tr ts : tr Δ and the
--     hypotheses of BrepInitTPBeta's betaK-wf / betaC-wf / betaS-wf,
--     Γ′ ⊢ tr (bnd recY y Δ ts) : tr (INIT's type of bnd recY y Δ ts).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; recY; module Construction)
open import CaTTExp.Binder.Brep using (brep; kBeta; pt)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPRecY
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

lenₛ-ηPre : ∀ Δ M → I.lenₛ (IC.ηPre Δ M) ≡ M
lenₛ-ηPre Δ zero    = refl
lenₛ-ηPre Δ (suc M) = cong suc (lenₛ-ηPre Δ M)

lenₛ-bvPre : ∀ M → I.lenₛ (IC.bvPre M) ≡ M
lenₛ-bvPre zero    = refl
lenₛ-bvPre (suc M) = cong suc (lenₛ-bvPre M)

pick-ηPre : ∀ Δ M j d → T (j <ℕ M) → I.pickOr (IC.ηPre Δ M) j d ≡ IC.ηAt Δ j
pick-ηPre Δ zero    j d ()
pick-ηPre Δ (suc M) j d p rewrite lenₛ-ηPre Δ M with j ==ℕ M in e
... | true  rewrite ==→≡ j M e = refl
... | false = pick-ηPre Δ M j d (<suc-≢ j M p e)

pick-bvPre : ∀ M j d → T (j <ℕ M) → I.pickOr (IC.bvPre M) j d ≡ I.bvar 0 j
pick-bvPre zero    j d ()
pick-bvPre (suc M) j d p rewrite lenₛ-bvPre M with j ==ℕ M in e
... | true  rewrite ==→≡ j M e = refl
... | false = pick-bvPre M j d (<suc-≢ j M p e)

tr-bvPre : ∀ M → trSub (IC.bvPre M) ≡ BC.bvPre M
tr-bvPre zero    = refl
tr-bvPre (suc M) = cong (_,ₛ bvar 0 M) (tr-bvPre M)

------------------------------------------------------------------------
-- η at an operation from a constant is lamOpK.

genOp-K : ∀ Δ y k κ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) → T (k <ℕ IC.sorts Δ) →
          BI.genOp (trCtx Δ) y ≡ lamOpK (trCtx Δ) y k κ
genOp-K Δ y k κ e ks =
  trans (genOp-map (trCtx Δ) y k (cst κ) (bvar 0 k) lk sk) (lamOpK≡ (trCtx Δ) y k κ os et)
  where
  lk : lookup (trCtx Δ) y ≡ just (arr ⋆ (cst κ) (bvar 0 k))
  lk = trans (lookup-tr Δ y) (cong (mapM trTy) e)
  sk : BC.srt (BC.sorts (trCtx Δ)) (bvar 0 k) ≡ just k
  sk rewrite sorts-tr Δ | T→≡ ks = refl
  os : BI.opShape (trCtx Δ) y ≡ just (k , cst κ)
  os rewrite lk | sk = refl
  et : BC.entryTy (trCtx Δ) y ≡ arr ⋆ (cst κ) (bvar 0 k)
  et rewrite lk = refl

------------------------------------------------------------------------
-- rec_y at an operation y : κ → X_k from a constant.

recY-K : ∀ Δ y k κ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) →
         T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false → T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
         trTy (IC.res recY y Δ) ≡ betaTy (trCtx Δ) k (cst κ) (lamOpK (trCtx Δ) y k κ) (bvar 0 y)
recY-K Δ y k κ e ks yns yl kl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
        | yns | T→≡ ks | genOp-K Δ y k κ e ks | tr-bvPre (I.len Δ) = refl


------------------------------------------------------------------------
-- η at an operation from a parameter is lamOpC; from a sort, lamOpS.

genOp-C : ∀ Δ y k c → I.lookup Δ y ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) → T (k <ℕ IC.sorts Δ) →
          BI.genOp (trCtx Δ) y ≡ lamOpC (trCtx Δ) y k c
genOp-C Δ y k c e ks =
  trans (genOp-map (trCtx Δ) y k (var c) (bvar 0 k) lk sk) (lamOp≡ (trCtx Δ) y k c os et)
  where
  lk : lookup (trCtx Δ) y ≡ just (arr ⋆ (var c) (bvar 0 k))
  lk = trans (lookup-tr Δ y) (cong (mapM trTy) e)
  sk : BC.srt (BC.sorts (trCtx Δ)) (bvar 0 k) ≡ just k
  sk rewrite sorts-tr Δ | T→≡ ks = refl
  os : BI.opShape (trCtx Δ) y ≡ just (k , var c)
  os rewrite lk | sk = refl
  et : BC.entryTy (trCtx Δ) y ≡ arr ⋆ (var c) (bvar 0 k)
  et rewrite lk = refl

genOp-S : ∀ Δ y k j → I.lookup Δ y ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) →
          BI.genOp (trCtx Δ) y ≡ lamOpS (trCtx Δ) y k j
genOp-S Δ y k j e ks js =
  trans (genOp-map (trCtx Δ) y k (bvar 0 j) (bvar 0 k) lk sk) (lamOpS≡ (trCtx Δ) y k j os sj et)
  where
  lk : lookup (trCtx Δ) y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k))
  lk = trans (lookup-tr Δ y) (cong (mapM trTy) e)
  sk : BC.srt (BC.sorts (trCtx Δ)) (bvar 0 k) ≡ just k
  sk rewrite sorts-tr Δ | T→≡ ks = refl
  sj : BC.srt (BC.sorts (trCtx Δ)) (bvar 0 j) ≡ just j
  sj rewrite sorts-tr Δ | T→≡ js = refl
  os : BI.opShape (trCtx Δ) y ≡ just (k , bvar 0 j)
  os rewrite lk | sk = refl
  et : BC.entryTy (trCtx Δ) y ≡ arr ⋆ (bvar 0 j) (bvar 0 k)
  et rewrite lk = refl

------------------------------------------------------------------------
-- rec_y at an operation y : C → X_k from a parameter C = var c.

recY-C : ∀ Δ y k c → I.lookup Δ y ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) →
         T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false → T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
         trTy (IC.res recY y Δ) ≡ betaTy (trCtx Δ) k (var c) (lamOpC (trCtx Δ) y k c) (bvar 0 y)
recY-C Δ y k c e ks yns yl kl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
        | yns | T→≡ ks | genOp-C Δ y k c e ks | tr-bvPre (I.len Δ) = refl

------------------------------------------------------------------------
-- rec_y at an operation y : X_j → X_k from a sort.

recY-S : ∀ Δ y k j → I.lookup Δ y ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
         T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false →
         T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) → T (j <ℕ I.len Δ) →
         trTy (IC.res recY y Δ) ≡ betaTy (trCtx Δ) k (allXt (trCtx Δ) j) (lamOpS (trCtx Δ) y k j) (lamBodyS (trCtx Δ) y k j)
recY-S Δ y k j e ks js yns yl kl jl
  rewrite e | len-tr Δ
        | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-ηPre Δ (I.len Δ) j (I.bvar 0 j) jl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
        | pick-bvPre (I.len Δ) j (I.bvar 0 j) jl
        | yns | T→≡ ks | T→≡ js | genOp-S Δ y k j e ks js | tr-bvPre (I.len Δ) | len-tr Δ = refl

------------------------------------------------------------------------
-- Opened at the arguments ts: tr of the INIT result type of
-- bnd recY y Δ ts is β's type opened at tr ts. Here Δ is binder-free
-- and locally closed at depth 1 (bnd-wf's premise).

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

mutual
  lc-trTy : ∀ d A → T (bfTy A) → lcTy? d (trTy A) ≡ I.lcTy? d A
  lc-trTy d I.⋆           _ = refl
  lc-trTy d (I.arr A t u) p
    rewrite lc-trTy d A (∧-l p) | lc-trTm d t (∧-l (∧-r {bfTy A} p)) | lc-trTm d u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

  lc-trTm : ∀ d t → T (bfTm t) → lcTm? d (trTm t) ≡ I.lcTm? d t
  lc-trTm d (I.var _)       _ = refl
  lc-trTm d (I.bvar _ _)    _ = refl
  lc-trTm d (I.coh Γ A σ)   p = lc-trSub d σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
  lc-trTm d (I.cst _)       _ = refl
  lc-trTm d (I.bnd _ _ _ _) ()

  lc-trSub : ∀ d σ → T (bfSub σ) → lcSub? d (trSub σ) ≡ I.lcSub? d σ
  lc-trSub d I.⟨⟩       _ = refl
  lc-trSub d (σ I.,ₛ t) p rewrite lc-trSub d σ (∧-l p) | lc-trTm d t (∧-r {bfSub σ} p) = refl

lc-trTel : ∀ d Δ → T (bfCtx Δ) → lcTel? d (trCtx Δ) ≡ I.lcTel? d Δ
lc-trTel d I.ε             _ = refl
lc-trTel d (Δ I.▸[ _ ] A)  p rewrite lc-trTel d Δ (∧-l p) | lc-trTy d A (∧-r {bfCtx Δ} p) = refl

bf-bvPre : ∀ M → T (bfSub (IC.bvPre M))
bf-bvPre zero    = tt
bf-bvPre (suc M) rewrite T→≡ (bf-bvPre M) = tt

-- tr of the opened prefix of rec's arguments.
tr-opBv : ∀ ts M → trSub (I.opSub 0 ts (IC.bvPre M)) ≡ opSub 0 (trSub ts) (BC.bvPre M)
tr-opBv ts M = trans (op-sub 0 ts (IC.bvPre M) (bf-bvPre M)) (cong (opSub 0 (trSub ts)) (tr-bvPre M))

module _ (Δ : I.Ctx) (ts : I.Sub) (bf : T (bfCtx Δ)) (lc : T (I.lcTel? 1 Δ)) where
  private
    lcB : T (lcTel? 1 (trCtx Δ))
    lcB = subst T (sym (lc-trTel 1 Δ bf)) lc
    oI : I.opTel 1 (I.shSub 0 ts) Δ ≡ Δ
    oI = IL.opTel-lc 1 (I.shSub 0 ts) Δ lc
    oB : opTel 1 (shSub 0 (trSub ts)) (trCtx Δ) ≡ trCtx Δ
    oB = opTel-lc 1 (shSub 0 (trSub ts)) (trCtx Δ) lcB
    oB2 : opTel 2 (shSub 0 (shSub 0 (trSub ts))) (trCtx Δ) ≡ trCtx Δ
    oB2 = opTel-lc 2 (shSub 0 (shSub 0 (trSub ts))) (trCtx Δ) (lcTel-suc (trCtx Δ) lcB)
    oBv : opSub 1 (shSub 0 (trSub ts)) (BC.bvPre (I.len Δ)) ≡ BC.bvPre (I.len Δ)
    oBv = opSub-lc 1 (shSub 0 (trSub ts)) (BC.bvPre (I.len Δ)) (subst T (sym (lc-bvPre 1 (I.len Δ) tt)) tt)

  recY-K-op : ∀ y k κ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) →
              T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false → T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
              trTy (I.opTy 0 ts (IC.res recY y Δ))
              ≡ opTy 0 (trSub ts) (betaTy (trCtx Δ) k (cst κ) (lamOpK (trCtx Δ) y k κ) (bvar 0 y))
  recY-K-op y k κ e ks yns yl kl
    rewrite e | len-tr Δ
          | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
          | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
          | yns | T→≡ ks | oI | genOp-K Δ y k κ e ks | tr-opBv ts (I.len Δ)
          | pickOr-tr ts k (I.bvar 0 k) | pickOr-tr ts y (I.bvar 0 y) | oB = refl

  recY-C-op : ∀ y k c → I.lookup Δ y ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) →
              T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false → T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
              trTy (I.opTy 0 ts (IC.res recY y Δ))
              ≡ opTy 0 (trSub ts) (betaTy (trCtx Δ) k (var c) (lamOpC (trCtx Δ) y k c) (bvar 0 y))
  recY-C-op y k c e ks yns yl kl
    rewrite e | len-tr Δ
          | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
          | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
          | yns | T→≡ ks | oI | genOp-C Δ y k c e ks | tr-opBv ts (I.len Δ)
          | pickOr-tr ts k (I.bvar 0 k) | pickOr-tr ts y (I.bvar 0 y) | oB = refl

  recY-S-op : ∀ y k j → I.lookup Δ y ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
              T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false →
              T (y <ℕ I.len Δ) → T (k <ℕ I.len Δ) → T (j <ℕ I.len Δ) →
              trTy (I.opTy 0 ts (IC.res recY y Δ))
              ≡ opTy 0 (trSub ts) (betaTy (trCtx Δ) k (allXt (trCtx Δ) j) (lamOpS (trCtx Δ) y k j) (lamBodyS (trCtx Δ) y k j))
  recY-S-op y k j e ks js yns yl kl jl
    rewrite e | len-tr Δ
          | pick-ηPre Δ (I.len Δ) y (I.bvar 0 y) yl | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
          | pick-ηPre Δ (I.len Δ) j (I.bvar 0 j) jl
          | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) y (I.bvar 0 y) yl
          | pick-bvPre (I.len Δ) j (I.bvar 0 j) jl
          | yns | T→≡ ks | T→≡ js | oI | genOp-S Δ y k j e ks js | tr-opBv ts (I.len Δ) | len-tr Δ
          | pickOr-tr ts k (I.bvar 0 k) | pickOr-tr ts y (I.bvar 0 y) | pickOr-tr ts j (I.bvar 0 j)
          | oB | oB2 | oBv = refl

------------------------------------------------------------------------
-- The translated rec_y is β on lamOp's telescope.

private
  telOf : Ctx → Tm → Ctx
  telOf _ (bnd _ _ Tl _) = Tl
  telOf d _              = d

module _ (Δ : I.Ctx) (ts : I.Sub) where
  private
    lkB : ∀ y s → I.lookup Δ y ≡ just s → lookup (trCtx Δ) y ≡ just (trTy s)
    lkB y s e = trans (lookup-tr Δ y) (cong (mapM trTy) e)
    skB : ∀ k → T (k <ℕ IC.sorts Δ) → BC.srt (BC.sorts (trCtx Δ)) (bvar 0 k) ≡ just k
    skB k ks rewrite sorts-tr Δ | T→≡ ks = refl

  j1-K : ∀ y k κ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) → T (k <ℕ IC.sorts Δ) →
         trTm (I.bnd recY y Δ ts) ≡ bnd (old (brep kBeta pt)) 0 (lamTelK (trCtx Δ) y k κ) (trSub ts)
  j1-K y k κ e ks =
    trans (j1Cell-map (trCtx Δ) y k (cst κ) (bvar 0 k) (trSub ts) (lkB y _ e) (skB k ks))
          (cong (λ Tl → bnd (old (brep kBeta pt)) 0 Tl (trSub ts))
                (trans (cong (telOf ε) (sym (genOp-map (trCtx Δ) y k (cst κ) (bvar 0 k) (lkB y _ e) (skB k ks))))
                       (cong (telOf ε) (genOp-K Δ y k κ e ks))))

  j1-C : ∀ y k c → I.lookup Δ y ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) → T (k <ℕ IC.sorts Δ) →
         trTm (I.bnd recY y Δ ts) ≡ bnd (old (brep kBeta pt)) 0 (lamTelC (trCtx Δ) y k c) (trSub ts)
  j1-C y k c e ks =
    trans (j1Cell-map (trCtx Δ) y k (var c) (bvar 0 k) (trSub ts) (lkB y _ e) (skB k ks))
          (cong (λ Tl → bnd (old (brep kBeta pt)) 0 Tl (trSub ts))
                (trans (cong (telOf ε) (sym (genOp-map (trCtx Δ) y k (var c) (bvar 0 k) (lkB y _ e) (skB k ks))))
                       (cong (telOf ε) (genOp-C Δ y k c e ks))))

  j1-S : ∀ y k j → I.lookup Δ y ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
         T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) →
         trTm (I.bnd recY y Δ ts) ≡ bnd (old (brep kBeta pt)) 0 (lamTelS (trCtx Δ) y k j) (trSub ts)
  j1-S y k j e ks js =
    trans (j1Cell-map (trCtx Δ) y k (bvar 0 j) (bvar 0 k) (trSub ts) (lkB y _ e) (skB k ks))
          (cong (λ Tl → bnd (old (brep kBeta pt)) 0 Tl (trSub ts))
                (trans (cong (telOf ε) (sym (genOp-map (trCtx Δ) y k (bvar 0 j) (bvar 0 k) (lkB y _ e) (skB k ks))))
                       (cong (telOf ε) (genOp-S Δ y k j e ks js))))

------------------------------------------------------------------------
-- The rec_y case of type preservation at operations from a constant,
-- a parameter or a sort: given the translated arguments typed against
-- the translated telescope, the translated rec_y has the translated
-- INIT type. Γ′ is any BREP context (in the induction, tr Γ).

module RecYCase
  (side : Signature.Ctx (cohSig cbase shape) → Signature.Ty (cohSig cbase shape) →
          Signature.Tm (cohSig cbase shape) → Signature.Tm (cohSig cbase shape) → Bool)
  (mark : Signature.Ctx (cohSig cbase shape) → BM.Mark → Signature.Tm (cohSig cbase shape) → Bool)
  where
  open Signature (cohSig cbase shape) using (_==Ctx_)
  open import CaTTExp.Binder.TypingWith (cohSig cbase shape) side mark
  open import CaTTExp.Binder.BrepInitTPBeta cbase shape side mark
    using (betaK-wf; betaC-wf; betaS-wf)
  open CohConstruction K _==K_ ==K-sound top? shape using (shapeOK; ncells)
  open import CaTTExp.Binder.Laws (cohSig cbase shape) using (Closed)
  import CaTTExp.Binder.BrepInitTPRen (cohSig cbase shape) side mark as R
  open import CaTTExp.Binder.PureEmbed (cohSig cbase shape) side mark using (SidePure)

  private
    ymB : ∀ Δ y → T (y <ℕ I.len Δ) → T (y <ℕ len (trCtx Δ))
    ymB Δ y p = subst (λ m → T (y <ℕ m)) (sym (len-tr Δ)) p
    ksB : ∀ Δ k → T (k <ℕ IC.sorts Δ) → T (k <ℕ BC.sorts (trCtx Δ))
    ksB Δ k p = subst (λ m → T (k <ℕ m)) (sym (sorts-tr Δ)) p
    lkB : ∀ Δ y s → I.lookup Δ y ≡ just s → lookup (trCtx Δ) y ≡ just (trTy s)
    lkB Δ y s e = trans (lookup-tr Δ y) (cong (mapM trTy) e)
    lcB : ∀ Δ → T (bfCtx Δ) → T (I.lcTel? 1 Δ) → T (lcTel? 1 (trCtx Δ))
    lcB Δ bf lc = subst T (sym (lc-trTel 1 Δ bf)) lc

  recY-tp-K : ∀ {Γ′ Δ ts y k κ} → T (bfCtx Δ) → T (I.lcTel? 1 Δ) →
              T (scTel? (len Γ′) (trCtx Δ)) → (Γ′ ⧺ openTel (len Γ′) (trCtx Δ)) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (BC.positive (trCtx Δ)) →
              T (k <ℕ y) → T (y <ℕ I.len Δ) → T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false →
              I.lookup Δ k ≡ just I.⋆ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) →
              (κ ==K κ) ≡ true → Valid κ → trTy (ty κ) ≡ ⋆ →
              Γ′ ⊢args trSub ts ∶ trCtx Δ →
              Γ′ ⊢tm trTm (I.bnd recY y Δ ts) ∶ trTy (I.opTy 0 ts (IC.res recY y Δ))
  recY-tp-K {Γ′} {Δ} {ts} {y} {k} {κ} bf lc sc wf sh nc pos ky yl ks yns lk ly Kr vκ tyκ as =
    subst (Γ′ ⊢tm_∶ trTy (I.opTy 0 ts (IC.res recY y Δ))) (sym (j1-K Δ ts y k κ ly ks))
      (subst (Γ′ ⊢tm bnd (old (brep kBeta pt)) 0 (lamTelK (trCtx Δ) y k κ) (trSub ts) ∶_)
        (sym (recY-K-op Δ ts bf lc y k κ ly ks yns yl kl))
        (betaK-wf sc (lcB Δ bf lc) wf sh nc pos ky (ymB Δ y yl) (ksB Δ k ks)
          (lkB Δ k I.⋆ lk) (lkB Δ y _ ly) Kr vκ tyκ as))
    where kl = <-trans k y (I.len Δ) ky yl

  recY-tp-C : ∀ {Γ′ Δ ts y k c} → T (bfCtx Δ) → T (I.lcTel? 1 Δ) →
              T (scTel? (len Γ′) (trCtx Δ)) → (Γ′ ⧺ openTel (len Γ′) (trCtx Δ)) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (BC.positive (trCtx Δ)) →
              T (k <ℕ y) → T (y <ℕ I.len Δ) → T (k <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false →
              I.lookup Δ k ≡ just I.⋆ → I.lookup Δ y ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) →
              T (c <ℕ len Γ′) → lookup Γ′ c ≡ just ⋆ →
              Γ′ ⊢args trSub ts ∶ trCtx Δ →
              Γ′ ⊢tm trTm (I.bnd recY y Δ ts) ∶ trTy (I.opTy 0 ts (IC.res recY y Δ))
  recY-tp-C {Γ′} {Δ} {ts} {y} {k} {c} bf lc sc wf sh nc pos ky yl ks yns lk ly cΓ lc′ as =
    subst (Γ′ ⊢tm_∶ trTy (I.opTy 0 ts (IC.res recY y Δ))) (sym (j1-C Δ ts y k c ly ks))
      (subst (Γ′ ⊢tm bnd (old (brep kBeta pt)) 0 (lamTelC (trCtx Δ) y k c) (trSub ts) ∶_)
        (sym (recY-C-op Δ ts bf lc y k c ly ks yns yl kl))
        (betaC-wf sc (lcB Δ bf lc) wf sh nc pos ky (ymB Δ y yl) (ksB Δ k ks)
          (lkB Δ k I.⋆ lk) (lkB Δ y _ ly) cΓ lc′ as))
    where kl = <-trans k y (I.len Δ) ky yl

  module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
           (cell0 : ∀ X L → CohConstruction.cellTy K _==K_ ==K-sound top? shape pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

    recY-tp-S : ∀ {Γ′ Δ ts y k j} → T (bfCtx Δ) → T (I.lcTel? 1 Δ) →
                T (R.nbCtx Γ′) → T (R.nbCtx (trCtx Δ)) → (trCtx Δ ==Ctx trCtx Δ) ≡ true →
                T (scTel? (len Γ′) (trCtx Δ)) → (Γ′ ⧺ openTel (len Γ′) (trCtx Δ)) ⊢ctx →
                T (shapeOK pt) → ncells pt ≡ 1 → T (BC.positive (trCtx Δ)) →
                T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ I.len Δ) →
                T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) → (y <ℕ IC.sorts Δ) ≡ false →
                I.lookup Δ k ≡ just I.⋆ → I.lookup Δ j ≡ just I.⋆ →
                I.lookup Δ y ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
                Γ′ ⊢args trSub ts ∶ trCtx Δ →
                Γ′ ⊢tm trTm (I.bnd recY y Δ ts) ∶ trTy (I.opTy 0 ts (IC.res recY y Δ))
    recY-tp-S {Γ′} {Δ} {ts} {y} {k} {j} bf lc nΓ nΔ e sc wf sh nc pos ky jy yl ks js yns lk lj ly as =
      subst (Γ′ ⊢tm_∶ trTy (I.opTy 0 ts (IC.res recY y Δ))) (sym (j1-S Δ ts y k j ly ks js))
        (subst (Γ′ ⊢tm bnd (old (brep kBeta pt)) 0 (lamTelS (trCtx Δ) y k j) (trSub ts) ∶_)
          (sym (recY-S-op Δ ts bf lc y k j ly ks js yns yl kl jl))
          (betaS-wf closed sp mren selfm cell0 nΓ nΔ e sc (lcB Δ bf lc) wf sh nc pos ky jy (ymB Δ y yl)
            (ksB Δ k ks) (ksB Δ j js) (lkB Δ k I.⋆ lk) (lkB Δ j I.⋆ lj) (lkB Δ y _ ly) as))
      where kl = <-trans k y (I.len Δ) ky yl
            jl = <-trans j y (I.len Δ) jy yl
