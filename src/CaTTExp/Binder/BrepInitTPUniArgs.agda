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

------------------------------------------------------------------------
-- Opened, each translated entry is the corresponding entry of BREP's
-- cone telescope morPre2 D |D| (CohConstruction's cylinder over
-- morD2): INIT's entry opened at σ ++ X ++ hp (X the arguments between
-- the model and this morphism block) equals morPre2's opened at
-- genModel ++ σ ++ hp.

import CaTTExp.Binder.BrepInitTPGen cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) triBF lawEtaLF triFF lawBetaLF as TG
import CaTTExp.Binder.BrepInitTPConeArgs cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) triBF lawEtaLF triFF lawBetaLF as TCG
open import CaTTExp.Binder.BrepInitTPConeAt cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) using (pickOr-++l; pickOr-++r)
open import CaTTExp.Binder.SyntaxLemmas K CF using (lenₛ-++; <-+; opTm-lc; ∧T)
open CohConstruction K _==K_ ==K-sound top? shape using (cylTyK; morD2)

cong₆ : ∀ {A B : Set} (f : A → A → A → A → A → A → B) {a a′ b b′ c c′ d d′ e e′ g g′} →
        a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → e ≡ e′ → g ≡ g′ → f a b c d e g ≡ f a′ b′ c′ d′ e′ g′
cong₆ f refl refl refl refl refl refl = refl

<-plus : ∀ a i n → T (i <ℕ n) → T ((a + i) <ℕ (a + n))
<-plus zero    i n p = p
<-plus (suc a) i n p = <-plus a i n p

module Match (D : Ctx) (lc : T (lcTel? 1 D)) (σ X hp : Sub) (lσ : lenₛ σ ≡ len D) where
  private
    m = len D
    gen = BI.genModel D
    ρI ρB : Sub
    ρI = σ ++ₛ X ++ₛ hp
    ρB = gen ++ₛ σ ++ₛ hp
    o = lenₛ (σ ++ₛ X)
    lg : lenₛ gen ≡ m
    lg = TG.lenₛ-genPre D m
    lgσ : lenₛ (gen ++ₛ σ) ≡ m + m
    lgσ = trans (lenₛ-++ gen σ) (cong₂ _+_ lg lσ)
    in-m : ∀ j → T (j <ℕ m) → T (j <ℕ lenₛ σ)
    in-m j p = subst (λ z → T (j <ℕ z)) (sym lσ) p
    lcAllX : ∀ j → T (lcTm? 0 (allXt D j))
    lcAllX j = ∧T (∧T lc tt) tt

  -- picks of the two argument lists
  pIσ : ∀ j d → T (j <ℕ m) → pickOr ρI j d ≡ pickOr σ j BI.junk
  pIσ j d p = trans (pickOr-++l (σ ++ₛ X) hp j d (subst (λ z → T (j <ℕ z)) (sym (lenₛ-++ σ X)) (<-+ j (lenₛ σ) (lenₛ X) (in-m j p))))
                    (trans (pickOr-++l σ X j d (in-m j p)) (TCG.pick-in σ j d BI.junk (in-m j p)))
  pIh : ∀ j d → T (j <ℕ lenₛ hp) → pickOr ρI (o + j) d ≡ pickOr hp j BI.junk
  pIh j d p = trans (pickOr-++r (σ ++ₛ X) hp j d p) (TCG.pick-in hp j d BI.junk p)
  pBg : ∀ j d → T (j <ℕ m) → pickOr ρB j d ≡ pickOr gen j d
  pBg j d p = trans (pickOr-++l (gen ++ₛ σ) hp j d (subst (λ z → T (j <ℕ z)) (sym lgσ) (<-+ j m m p)))
                    (pickOr-++l gen σ j d (subst (λ z → T (j <ℕ z)) (sym lg) p))
  pBσ : ∀ j d → T (j <ℕ m) → pickOr ρB (m + j) d ≡ pickOr σ j BI.junk
  pBσ j d p = trans (pickOr-++l (gen ++ₛ σ) hp (m + j) d (subst (λ z → T ((m + j) <ℕ z)) (sym lgσ) (<-plus m j m p)))
                    (trans (subst (λ z → pickOr (gen ++ₛ σ) (z + j) d ≡ pickOr σ j d) lg (pickOr-++r gen σ j d (in-m j p)))
                           (TCG.pick-in σ j d BI.junk (in-m j p)))
  pBh : ∀ j d → T (j <ℕ lenₛ hp) → pickOr ρB (m + m + j) d ≡ pickOr hp j BI.junk
  pBh j d p = trans (subst (λ z → pickOr ρB (z + j) d ≡ pickOr hp j d) lgσ (pickOr-++r (gen ++ₛ σ) hp j d p))
                    (TCG.pick-in hp j d BI.junk p)

  match0 : ∀ i → T (i <ℕ m) → lookup D i ≡ just ⋆ → T (i <ℕ BC.sorts D) →
           opTy 0 ρI (arr ⋆ (allXt D i) (bvar 0 i))
           ≡ opTy 0 ρB (cylTyK (BC.sorts D) (morD2 m) (bvar 0 i) (BC.entryTy D i))
  match0 i im l s rewrite TCG.cyl0 D i im l =
    cong₂ (arr ⋆) (trans (opTm-lc 0 ρI (allXt D i) (lcAllX i)) (sym (trans (pBg i (bvar 0 i) im) (TG.pick-sort D m i (bvar 0 i) im s))))
                  (trans (pIσ i (bvar 0 i) im) (sym (pBσ i (bvar 0 (m + i)) im)))

  private
    genOpAt : ∀ i → T (i <ℕ m) → (i <ℕ BC.sorts D) ≡ false → ∀ d → pickOr ρB i d ≡ BI.genOp D i
    genOpAt i im ns d = trans (pBg i d im) (trans (TG.pick-genPre D m i d im) eq)
      where
      eq : BI.genAtP D (BI.genPre D i) i ≡ BI.genOp D i
      eq rewrite ns = refl
    sortAt : ∀ j → T (j <ℕ m) → T (j <ℕ BC.sorts D) → ∀ d → pickOr ρB j d ≡ allXt D j
    sortAt j jm js d = trans (pBg j d jm) (TG.pick-sort D m j d jm js)

  matchK : ∀ i k κ → T (i <ℕ m) → T (k <ℕ m) → T (k <ℕ BC.sorts D) → (i <ℕ BC.sorts D) ≡ false →
           lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) → T (k <ℕ lenₛ hp) →
           opTy 0 ρI (arr (arr ⋆ (cst κ) (bvar 0 k))
                          (comp (lamOpK D i k κ) (arr ⋆ (cst κ) (allXt D k)) (bvar 0 k) (bvar 0 (o + k))) (bvar 0 i))
           ≡ opTy 0 ρB (cylTyK (BC.sorts D) (morD2 m) (bvar 0 i) (BC.entryTy D i))
  matchK i k κ im km ks ns l kh rewrite TCG.cylK D i k κ im km ks l =
    trans (cong₆ F (pIσ k _ km) (opTm-lc 0 ρI _ lcK) (opTm-lc 0 ρI _ (lcAllX k)) (pIσ k _ km) (pIh k _ kh) (pIσ i _ im))
          (sym (cong₆ F (pBσ k _ km) (trans (genOpAt i im ns _) (TG.genOp-K D i k κ ks l)) (sortAt k km ks _)
                        (pBσ k _ km) (pBh k _ kh) (pBσ i _ im)))
    where
    F : Tm → Tm → Tm → Tm → Tm → Tm → Ty
    F a b c d e g = arr (arr ⋆ (cst κ) a) (comp b (arr ⋆ (cst κ) c) d e) g
    lcK : T (lcTm? 0 (lamOpK D i k κ))
    lcK = subst T (sym eq) tt
      where
      eq : lcTm? 0 (lamOpK D i k κ) ≡ true
      eq rewrite T→≡ lc = refl

  matchC : ∀ i k c → T (i <ℕ m) → T (k <ℕ m) → T (k <ℕ BC.sorts D) → (i <ℕ BC.sorts D) ≡ false →
           lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) → T (k <ℕ lenₛ hp) →
           opTy 0 ρI (arr (arr ⋆ (var c) (bvar 0 k))
                          (comp (lamOpC D i k c) (arr ⋆ (var c) (allXt D k)) (bvar 0 k) (bvar 0 (o + k))) (bvar 0 i))
           ≡ opTy 0 ρB (cylTyK (BC.sorts D) (morD2 m) (bvar 0 i) (BC.entryTy D i))
  matchC i k c im km ks ns l kh rewrite TCG.cylC D i k c im km ks l =
    trans (cong₆ F (pIσ k _ km) (opTm-lc 0 ρI _ lcC) (opTm-lc 0 ρI _ (lcAllX k)) (pIσ k _ km) (pIh k _ kh) (pIσ i _ im))
          (sym (cong₆ F (pBσ k _ km) (trans (genOpAt i im ns _) (TG.genOp-C D i k c ks l)) (sortAt k km ks _)
                        (pBσ k _ km) (pBh k _ kh) (pBσ i _ im)))
    where
    F : Tm → Tm → Tm → Tm → Tm → Tm → Ty
    F a b c′ d e g = arr (arr ⋆ (var c) a) (comp b (arr ⋆ (var c) c′) d e) g
    lcC : T (lcTm? 0 (lamOpC D i k c))
    lcC = subst T (sym eq) tt
      where
      eq : lcTm? 0 (lamOpC D i k c) ≡ true
      eq rewrite T→≡ lc = refl

  matchS : ∀ i k j → T (i <ℕ m) → T (k <ℕ m) → T (j <ℕ m) → T (k <ℕ BC.sorts D) → T (j <ℕ BC.sorts D) →
           (i <ℕ BC.sorts D) ≡ false → lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
           T (k <ℕ lenₛ hp) → T (j <ℕ lenₛ hp) →
           opTy 0 ρI (arr (arr ⋆ (allXt D j) (bvar 0 k))
                          (comp (lamOpS D i k j) (arr ⋆ (allXt D j) (allXt D k)) (bvar 0 k) (bvar 0 (o + k)))
                          (comp (bvar 0 (o + j)) (arr ⋆ (allXt D j) (bvar 0 j)) (bvar 0 k) (bvar 0 i)))
           ≡ opTy 0 ρB (cylTyK (BC.sorts D) (morD2 m) (bvar 0 i) (BC.entryTy D i))
  matchS i k j im km jm ks js ns l kh jh rewrite TCG.cylS D i k j im km jm ks js l =
    trans (cong₈ (opTm-lc 0 ρI _ (lcAllX j)) (pIσ k _ km) (opTm-lc 0 ρI _ lcS) (opTm-lc 0 ρI _ (lcAllX k))
                 (pIh k _ kh) (pIh j _ jh) (pIσ j _ jm) (pIσ i _ im))
          (sym (cong₈ (sortAt j jm js _) (pBσ k _ km) (trans (genOpAt i im ns _) (TG.genOp-S D i k j ks js l)) (sortAt k km ks _)
                      (pBh k _ kh) (pBh j _ jh) (pBσ j _ jm) (pBσ i _ im)))
    where
    F : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Ty
    F a b c d e f g h = arr (arr ⋆ a b) (comp c (arr ⋆ a d) b e) (comp f (arr ⋆ a g) b h)
    cong₈ : ∀ {a a′ b b′ c c′ d d′ e e′ f f′ g g′ h h′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ →
            e ≡ e′ → f ≡ f′ → g ≡ g′ → h ≡ h′ → F a b c d e f g h ≡ F a′ b′ c′ d′ e′ f′ g′ h′
    cong₈ refl refl refl refl refl refl refl refl = refl
    lcS : T (lcTm? 0 (lamOpS D i k j))
    lcS = subst T (sym eq) tt
      where
      eq : lcTm? 0 (lamOpS D i k j) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc D lc) | lc-bvPre 1 m tt = refl
