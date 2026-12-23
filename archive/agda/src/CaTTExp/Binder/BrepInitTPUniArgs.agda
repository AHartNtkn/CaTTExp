------------------------------------------------------------------------
-- S52(b4), uni: the type-preservation case of INIT's uni former.
--
-- Main result: UniCase.uni-tp. For a sort y and a binder-free context,
-- with Δ map-only, binder-free, locally closed and covered by the entry
-- kinds (IShape on the INIT side, BrepInitTPGen's Ent on the BREP side),
-- the translated arguments typed against tr (Δ ⧺ morTel Δ |Δ| ⧺
-- morTel Δ 2|Δ|) give tr (bnd uni y Δ ts) = j2 the translated uni type.
--
-- On the way: INIT's model-morphism telescope morTel Δ o, translated,
-- matches BREP's cone telescope morPre2 Δ |Δ| (CohConstruction) entry
-- by entry (Match, EntryMatch).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; recY; uni; module Construction)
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
open import CaTTExp.Binder.BrepInitTPRecY β shape triBF lawEtaLF triFF lawBetaLF uY using (pick-ηPre; pick-bvPre; genOp-K; genOp-C; genOp-S; lc-trTel)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY using (⧺-tr)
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
  rewrite e
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | ins | T→≡ ks | genOp-K Δ i k κ e ks = refl

tr-morC : ∀ Δ o i k c → I.lookup Δ i ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → (i <ℕ IC.sorts Δ) ≡ false → T (i <ℕ I.len Δ) → T (k <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i)
          ≡ arr (arr ⋆ (var c) (bvar 0 k))
                (comp (lamOpC (trCtx Δ) i k c) (arr ⋆ (var c) (allXt (trCtx Δ) k)) (bvar 0 k) (bvar 0 (o + k)))
                (bvar 0 i)
tr-morC Δ o i k c e ks ins il kl
  rewrite e
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | ins | T→≡ ks | genOp-C Δ i k c e ks = refl

tr-morS : ∀ Δ o i k j → I.lookup Δ i ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) →
          T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) → (i <ℕ IC.sorts Δ) ≡ false →
          T (i <ℕ I.len Δ) → T (k <ℕ I.len Δ) → T (j <ℕ I.len Δ) →
          trTy (IC.morEntry Δ o i)
          ≡ arr (arr ⋆ (allXt (trCtx Δ) j) (bvar 0 k))
                (comp (lamOpS (trCtx Δ) i k j) (arr ⋆ (allXt (trCtx Δ) j) (allXt (trCtx Δ) k)) (bvar 0 k) (bvar 0 (o + k)))
                (comp (bvar 0 (o + j)) (arr ⋆ (allXt (trCtx Δ) j) (bvar 0 j)) (bvar 0 k) (bvar 0 i))
tr-morS Δ o i k j e ks js ins il kl jl
  rewrite e
        | pick-ηPre Δ (I.len Δ) i (I.bvar 0 i) il | pick-ηPre Δ (I.len Δ) k (I.bvar 0 k) kl
        | pick-ηPre Δ (I.len Δ) j (I.bvar 0 j) jl
        | pick-bvPre (I.len Δ) k (I.bvar 0 k) kl | pick-bvPre (I.len Δ) i (I.bvar 0 i) il
        | pick-bvPre (I.len Δ) j (I.bvar 0 j) jl
        | ins | T→≡ ks | T→≡ js | genOp-S Δ i k j e ks js | len-tr Δ = refl

------------------------------------------------------------------------
-- Opened, each translated entry is the corresponding entry of BREP's
-- cone telescope morPre2 D |D| (CohConstruction's cylinder over
-- morD2): INIT's entry opened at σ ++ X ++ hp (X the arguments between
-- the model and this morphism block) equals morPre2's opened at
-- genModel ++ σ ++ hp.

import CaTTExp.Binder.BrepInitTPGen cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) triBF lawEtaLF triFF lawBetaLF as TG
import CaTTExp.Binder.BrepInitTPConeArgs cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) triBF lawEtaLF triFF lawBetaLF as TCG
open import CaTTExp.Binder.BrepInitTPConeAt cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) using (pickOr-++l; pickOr-++r)
open import CaTTExp.Binder.SyntaxLemmas K CF using (lenₛ-++; <-+; opTm-lc; ∧T; <-self)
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

------------------------------------------------------------------------
-- The four entry kinds of a map-only INIT telescope (INIT-side
-- lookups), and the opened entry match for every entry.

data IShape (Δ : I.Ctx) (i : Nat) : Set where
  iSort : I.lookup Δ i ≡ just I.⋆ → T (i <ℕ IC.sorts Δ) → IShape Δ i
  iCst  : ∀ k κ → (i <ℕ IC.sorts Δ) ≡ false → T (k <ℕ i) → T (k <ℕ IC.sorts Δ) → I.lookup Δ k ≡ just I.⋆ →
          I.lookup Δ i ≡ just (I.arr I.⋆ (I.cst κ) (I.bvar 0 k)) → IShape Δ i
  iPar  : ∀ k c → (i <ℕ IC.sorts Δ) ≡ false → T (k <ℕ i) → T (k <ℕ IC.sorts Δ) → I.lookup Δ k ≡ just I.⋆ →
          I.lookup Δ i ≡ just (I.arr I.⋆ (I.var c) (I.bvar 0 k)) → IShape Δ i
  iSrt  : ∀ k j → (i <ℕ IC.sorts Δ) ≡ false → T (k <ℕ i) → T (j <ℕ i) → T (k <ℕ IC.sorts Δ) → T (j <ℕ IC.sorts Δ) →
          I.lookup Δ k ≡ just I.⋆ → I.lookup Δ j ≡ just I.⋆ →
          I.lookup Δ i ≡ just (I.arr I.⋆ (I.bvar 0 j) (I.bvar 0 k)) → IShape Δ i

module EntryMatch (Δ : I.Ctx) (lc : T (lcTel? 1 (trCtx Δ))) (σ X : Sub) (lσ : lenₛ σ ≡ len (trCtx Δ)) where
  private
    D = trCtx Δ
    m = len D
    lD : m ≡ I.len Δ
    lD = len-tr Δ
    toM : ∀ j → T (j <ℕ I.len Δ) → T (j <ℕ m)
    toM j p = subst (λ z → T (j <ℕ z)) (sym lD) p
    toS : ∀ j → T (j <ℕ IC.sorts Δ) → T (j <ℕ BC.sorts D)
    toS j p = subst (λ z → T (j <ℕ z)) (sym (sorts-tr Δ)) p
    toNS : ∀ j → (j <ℕ IC.sorts Δ) ≡ false → (j <ℕ BC.sorts D) ≡ false
    toNS j p = trans (cong (j <ℕ_) (sorts-tr Δ)) p
    lkB : ∀ j s → I.lookup Δ j ≡ just s → lookup D j ≡ just (trTy s)
    lkB j s e = trans (lookup-tr Δ j) (cong (mapM trTy) e)
    <h : ∀ {hp i} j → lenₛ hp ≡ i → T (j <ℕ i) → T (j <ℕ lenₛ hp)
    <h j e p = subst (λ z → T (j <ℕ z)) (sym e) p

  entry-match : ∀ hp i → lenₛ hp ≡ i → T (i <ℕ I.len Δ) → IShape Δ i →
                opTy 0 (σ ++ₛ X ++ₛ hp) (trTy (IC.morEntry Δ (lenₛ (σ ++ₛ X)) i))
                ≡ opTy 0 (BI.genModel D ++ₛ σ ++ₛ hp) (cylTyK (BC.sorts D) (morD2 m) (bvar 0 i) (BC.entryTy D i))
  entry-match hp i eh il (iSort l s) =
    trans (cong (opTy 0 (σ ++ₛ X ++ₛ hp)) (tr-mor0 Δ _ i l s il))
          (M.match0 i (toM i il) (lkB i I.⋆ l) (toS i s))
    where module M = Match D lc σ X hp lσ
  entry-match hp i eh il (iCst k κ ns ki ks lk l) =
    trans (cong (opTy 0 (σ ++ₛ X ++ₛ hp)) (tr-morK Δ _ i k κ l ks ns il kl))
          (M.matchK i k κ (toM i il) (toM k kl) (toS k ks) (toNS i ns) (lkB i _ l) (<h k eh ki))
    where module M = Match D lc σ X hp lσ
          kl = <-trans k i (I.len Δ) ki il
  entry-match hp i eh il (iPar k c ns ki ks lk l) =
    trans (cong (opTy 0 (σ ++ₛ X ++ₛ hp)) (tr-morC Δ _ i k c l ks ns il kl))
          (M.matchC i k c (toM i il) (toM k kl) (toS k ks) (toNS i ns) (lkB i _ l) (<h k eh ki))
    where module M = Match D lc σ X hp lσ
          kl = <-trans k i (I.len Δ) ki il
  entry-match hp i eh il (iSrt k j ns ki ji ks js lk lj l) =
    trans (cong (opTy 0 (σ ++ₛ X ++ₛ hp)) (tr-morS Δ _ i k j l ks js ns il kl jl))
          (M.matchS i k j (toM i il) (toM k kl) (toM j jl) (toS k ks) (toS j js) (toNS i ns) (lkB i _ l)
             (<h k eh ki) (<h j eh ji))
    where module M = Match D lc σ X hp lσ
          kl = <-trans k i (I.len Δ) ki il
          jl = <-trans j i (I.len Δ) ji il

------------------------------------------------------------------------
-- uni's case of type preservation (sort y, map-only Δ covered by
-- BrepInitTPGen's entry kinds): the translated arguments, typed against
-- the translated telescope Δ ⧺ morTel Δ |Δ| ⧺ morTel Δ 2|Δ|, give J2's
-- hypotheses, and J2's type h_y ⇒ h′_y is tr of INIT's uni type.

module UniCase
  (side : Signature.Ctx (cohSig cbase shape) → Signature.Ty (cohSig cbase shape) →
          Signature.Tm (cohSig cbase shape) → Signature.Tm (cohSig cbase shape) → Bool)
  (mark : Signature.Ctx (cohSig cbase shape) → BM.Mark → Signature.Tm (cohSig cbase shape) → Bool)
  where
  open Signature (cohSig cbase shape) using (_==Ctx_; _==Tm_)
  open import CaTTExp.Binder.TypingWith (cohSig cbase shape) side mark
  open CohConstruction K _==K_ ==K-sound top? shape using (shapeOK; ncells; cellTy; shiftTel; morPre2)
  open import CaTTExp.Binder.Laws (cohSig cbase shape) using (Closed)
  import CaTTExp.Binder.BrepInitTPRen (cohSig cbase shape) side mark as R
  open import CaTTExp.Binder.PureEmbed (cohSig cbase shape) side mark using (SidePure)
  import CaTTExp.Binder.BrepInitTPGen cbase shape side mark triBF lawEtaLF triFF lawBetaLF as TGs
  import CaTTExp.Binder.BrepInitTPConeArgs cbase shape side mark triBF lawEtaLF triFF lawBetaLF as TCs
  import CaTTExp.Binder.BrepInitTPUniChain cbase shape side mark triBF lawEtaLF triFF lawBetaLF as TUC
  open import CaTTExp.Binder.BrepInitTPConeAt cbase shape side mark using (coneArgs)
  open import CaTTExp.Binder.BrepInitTP cbase shape side mark using (prefix-wf)

  -- Splitting typed arguments along an appended telescope.
  args-split : ∀ {G τ} Θ Ξ → G ⊢args τ ∶ (Θ ⧺ Ξ) →
               Σ Sub λ τ₁ → Σ Sub λ τ₂ → (τ ≡ τ₁ ++ₛ τ₂) × (G ⊢args τ₁ ∶ Θ) × (lenₛ τ₂ ≡ len Ξ)
  args-split {τ = τ} Θ ε a = τ , ⟨⟩ , refl , a , refl
  args-split {τ = τ ,ₛ t} Θ (Ξ ▸[ ms ] A) (,-a s d mk) =
    let (τ₁ , τ₂ , eq , a₁ , l) = args-split Θ Ξ s in τ₁ , (τ₂ ,ₛ t) , cong (_,ₛ t) eq , a₁ , cong suc l

  module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
           (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
           {Γ′ : Ctx} {Δ : I.Ctx} (lcI : T (lcTel? 1 (trCtx Δ)))
           (nΓ : T (R.nbCtx Γ′)) (nD : T (R.nbCtx (trCtx Δ))) (e : (trCtx Δ ==Ctx trCtx Δ) ≡ true)
           (sc : T (scTel? (len Γ′) (trCtx Δ))) (wf : (Γ′ ⧺ openTel (len Γ′) (trCtx Δ)) ⊢ctx)
           (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (BC.positive (trCtx Δ)))
           (ish : ∀ i → T (i <ℕ I.len Δ) → IShape Δ i)
           (ents : ∀ i {A} → lookup (trCtx Δ) i ≡ just A → TGs.Ent Γ′ (trCtx Δ) i) (nm : T (TGs.noMarks (trCtx Δ))) where

    private
      D = trCtx Δ
      m = len D
      gen = BI.genModel D
      lD : m ≡ I.len Δ
      lD = len-tr Δ
      wΓ : Γ′ ⊢ctx
      wΓ = prefix-wf Γ′ (openTel (len Γ′) D) wf

    module Blocks {σ : Sub} (aσ : Γ′ ⊢args σ ∶ D) where
      private
        lσ : lenₛ σ ≡ m
        lσ = TCs.args-len′ aσ
        module CA = TCs.At closed sp mren selfm cell0 {Γ′} {D} nΓ nD e sc lcI wf sh nc pos ents nm ε wΓ aσ

      -- One morphism block, after σ ++ X typed against Θ₀.
      conv : ∀ (X : Sub) Θ₀ hp → T (lenₛ hp <ℕ suc m) →
             Γ′ ⊢args (σ ++ₛ X ++ₛ hp) ∶ (Θ₀ ⧺ trCtx (IC.morPre Δ (lenₛ (σ ++ₛ X)) (lenₛ hp))) →
             Γ′ ⊢args (gen ++ₛ σ ++ₛ hp) ∶ (D ⧺ shiftTel m D ⧺ morPre2 D (lenₛ hp))
      conv X Θ₀ ⟨⟩       _ _ = CA.shiftArgs aσ ε refl
      conv X Θ₀ (hp ,ₛ t) p (,-a s dt _) =
        ,-a (conv X Θ₀ hp (<-trans (lenₛ hp) (suc (lenₛ hp)) (suc m) (<-self (lenₛ hp)) p) s)
            (subst (Γ′ ⊢tm t ∶_) (EM.entry-match hp (lenₛ hp) refl il (ish (lenₛ hp) il)) dt) tt
        where
        module EM = EntryMatch Δ lcI σ X lσ
        il : T (lenₛ hp <ℕ I.len Δ)
        il = subst (λ z → T (lenₛ hp <ℕ z)) lD p

      -- The component of the block at a sort entry k : L → σ_k.
      compAt : ∀ (X : Sub) Θ₀ hp → T (lenₛ hp <ℕ suc m) →
               Γ′ ⊢args (σ ++ₛ X ++ₛ hp) ∶ (Θ₀ ⧺ trCtx (IC.morPre Δ (lenₛ (σ ++ₛ X)) (lenₛ hp))) →
               ∀ k → T (k <ℕ lenₛ hp) → I.lookup Δ k ≡ just I.⋆ → T (k <ℕ IC.sorts Δ) →
               Γ′ ⊢tm pickOr hp k BI.junk ∶ arr ⋆ (allXt D k) (pickOr σ k BI.junk)
      compAt X Θ₀ ⟨⟩ _ _ k () _ _
      compAt X Θ₀ (hp ,ₛ t) p (,-a s dt _) k kp lk ks with k ==ℕ lenₛ hp in eq
      ... | true rewrite ==→≡ k (lenₛ hp) eq =
        subst (Γ′ ⊢tm t ∶_) (trans (EM.entry-match hp (lenₛ hp) refl il (ish (lenₛ hp) il)) at0) dt
        where
        module EM = EntryMatch Δ lcI σ X lσ
        il : T (lenₛ hp <ℕ I.len Δ)
        il = subst (λ z → T (lenₛ hp <ℕ z)) lD p
        im : T (lenₛ hp <ℕ m)
        im = p
        lkD : lookup D (lenₛ hp) ≡ just ⋆
        lkD = trans (lookup-tr Δ (lenₛ hp)) (cong (mapM trTy) lk)
        at0 : opTy 0 (gen ++ₛ σ ++ₛ hp) (cylTyK (BC.sorts D) (morD2 m) (bvar 0 (lenₛ hp)) (BC.entryTy D (lenₛ hp)))
              ≡ arr ⋆ (allXt D (lenₛ hp)) (pickOr σ (lenₛ hp) BI.junk)
        at0 = trans (sym (MM.match0 (lenₛ hp) im lkD (subst (λ z → T (lenₛ hp <ℕ z)) (sym (sorts-tr Δ)) ks)))
                    (cong₂ (arr ⋆) (opTm-lc 0 _ (allXt D (lenₛ hp)) (∧T (∧T lcI tt) tt)) (MM.pIσ (lenₛ hp) _ im))
          where module MM = Match D lcI σ X hp lσ
      ... | false = compAt X Θ₀ hp (<-trans (lenₛ hp) (suc (lenₛ hp)) (suc m) (<-self (lenₛ hp)) p) s k
                      (<suc-≢ k (lenₛ hp) kp eq) lk ks

    -- The length of INIT's morphism telescope.
    len-morPre : ∀ o n → len (trCtx (IC.morPre Δ o n)) ≡ n
    len-morPre o zero    = refl
    len-morPre o (suc n) = cong suc (len-morPre o n)

    module _ {y : Nat} (yl : T (y <ℕ I.len Δ)) (ys : T (y <ℕ IC.sorts Δ)) (lky : I.lookup Δ y ≡ just I.⋆)
             (lcΔ : T (I.lcTel? 1 Δ))
             (eg : (BI.πg D y ==Tm BI.πg D y) ≡ true) (egX : (BI.gX D y ==Tm BI.gX D y) ≡ true)
             (eπ : (BI.πX D y ==Tm BI.πX D y) ≡ true)
             (ec : (BI.cX D y ==Tm BI.cX D y) ≡ true) (ecI : (BI.cXI D y ==Tm BI.cXI D y) ≡ true) where

      uni-tp : ∀ {ts} → Γ′ ⊢args trSub ts ∶ trCtx (IC.args uni y Δ) →
               Γ′ ⊢tm trTm (I.bnd uni y Δ ts) ∶ trTy (I.opTy 0 ts (IC.res uni y Δ))
      uni-tp {ts} as = subst (Γ′ ⊢tm trTm (I.bnd uni y Δ ts) ∶_) (sym resEq)
                          (subst (Γ′ ⊢tm_∶ arr (arr ⋆ (allXt D y) (pickOr σ y BI.junk)) (pickOr h y BI.junk) (pickOr h′ y BI.junk))
                                 (sym (cong (BI.j2 D y) eqT)) J2.j2-wf)
        where
        n = I.len Δ
        M₁ = trCtx (IC.morTel Δ n)
        M₂ = trCtx (IC.morTel Δ (n + n))
        as′ : Γ′ ⊢args trSub ts ∶ ((D ⧺ M₁) ⧺ M₂)
        as′ = subst (Γ′ ⊢args trSub ts ∶_)
                (trans (⧺-tr (Δ I.⧺ IC.morTel Δ n) (IC.morTel Δ (n + n))) (cong (_⧺ M₂) (⧺-tr Δ (IC.morTel Δ n)))) as
        sp₂ = args-split (D ⧺ M₁) M₂ as′
        τ₁₂ = fst sp₂
        h′ = fst (snd sp₂)
        eq₁ = fst (snd (snd sp₂))
        a₁₂ = fst (snd (snd (snd sp₂)))
        lh′₀ = snd (snd (snd (snd sp₂)))
        sp₁ = args-split D M₁ a₁₂
        σ = fst sp₁
        h = fst (snd sp₁)
        eq₂ = fst (snd (snd sp₁))
        aσ = fst (snd (snd (snd sp₁)))
        lh₀ = snd (snd (snd (snd sp₁)))
        eqT : trSub ts ≡ σ ++ₛ h ++ₛ h′
        eqT = trans eq₁ (cong (_++ₛ h′) eq₂)
        lσ : lenₛ σ ≡ m
        lσ = TCs.args-len′ aσ
        lσn : lenₛ σ ≡ n
        lσn = trans lσ lD
        lhn : lenₛ h ≡ n
        lhn = trans lh₀ (len-morPre n n)
        lh′n : lenₛ h′ ≡ n
        lh′n = trans lh′₀ (len-morPre (n + n) n)
        lσh : lenₛ (σ ++ₛ h) ≡ n + n
        lσh = trans (lenₛ-++ σ h) (cong₂ _+_ lσn lhn)
        toM : lenₛ h ≡ m
        toM = trans lhn (sym lD)
        toM′ : lenₛ h′ ≡ m
        toM′ = trans lh′n (sym lD)
        a₁₂′ : Γ′ ⊢args (σ ++ₛ ⟨⟩ ++ₛ h) ∶ (D ⧺ trCtx (IC.morPre Δ (lenₛ (σ ++ₛ ⟨⟩)) (lenₛ h)))
        a₁₂′ = subst (λ τ → Γ′ ⊢args τ ∶ (D ⧺ trCtx (IC.morPre Δ (lenₛ σ) (lenₛ h)))) eq₂
                 (subst (λ o → Γ′ ⊢args τ₁₂ ∶ (D ⧺ trCtx (IC.morPre Δ o (lenₛ h)))) (sym lσn)
                   (subst (λ c → Γ′ ⊢args τ₁₂ ∶ (D ⧺ trCtx (IC.morPre Δ n c))) (sym lhn) a₁₂))
        as″ : Γ′ ⊢args (σ ++ₛ h ++ₛ h′) ∶ ((D ⧺ M₁) ⧺ trCtx (IC.morPre Δ (lenₛ (σ ++ₛ h)) (lenₛ h′)))
        as″ = subst (λ τ → Γ′ ⊢args τ ∶ ((D ⧺ M₁) ⧺ trCtx (IC.morPre Δ (lenₛ (σ ++ₛ h)) (lenₛ h′)))) eqT
                (subst (λ o → Γ′ ⊢args trSub ts ∶ ((D ⧺ M₁) ⧺ trCtx (IC.morPre Δ o (lenₛ h′)))) (sym lσh)
                  (subst (λ c → Γ′ ⊢args trSub ts ∶ ((D ⧺ M₁) ⧺ trCtx (IC.morPre Δ (n + n) c))) (sym lh′n) as′))
        module B = Blocks aσ
        hm : T (lenₛ h <ℕ suc m)
        hm = subst (λ z → T (z <ℕ suc m)) (sym toM) (<-self m)
        hm′ : T (lenₛ h′ <ℕ suc m)
        hm′ = subst (λ z → T (z <ℕ suc m)) (sym toM′) (<-self m)
        ah : Γ′ ⊢args (gen ++ₛ σ ++ₛ h) ∶ coneArgs D
        ah = subst (λ c → Γ′ ⊢args (gen ++ₛ σ ++ₛ h) ∶ (D ⧺ shiftTel m D ⧺ morPre2 D c)) toM (B.conv ⟨⟩ D h hm a₁₂′)
        ah′ : Γ′ ⊢args (gen ++ₛ σ ++ₛ h′) ∶ coneArgs D
        ah′ = subst (λ c → Γ′ ⊢args (gen ++ₛ σ ++ₛ h′) ∶ (D ⧺ shiftTel m D ⧺ morPre2 D c)) toM′ (B.conv h (D ⧺ M₁) h′ hm′ as″)
        yh : T (y <ℕ lenₛ h)
        yh = subst (λ z → T (y <ℕ z)) (sym lhn) yl
        yh′ : T (y <ℕ lenₛ h′)
        yh′ = subst (λ z → T (y <ℕ z)) (sym lh′n) yl
        ym : T (y <ℕ m)
        ym = subst (λ z → T (y <ℕ z)) (sym lD) yl
        ysD : T (y <ℕ BC.sorts D)
        ysD = subst (λ z → T (y <ℕ z)) (sym (sorts-tr Δ)) ys
        lkD : lookup D y ≡ just ⋆
        lkD = trans (lookup-tr Δ y) (cong (mapM trTy) lky)
        module C = TUC.Chains closed sp mren selfm cell0 {Γ′} {D} nΓ nD e sc lcI wf sh nc pos ents nm {y} ym ysD lkD eg egX eπ ec ecI
        module J2 = C.J2At {σ} {h} {h′} aσ toM toM′ ah ah′
                      (B.compAt ⟨⟩ D h hm a₁₂′ y yh lky ys) (B.compAt h (D ⧺ M₁) h′ hm′ as″ y yh′ lky ys)
        -- the result type
        pσ : pickOr (σ ++ₛ h ++ₛ h′) y (bvar 0 y) ≡ pickOr σ y BI.junk
        pσ = trans (pickOr-++l (σ ++ₛ h) h′ y _ (subst (λ z → T (y <ℕ z)) (sym (lenₛ-++ σ h)) (<-+ y (lenₛ σ) (lenₛ h) yσ)))
                   (trans (pickOr-++l σ h y _ yσ) (TCG.pick-in σ y _ BI.junk yσ))
          where yσ = subst (λ z → T (y <ℕ z)) (sym lσn) yl
        ph : pickOr (σ ++ₛ h ++ₛ h′) (n + y) (bvar 0 (n + y)) ≡ pickOr h y BI.junk
        ph = trans (pickOr-++l (σ ++ₛ h) h′ (n + y) _ (subst (λ z → T ((n + y) <ℕ z)) (sym lσh) (<-plus n y n yl)))
                   (trans (subst (λ o → pickOr (σ ++ₛ h) (o + y) (bvar 0 (n + y)) ≡ pickOr h y (bvar 0 (n + y))) lσn
                             (pickOr-++r σ h y _ yh))
                          (TCG.pick-in h y _ BI.junk yh))
        ph′ : pickOr (σ ++ₛ h ++ₛ h′) (n + n + y) (bvar 0 (n + n + y)) ≡ pickOr h′ y BI.junk
        ph′ = trans (subst (λ o → pickOr (σ ++ₛ h ++ₛ h′) (o + y) (bvar 0 (n + n + y)) ≡ pickOr h′ y (bvar 0 (n + n + y))) lσh
                       (pickOr-++r (σ ++ₛ h) h′ y _ yh′))
                    (TCG.pick-in h′ y _ BI.junk yh′)
        oμ : I.opTel 1 (I.shSub 0 ts) Δ ≡ Δ
        oμ = IL.opTel-lc 1 (I.shSub 0 ts) Δ lcΔ
        resEq : trTy (I.opTy 0 ts (IC.res uni y Δ))
                ≡ arr (arr ⋆ (allXt D y) (pickOr σ y BI.junk)) (pickOr h y BI.junk) (pickOr h′ y BI.junk)
        resEq rewrite oμ | pickOr-tr ts y (I.bvar 0 y) | pickOr-tr ts (n + y) (I.bvar 0 (n + y))
                    | pickOr-tr ts (n + n + y) (I.bvar 0 (n + n + y)) =
          trans (cong (λ τ → arr (arr ⋆ (allXt D y) (pickOr τ y (bvar 0 y))) (pickOr τ (n + y) (bvar 0 (n + y)))
                                 (pickOr τ (n + n + y) (bvar 0 (n + n + y)))) eqT)
                (cong₃′ pσ ph ph′)
          where
          cong₃′ : ∀ {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ →
                   arr (arr ⋆ (allXt D y) a) b c ≡ arr (arr ⋆ (allXt D y) a′) b′ c′
          cong₃′ refl refl refl = refl
