------------------------------------------------------------------------
-- S52(b4) step 2 (notes/brep-type-preservation.md): the binder rule of
-- type preservation, one lemma per INIT former, as typing derivations
-- of CaTTExp.Binder.TypingWith over BREP with BrepCoh (`cohSig`), for
-- any base, cone shape, coh side condition and mark judgment.
--
-- This file: μ ↦ ∀Δ.X_k (`allX`). The lemma is stated at the BREP
-- level: its hypotheses are facts about the translated telescope
-- (positivity, k a sort, the opened telescope well-formed). Deriving
-- them from INIT's premises (tr preserves positivity and context
-- formation) is the structural part of TP, not done here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTP
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (parts; Parts; boundOK; shapeOK; tag; srcK; okBaseK; posFromK; positiveK; invSrcK; sortFreeK; invTyK; invOKK)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; entryTy; srcOK; okBase; posFrom; mTm; marksOKAt; invOK; hdrOK; invSrc; invEnd; freeSort; srt; isTop?; hasInv; base)

------------------------------------------------------------------------
-- Opening and lookup.

==ℕ-refl′ : ∀ n → (n ==ℕ n) ≡ true
==ℕ-refl′ zero    = refl
==ℕ-refl′ (suc n) = ==ℕ-refl′ n

==-+ : ∀ a k j → (a + k ==ℕ a + j) ≡ (k ==ℕ j)
==-+ zero    k j = refl
==-+ (suc a) k j = ==-+ a k j

pickOr-fresh : ∀ n m k t → T (k <ℕ m) → pickOr (fresh n m) k t ≡ var (n + k)
pickOr-fresh n zero    k t ()
pickOr-fresh n (suc m) k t p rewrite lenₛ-fresh n m with k ==ℕ m in e
... | true  rewrite ==ℕ-sound k m (subst T (sym e) tt) = refl
... | false = pickOr-fresh n m k t (<suc-≢ k m p e)

-- A sort entry of Δ (type ⋆) is a variable of type ⋆ once Δ is opened
-- after Γ.
lookup-open : ∀ Γ Δ k → T (k <ℕ len Δ) → lookup Δ k ≡ just ⋆ →
              lookup (Γ ⧺ openTel (len Γ) Δ) (len Γ + k) ≡ just ⋆
lookup-open Γ ε             k () _
lookup-open Γ (Δ ▸[ ms ] A) k p q
  rewrite len-⧺ Γ (openTel (len Γ) Δ) | len-openTel (len Γ) Δ | ==-+ (len Γ) k (len Δ)
  with k ==ℕ len Δ in e
... | true  with q
...   | refl = refl
lookup-open Γ (Δ ▸[ ms ] A) k p q | false = lookup-open Γ Δ k (<suc-≢ k (len Δ) p e) q

-- A prefix of a well-formed context is well-formed.
prefix-wf : ∀ Γ Ξ → (Γ ⧺ Ξ) ⊢ctx → Γ ⊢ctx
prefix-wf Γ ε             w            = w
prefix-wf Γ (Ξ ▸[ ms ] A) (▸-wf w _)   = prefix-wf Γ Ξ w

------------------------------------------------------------------------
-- μ ↦ ∀Δ.X_k: the term allX Δ k of CaTTExp.Binder.BrepInit (by
-- definition allTm pt (θtel Δ k), with BrepCoh's injection `old`).

allXt : Ctx → Nat → Tm
allXt Δ k = bnd (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ⟨⟩

-- BREP's positivity check (finite-limit sources, S77(k)) accepts every
-- INIT-positive telescope: at BrepCoh no former proposes a limit
-- source, and an INIT source is a sort or free of Δ.
private
  ∨-l′ : ∀ {a c} → T a → T (a ∨ c)
  ∨-l′ {true} _ = tt
  ∨-map : ∀ {a b c} → (T b → T c) → T (a ∨ b) → T (a ∨ c)
  ∨-map {true}  f _ = tt
  ∨-map {false} f p = f p

srcOK-K : ∀ m S → T (srcOK m S) → T (srcK 0 m S)
srcOK-K m (var _)          p = tt
srcOK-K m (bvar zero j)    p with j <ℕ m
... | true  = tt
... | false = p
srcOK-K m (bvar (suc e) j) p = tt
srcOK-K m (coh Q B σ)      p = ∨-l′ {not (mTm 0 (coh Q B σ))} p
srcOK-K m (cst _)          p = tt
srcOK-K m (bnd b zero Tl ⟨⟩) p = ∨-l′ {not (mTm 0 (bnd b zero Tl ⟨⟩))} p
srcOK-K m (bnd b zero Tl (σ ,ₛ t)) p = ∨-l′ {not (mTm 0 (bnd b zero Tl (σ ,ₛ t)))} p
srcOK-K m (bnd b (suc y) Tl σ) p = ∨-l′ {not (mTm 0 (bnd b (suc y) Tl σ))} p

okBase-K : ∀ m B → T (okBase m B) → T (okBaseK m B)
okBase-K m (just (S , T′)) p = let (a , b) = T∧ {srcOK m S} p in ∧T (srcOK-K m S a) b

-- INIT's inv-source condition implies BREP's (which adds finite limits).
freeSort-K : ∀ m Δ t → T (freeSort m Δ (srt m t)) → T (sortFreeK 0 m Δ t)
freeSort-K m Δ (bvar zero j) p with j <ℕ m
... | true  = p
... | false = p
freeSort-K m Δ (bvar (suc _) _) ()
freeSort-K m Δ (var _) ()
freeSort-K m Δ (coh _ _ _) ()
freeSort-K m Δ (cst _) ()
freeSort-K m Δ (bnd _ _ _ _) ()

invEnd-K : ∀ m Δ t → T (invEnd m Δ t) → T (invSrcK 0 m Δ t)
invEnd-K m Δ t p = ∨-l′ {isTop? t ∨ sortFreeK 0 m Δ t} (∨-map {isTop? t} (freeSort-K m Δ t) p)

invOK-K : ∀ m Δ ms A → T (invOK m Δ ms A) → T (invOKK m Δ ms A)
invOK-K m Δ ms A = ∨-map {not (hasInv ms)} (go A)
  where
  go : ∀ A → T (invSrc m Δ A) → T (invTyK m Δ A)
  go ⋆ p = p
  go (arr ⋆ S T₀) p = let (a , b) = T∧ {invEnd m Δ S} p in ∧T (invEnd-K m Δ S a) (invEnd-K m Δ T₀ b)
  go (arr (arr _ _ _) _ _) p = p

posFrom-K : ∀ m Δ → T (posFrom m Δ) → T (posFromK m Δ)
posFrom-K m ε             _ = tt
posFrom-K m (Δ ▸[ ms ] A) p =
  let (a , q) = T∧ {posFrom m Δ} p ; (b , q′) = T∧ {marksOKAt m (len Δ) ms} q
      (e , c) = T∧ {invOK m Δ ms A ∧ hdrOK m Δ A} q′
      (e₁ , e₂) = T∧ {invOK m Δ ms A} e in
  ∧T (posFrom-K m Δ a) (∧T b (∧T (∧T (invOK-K m Δ ms A e₁) e₂) (∨-map (okBase-K m (base A)) c)))

boundOK-pos : ∀ Δ → T (positive Δ) → T (boundOK Δ)
boundOK-pos ε             _ = tt
boundOK-pos (Δ ▸[ ms ] A) p =
  let (a , b) = T∧ {(0 <ℕ sorts (Δ ▸[ ms ] A)) ∧ posFrom (sorts (Δ ▸[ ms ] A)) (Δ ▸[ ms ] A)} p
      (c , d) = T∧ {0 <ℕ sorts (Δ ▸[ ms ] A)} a in
  ∧T (∧T c (posFrom-K _ (Δ ▸[ ms ] A) d)) b

-- The side condition of ∀ at θtel Δ k.
allX-side : ∀ Δ k → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)))
allX-side Δ k sh pos km ks
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) tt)))
  where
  ∨-r : ∀ {a c} → T c → T (a ∨ c)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

-- ∀'s result type is ⋆.
allX-res : ∀ Δ k → opTy 0 ⟨⟩ (bres (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k))) ≡ ⋆
allX-res Δ k rewrite ==ℕ-refl′ k = refl

-- ∀ takes no arguments.
allX-args : ∀ Δ k → bargs (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ ε
allX-args Δ k rewrite ==ℕ-refl′ k = refl

-- The binder rule at μ: ∀Δ.X_k is an object.
allX-wf : ∀ {Γ Δ k} →
          T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
          (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
          T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
          lookup Δ k ≡ just ⋆ →
          Γ ⊢tm allXt Δ k ∶ ⋆
allX-wf {Γ} {Δ} {k} sc lc wf sh pos km ks lk =
  subst (Γ ⊢tm allXt Δ k ∶_) (allX-res Δ k) (bnd-wf {b = old (brep kAll pt)} {y = 0} {ts = ⟨⟩}
    (∧T sc tt) (∧T lc tt) wfθ (allX-side Δ k sh pos km ks) (subst (Γ ⊢args ⟨⟩ ∶_) (sym (allX-args Δ k)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

------------------------------------------------------------------------
-- rec ↦ π_σ: the leg legX Δ k σ of CaTTExp.Binder.BrepInit (by
-- definition legTm pt (θtel Δ k) 0 σ). Its type is the cone shape's
-- cell 0 at (X_k, ∀Δ.X_k), instantiated at σ; for coneShape that is
-- ∀Δ.X_k → σ_k.

legXt : Ctx → Nat → Sub → Tm
legXt Δ k σ = bnd (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) σ

open CohConstruction K _==K_ ==K-sound top? shape using (ncells; cellTy)

legX-side : ∀ Δ k → T (shapeOK pt) → T (0 <ℕ ncells pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)))
legX-side Δ k sh nc pos km ks
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) nc)))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

legX-args : ∀ Δ k → bargs (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ Δ
legX-args Δ k rewrite ==ℕ-refl′ k = refl

legX-res : ∀ Δ k → bres (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])
legX-res Δ k rewrite ==ℕ-refl′ k = refl

-- The binder rule at rec: the leg at a model σ of Δ.
legX-wf : ∀ {Γ Δ k σ} →
          T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
          (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
          T (shapeOK pt) → T (0 <ℕ ncells pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
          lookup Δ k ≡ just ⋆ →
          Γ ⊢args σ ∶ Δ →
          Γ ⊢tm legXt Δ k σ ∶ opTy 0 σ (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ []))
legX-wf {Γ} {Δ} {k} {σ} sc lc wf sh nc pos km ks lk as =
  subst (Γ ⊢tm legXt Δ k σ ∶_) (cong (opTy 0 σ) (legX-res Δ k)) (bnd-wf
    (∧T sc tt) (∧T lc tt) wfθ (legX-side Δ k sh nc pos km ks)
    (subst (Γ ⊢args σ ∶_) (sym (legX-args Δ k)) as))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

------------------------------------------------------------------------
-- allXt and legXt are BrepInit's allX and legX (BrepInit at BrepCoh's
-- syntax, injection `old`; its remaining parameters do not matter).

module AtBrepInit
  (triBF : Ctx → Sub → Tm) (lawEtaLF : Ctx → Tm)
  (triFF : Ctx → Sub → Tm) (lawBetaLF : Ctx → Sub → Tm) where
  import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
    triBF lawEtaLF triFF lawBetaLF as BI

  allX≡ : ∀ Δ k → BI.allX Δ k ≡ allXt Δ k
  allX≡ Δ k = refl

  legX≡ : ∀ Δ k σ → BI.legX Δ k σ ≡ legXt Δ k σ
  legX≡ Δ k σ = refl

------------------------------------------------------------------------
-- η at an operation y : C → X_k from an X-free source C (a variable c
-- of Γ, e.g. ℕ's z with C = ⊤ a parameter): Λ of the body o itself,
-- lamOp Δ y of CaTTExp.Binder.BrepInit (its telescope lamTel Δ y is
-- θtel Δ k ▸ tag ⋆ C ▸ tag (C → X_k) (bvar 0 y)). Typing it needs no
-- weakening: W = C and the body are variables. The sort-source case
-- (W = ∀Δ.X_j, body π_j ; o) needs the telescope reopened inside
-- itself, i.e. weakening (BinderLaws for BrepCoh, S52(b1′)).

open CohConstruction K _==K_ ==K-sound top? shape using (liftTy)

lamTelC : Ctx → Nat → Nat → Nat → Ctx
lamTelC Δ y k c = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ (var c) ▸ tag (arr ⋆ (var c) (bvar 0 k)) (bvar 0 y)

lamOpC : Ctx → Nat → Nat → Nat → Tm
lamOpC Δ y k c = bnd (old (brep kLam pt)) 0 (lamTelC Δ y k c) ⟨⟩

-- Opened entries of any type.
lookup-open′ : ∀ Γ Δ k A → T (k <ℕ len Δ) → lookup Δ k ≡ just A →
               lookup (Γ ⧺ openTel (len Γ) Δ) (len Γ + k) ≡ just (opTy 0 (fresh (len Γ) k) A)
lookup-open′ Γ ε             k A () _
lookup-open′ Γ (Δ ▸[ ms ] B) k A p q
  rewrite len-⧺ Γ (openTel (len Γ) Δ) | len-openTel (len Γ) Δ | ==-+ (len Γ) k (len Δ)
  with k ==ℕ len Δ in e
... | true  with q
...   | refl rewrite ==ℕ-sound k (len Δ) (subst T (sym e) tt) = refl
lookup-open′ Γ (Δ ▸[ ms ] B) k A p q | false = lookup-open′ Γ Δ k A (<suc-≢ k (len Δ) p e) q

-- Variables of Γ keep their types after an extension.
<-+′ : ∀ c a b → T (c <ℕ a) → (c ==ℕ a + b) ≡ false
<-+′ zero    (suc a) b _ = refl
<-+′ (suc c) (suc a) b p = <-+′ c a b p

lookup-pre : ∀ Γ Ξ c → T (c <ℕ len Γ) → lookup (Γ ⧺ Ξ) c ≡ lookup Γ c
lookup-pre Γ ε             c p = refl
lookup-pre Γ (Ξ ▸[ ms ] A) c p rewrite len-⧺ Γ Ξ | <-+′ c (len Γ) (len Ξ) p = lookup-pre Γ Ξ c p

<-ne : ∀ a b → T (a <ℕ b) → (a ==ℕ b) ≡ false
<-ne zero    (suc b) _ = refl
<-ne (suc a) (suc b) q = <-ne a b q

<-s : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
<-s zero    b       _ = tt
<-s (suc a) (suc b) p = <-s a b p

<-mono+ : ∀ k a b → T (k <ℕ a) → T (k <ℕ a + b)
<-mono+ zero    (suc a) b _ = tt
<-mono+ (suc k) (suc a) b p = <-mono+ k a b p

lamC-side : ∀ Δ y k c → T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kLam pt)) 0 (lamTelC Δ y k c))
lamC-side Δ y k c sh nc pos km ym ks rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c =
  ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km (∧T tt (∧T (∧T km ym) tt)))
    (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) (∧T (∧T (==ℕ-refl c) (==ℕ-refl k)) tt))))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

lamC-args : ∀ Δ y k c → ncells pt ≡ 1 → bargs (old (brep kLam pt)) 0 (lamTelC Δ y k c) ≡ ε
lamC-args Δ y k c nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c = refl

lamC-res : ∀ Δ y k c → ncells pt ≡ 1 →
           bres (old (brep kLam pt)) 0 (lamTelC Δ y k c) ≡ arr ⋆ (var c) (allXt Δ k)
lamC-res Δ y k c nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c = refl

-- The binder rule at η (X-free source): Λo : C → ∀Δ.X_k.
lamTelC-ctx : ∀ {Γ Δ y k c} →
            T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
            (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
            T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            lookup Δ k ≡ just ⋆ →
            lookup Δ y ≡ just (arr ⋆ (var c) (bvar 0 k)) →
            T (c <ℕ len Γ) → lookup Γ c ≡ just ⋆ →
            (Γ ⧺ openTel (len Γ) (lamTelC Δ y k c)) ⊢ctx
lamTelC-ctx {Γ} {Δ} {y} {k} {c} sc lc wf sh nc pos ky ym ks lk ly cΓ lc′ = wfL
  where
  n = len Γ
  m = len Δ
  km : T (k <ℕ m)
  km = <-trans′ k y m ky ym
    where
    <-trans′ : ∀ a b d → T (a <ℕ b) → T (b <ℕ d) → T (a <ℕ d)
    <-trans′ zero    (suc b) (suc d) _ _ = tt
    <-trans′ (suc a) (suc b) (suc d) p q = <-trans′ a b d p q
  c<₀ : T (c <ℕ n)
  c<₀ = cΓ
  Γ₀ = Γ ⧺ openTel n Δ
  vk vy C : Tm
  vk = var (n + k)
  vy = var (n + y)
  C  = var c
  Γ₁ = Γ₀ ▸ arr ⋆ vk vk
  Γ₂ = Γ₁ ▸ arr ⋆ C C
  ok-k : ∀ j → T (k <ℕ j) → opTm 0 (fresh n j) (bvar 0 k) ≡ vk
  ok-k j p = pickOr-fresh n j k (bvar 0 k) p
  vk-wf : Γ₀ ⊢tm vk ∶ ⋆
  vk-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wf₁ : Γ₁ ⊢ctx
  wf₁ = ▸-wf wf (arr-wf vk-wf vk-wf)
  C-wf₁ : Γ₁ ⊢tm C ∶ ⋆
  C-wf₁ = var-wf wf₁ (trans (lookup-pre Γ (openTel n Δ ▸ arr ⋆ vk vk) c cΓ) lc′)
  wf₂ : Γ₂ ⊢ctx
  wf₂ = ▸-wf wf₁ (arr-wf C-wf₁ C-wf₁)
  ly′ : lookup Γ₀ (n + y) ≡ just (arr ⋆ C vk)
  ly′ rewrite sym (ok-k y ky) = lookup-open′ Γ Δ y _ ym ly
  vy-wf : Γ₂ ⊢tm vy ∶ arr ⋆ C vk
  vy-wf = var-wf wf₂ (trans (lookup-pre-ext y ym) ly′)
    where
    lookup-pre-ext : ∀ j → T (j <ℕ m) → lookup Γ₂ (n + j) ≡ lookup Γ₀ (n + j)
    lookup-pre-ext j p rewrite len-⧺ Γ (openTel n Δ) | len-openTel n Δ
                             | ==-+ n j m | <-ne j m p | sym (+-suc n m) | ==-+ n j (suc m) | <-ne j (suc m) (<-s j m p) = refl
  E : (Γ ⧺ openTel n (lamTelC Δ y k c)) ≡ (Γ₂ ▸ arr (arr ⋆ C vk) vy vy)
  E = trans (cong (λ a → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ C C
                           ▸ opTy 0 (fresh n (suc (suc m))) (tag (arr ⋆ C (bvar 0 k)) (bvar 0 y)))
                  (ok-k m km))
            (cong₂ (λ a b → Γ₁ ▸ arr ⋆ C C ▸ arr (arr ⋆ C a) b b)
                   (ok-k (suc (suc m)) (<-s k (suc m) (<-s k m km)))
                   (pickOr-fresh n (suc (suc m)) y (bvar 0 y) (<-s y (suc m) (<-s y m ym))))
  wfL : (Γ ⧺ openTel n (lamTelC Δ y k c)) ⊢ctx
  wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf vy-wf vy-wf))


lamOpC-wf : ∀ {Γ Δ y k c} →
            T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
            (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
            T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            lookup Δ k ≡ just ⋆ →
            lookup Δ y ≡ just (arr ⋆ (var c) (bvar 0 k)) →
            T (c <ℕ len Γ) → lookup Γ c ≡ just ⋆ →
            Γ ⊢tm lamOpC Δ y k c ∶ opTy 0 ⟨⟩ (arr ⋆ (var c) (allXt Δ k))
lamOpC-wf {Γ} {Δ} {y} {k} {c} sc lc wf sh nc pos ky ym ks lk ly cΓ lc′ =
  subst (Γ ⊢tm lamOpC Δ y k c ∶_) (cong (opTy 0 ⟨⟩) (lamC-res Δ y k c nc)) (bnd-wf
    (∧T (∧T (∧T sc tt) (∧T cΓ cΓ)) (∧T (∧T cΓ tt) tt))
    (∧T (∧T (∧T lc tt) tt) tt)
    (lamTelC-ctx sc lc wf sh nc pos ky ym ks lk ly cΓ lc′) (lamC-side Δ y k c sh nc pos (<-trans k y (len Δ) ky ym) ym ks)
    (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamC-args Δ y k c nc)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))

------------------------------------------------------------------------
-- η at an operation y : C → X_k from a constant source C = cst κ of
-- type ⋆ (e.g. ℕ's z : ⊤ → X). As for a parameter source; a constant
-- is typed in every context, so again no weakening.

lamTelK : Ctx → Nat → Nat → K → Ctx
lamTelK Δ y k κ = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ (cst κ) ▸ tag (arr ⋆ (cst κ) (bvar 0 k)) (bvar 0 y)

lamOpK : Ctx → Nat → Nat → K → Tm
lamOpK Δ y k κ = bnd (old (brep kLam pt)) 0 (lamTelK Δ y k κ) ⟨⟩

lamK-side : ∀ Δ y k κ → (κ ==K κ) ≡ true → T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kLam pt)) 0 (lamTelK Δ y k κ))
lamK-side Δ y k κ Kr sh nc pos km ym ks rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr =
  ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km (∧T tt (∧T (∧T km ym) tt)))
    (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) (∧T (∧T (subst T (sym Kr) tt) (==ℕ-refl k)) tt))))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

lamK-args : ∀ Δ y k κ → (κ ==K κ) ≡ true → ncells pt ≡ 1 → bargs (old (brep kLam pt)) 0 (lamTelK Δ y k κ) ≡ ε
lamK-args Δ y k κ Kr nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr = refl

lamK-res : ∀ Δ y k κ → (κ ==K κ) ≡ true → ncells pt ≡ 1 →
           bres (old (brep kLam pt)) 0 (lamTelK Δ y k κ) ≡ arr ⋆ (cst κ) (allXt Δ k)
lamK-res Δ y k κ Kr nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr = refl

-- The binder rule at η (X-free source): Λo : C → ∀Δ.X_k.
lamTelK-ctx : ∀ {Γ Δ y k κ} →
            T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
            (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
            T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            lookup Δ k ≡ just ⋆ →
            lookup Δ y ≡ just (arr ⋆ (cst κ) (bvar 0 k)) →
            (κ ==K κ) ≡ true → Valid κ → ty κ ≡ ⋆ →
            (Γ ⧺ openTel (len Γ) (lamTelK Δ y k κ)) ⊢ctx
lamTelK-ctx {Γ} {Δ} {y} {k} {κ} sc lc wf sh nc pos ky ym ks lk ly Kr vκ tyκ = wfL
  where
  n = len Γ
  m = len Δ
  km : T (k <ℕ m)
  km = <-trans′ k y m ky ym
    where
    <-trans′ : ∀ a b d → T (a <ℕ b) → T (b <ℕ d) → T (a <ℕ d)
    <-trans′ zero    (suc b) (suc d) _ _ = tt
    <-trans′ (suc a) (suc b) (suc d) p q = <-trans′ a b d p q
  Γ₀ = Γ ⧺ openTel n Δ
  vk vy C : Tm
  vk = var (n + k)
  vy = var (n + y)
  C  = cst κ
  Γ₁ = Γ₀ ▸ arr ⋆ vk vk
  Γ₂ = Γ₁ ▸ arr ⋆ C C
  ok-k : ∀ j → T (k <ℕ j) → opTm 0 (fresh n j) (bvar 0 k) ≡ vk
  ok-k j p = pickOr-fresh n j k (bvar 0 k) p
  vk-wf : Γ₀ ⊢tm vk ∶ ⋆
  vk-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wf₁ : Γ₁ ⊢ctx
  wf₁ = ▸-wf wf (arr-wf vk-wf vk-wf)
  C-wf₁ : Γ₁ ⊢tm C ∶ ⋆
  C-wf₁ = subst (Γ₁ ⊢tm C ∶_) tyκ (cst-wf wf₁ vκ)
  wf₂ : Γ₂ ⊢ctx
  wf₂ = ▸-wf wf₁ (arr-wf C-wf₁ C-wf₁)
  ly′ : lookup Γ₀ (n + y) ≡ just (arr ⋆ C vk)
  ly′ rewrite sym (ok-k y ky) = lookup-open′ Γ Δ y _ ym ly
  vy-wf : Γ₂ ⊢tm vy ∶ arr ⋆ C vk
  vy-wf = var-wf wf₂ (trans (lookup-pre-ext y ym) ly′)
    where
    lookup-pre-ext : ∀ j → T (j <ℕ m) → lookup Γ₂ (n + j) ≡ lookup Γ₀ (n + j)
    lookup-pre-ext j p rewrite len-⧺ Γ (openTel n Δ) | len-openTel n Δ
                             | ==-+ n j m | <-ne j m p | sym (+-suc n m) | ==-+ n j (suc m) | <-ne j (suc m) (<-s j m p) = refl
  E : (Γ ⧺ openTel n (lamTelK Δ y k κ)) ≡ (Γ₂ ▸ arr (arr ⋆ C vk) vy vy)
  E = trans (cong (λ a → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ C C
                           ▸ opTy 0 (fresh n (suc (suc m))) (tag (arr ⋆ C (bvar 0 k)) (bvar 0 y)))
                  (ok-k m km))
            (cong₂ (λ a b → Γ₁ ▸ arr ⋆ C C ▸ arr (arr ⋆ C a) b b)
                   (ok-k (suc (suc m)) (<-s k (suc m) (<-s k m km)))
                   (pickOr-fresh n (suc (suc m)) y (bvar 0 y) (<-s y (suc m) (<-s y m ym))))
  wfL : (Γ ⧺ openTel n (lamTelK Δ y k κ)) ⊢ctx
  wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf vy-wf vy-wf))



lamOpK-wf : ∀ {Γ Δ y k κ} →
            T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
            (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
            T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
            T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            lookup Δ k ≡ just ⋆ →
            lookup Δ y ≡ just (arr ⋆ (cst κ) (bvar 0 k)) →
            (κ ==K κ) ≡ true → Valid κ → ty κ ≡ ⋆ →
            Γ ⊢tm lamOpK Δ y k κ ∶ opTy 0 ⟨⟩ (arr ⋆ (cst κ) (allXt Δ k))
lamOpK-wf {Γ} {Δ} {y} {k} {κ} sc lc wf sh nc pos ky ym ks lk ly Kr vκ tyκ =
  subst (Γ ⊢tm lamOpK Δ y k κ ∶_) (cong (opTy 0 ⟨⟩) (lamK-res Δ y k κ Kr nc)) (bnd-wf
    (∧T (∧T (∧T sc tt) tt) tt)
    (∧T (∧T (∧T lc tt) tt) tt)
    (lamTelK-ctx sc lc wf sh nc pos ky ym ks lk ly Kr vκ tyκ) (lamK-side Δ y k κ Kr sh nc pos (<-trans k y (len Δ) ky ym) ym ks)
    (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamK-args Δ y k κ Kr nc)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))

-- lamOpC is BrepInit's lamOp at an operation from an X-free source.
module AtBrepInitLam
  (triBF : Ctx → Sub → Tm) (lawEtaLF : Ctx → Tm)
  (triFF : Ctx → Sub → Tm) (lawBetaLF : Ctx → Sub → Tm) where
  import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
    triBF lawEtaLF triFF lawBetaLF as BI

  lamOp≡ : ∀ Δ y k c → BI.opShape Δ y ≡ just (k , var c) → entryTy Δ y ≡ arr ⋆ (var c) (bvar 0 k) →
           BI.lamOp Δ y ≡ lamOpC Δ y k c
  lamOp≡ Δ y k c e₁ e₂ rewrite e₁ | e₂ = refl

  lamOpK≡ : ∀ Δ y k κ → BI.opShape Δ y ≡ just (k , cst κ) → entryTy Δ y ≡ arr ⋆ (cst κ) (bvar 0 k) →
            BI.lamOp Δ y ≡ lamOpK Δ y k κ
  lamOpK≡ Δ y k κ e₁ e₂ rewrite e₁ | e₂ = refl
