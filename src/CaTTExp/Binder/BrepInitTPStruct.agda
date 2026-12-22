------------------------------------------------------------------------
-- S52(b4), structural part of type preservation
-- (notes/brep-type-preservation.md): the translation tr of
-- CaTTExp.Binder.BrepInit preserves INIT's positivity check, sorts and
-- sort recognition on binder-free map-only telescopes. So the
-- positivity and sort hypotheses of CaTTExp.Binder.BrepInitTP's
-- lemmas, stated about tr Δ, follow from INIT's side condition on Δ.
--
-- Binder-free: no `bnd` anywhere in Δ (tr changes binder terms).
-- Map-only: every entry type is ⋆ or a map arr ⋆ S T (cells would need
-- INIT's companion-shape check, which matches a literal pasting
-- context, to commute with tr; not needed for map-only telescopes).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Init using (Former; module ConstructionT)
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPStruct
  (K : Set) (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (B : Set) (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B)
  (triBF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawEtaLF : Syntax.Ctx K B → Syntax.Tm K B)
  (triFF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawBetaLF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (uY : Nat → Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  where

module I = Syntax K Former
open Syntax K B
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape B _==B_ ==B-sound inj triBF lawEtaLF triFF lawBetaLF
  using (module Translation)
open Translation uY using (trTy; trTm; trCtx; trSub)
module IC = ConstructionT K Former (λ b → b) top? (λ _ → false)
module BC = ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)

------------------------------------------------------------------------
-- Binder-free and map-only INIT syntax.

mutual
  bfTy : I.Ty → Bool
  bfTy I.⋆           = true
  bfTy (I.arr A t u) = bfTy A ∧ bfTm t ∧ bfTm u

  bfTm : I.Tm → Bool
  bfTm (I.var _)       = true
  bfTm (I.bvar _ _)    = true
  bfTm (I.coh Γ A σ)   = bfCtx Γ ∧ bfTy A ∧ bfSub σ
  bfTm (I.cst _)       = true
  bfTm (I.bnd _ _ _ _) = false

  bfCtx : I.Ctx → Bool
  bfCtx I.ε             = true
  bfCtx (Γ I.▸[ _ ] A)  = bfCtx Γ ∧ bfTy A

  bfSub : I.Sub → Bool
  bfSub I.⟨⟩       = true
  bfSub (σ I.,ₛ t) = bfSub σ ∧ bfTm t

mapTy : I.Ty → Bool
mapTy I.⋆                     = true
mapTy (I.arr I.⋆ _ _)         = true
mapTy (I.arr (I.arr _ _ _) _ _) = false

mapCtx : I.Ctx → Bool
mapCtx I.ε            = true
mapCtx (Γ I.▸[ _ ] A) = mapCtx Γ ∧ mapTy A

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

------------------------------------------------------------------------
-- Lengths, lookup, marks, sorts.

len-tr : ∀ Δ → len (trCtx Δ) ≡ I.len Δ
len-tr I.ε             = refl
len-tr (Δ I.▸[ _ ] A)  = cong suc (len-tr Δ)

mapM : {A C : Set} → (A → C) → Maybe A → Maybe C
mapM f nothing  = nothing
mapM f (just a) = just (f a)

lookup-tr : ∀ Δ j → lookup (trCtx Δ) j ≡ mapM trTy (I.lookup Δ j)
lookup-tr I.ε            j = refl
lookup-tr (Δ I.▸[ _ ] A) j rewrite len-tr Δ with j ==ℕ I.len Δ
... | true  = refl
... | false = lookup-tr Δ j

marksAt-tr : ∀ Δ j → marksAt (trCtx Δ) j ≡ I.marksAt Δ j
marksAt-tr I.ε            j = refl
marksAt-tr (Δ I.▸[ _ ] A) j rewrite len-tr Δ with j ==ℕ I.len Δ
... | true  = refl
... | false = marksAt-tr Δ j

isStar-tr : ∀ A → BC.isStar (trTy A) ≡ IC.isStar A
isStar-tr I.⋆           = refl
isStar-tr (I.arr _ _ _) = refl

sorts-tr : ∀ Δ → BC.sorts (trCtx Δ) ≡ IC.sorts Δ
sorts-tr I.ε            = refl
sorts-tr (Δ I.▸[ _ ] A) rewrite sorts-tr Δ | len-tr Δ | isStar-tr A = refl

srt-tr : ∀ n t → T (bfTm t) → BC.srt n (trTm t) ≡ IC.srt n t
srt-tr n (I.var _)          _ = refl
srt-tr n (I.bvar zero j)    _ = refl
srt-tr n (I.bvar (suc d) j) _ = refl
srt-tr n (I.coh _ _ _)      _ = refl
srt-tr n (I.cst _)          _ = refl
srt-tr n (I.bnd _ _ _ _)    ()

dim-tr : ∀ A → dim (trTy A) ≡ I.dim A
dim-tr I.⋆           = refl
dim-tr (I.arr A _ _) = cong suc (dim-tr A)

------------------------------------------------------------------------
-- Mentions of the binder's variables, and ⊤ targets.

mutual
  mTy-tr : ∀ d A → T (bfTy A) → BC.mTy d (trTy A) ≡ IC.mTy d A
  mTy-tr d I.⋆           _ = refl
  mTy-tr d (I.arr A t u) p
    rewrite mTy-tr d A (∧-l p) | mTm-tr d t (∧-l (∧-r {bfTy A} p)) | mTm-tr d u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

  mTm-tr : ∀ d t → T (bfTm t) → BC.mTm d (trTm t) ≡ IC.mTm d t
  mTm-tr d (I.var _)       _ = refl
  mTm-tr d (I.bvar e _)    _ = refl
  mTm-tr d (I.coh Γ A σ)   p = mSub-tr d σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
  mTm-tr d (I.cst _)       _ = refl
  mTm-tr d (I.bnd _ _ _ _) ()

  mSub-tr : ∀ d σ → T (bfSub σ) → BC.mSub d (trSub σ) ≡ IC.mSub d σ
  mSub-tr d I.⟨⟩       _ = refl
  mSub-tr d (σ I.,ₛ t) p rewrite mSub-tr d σ (∧-l p) | mTm-tr d t (∧-r {bfSub σ} p) = refl

isTop-tr : ∀ t → T (bfTm t) → BC.isTop? (trTm t) ≡ IC.isTop? t
isTop-tr (I.var _)       _ = refl
isTop-tr (I.bvar _ _)    _ = refl
isTop-tr (I.coh _ _ _)   _ = refl
isTop-tr (I.cst _)       _ = refl
isTop-tr (I.bnd _ _ _ _) ()

------------------------------------------------------------------------
-- Entries.

pairTr : Maybe (I.Tm × I.Tm) → Maybe (Tm × Tm)
pairTr = mapM (λ p → trTm (fst p) , trTm (snd p))

base-tr : ∀ A → BC.base (trTy A) ≡ pairTr (IC.base A)
base-tr I.⋆                        = refl
base-tr (I.arr I.⋆ s t)            = refl
base-tr (I.arr (I.arr A a b) _ _)  = base-tr (I.arr A a b)

-- The source and target of a binder-free type are binder-free.
bf-base : ∀ A → T (bfTy A) → (p : I.Tm × I.Tm) → IC.base A ≡ just p → T (bfTm (fst p)) × T (bfTm (snd p))
bf-base I.⋆ _ p ()
bf-base (I.arr I.⋆ s t) q (.s , .t) refl = ∧-l (∧-r {bfTy I.⋆} q) , ∧-r {bfTm s} (∧-r {bfTy I.⋆} q)
bf-base (I.arr (I.arr A a b) _ _) q p e = bf-base (I.arr A a b) (∧-l q) p e

isSort-tr : ∀ n t → T (bfTm t) → BC.isSort n (trTm t) ≡ IC.isSort n t
isSort-tr n t p rewrite srt-tr n t p = refl

okBase-tr : ∀ n A → T (bfTy A) → BC.okBase n (BC.base (trTy A)) ≡ IC.okBase n (IC.base A)
okBase-tr n A p rewrite base-tr A with IC.base A in e
... | nothing = refl
... | just (S , T′) =
  let (bS , bT) = bf-base A p (S , T′) e in
  cong₂ _∧_ (cong₂ _∨_ (isSort-tr n S bS) (cong not (mTm-tr 0 S bS)))
            (cong₂ _∨_ (isSort-tr n T′ bT) (cong not (mTm-tr 0 T′ bT)))

-- The mark checks are the same function in both instances.
marksOKAt-eq : ∀ m j ms → BC.marksOKAt m j ms ≡ IC.marksOKAt m j ms
marksOKAt-eq m j ms with j <ℕ m
... | true  = allS ms
  where
  allS : ∀ ms → all BC.isSortMark ms ≡ all IC.isSortMark ms
  allS []                   = refl
  allS (BM.minv ∷ ms)       = refl
  allS (BM.mps ∷ ms)        = refl
  allS (BM.mgrpd _ ∷ ms)    = allS ms
  allS (BM.mtrunc _ ∷ ms)   = allS ms
... | false = allI ms
  where
  allI : ∀ ms → all BC.isInvMark ms ≡ all IC.isInvMark ms
  allI []                   = refl
  allI (BM.minv ∷ ms)       = allI ms
  allI (BM.mps ∷ ms)        = refl
  allI (BM.mgrpd _ ∷ ms)    = refl
  allI (BM.mtrunc _ ∷ ms)   = refl

-- The inv-source condition (kernel-soundness.md §34.5) agrees.
hasInv-eq : ∀ ms → BC.hasInv ms ≡ IC.hasInv ms
hasInv-eq []                 = refl
hasInv-eq (BM.minv ∷ ms)     = refl
hasInv-eq (BM.mps ∷ ms)      = hasInv-eq ms
hasInv-eq (BM.mgrpd _ ∷ ms)  = hasInv-eq ms
hasInv-eq (BM.mtrunc _ ∷ ms) = hasInv-eq ms

hdrIs-tr : ∀ m k A → T (bfTy A) → BC.hdrIs m k (trTy A) ≡ IC.hdrIs m k A
hdrIs-tr m k I.⋆                       _ = refl
hdrIs-tr m k (I.arr I.⋆ s b)           p rewrite mTm-tr 0 b (∧-r {bfTm s} p) | srt-tr m s (∧-l {bfTm s} p) = refl
hdrIs-tr m k (I.arr (I.arr _ _ _) _ _) _ = refl

basedIn-tr : ∀ m Δ k → T (bfCtx Δ) → BC.basedIn m (trCtx Δ) k ≡ IC.basedIn m Δ k
basedIn-tr m I.ε             k _ = refl
basedIn-tr m (Δ I.▸[ _ ] A) k p rewrite basedIn-tr m Δ k (∧-l p) | hdrIs-tr m k A (∧-r {bfCtx Δ} p) = refl

freeSort-tr : ∀ m Δ mk → T (bfCtx Δ) → BC.freeSort m (trCtx Δ) mk ≡ IC.freeSort m Δ mk
freeSort-tr m Δ nothing  _ = refl
freeSort-tr m Δ (just k) p = cong not (basedIn-tr m Δ k p)

invEnd-tr : ∀ m Δ t → T (bfCtx Δ) → T (bfTm t) → BC.invEnd m (trCtx Δ) (trTm t) ≡ IC.invEnd m Δ t
invEnd-tr m Δ t pΔ pt rewrite isTop-tr t pt | srt-tr m t pt | freeSort-tr m Δ (IC.srt m t) pΔ = refl

notBased-tr : ∀ m Δ mk → T (bfCtx Δ) → BC.notBased m (trCtx Δ) mk ≡ IC.notBased m Δ mk
notBased-tr m Δ nothing  _ = refl
notBased-tr m Δ (just k) p = cong not (basedIn-tr m Δ k p)

cellTgt-tr : ∀ m Δ A → T (bfCtx Δ) → T (bfTy A) → BC.cellTgt m (trCtx Δ) (BC.base (trTy A)) ≡ IC.cellTgt m Δ (IC.base A)
cellTgt-tr m Δ A pΔ pA rewrite base-tr A with IC.base A in e
... | nothing = refl
... | just (S , T′) rewrite srt-tr m T′ (snd (bf-base A pA (S , T′) e)) | notBased-tr m Δ (IC.srt m T′) pΔ = refl

noMarks-eq : ∀ ms → BC.noMarks ms ≡ IC.noMarks ms
noMarks-eq []      = refl
noMarks-eq (_ ∷ _) = refl

unmarked-tr : ∀ Δ mk → BC.unmarked (trCtx Δ) mk ≡ IC.unmarked Δ mk
unmarked-tr Δ nothing  = refl
unmarked-tr Δ (just k) rewrite marksAt-tr Δ k = noMarks-eq (I.marksAt Δ k)

hdrOK-tr : ∀ m Δ A → T (bfTy A) → BC.hdrOK m (trCtx Δ) (trTy A) ≡ IC.hdrOK m Δ A
hdrOK-tr m Δ I.⋆                       _ = refl
hdrOK-tr m Δ (I.arr I.⋆ s b)           p
  rewrite mTm-tr 0 b (∧-r {bfTm s} p) | srt-tr m s (∧-l {bfTm s} p) | unmarked-tr Δ (IC.srt m s) = refl
hdrOK-tr m Δ (I.arr (I.arr _ _ _) _ _) _ = refl

invSrc-tr : ∀ m Δ A → T (bfCtx Δ) → T (bfTy A) → BC.invSrc m (trCtx Δ) (trTy A) ≡ IC.invSrc m Δ A
invSrc-tr m Δ I.⋆                       _  _ = refl
invSrc-tr m Δ (I.arr I.⋆ s t)           pΔ p
  rewrite invEnd-tr m Δ s pΔ (∧-l {bfTm s} p) | invEnd-tr m Δ t pΔ (∧-r {bfTm s} p) = refl
invSrc-tr m Δ (I.arr (I.arr A a b) _ _) pΔ p = cellTgt-tr m Δ (I.arr A a b) pΔ (∧-l p)

invOK-tr : ∀ m Δ ms A → T (bfCtx Δ) → T (bfTy A) → BC.invOK m (trCtx Δ) ms (trTy A) ≡ IC.invOK m Δ ms A
invOK-tr m Δ ms A pΔ pA rewrite hasInv-eq ms | invSrc-tr m Δ A pΔ pA = refl

posFrom-tr : ∀ m Δ → T (bfCtx Δ) → BC.posFrom m (trCtx Δ) ≡ IC.posFrom m Δ
posFrom-tr m I.ε             _ = refl
posFrom-tr m (Δ I.▸[ ms ] A) p
  rewrite posFrom-tr m Δ (∧-l p) | invOK-tr m Δ ms A (∧-l p) (∧-r {bfCtx Δ} p) | hdrOK-tr m Δ A (∧-r {bfCtx Δ} p) | len-tr Δ | okBase-tr m A (∧-r {bfCtx Δ} p) | marksOKAt-eq m (I.len Δ) ms = refl

------------------------------------------------------------------------
-- INIT's based-telescope check, through its Info record.

module _ (I₁ : BC.Info) (I₂ : IC.Info)
  (hs≡ : ∀ j → BC.Info.hs I₁ j ≡ IC.Info.hs I₂ j)
  (ts≡ : ∀ j → BC.Info.ts I₁ j ≡ IC.Info.ts I₂ j)
  (tp≡ : ∀ j → BC.Info.tp I₁ j ≡ IC.Info.tp I₂ j)
  (dm≡ : ∀ j → BC.Info.dm I₁ j ≡ IC.Info.dm I₂ j)
  (cm≡ : ∀ j → BC.Info.cm I₁ j ≡ IC.Info.cm I₂ j)
  (iv≡ : ∀ j → BC.Info.iv I₁ j ≡ IC.Info.iv I₂ j) where

  hdrGo-ext : ∀ f j lo → BC.hdrGo (BC.Info.hs I₁) f j lo ≡ IC.hdrGo (IC.Info.hs I₂) f j lo
  hdrGo-ext zero    j lo = refl
  hdrGo-ext (suc f) j lo with BC.Info.hs I₁ j | IC.Info.hs I₂ j | hs≡ j
  ... | nothing | .nothing | refl = refl
  ... | just k  | .(just k) | refl = cong (λ x → if k <ℕ lo then 0 else suc x) (hdrGo-ext f (suc j) (suc k))

  findHdr-ext : ∀ k c j → BC.findHdr (BC.Info.hs I₁) k c j ≡ IC.findHdr (IC.Info.hs I₂) k c j
  findHdr-ext k zero    j = refl
  findHdr-ext k (suc c) j rewrite hs≡ j | findHdr-ext k c (suc j) = refl

  okBased-ext : ∀ j k h mp → BC.okBased I₁ j k h mp ≡ IC.okBased I₂ j k h mp
  okBased-ext j k h nothing  = refl
  okBased-ext j k h (just p) rewrite dm≡ j | dm≡ (suc j) | cm≡ (suc j) | iv≡ (suc j) with IC.Info.cm I₂ (suc j)
  ... | nothing = refl
  ... | just _  = refl

  okComp-ext : ∀ n h j mc → BC.okComp I₁ n h j mc ≡ IC.okComp I₂ n h j mc
  okComp-ext n h j nothing = refl
  okComp-ext n h j (just (k , j′ , p)) rewrite findHdr-ext k h n = refl

  okTgt-ext : ∀ n h j mk → BC.okTgt I₁ n h j mk ≡ IC.okTgt I₂ n h j mk
  okTgt-ext n h j (just k) rewrite findHdr-ext k h n = okBased-ext j k h (IC.findHdr (IC.Info.hs I₂) k h n)
  okTgt-ext n h j nothing  rewrite tp≡ j | cm≡ j = cong (IC.Info.tp I₂ j ∨_) (okComp-ext n h j (IC.Info.cm I₂ j))

  okB-ext : ∀ n L j → BC.okB n L I₁ j ≡ IC.okB n L I₂ j
  okB-ext n L j rewrite hdrGo-ext L n 0 | ts≡ j = cong (if j <ℕ (n + IC.hdrGo (IC.Info.hs I₂) L n 0) then true else_)
    (okTgt-ext n (IC.hdrGo (IC.Info.hs I₂) L n 0) j (IC.Info.ts I₂ j))

  allBelow-ext : ∀ n L c → BC.allBelow c (BC.okB n L I₁) ≡ IC.allBelow c (IC.okB n L I₂)
  allBelow-ext n L zero    = refl
  allBelow-ext n L (suc c) rewrite allBelow-ext n L c | okB-ext n L c = refl

------------------------------------------------------------------------
-- The Info record of tr Δ agrees with Δ's, pointwise.

bf-lookup : ∀ Δ j A → T (bfCtx Δ) → I.lookup Δ j ≡ just A → T (bfTy A)
bf-lookup I.ε j A _ ()
bf-lookup (Δ I.▸[ _ ] B) j A p e with j ==ℕ I.len Δ
bf-lookup (Δ I.▸[ _ ] B) j .B p refl | true = ∧-r {bfCtx Δ} p
... | false = bf-lookup Δ j A (∧-l p) e

map-lookup : ∀ Δ j A → T (mapCtx Δ) → I.lookup Δ j ≡ just A → T (mapTy A)
map-lookup I.ε j A _ ()
map-lookup (Δ I.▸[ _ ] B) j A p e with j ==ℕ I.len Δ
map-lookup (Δ I.▸[ _ ] B) j .B p refl | true = ∧-r {mapCtx Δ} p
... | false = map-lookup Δ j A (∧-l p) e

module _ (Δ : I.Ctx) (bf : T (bfCtx Δ)) (mo : T (mapCtx Δ)) where

  private
    n = IC.sorts Δ
    I₁ = BC.infoOf (trCtx Δ)
    I₂ = IC.infoOf Δ

  hs≡ : ∀ j → BC.Info.hs I₁ j ≡ IC.Info.hs I₂ j
  hs≡ j rewrite lookup-tr Δ j | sorts-tr Δ with I.lookup Δ j in e
  ... | nothing = refl
  ... | just I.⋆ = refl
  ... | just (I.arr (I.arr _ _ _) _ _) = refl
  ... | just (I.arr I.⋆ S T′) =
    let p = bf-lookup Δ j _ bf e in
    trans (cong (λ b → if b then nothing else BC.srt n (trTm S)) (mTm-tr 0 T′ (∧-r {bfTm S} (∧-r {bfTy I.⋆} p))))
          (cong (λ x → if IC.mTm 0 T′ then nothing else x) (srt-tr n S (∧-l (∧-r {bfTy I.⋆} p))))

  base-lookup : ∀ j → BC.entryBase (trCtx Δ) j ≡ pairTr (IC.entryBase Δ j)
  base-lookup j rewrite lookup-tr Δ j with I.lookup Δ j
  ... | nothing = refl
  ... | just A  = base-tr A

  ts≡ : ∀ j → BC.Info.ts I₁ j ≡ IC.Info.ts I₂ j
  ts≡ j rewrite base-lookup j | sorts-tr Δ with I.lookup Δ j in e
  ... | nothing = refl
  ... | just A with IC.base A in eb
  ...   | nothing = refl
  ...   | just (S , T′) = srt-tr n T′ (snd (bf-base A (bf-lookup Δ j A bf e) (S , T′) eb))

  tp≡ : ∀ j → BC.Info.tp I₁ j ≡ IC.Info.tp I₂ j
  tp≡ j rewrite base-lookup j with I.lookup Δ j in e
  ... | nothing = refl
  ... | just A with IC.base A in eb
  ...   | nothing = refl
  ...   | just (S , T′) = isTop-tr T′ (snd (bf-base A (bf-lookup Δ j A bf e) (S , T′) eb))

  dm≡ : ∀ j → BC.Info.dm I₁ j ≡ IC.Info.dm I₂ j
  dm≡ j rewrite lookup-tr Δ j with I.lookup Δ j
  ... | nothing = refl
  ... | just A  = dim-tr A

  cm≡ : ∀ j → BC.Info.cm I₁ j ≡ IC.Info.cm I₂ j
  cm≡ j rewrite lookup-tr Δ j with I.lookup Δ j in e
  ... | nothing = refl
  ... | just I.⋆ = refl
  ... | just (I.arr I.⋆ _ _) = refl
  ... | just (I.arr (I.arr _ _ _) _ _) with map-lookup Δ j _ mo e
  ...   | ()

  iv≡ : ∀ j → BC.Info.iv I₁ j ≡ IC.Info.iv I₂ j
  iv≡ j rewrite marksAt-tr Δ j = refl

  basedOK-tr : BC.basedOK (trCtx Δ) ≡ IC.basedOK Δ
  basedOK-tr =
    trans (cong₂ (λ a b → BC.allBelow a (BC.okB b a I₁)) (len-tr Δ) (sorts-tr Δ))
          (allBelow-ext I₁ I₂ hs≡ ts≡ tp≡ dm≡ cm≡ iv≡ n (I.len Δ) (I.len Δ))

  -- tr preserves INIT's positivity check.
  positive-tr : BC.positive (trCtx Δ) ≡ IC.positive Δ
  positive-tr =
    trans (cong (λ a → ((0 <ℕ a) ∧ BC.posFrom a (trCtx Δ)) ∧ BC.basedOK (trCtx Δ)) (sorts-tr Δ))
          (cong₂ (λ a b → ((0 <ℕ n) ∧ a) ∧ b) (posFrom-tr n Δ bf) basedOK-tr)
