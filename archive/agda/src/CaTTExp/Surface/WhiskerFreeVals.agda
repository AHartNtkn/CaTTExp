------------------------------------------------------------------------
-- The whiskered composites are sound values for the whisker heads, in
-- every degree (open-issues S50(a), first half).
--
-- WhiskerFree takes as hypotheses that (i) the value of each whisker
-- head is the whiskered composite of its two top generators (val-BK,
-- val-LK) and (ii) every accepted head's value is a cell of F_P(Δ) on
-- Δ's generators with the boundary its type prescribes (ValSound).
-- This module proves that (i) is compatible with (ii) at the whisker
-- heads: under val-BK / val-LK alone, the value at BK k j (resp.
-- LK k j) is Good over the generic environment, with the boundary
-- wK k j (resp. lK k j) prescribes, and uses only the head's
-- generators (`vals-BK`, `vals-LK`, for all k, j).
--
-- The boundary of the head type wK k (j+1) mentions the head BK k j
-- itself, through coh (BK k j) (wK k j) ρsK/ρtK, so its image is the
-- whiskered composite at level j substituted along the face maps; the
-- proof matches it against the faces of the composite at level j + 1
-- (FreeUnit.wR-bd / wL-bd0 / wL-bdS) and congruence (wR-congX,
-- wL-congC). No induction on j is needed: each level is checked
-- against the hypothesis val-BK/val-LK at the level below.
--
-- The second half of S50(a), a concrete side condition accepting
-- exactly the whisker heads with val defined by val-BK/val-LK, is in
-- CaTTExp.Surface.WhiskerFreeSat.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
import CaTTExp.Subst as SubstM
open import CaTTExp.GrayCtx.Natural using (dbl; aL)
open import CaTTExp.Derived using (nB; zK; hTy; BK; wK; LK; LPK; lK; tL; bLK; ρK; ρsK; ρtK; λsK; λtK)
open import CaTTExp.Uniform.FreeAll hiding (Sub; sub)
import CaTTExp.Surface.ImageFree as IF

module CaTTExp.Surface.WhiskerFreeVals
  (side : Ctx → Ty → Tm → Tm → Bool)
  (closedS : SubstM.Closed ∅ side)
  (P : Pres) (hs : HasSesqui P)
  (val : Ctx → Ty → Tm → Tm → FTm)
  (val-BK : ∀ k j → IF.valW side closedS P val (BK k j) (wK k j)
                    ≡ wR k j (gen (nB k j) (dbl (nB k j))) (gen (suc k) (suc (zK k j))))
  (val-LK : ∀ k j → IF.valW side closedS P val (LK k j) (lK k j)
                    ≡ wL k j (gen (suc k) (dbl (suc k))) (gen (nB k j) (tL k j)))
  where

import CaTTExp.Derived as D
open import CaTTExp.GrayCtx.NaturalWF using (dim-aL; <-suc; n<sn)
open IF side closedS P val

------------------------------------------------------------------------
-- Arithmetic and lookups (as in Surface.WhiskerFree / WhiskerImage).

private
  ==-refl : ∀ n → (n ==ℕ n) ≡ true
  ==-refl zero    = refl
  ==-refl (suc n) = ==-refl n

  ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡ a b p = ==ℕ-sound a b (subst T (sym p) tt)

  <→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢ zero    (suc n) _ = refl
  <→≢ (suc i) (suc n) p = <→≢ i n p

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) zero    p _ = ⊥-elim (z a p)
    where
    z : ∀ a → T (suc a <ℕ 1) → ⊥
    z zero    ()
    z (suc a) ()
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  lt-dl : ∀ j k → T (dbl k <ℕ suc (suc (dbl (j + k))))
  lt-dl j zero    = tt
  lt-dl j (suc k) rewrite +-suc j k = lt-dl j k

  lt-h : ∀ k j → T (dbl (suc k) <ℕ tL k j)
  lt-h k j = lt-dl j k

  sdbl< : ∀ m n → T (m <ℕ n) → T (suc (dbl m) <ℕ dbl n)
  sdbl< zero    (suc n) _ = tt
  sdbl< (suc m) (suc n) p = sdbl< m n p

  k<s[j+k] : ∀ j k → T (k <ℕ suc (j + k))
  k<s[j+k] zero    k = n<sn k
  k<s[j+k] (suc j) k = <-suc k (suc (j + k)) (k<s[j+k] j k)

  lt-+ : ∀ m j k → T (m <ℕ suc j) → T (m + k <ℕ suc (j + k))
  lt-+ zero    j       k _ = k<s[j+k] j k
  lt-+ (suc m) zero    k ()
  lt-+ (suc m) (suc j) k p = lt-+ m j k p

  lkₑ-top : ∀ E X i → lenₑ E ≡ i → lookupₑ (E ,ₑ X) i ≡ X
  lkₑ-top E X i refl rewrite ==-refl (lenₑ E) = refl

  lkₑ-skip : ∀ E X i → T (i <ℕ lenₑ E) → lookupₑ (E ,ₑ X) i ≡ lookupₑ E i
  lkₑ-skip E X i p rewrite <→≢ i (lenₑ E) p = refl

  lt-ss : ∀ m → T (m <ℕ suc (suc m))
  lt-ss zero    = tt
  lt-ss (suc m) = lt-ss m

  lk3-a : ∀ E₀ m A B C → lenₑ E₀ ≡ m → lookupₑ (((E₀ ,ₑ A) ,ₑ B) ,ₑ C) m ≡ A
  lk3-a E₀ m A B C l =
    trans (lkₑ-skip ((E₀ ,ₑ A) ,ₑ B) C m (subst (λ n → T (m <ℕ suc (suc n))) (sym l) (lt-ss m)))
   (trans (lkₑ-skip (E₀ ,ₑ A) B m (subst (λ n → T (m <ℕ suc n)) (sym l) (n<sn m)))
          (lkₑ-top E₀ A m l))

  lk3-c : ∀ E₀ m A B C → lenₑ E₀ ≡ m → lookupₑ (((E₀ ,ₑ A) ,ₑ B) ,ₑ C) (suc (suc m)) ≡ C
  lk3-c E₀ m A B C l = lkₑ-top ((E₀ ,ₑ A) ,ₑ B) C (suc (suc m)) (cong (λ n → suc (suc n)) l)

  lk-Dsk : ∀ n → lookup (D.Dsk n) (dbl n) ≡ just (aL n)
  lk-Dsk n = subst (λ i → lookup (D.Dsk n) i ≡ just (aL n)) (D.len-Sph n) (D.last-lookup (D.Sph n) (aL n))

  lt-Dsk : ∀ n → T (dbl n <ℕ len (D.Dsk n))
  lt-Dsk n = subst (λ m → T (dbl n <ℕ m)) (sym (D.len-Dsk n)) (n<sn (dbl n))

  lk-cR : ∀ k j → lookup (BK k j) (dbl (nB k j)) ≡ just (aL (nB k j))
  lk-cR k j =
    trans (D.lk-skip (D.Dsk n ▸ aL k) (hTy k j) (dbl n) (<-suc (dbl n) (len (D.Dsk n)) (lt-Dsk n)))
   (trans (D.lk-skip (D.Dsk n) (aL k) (dbl n) (lt-Dsk n)) (lk-Dsk n))
    where n = nB k j

  lk-Sph-lt : ∀ m n → T (m <ℕ n) → lookup (D.Sph n) (suc (dbl m)) ≡ just (aL m)
  lk-Sph-lt m (suc n) p with m ==ℕ n in e
  ... | true  rewrite ==→≡ m n e = D.lk-Sph-t n
  ... | false =
    trans (D.lk-skip (D.Sph n ▸ aL n) (aL n) (suc (dbl m)) (<-suc (suc (dbl m)) (len (D.Sph n)) lt0))
          (trans (D.lk-skip (D.Sph n) (aL n) (suc (dbl m)) lt0) (lk-Sph-lt m n p′))
    where
    p′ : T (m <ℕ n)
    p′ = <suc-≢ m n p e
    lt0 : T (suc (dbl m) <ℕ len (D.Sph n))
    lt0 = subst (λ x → T (suc (dbl m) <ℕ x)) (sym (D.len-Sph n)) (sdbl< m n p′)

  lk-BK-t : ∀ k j m → T (m <ℕ nB k j) → lookup (BK k j) (suc (dbl m)) ≡ just (aL m)
  lk-BK-t k j m p = trans (D.lk-BK-Sph k j (suc (dbl m)) (sdbl< m (nB k j) p)) (lk-Sph-lt m (nB k j) p)

  lk-hL0 : ∀ k → lookup (LK k 0) (dbl (suc k)) ≡ just (aL (suc k))
  lk-hL0 k =
    trans (D.lk-skip (D.Dsk (suc k) ▸ aL k) (bLK k 1) (dbl (suc k)) (<-suc (dbl (suc k)) (len (D.Dsk (suc k))) (lt-Dsk (suc k))))
   (trans (D.lk-skip (D.Dsk (suc k)) (aL k) (dbl (suc k)) (lt-Dsk (suc k))) (lk-Dsk (suc k)))

  lk-hL : ∀ k j → lookup (LK k j) (dbl (suc k)) ≡ just (aL (suc k))
  lk-hL k zero    = lk-hL0 k
  lk-hL k (suc j) =
    trans (D.lk-skip (LK k j ▸ bLK k (suc j)) (bLK k (suc (suc j))) (dbl (suc k))
             (<-suc (dbl (suc k)) (len (LK k j)) lt))
          (trans (D.lk-skip (LK k j) (bLK k (suc j)) (dbl (suc k)) lt) (lk-hL k j))
    where
    lt : T (dbl (suc k) <ℕ len (LK k j))
    lt = subst (λ m → T (dbl (suc k) <ℕ m)) (sym (D.len-LK k j)) (<-suc (dbl (suc k)) (tL k j) (lt-h k j))

  lk-cL : ∀ k j → lookup (LK k j) (tL k j) ≡ just (bLK k (suc j))
  lk-cL k j = subst (λ i → lookup (LK k j) i ≡ just (bLK k (suc j))) (D.len-LPK k j)
                (D.last-lookup (LPK k j) (bLK k (suc j)))

  tL-lt : ∀ k m j → T (m <ℕ suc j) → T (tL k m <ℕ suc (tL k j))
  tL-lt k m j p = D.dbl-mono (suc (nB k m)) (suc (nB k j)) (lt-+ m j k p)

  lk-LK-lt : ∀ k m j → T (m <ℕ suc j) → lookup (LK k j) (tL k m) ≡ just (bLK k (suc m))
  lk-LK-lt k zero    zero    _ = lk-cL k 0
  lk-LK-lt k (suc m) zero    ()
  lk-LK-lt k m (suc j) p with m ==ℕ suc j in e
  ... | true  rewrite ==→≡ m (suc j) e = lk-cL k (suc j)
  ... | false =
    trans (D.lk-skip (LK k j ▸ bLK k (suc j)) (bLK k (suc (suc j))) (tL k m)
             (<-suc (tL k m) (len (LK k j)) lt))
          (trans (D.lk-skip (LK k j) (bLK k (suc j)) (tL k m) lt) (lk-LK-lt k m j p′))
    where
    p′ : T (m <ℕ suc j)
    p′ = <suc-≢ m (suc j) p e
    lt : T (tL k m <ℕ len (LK k j))
    lt = subst (λ x → T (tL k m <ℕ x)) (sym (D.len-LK k j)) (tL-lt k m j p′)

  wK-arr : ∀ k j → ∃ λ B → ∃ λ t → ∃ λ u → wK k j ≡ arr B t u
  wK-arr k zero    = _ , _ , _ , refl
  wK-arr k (suc j) = _ , _ , _ , refl

  lK-arr : ∀ k j → ∃ λ B → ∃ λ t → ∃ λ u → lK k j ≡ arr B t u
  lK-arr k zero    = _ , _ , _ , refl
  lK-arr k (suc j) = _ , _ , _ , refl

  len-ρK₀ : ∀ k j ρ → lenₑ (⟦ D.sphSub (aL (nB k j)) ⟧ₛ ρ) ≡ dbl (nB k j)
  len-ρK₀ k j ρ = trans (lenₑ-⟦⟧ₛ (D.sphSub (aL (nB k j))) ρ)
                        (trans (D.lenₛ-sph (aL (nB k j))) (cong dbl (dim-aL (nB k j))))

  ρK-c : ∀ k j v ρ → lookupₑ (⟦ ρK k j v ⟧ₛ ρ) (dbl (nB k j)) ≡ lookupₑ ρ v
  ρK-c k j v ρ = lk3-a _ (dbl (nB k j)) _ _ _ (len-ρK₀ k j ρ)

  ρK-h : ∀ k j v ρ → lookupₑ (⟦ ρK k j v ⟧ₛ ρ) (suc (zK k j)) ≡ lookupₑ ρ (suc (zK k (suc j)))
  ρK-h k j v ρ = lk3-c _ (dbl (nB k j)) _ _ _ (len-ρK₀ k j ρ)

  idS-lk : ∀ m ρ i → T (i <ℕ m) → lookupₑ (⟦ D.idS m ⟧ₛ ρ) i ≡ lookupₑ ρ i
  idS-lk m ρ i p =
    trans (lookup-⟦⟧ₛ (D.idS m) ρ i (subst (λ n → T (i <ℕ n)) (sym (D.lenₛ-renS m (λ i → i))) p))
          (cong (λ t → ⟦ t ⟧ ρ) (D.lookup-renS m (λ i → i) i p))

  len-idS : ∀ m ρ → lenₑ (⟦ D.idS m ⟧ₛ ρ) ≡ m
  len-idS m ρ = trans (lenₑ-⟦⟧ₛ (D.idS m) ρ) (D.lenₛ-renS m (λ i → i))

------------------------------------------------------------------------
-- Dimensions.

dim-wK : ∀ k j → dim (wK k j) ≡ suc (j + k)
dim-wK k zero    = cong suc (dim-aL k)
dim-wK k (suc j) = cong suc (trans (dim-[] (wK k j) (ρsK k j)) (dim-wK k j))

dim-lK : ∀ k j → dim (lK k j) ≡ suc (j + k)
dim-lK k zero    = dim-wK k zero
dim-lK k (suc j) = cong suc (trans (dim-[] (lK k j) (λsK k j)) (dim-lK k j))

dimF-wR : ∀ k j X Q → dimF (wR k j X Q) ≡ suc (j + k)
dimF-wR k zero    X Q = refl
dimF-wR k (suc j) X Q = refl

dimF-wL : ∀ k j Q C → dimF (wL k j Q C) ≡ suc (j + k)
dimF-wL k zero    Q C = refl
dimF-wL k (suc j) Q C = refl

gb-wR : ∀ k j {m X Q} → GensBelow m X → GensBelow m Q → GensBelow m (wR k j X Q)
gb-wR k zero    a b = gb-comp a b
gb-wR k (suc j) a b = gb-rgt a b

gb-wL : ∀ k j {m Q C} → GensBelow m Q → GensBelow m C → GensBelow m (wL k j Q C)
gb-wL k zero    a b = gb-comp a b
gb-wL k (suc j) a b = gb-lft a b

------------------------------------------------------------------------
-- The images of the boundary heads.

-- θ ⊛ (whiskered composite of generators) = whiskered composite of θ's values
img-BK : ∀ k j σ ρ → ⟦ coh (BK k j) (wK k j) σ ⟧ ρ
         ≡ wR k j (lookupₑ (⟦ σ ⟧ₛ ρ) (dbl (nB k j))) (lookupₑ (⟦ σ ⟧ₛ ρ) (suc (zK k j)))
img-BK k j σ ρ =
  trans (img-coh (BK k j) (wK k j) σ ρ (wK-arr k j))
 (trans (cong (lookupₑ (⟦ σ ⟧ₛ ρ) ⊛_) (val-BK k j))
        (wR-⊛ (lookupₑ (⟦ σ ⟧ₛ ρ)) k j _ _))

img-LK : ∀ k j σ ρ → ⟦ coh (LK k j) (lK k j) σ ⟧ ρ
         ≡ wL k j (lookupₑ (⟦ σ ⟧ₛ ρ) (dbl (suc k))) (lookupₑ (⟦ σ ⟧ₛ ρ) (tL k j))
img-LK k j σ ρ =
  trans (img-coh (LK k j) (lK k j) σ ρ (lK-arr k j))
 (trans (cong (lookupₑ (⟦ σ ⟧ₛ ρ) ⊛_) (val-LK k j))
        (wL-⊛ (lookupₑ (⟦ σ ⟧ₛ ρ)) k j _ _))

------------------------------------------------------------------------
-- Soundness of the whiskered composites over any good environment.

module _ (GS : GenSet) where
  open Free P GS
  open Judg GS
  open import CaTTExp.Uniform.FreeUnit P hs GS

  -- target faces of the top cell of BK k j
  chainR : ∀ k j {ρ′} → GoodEnv ρ′ (BK k j) → ∀ e → T (e <ℕ suc j) → ∀ Y → Good Y (aL (suc e + k)) ρ′ →
           fs true (suc e) (suc e + k) Y ≐ lookupₑ ρ′ (suc (dbl k))
  chainR k j gρ zero    _ Y (_ , _ , _ , b) rewrite dim-aL k = b
  chainR k j {ρ′} gρ (suc e) p Y (_ , _ , _ , b) rewrite dim-aL (suc e + k) =
    ≐-trans (fs-cong true (suc e) (suc e + k) b)
            (chainR k j gρ e (<-suc e j p) _ (gρ _ _ (lk-BK-t k j (suc e + k) (lt-+ (suc e) j k p))))

  -- source faces of the top cell of LK k j
  chainL : ∀ k j {ρ′} → GoodEnv ρ′ (LK k j) → ∀ e → T (e <ℕ suc j) → ∀ Y → Good Y (bLK k (suc e)) ρ′ →
           fs false (suc e) (suc e + k) Y ≐ lookupₑ ρ′ (suc (dbl k))
  chainL k j gρ zero    _ Y (_ , _ , b , _) rewrite dim-aL k = b
  chainL k j {ρ′} gρ (suc e) p Y (_ , _ , b , _) rewrite D.dim-bLK k (suc e) =
    ≐-trans (fs-cong false (suc e) (suc e + k) b)
            (chainL k j gρ e (<-suc e j p) _ (gρ _ _ (lk-LK-lt k e j (<-suc e j p))))

  -- moving a face level along an equation of dimensions
  private
    sF≡ : ∀ {m m′} Y Z → m ≡ m′ → sF (suc m) Y ≐ Z → sF (suc m′) Y ≐ Z
    sF≡ Y Z refl p = p
    tF≡ : ∀ {m m′} Y Z → m ≡ m′ → tF (suc m) Y ≐ Z → tF (suc m′) Y ≐ Z
    tF≡ Y Z refl p = p

  module VR (k j : Nat) {ρ′ : Env} (gρ : GoodEnv ρ′ (BK k j)) where
    n = nB k j
    X = lookupₑ ρ′ (dbl n)
    Q = lookupₑ ρ′ (suc (zK k j))
    gX : Good X (aL n) ρ′
    gX = gρ _ _ (lk-cR k j)
    gQ : Good Q (hTy k j) ρ′
    gQ = gρ _ _ (D.lk-hK k j)
    dX : Typed X
    dX = fst gX
    eX : dimF X ≡ suc j + k
    eX = trans (fst (snd gX)) (dim-aL n)
    dQ : Typed Q
    dQ = fst gQ
    eQ : dimF Q ≡ suc k
    eQ = trans (fst (snd gQ)) (cong suc (dim-aL k))
    bQs : sF (suc k) Q ≐ lookupₑ ρ′ (suc (dbl k))
    bQs = sF≡ Q _ (dim-aL k) (fst (snd (snd gQ)))
    bQt : tF (suc k) Q ≐ lookupₑ ρ′ (zK k j)
    bQt = tF≡ Q _ (dim-aL k) (snd (snd (snd gQ)))
    g : tface k j X ≐ sF (suc k) Q
    g = ≐-trans (chainR k j gρ j (n<sn j) X gX) (≐-sym bQs)
    typed : Typed (wR k j X Q)
    typed = wR-typed k j dX eX dQ eQ g
    dimeq : dimF (wR k j X Q) ≡ dim (wK k j)
    dimeq = trans (dimF-wR k j X Q) (sym (dim-wK k j))

  vR : ∀ k j {ρ′} (gρ : GoodEnv ρ′ (BK k j)) →
       Good (wR k j (lookupₑ ρ′ (dbl (nB k j))) (lookupₑ ρ′ (suc (zK k j)))) (wK k j) ρ′
  vR k zero {ρ′} gρ = typed , dimeq , s0 , t0
    where
    open VR k zero gρ
    w0 = fst (wR-bd k zero dX eX dQ eQ g) refl
    s0 : sF (suc (dim (aL k))) (wR k 0 X Q) ≐ lookupₑ ρ′ (dbl k)
    s0 = sF≡ (wR k 0 X Q) _ (sym (dim-aL k))
           (≐-trans (fst w0) (sF≡ X _ (dim-aL k) (fst (snd (snd gX)))))
    t0 : tF (suc (dim (aL k))) (wR k 0 X Q) ≐ lookupₑ ρ′ (zK k 0)
    t0 = tF≡ (wR k 0 X Q) _ (sym (dim-aL k)) (≐-trans (snd w0) bQt)
  vR k (suc j) {ρ′} gρ = typed , dimeq , sS , tS
    where
    open VR k (suc j) gρ
    nj = nB k j
    m  = suc (j + k)
    wS = snd (wR-bd k (suc j) dX eX dQ eQ g) {j} refl
    dme : dim (wK k j [ ρsK k j ]ty) ≡ m
    dme = trans (dim-[] (wK k j) (ρsK k j)) (dim-wK k j)
    -- the two faces of the whiskered cell
    Ys = lookupₑ ρ′ (dbl nj)
    Yt = lookupₑ ρ′ (suc (dbl nj))
    gYs : Good Ys (aL nj) ρ′
    gYs = gρ _ _ (D.lk-face-s k j)
    gYt : Good Yt (aL nj) ρ′
    gYt = gρ _ _ (D.lk-face-t k j)
    pXs : sF (suc m) X ≐ Ys
    pXs = sF≡ X _ (dim-aL nj) (fst (snd (snd gX)))
    pXt : tF (suc m) X ≐ Yt
    pXt = tF≡ X _ (dim-aL nj) (snd (snd (snd gX)))
    lt : T (j <ℕ suc (suc j))
    lt = <-suc j (suc j) (n<sn j)
    gs′ : tface k j Ys ≐ sF (suc k) Q
    gs′ = ≐-trans (chainR k (suc j) gρ j lt Ys gYs) (≐-sym bQs)
    gt′ : tface k j Yt ≐ sF (suc k) Q
    gt′ = ≐-trans (chainR k (suc j) gρ j lt Yt gYt) (≐-sym bQs)
    eYs : dimF Ys ≡ suc j + k
    eYs = trans (fst (snd gYs)) (dim-aL nj)
    eYt : dimF Yt ≡ suc j + k
    eYt = trans (fst (snd gYt)) (dim-aL nj)
    srcEq : wR k j (sF (suc m) X) Q ≐ wR k j Ys Q
    srcEq = wR-congX k j (t-s dX eX) refl (fst gYs) eYs dQ eQ
              (≐-trans (fs-cong true (suc j) (suc j + k) pXs) gs′) gs′ pXs
    tgtEq : wR k j (tF (suc m) X) Q ≐ wR k j Yt Q
    tgtEq = wR-congX k j (t-t dX eX) refl (fst gYt) eYt dQ eQ
              (≐-trans (fs-cong true (suc j) (suc j + k) pXt) gt′) gt′ pXt
    imS : ⟦ coh (BK k j) (wK k j) (ρsK k j) ⟧ ρ′ ≡ wR k j Ys Q
    imS = trans (img-BK k j (ρsK k j) ρ′)
                (cong₂ (wR k j) (ρK-c k j (dbl nj) ρ′) (ρK-h k j (dbl nj) ρ′))
    imT : ⟦ coh (BK k j) (wK k j) (ρtK k j) ⟧ ρ′ ≡ wR k j Yt Q
    imT = trans (img-BK k j (ρtK k j) ρ′)
                (cong₂ (wR k j) (ρK-c k j (suc (dbl nj)) ρ′) (ρK-h k j (suc (dbl nj)) ρ′))
    sS : sF (suc (dim (wK k j [ ρsK k j ]ty))) (wR k (suc j) X Q) ≐ ⟦ coh (BK k j) (wK k j) (ρsK k j) ⟧ ρ′
    sS = sF≡ (wR k (suc j) X Q) _ (sym dme)
           (subst (sF (suc m) (wR k (suc j) X Q) ≐_) (sym imS) (≐-trans (fst wS) srcEq))
    tS : tF (suc (dim (wK k j [ ρsK k j ]ty))) (wR k (suc j) X Q) ≐ ⟦ coh (BK k j) (wK k j) (ρtK k j) ⟧ ρ′
    tS = tF≡ (wR k (suc j) X Q) _ (sym dme)
           (subst (tF (suc m) (wR k (suc j) X Q) ≐_) (sym imT) (≐-trans (snd wS) tgtEq))

  module VL (k j : Nat) {ρ′ : Env} (gρ : GoodEnv ρ′ (LK k j)) where
    Q = lookupₑ ρ′ (dbl (suc k))
    C = lookupₑ ρ′ (tL k j)
    gQ : Good Q (aL (suc k)) ρ′
    gQ = gρ _ _ (lk-hL k j)
    gC : Good C (bLK k (suc j)) ρ′
    gC = gρ _ _ (lk-cL k j)
    dQ : Typed Q
    dQ = fst gQ
    eQ : dimF Q ≡ suc k
    eQ = trans (fst (snd gQ)) (dim-aL (suc k))
    dC : Typed C
    dC = fst gC
    eC : dimF C ≡ suc j + k
    eC = trans (fst (snd gC)) (D.dim-bLK k (suc j))
    bQs : sF (suc k) Q ≐ lookupₑ ρ′ (dbl k)
    bQs = sF≡ Q _ (dim-aL k) (fst (snd (snd gQ)))
    bQt : tF (suc k) Q ≐ lookupₑ ρ′ (suc (dbl k))
    bQt = tF≡ Q _ (dim-aL k) (snd (snd (snd gQ)))
    g : tF (suc k) Q ≐ sface k j C
    g = ≐-trans bQt (≐-sym (chainL k j gρ j (n<sn j) C gC))
    typed : Typed (wL k j Q C)
    typed = wL-typed k j dC eC dQ eQ g
    dimeq : dimF (wL k j Q C) ≡ dim (lK k j)
    dimeq = trans (dimF-wL k j Q C) (sym (dim-lK k j))

  vL : ∀ k j {ρ′} (gρ : GoodEnv ρ′ (LK k j)) →
       Good (wL k j (lookupₑ ρ′ (dbl (suc k))) (lookupₑ ρ′ (tL k j))) (lK k j) ρ′
  vL k zero {ρ′} gρ = typed , dimeq , s0 , t0
    where
    open VL k zero gρ
    w0 = wL-bd0 k dQ eQ dC eC g
    s0 : sF (suc (dim (aL k))) (wL k 0 Q C) ≐ lookupₑ ρ′ (dbl k)
    s0 = sF≡ (wL k 0 Q C) _ (sym (dim-aL k)) (≐-trans (fst w0) bQs)
    t0 : tF (suc (dim (aL k))) (wL k 0 Q C) ≐ lookupₑ ρ′ (zK k 0)
    t0 = tF≡ (wL k 0 Q C) _ (sym (dim-aL k))
           (≐-trans (snd w0) (tF≡ C _ (dim-aL k) (snd (snd (snd gC)))))
  vL k (suc j) {ρ′} gρ = typed , dimeq , sS , tS
    where
    open VL k (suc j) gρ
    m  = suc (j + k)
    wS = wL-bdS k dQ eQ j dC eC g
    dme : dim (lK k j [ λsK k j ]ty) ≡ m
    dme = trans (dim-[] (lK k j) (λsK k j)) (dim-lK k j)
    Ys = lookupₑ ρ′ (tL k j)
    Yt = lookupₑ ρ′ (suc (tL k j))
    lt : T (j <ℕ suc (suc j))
    lt = <-suc j (suc j) (n<sn j)
    gYs : Good Ys (bLK k (suc j)) ρ′
    gYs = gρ _ _ (lk-LK-lt k j (suc j) lt)
    -- the target face variable of the whiskered cell, of type bLK k (suc j)
    gYt : Good Yt (bLK k (suc j)) ρ′
    gYt = gρ _ _ lkT
      where
      lkT : lookup (LK k (suc j)) (suc (tL k j)) ≡ just (bLK k (suc j))
      lkT = trans (D.lk-skip (LK k j ▸ bLK k (suc j)) (bLK k (suc (suc j))) (suc (tL k j))
                    (subst (λ x → T (suc (tL k j) <ℕ suc x)) (sym (D.len-LK k j)) (n<sn (suc (tL k j)))))
                  (subst (λ i → lookup (LK k j ▸ bLK k (suc j)) i ≡ just (bLK k (suc j))) (D.len-LK k j)
                         (D.last-lookup (LK k j) (bLK k (suc j))))
    pCs : sF (suc m) C ≐ Ys
    pCs = sF≡ C _ (D.dim-bLK k (suc j)) (fst (snd (snd gC)))
    pCt : tF (suc m) C ≐ Yt
    pCt = tF≡ C _ (D.dim-bLK k (suc j)) (snd (snd (snd gC)))
    eYs : dimF Ys ≡ suc j + k
    eYs = trans (fst (snd gYs)) (D.dim-bLK k (suc j))
    eYt : dimF Yt ≡ suc j + k
    eYt = trans (fst (snd gYt)) (D.dim-bLK k (suc j))
    gs′ : tF (suc k) Q ≐ sface k j Ys
    gs′ = ≐-trans bQt (≐-sym (chainL k (suc j) gρ j lt Ys gYs))
    gt′ : tF (suc k) Q ≐ sface k j Yt
    gt′ = ≐-trans bQt (≐-sym (chainL k (suc j) gρ j lt Yt gYt))
    srcEq : wL k j Q (sF (suc m) C) ≐ wL k j Q Ys
    srcEq = wL-congC k j (t-s dC eC) refl (fst gYs) eYs dQ eQ
              (≐-trans gs′ (≐-sym (fs-cong false (suc j) (suc j + k) pCs))) gs′ pCs
    tgtEq : wL k j Q (tF (suc m) C) ≐ wL k j Q Yt
    tgtEq = wL-congC k j (t-t dC eC) refl (fst gYt) eYt dQ eQ
              (≐-trans gt′ (≐-sym (fs-cong false (suc j) (suc j + k) pCt))) gt′ pCt
    ltQ : T (dbl (suc k) <ℕ tL k j)
    ltQ = lt-h k j
    imS : ⟦ coh (LK k j) (lK k j) (λsK k j) ⟧ ρ′ ≡ wL k j Q Ys
    imS = trans (img-LK k j (λsK k j) ρ′)
                (cong₂ (wL k j) (idS-lk (suc (tL k j)) ρ′ (dbl (suc k)) (<-suc (dbl (suc k)) (tL k j) ltQ))
                                (idS-lk (suc (tL k j)) ρ′ (tL k j) (n<sn (tL k j))))
    imT : ⟦ coh (LK k j) (lK k j) (λtK k j) ⟧ ρ′ ≡ wL k j Q Yt
    imT = trans (img-LK k j (λtK k j) ρ′)
                (cong₂ (wL k j)
                  (trans (lkₑ-skip (⟦ D.idS (tL k j) ⟧ₛ ρ′) Yt (dbl (suc k))
                            (subst (λ x → T (dbl (suc k) <ℕ x)) (sym (len-idS (tL k j) ρ′)) ltQ))
                         (idS-lk (tL k j) ρ′ (dbl (suc k)) ltQ))
                  (lkₑ-top (⟦ D.idS (tL k j) ⟧ₛ ρ′) Yt (tL k j) (len-idS (tL k j) ρ′)))
    sS : sF (suc (dim (lK k j [ λsK k j ]ty))) (wL k (suc j) Q C) ≐ ⟦ coh (LK k j) (lK k j) (λsK k j) ⟧ ρ′
    sS = sF≡ (wL k (suc j) Q C) _ (sym dme)
           (subst (sF (suc m) (wL k (suc j) Q C) ≐_) (sym imS) (≐-trans (fst wS) srcEq))
    tS : tF (suc (dim (lK k j [ λsK k j ]ty))) (wL k (suc j) Q C) ≐ ⟦ coh (LK k j) (lK k j) (λtK k j) ⟧ ρ′
    tS = tF≡ (wL k (suc j) Q C) _ (sym dme)
           (subst (tF (suc m) (wL k (suc j) Q C) ≐_) (sym imT) (≐-trans (snd wS) tgtEq))

------------------------------------------------------------------------
-- At the generic environment: the conclusion of ValSound at every
-- whisker head.

private
  ltB1 : ∀ k j → T (dbl (nB k j) <ℕ len (BK k j))
  ltB1 k j = subst (λ x → T (dbl (nB k j) <ℕ suc (suc x))) (sym (D.len-Dsk (nB k j)))
               (<-suc (dbl (nB k j)) (suc (suc (dbl (nB k j))))
                 (<-suc (dbl (nB k j)) (suc (dbl (nB k j))) (n<sn (dbl (nB k j)))))
  ltB2 : ∀ k j → T (suc (zK k j) <ℕ len (BK k j))
  ltB2 k j = subst (λ x → T (suc (zK k j) <ℕ suc (suc x))) (sym (D.len-Dsk (nB k j)))
               (n<sn (suc (zK k j)))
  ltL1 : ∀ k j → T (dbl (suc k) <ℕ len (LK k j))
  ltL1 k j = subst (λ x → T (dbl (suc k) <ℕ x)) (sym (D.len-LK k j)) (<-suc (dbl (suc k)) (tL k j) (lt-h k j))
  ltL2 : ∀ k j → T (tL k j <ℕ len (LK k j))
  ltL2 k j = subst (λ x → T (tL k j <ℕ x)) (sym (D.len-LK k j)) (n<sn (tL k j))

vals-BK : ∀ k j → Judg.Good (genSet (BK k j)) (valW (BK k j) (wK k j)) (wK k j) (η (BK k j))
                × GensBelow (len (BK k j)) (valW (BK k j) (wK k j))
vals-BK k j rewrite val-BK k j =
  subst (λ Y → Judg.Good (genSet Γ) Y (wK k j) (η Γ)) (cong₂ (wR k j) e1 e2)
        (vR (genSet Γ) k j (GoodEnv-η Γ)) ,
  gb-wR k j (gb-gen (ltB1 k j)) (gb-gen (ltB2 k j))
  where
  Γ = BK k j
  e1 : lookupₑ (η Γ) (dbl (nB k j)) ≡ gen (nB k j) (dbl (nB k j))
  e1 = trans (lookup-η Γ _ _ (lk-cR k j)) (cong (λ d → gen d (dbl (nB k j))) (dim-aL (nB k j)))
  e2 : lookupₑ (η Γ) (suc (zK k j)) ≡ gen (suc k) (suc (zK k j))
  e2 = trans (lookup-η Γ _ _ (D.lk-hK k j)) (cong (λ d → gen (suc d) (suc (zK k j))) (dim-aL k))

vals-LK : ∀ k j → Judg.Good (genSet (LK k j)) (valW (LK k j) (lK k j)) (lK k j) (η (LK k j))
                × GensBelow (len (LK k j)) (valW (LK k j) (lK k j))
vals-LK k j rewrite val-LK k j =
  subst (λ Y → Judg.Good (genSet Γ) Y (lK k j) (η Γ)) (cong₂ (wL k j) e1 e2)
        (vL (genSet Γ) k j (GoodEnv-η Γ)) ,
  gb-wL k j (gb-gen (ltL1 k j)) (gb-gen (ltL2 k j))
  where
  Γ = LK k j
  e1 : lookupₑ (η Γ) (dbl (suc k)) ≡ gen (suc k) (dbl (suc k))
  e1 = trans (lookup-η Γ _ _ (lk-hL k j)) (cong (λ d → gen d (dbl (suc k))) (dim-aL (suc k)))
  e2 : lookupₑ (η Γ) (tL k j) ≡ gen (nB k j) (tL k j)
  e2 = trans (lookup-η Γ _ _ (lk-cL k j)) (cong (λ d → gen d (tL k j)) (D.dim-bLK k (suc j)))
