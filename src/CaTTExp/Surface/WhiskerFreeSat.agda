------------------------------------------------------------------------
-- The hypotheses of Surface.WhiskerFree are jointly satisfiable
-- (open-issues S50(a)).
--
-- A concrete side condition and head valuation, for any presentation
-- P with OpsNV and HasSesqui (e.g. FreeAll.presP4ω):
--
--   sideW Δ A t u = true  iff  (Δ, arr A t u) is a whisker head
--                   (BK k j, wK k j) or (LK k j, lK k j) for some k, j
--                   (found by a bounded search with Boolean syntactic
--                   equality, so sideW is computable);
--   valW′ Δ A t u = the whiskered composite of the head's two top
--                   generators (comp / right / left), and gen 0 0 on
--                   heads sideW rejects.
--
-- We prove every module parameter of WhiskerFree for this pair:
-- side-BK0/BK/LK (completeness of the search), val-BK/val-LK (the
-- search finds the head it is given: BK and LK are injective in (k, j)
-- and LK k (j+1) is never a BK head; LK k 0 = BK k 0 with equal values),
-- and ValSound (an accepted head is a whisker head, whose value is
-- sound by Surface.WhiskerFreeVals). `Inst` then opens WhiskerFree with
-- no parameter left except P, nv, hs, so `Inst.Instance.kc-from-el`
-- holds outright for this side condition.
--
-- What this does and does not show: the hypotheses are jointly
-- satisfiable, by a side condition that accepts exactly the whisker
-- heads (`sideW-sound`, `sideW-complete`). It does not show that the
-- conclusion has content: non-degeneracy of ≐ is open-issues S50(d). It is not uniform L's side condition (which also
-- accepts every other forced head); that instance is on paper.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
import CaTTExp.Subst as SubstM
open import CaTTExp.GrayCtx.Natural using (dbl; aL)
open import CaTTExp.Derived using (nB; zK; hTy; BK; wK; LK; LPK; lK; tL; bLK; ρsK; ρtK; λsK; λtK; _⊎_; inj₁; inj₂)
open import CaTTExp.Uniform.FreeAll hiding (Sub; sub)
import CaTTExp.Surface.ImageFree as IF

module CaTTExp.Surface.WhiskerFreeSat (P : Pres) (nv : OpsNV P) (hs : HasSesqui P) where

import CaTTExp.Derived as D
open import CaTTExp.GrayCtx.NaturalWF using (dim-aL; <-suc; n<sn; <-trans)

------------------------------------------------------------------------
-- Booleans, naturals.

private
  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ∨-introˡ : ∀ {a b} → T a → T (a ∨ b)
  ∨-introˡ {true} _ = tt

  ∨-introʳ : ∀ {a b} → T b → T (a ∨ b)
  ∨-introʳ {true}  _ = tt
  ∨-introʳ {false} q = q

  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
  suc-inj refl = refl

  n≢sn : ∀ n → n ≡ suc n → ⊥
  n≢sn zero    ()
  n≢sn (suc n) e = n≢sn n (suc-inj e)

  dbl-inj : ∀ a b → dbl a ≡ dbl b → a ≡ b
  dbl-inj zero    zero    _ = refl
  dbl-inj zero    (suc b) ()
  dbl-inj (suc a) zero    ()
  dbl-inj (suc a) (suc b) e = cong suc (dbl-inj a b (suc-inj (suc-inj e)))

  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-cancelʳ : ∀ k j j′ → j + k ≡ j′ + k → j ≡ j′
  +-cancelʳ zero    j j′ e = trans (sym (+-zero j)) (trans e (+-zero j′))
  +-cancelʳ (suc k) j j′ e =
    +-cancelʳ k j j′ (suc-inj (trans (sym (+-suc j k)) (trans e (+-suc j′ k))))

  tri : ∀ a b → (a ≡ b) ⊎ (T (a <ℕ b) ⊎ T (b <ℕ a))
  tri zero    zero    = inj₁ refl
  tri zero    (suc b) = inj₂ (inj₁ tt)
  tri (suc a) zero    = inj₂ (inj₂ tt)
  tri (suc a) (suc b) with tri a b
  ... | inj₁ e        = inj₁ (cong suc e)
  ... | inj₂ (inj₁ p) = inj₂ (inj₁ p)
  ... | inj₂ (inj₂ p) = inj₂ (inj₂ p)

  le-dbl : ∀ m → T (m <ℕ suc (dbl m))
  le-dbl zero    = tt
  le-dbl (suc m) = <-suc m (suc (dbl m)) (le-dbl m)

  k<s[j+k] : ∀ j k → T (k <ℕ suc (j + k))
  k<s[j+k] zero    k = n<sn k
  k<s[j+k] (suc j) k = <-suc k (suc (j + k)) (k<s[j+k] j k)

  j<s[j+k] : ∀ j k → T (j <ℕ suc (j + k))
  j<s[j+k] zero    k = tt
  j<s[j+k] (suc j) k = j<s[j+k] j k

  sdbl< : ∀ m n → T (m <ℕ n) → T (suc (dbl m) <ℕ dbl n)
  sdbl< zero    (suc n) _ = tt
  sdbl< (suc m) (suc n) p = sdbl< m n p

  lt-dl : ∀ j k → T (dbl k <ℕ suc (suc (dbl (j + k))))
  lt-dl j zero    = tt
  lt-dl j (suc k) rewrite +-suc j k = lt-dl j k

  lt-h : ∀ k j → T (dbl (suc k) <ℕ tL k j)
  lt-h k j = lt-dl j k

------------------------------------------------------------------------
-- Boolean syntactic equality is reflexive (the converse of the
-- soundness lemmas of Syntax.Equality).

mutual
  ==Ty-refl : ∀ A → T (A ==Ty A)
  ==Ty-refl ⋆           = tt
  ==Ty-refl (arr A t u) = ∧-intro (==Ty-refl A) (∧-intro (==Tm-refl t) (==Tm-refl u))

  ==Tm-refl : ∀ t → T (t ==Tm t)
  ==Tm-refl (var i)     = ==ℕ-refl i
  ==Tm-refl (coh Γ A σ) = ∧-intro (==Ctx-refl Γ) (∧-intro (==Ty-refl A) (==Sub-refl σ))
  ==Tm-refl (cst ())

  ==Ctx-refl : ∀ Γ → T (Γ ==Ctx Γ)
  ==Ctx-refl ε       = tt
  ==Ctx-refl (Γ ▸ A) = ∧-intro (==Ctx-refl Γ) (==Ty-refl A)

  ==Sub-refl : ∀ σ → T (σ ==Sub σ)
  ==Sub-refl ⟨⟩       = tt
  ==Sub-refl (σ ,ₛ t) = ∧-intro (==Sub-refl σ) (==Tm-refl t)

------------------------------------------------------------------------
-- Bounded search.

IsJust : ∀ {A : Set} → Maybe A → Set
IsJust (just _) = ⊤
IsJust nothing  = ⊥

isJ : ∀ {A : Set} → Maybe A → Bool
isJ (just _) = true
isJ nothing  = false

private
  sel : Bool → Nat × Nat → Maybe (Nat × Nat) → Maybe (Nat × Nat)
  sel true  p _ = just p
  sel false _ m = m

  orElse : Maybe (Nat × Nat) → Maybe (Nat × Nat) → Maybe (Nat × Nat)
  orElse (just p) _ = just p
  orElse nothing  m = m

-- findJ f k n: the first j < n (from the top) with f k j, k fixed;
-- findK f b n: the first (k, j) with k < n, j < b and f k j.
findJ : (Nat → Nat → Bool) → Nat → Nat → Maybe (Nat × Nat)
findJ f k zero    = nothing
findJ f k (suc n) = sel (f k n) (k , n) (findJ f k n)

findK : (Nat → Nat → Bool) → Nat → Nat → Maybe (Nat × Nat)
findK f b zero     = nothing
findK f b (suc n)  = orElse (findJ f n b) (findK f b n)

private
  sel-sound : ∀ f k n {p} → sel (f k n) (k , n) (findJ f k n) ≡ just p →
              (findJ f k n ≡ just p → T (f (fst p) (snd p))) → T (f (fst p) (snd p))
  sel-sound f k n {p} e ih with f k n in q
  ... | true  with just-inj e
  ...   | refl = subst T (sym q) tt
  sel-sound f k n {p} e ih | false = ih e

findJ-sound : ∀ f k n {p} → findJ f k n ≡ just p → T (f (fst p) (snd p))
findJ-sound f k zero    ()
findJ-sound f k (suc n) e = sel-sound f k n e (findJ-sound f k n)

findK-sound : ∀ f b n {p} → findK f b n ≡ just p → T (f (fst p) (snd p))
findK-sound f b zero    ()
findK-sound f b (suc n) {p} e with findJ f n b in q
... | just p′ with just-inj e
...   | refl = findJ-sound f n b q
findK-sound f b (suc n) {p} e | nothing = findK-sound f b n e

private
  sel-just : ∀ c p m → T c → IsJust (sel c p m)
  sel-just true p m _ = tt

  sel-keep : ∀ c p m → IsJust m → IsJust (sel c p m)
  sel-keep true  p m _ = tt
  sel-keep false p m h = h

  orElse-l : ∀ m m′ → IsJust m → IsJust (orElse m m′)
  orElse-l (just _) m′ _ = tt

  orElse-r : ∀ m m′ → IsJust m′ → IsJust (orElse m m′)
  orElse-r (just _) m′ _ = tt
  orElse-r nothing  m′ h = h

  ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡ a b p = ==ℕ-sound a b (subst T (sym p) tt)

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) zero    p _ = ⊥-elim (z a p)
    where
    z : ∀ a → T (suc a <ℕ 1) → ⊥
    z zero    ()
    z (suc a) ()
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

findJ-complete : ∀ f k j n → T (f k j) → T (j <ℕ n) → IsJust (findJ f k n)
findJ-complete f k j (suc n) h p with j ==ℕ n in e
... | true  rewrite ==→≡ j n e = sel-just (f k n) (k , n) (findJ f k n) h
... | false = sel-keep (f k n) (k , n) (findJ f k n) (findJ-complete f k j n h (<suc-≢ j n p e))

findK-complete : ∀ f k j b n → T (f k j) → T (k <ℕ n) → T (j <ℕ b) → IsJust (findK f b n)
findK-complete f k j b (suc n) h p q with k ==ℕ n in e
... | true  rewrite ==→≡ k n e = orElse-l (findJ f n b) (findK f b n) (findJ-complete f n j b h q)
... | false = orElse-r (findJ f n b) (findK f b n) (findK-complete f k j b n h (<suc-≢ k n p e) q)

------------------------------------------------------------------------
-- The side condition and the valuation.

-- abstract, so that unification never unfolds the syntactic comparison
-- of a context against BK k j / LK k j; the definitions are exported
-- as the equations isBK-def / isLK-def.
abstract
  isBK isLK : Ctx → Ty → Nat → Nat → Bool
  isBK Δ B k j = (Δ ==Ctx BK k j) ∧ (B ==Ty wK k j)
  isLK Δ B k j = (Δ ==Ctx LK k j) ∧ (B ==Ty lK k j)

  isBK-def : ∀ Δ B k j → isBK Δ B k j ≡ ((Δ ==Ctx BK k j) ∧ (B ==Ty wK k j))
  isBK-def Δ B k j = refl

  isLK-def : ∀ Δ B k j → isLK Δ B k j ≡ ((Δ ==Ctx LK k j) ∧ (B ==Ty lK k j))
  isLK-def Δ B k j = refl

fB fL : Ctx → Ty → Maybe (Nat × Nat)
fB Δ B = findK (isBK Δ B) (len Δ) (len Δ)
fL Δ B = findK (isLK Δ B) (len Δ) (len Δ)

sideW : Ctx → Ty → Tm → Tm → Bool
sideW Δ A t u = isJ (fB Δ (arr A t u)) ∨ isJ (fL Δ (arr A t u))

vB : Maybe (Nat × Nat) → FTm → FTm
vB (just (k , j)) _ = wR k j (gen (nB k j) (dbl (nB k j))) (gen (suc k) (suc (zK k j)))
vB nothing        d = d

vL : Maybe (Nat × Nat) → FTm → FTm
vL (just (k , j)) _ = wL k j (gen (suc k) (dbl (suc k))) (gen (nB k j) (tL k j))
vL nothing        d = d

V : Ctx → Ty → FTm
V Δ B = vB (fB Δ B) (vL (fL Δ B) (gen 0 0))

valW′ : Ctx → Ty → Tm → Tm → FTm
valW′ Δ A t u = V Δ (arr A t u)

closedW : SubstM.Closed ∅ sideW
closedW ()

------------------------------------------------------------------------
-- Lengths and lookups of the whisker contexts.

private
  len-BK : ∀ k j → len (BK k j) ≡ suc (suc (suc (dbl (nB k j))))
  len-BK k j = cong (λ n → suc (suc n)) (D.len-Dsk (nB k j))

  below-BK : ∀ k j x → T (x <ℕ nB k j) → T (x <ℕ len (BK k j))
  below-BK k j x p = subst (λ m → T (x <ℕ m)) (sym (len-BK k j))
    (<-suc x _ (<-suc x _ (<-trans x (nB k j) (suc (dbl (nB k j))) p (le-dbl (nB k j)))))

  below-LK : ∀ k j x → T (x <ℕ nB k j) → T (x <ℕ len (LK k j))
  below-LK k j x p = subst (λ m → T (x <ℕ m)) (sym (D.len-LK k j))
    (<-trans x (suc (nB k j)) (suc (tL k j)) (<-suc x (nB k j) p) (le-dbl (suc (nB k j))))

  -- in LK k j, the variable at index zK k 0 = len (Dsk (suc k)) has type aL k
  L1 : ∀ k j → lookup (LK k j) (zK k 0) ≡ just (aL k)
  L1 k zero =
    trans (D.lk-skip (D.Dsk (suc k) ▸ aL k) (bLK k 1) (zK k 0)
             (subst (λ m → T (zK k 0 <ℕ suc m)) (sym (D.len-Dsk (suc k))) (n<sn (zK k 0))))
          (subst (λ i → lookup (D.Dsk (suc k) ▸ aL k) i ≡ just (aL k)) (D.len-Dsk (suc k))
                 (D.last-lookup (D.Dsk (suc k)) (aL k)))
  L1 k (suc j) =
    trans (D.lk-skip (LK k j ▸ bLK k (suc j)) (bLK k (suc (suc j))) (zK k 0) (<-suc (zK k 0) (len (LK k j)) lt))
          (trans (D.lk-skip (LK k j) (bLK k (suc j)) (zK k 0) lt) (L1 k j))
    where
    lt : T (zK k 0 <ℕ len (LK k j))
    lt = subst (λ m → T (zK k 0 <ℕ m)) (sym (D.len-LK k j)) (lt-h k j)

  -- below dbl (suc k), LK k j looks like the sphere Sph (suc k)
  L2 : ∀ k j i → T (i <ℕ dbl (suc k)) → lookup (LK k j) i ≡ lookup (D.Sph (suc k)) i
  L2 k zero i p =
    trans (D.lk-skip (D.Dsk (suc k) ▸ aL k) (bLK k 1) i (<-suc i _ lD))
   (trans (D.lk-skip (D.Dsk (suc k)) (aL k) i lD)
          (D.lk-skip (D.Sph (suc k)) (aL (suc k)) i lS))
    where
    lS : T (i <ℕ len (D.Sph (suc k)))
    lS = subst (λ m → T (i <ℕ m)) (sym (D.len-Sph (suc k))) p
    lD : T (i <ℕ len (D.Dsk (suc k)))
    lD = <-suc i _ lS
  L2 k (suc j) i p =
    trans (D.lk-skip (LK k j ▸ bLK k (suc j)) (bLK k (suc (suc j))) i (<-suc i (len (LK k j)) lt))
          (trans (D.lk-skip (LK k j) (bLK k (suc j)) i lt) (L2 k j i p))
    where
    lt : T (i <ℕ len (LK k j))
    lt = subst (λ m → T (i <ℕ m)) (sym (D.len-LK k j))
           (<-suc i (tL k j) (<-trans i (dbl (suc k)) (tL k j) p (lt-h k j)))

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

  aL-ne : ∀ k → just (aL k) ≡ just (aL (suc k)) → ⊥
  aL-ne k e = n≢sn (dim (aL k)) (cong dim (just-inj e))

  -- LK k′ j′ with k < k′ has a (k+1)-cell at index zK k 0
  L3 : ∀ k k′ j′ → T (k <ℕ k′) → lookup (LK k′ j′) (zK k 0) ≡ just (aL (suc k))
  L3 k k′ j′ p = trans (L2 k′ j′ (zK k 0) (sdbl< (suc k) (suc k′) p)) (lk-Sph-lt (suc k) (suc k′) p)

------------------------------------------------------------------------
-- Injectivity and disjointness of the whisker heads.

lastTy : Ctx → Ty
lastTy ε       = ⋆
lastTy (Γ ▸ A) = A

srcIx tgtIx : Ty → Nat
srcIx (arr _ (var i) _) = i
srcIx _                 = 0
tgtIx (arr _ _ (var i)) = i
tgtIx _                 = 0

BK-inj : ∀ {k j k′ j′} → BK k j ≡ BK k′ j′ → (k ≡ k′) × (j ≡ j′)
BK-inj {k} {j} {k′} {j′} e = ek , +-cancelʳ k j j′ (trans ejk (cong (j′ +_) (sym ek)))
  where
  h = cong lastTy e
  ek : k ≡ k′
  ek = dbl-inj k k′ (suc-inj (cong srcIx h))
  ejk : j + k ≡ j′ + k′
  ejk = suc-inj (dbl-inj (nB k j) (nB k′ j′) (suc-inj (cong tgtIx h)))

LK-inj : ∀ {k j k′ j′} → LK k j ≡ LK k′ j′ → (k ≡ k′) × (j ≡ j′)
LK-inj {k} {j} {k′} {j′} e with tri k k′
... | inj₁ ek = ek , +-cancelʳ k j j′ (trans ejk (cong (j′ +_) (sym ek)))
  where
  ejk : j + k ≡ j′ + k′
  ejk = suc-inj (suc-inj (dbl-inj (suc (nB k j)) (suc (nB k′ j′))
          (suc-inj (trans (sym (D.len-LK k j)) (trans (cong len e) (D.len-LK k′ j′))))))
... | inj₂ (inj₁ p) =
  ⊥-elim (aL-ne k (trans (sym (L1 k j)) (trans (cong (λ Γ → lookup Γ (zK k 0)) e) (L3 k k′ j′ p))))
... | inj₂ (inj₂ p) =
  ⊥-elim (aL-ne k′ (trans (sym (L1 k′ j′)) (trans (cong (λ Γ → lookup Γ (zK k′ 0)) (sym e)) (L3 k′ k j p))))

BK≢LK : ∀ k j k′ j′ → BK k′ j′ ≡ LK k (suc j) → ⊥
BK≢LK k j k′ j′ e = aL-ne k (trans (sym (L1 k (suc j))) (trans (cong (λ Γ → lookup Γ (zK k 0)) (sym e)) inBK))
  where
  -- lengths: j′ + k′ = suc (j + k)
  en : nB k′ j′ ≡ suc (suc (j + k))
  en = dbl-inj (nB k′ j′) (suc (suc (j + k)))
         (suc-inj (suc-inj (suc-inj (trans (sym (len-BK k′ j′))
           (trans (cong len e) (D.len-LK k (suc j)))))))
  lt : T (suc k <ℕ nB k′ j′)
  lt = subst (λ m → T (suc k <ℕ m)) (sym en) (k<s[j+k] j k)
  inBK : lookup (BK k′ j′) (zK k 0) ≡ just (aL (suc k))
  inBK = trans (D.lk-BK-Sph k′ j′ (zK k 0) (sdbl< (suc k) (nB k′ j′) lt)) (lk-Sph-lt (suc k) (nB k′ j′) lt)

------------------------------------------------------------------------
-- The search finds exactly the whisker heads.

private
  isBK-sound : ∀ Δ B k j → T (isBK Δ B k j) → (Δ ≡ BK k j) × (B ≡ wK k j)
  isBK-sound Δ B k j h′ = ==Ctx-sound Δ (BK k j) (∧-fst h) , ==Ty-sound B (wK k j) (∧-snd {Δ ==Ctx BK k j} h)
    where h = subst T (isBK-def Δ B k j) h′

  isLK-sound : ∀ Δ B k j → T (isLK Δ B k j) → (Δ ≡ LK k j) × (B ≡ lK k j)
  isLK-sound Δ B k j h′ = ==Ctx-sound Δ (LK k j) (∧-fst h) , ==Ty-sound B (lK k j) (∧-snd {Δ ==Ctx LK k j} h)
    where h = subst T (isLK-def Δ B k j) h′

fB-BK : ∀ k j → IsJust (fB (BK k j) (wK k j))
fB-BK k j = findK-complete (isBK (BK k j) (wK k j)) k j (len (BK k j)) (len (BK k j))
              (subst T (sym (isBK-def (BK k j) (wK k j) k j)) (∧-intro (==Ctx-refl (BK k j)) (==Ty-refl (wK k j))))
              (below-BK k j k (k<s[j+k] j k)) (below-BK k j j (j<s[j+k] j k))

fL-LK : ∀ k j → IsJust (fL (LK k j) (lK k j))
fL-LK k j = findK-complete (isLK (LK k j) (lK k j)) k j (len (LK k j)) (len (LK k j))
              (subst T (sym (isLK-def (LK k j) (lK k j) k j)) (∧-intro (==Ctx-refl (LK k j)) (==Ty-refl (lK k j))))
              (below-LK k j k (k<s[j+k] j k)) (below-LK k j j (j<s[j+k] j k))

fB-eq : ∀ k j → fB (BK k j) (wK k j) ≡ just (k , j)
fB-eq k j with fB (BK k j) (wK k j) in e | fB-BK k j
... | just (k′ , j′) | _ =
  let ee = BK-inj (sym (fst (isBK-sound _ _ k′ j′ (findK-sound (isBK (BK k j) (wK k j)) (len (BK k j)) (len (BK k j)) e))))
  in cong just (cong₂ _,_ (fst ee) (snd ee))
... | nothing | ()

fB-LKs : ∀ k j → fB (LK k (suc j)) (lK k (suc j)) ≡ nothing
fB-LKs k j with fB (LK k (suc j)) (lK k (suc j)) in e
... | just (k′ , j′) = ⊥-elim (BK≢LK k j k′ j′ (sym (fst (isBK-sound _ _ k′ j′ (findK-sound (isBK (LK k (suc j)) (lK k (suc j))) (len (LK k (suc j))) (len (LK k (suc j))) e)))))
... | nothing        = refl

fL-eq : ∀ k j → fL (LK k j) (lK k j) ≡ just (k , j)
fL-eq k j with fL (LK k j) (lK k j) in e | fL-LK k j
... | just (k′ , j′) | _ =
  let ee = LK-inj (sym (fst (isLK-sound _ _ k′ j′ (findK-sound (isLK (LK k j) (lK k j)) (len (LK k j)) (len (LK k j)) e))))
  in cong just (cong₂ _,_ (fst ee) (snd ee))
... | nothing | ()

------------------------------------------------------------------------
-- The module parameters of WhiskerFree.

side-BK0 : ∀ k → T (sideW (BK k 0) (aL k) (var (dbl k)) (var (zK k 0)))
side-BK0 k = ∨-introˡ (subst (λ m → T (isJ m)) (sym (fB-eq k 0)) tt)

side-BK : ∀ k j → T (sideW (BK k (suc j)) (wK k j [ ρsK k j ]ty)
                     (coh (BK k j) (wK k j) (ρsK k j)) (coh (BK k j) (wK k j) (ρtK k j)))
side-BK k j = ∨-introˡ (subst (λ m → T (isJ m)) (sym (fB-eq k (suc j))) tt)

side-LK : ∀ k j → T (sideW (LK k (suc j)) (lK k j [ λsK k j ]ty)
                     (coh (LK k j) (lK k j) (λsK k j)) (coh (LK k j) (lK k j) (λtK k j)))
side-LK k j = ∨-introʳ {isJ (fB (LK k (suc j)) (lK k (suc j)))}
                (subst (λ m → T (isJ m)) (sym (fL-eq k (suc j))) tt)

private
  valW-arr : ∀ Δ B → (∃ λ A → ∃ λ t → ∃ λ u → B ≡ arr A t u) →
             IF.valW sideW closedW P valW′ Δ B ≡ V Δ B
  valW-arr Δ .(arr A t u) (A , t , u , refl) = refl

  wK-arr : ∀ k j → ∃ λ B → ∃ λ t → ∃ λ u → wK k j ≡ arr B t u
  wK-arr k zero    = _ , _ , _ , refl
  wK-arr k (suc j) = _ , _ , _ , refl

  lK-arr : ∀ k j → ∃ λ B → ∃ λ t → ∃ λ u → lK k j ≡ arr B t u
  lK-arr k zero    = _ , _ , _ , refl
  lK-arr k (suc j) = _ , _ , _ , refl

val-BK : ∀ k j → IF.valW sideW closedW P valW′ (BK k j) (wK k j)
                 ≡ wR k j (gen (nB k j) (dbl (nB k j))) (gen (suc k) (suc (zK k j)))
val-BK k j = trans (valW-arr (BK k j) (wK k j) (wK-arr k j)) (cong (λ m → vB m (vL (fL (BK k j) (wK k j)) (gen 0 0))) (fB-eq k j))

val-LK : ∀ k j → IF.valW sideW closedW P valW′ (LK k j) (lK k j)
                 ≡ wL k j (gen (suc k) (dbl (suc k))) (gen (nB k j) (tL k j))
val-LK k zero    = val-BK k 0
val-LK k (suc j) =
  trans (valW-arr (LK k (suc j)) (lK k (suc j)) (lK-arr k (suc j)))
 (trans (cong (λ m → vB m (vL (fL (LK k (suc j)) (lK k (suc j))) (gen 0 0))) (fB-LKs k j))
        (cong (λ m → vL m (gen 0 0)) (fL-eq k (suc j))))

open import CaTTExp.Surface.WhiskerFreeVals sideW closedW P hs valW′ val-BK val-LK
  using (vals-BK; vals-LK)
open IF sideW closedW P valW′ using (ValSound; module Judg; genSet; η; valW)
import CaTTExp.Surface.WhiskerFree

valSound : ValSound
valSound {Δ} {A} {t} {u} _ _ _ h with fB Δ (arr A t u) in e
... | just (k , j) = go (fst s) (snd s) (sym (val-BK k j))
  where
  s = isBK-sound Δ (arr A t u) k j (findK-sound (isBK Δ (arr A t u)) (len Δ) (len Δ) e)
  go : ∀ {Δ′ B Y} → Δ′ ≡ BK k j → B ≡ wK k j → Y ≡ valW (BK k j) (wK k j) →
       Judg.Good (genSet Δ′) Y B (η Δ′) × GensBelow (len Δ′) Y
  go refl refl refl = vals-BK k j
... | nothing with fL Δ (arr A t u) in e′
...   | just (k , j) = go (fst s) (snd s) (sym (val-LK k j))
  where
  s = isLK-sound Δ (arr A t u) k j (findK-sound (isLK Δ (arr A t u)) (len Δ) (len Δ) e′)
  go : ∀ {Δ′ B Y} → Δ′ ≡ LK k j → B ≡ lK k j → Y ≡ valW (LK k j) (lK k j) →
       Judg.Good (genSet Δ′) Y B (η Δ′) × GensBelow (len Δ′) Y
  go refl refl refl = vals-LK k j
...   | nothing = ⊥-elim h

------------------------------------------------------------------------
-- sideW accepts exactly the whisker heads.

sideW-sound : ∀ Δ A t u → T (sideW Δ A t u) →
  (∃ λ k → ∃ λ j → (Δ ≡ BK k j) × (arr A t u ≡ wK k j)) ⊎
  (∃ λ k → ∃ λ j → (Δ ≡ LK k j) × (arr A t u ≡ lK k j))
sideW-sound Δ A t u h with fB Δ (arr A t u) in e
... | just (k , j) = inj₁ (k , j , isBK-sound Δ (arr A t u) k j (findK-sound (isBK Δ (arr A t u)) (len Δ) (len Δ) e))
... | nothing with fL Δ (arr A t u) in e′
...   | just (k , j) = inj₂ (k , j , isLK-sound Δ (arr A t u) k j (findK-sound (isLK Δ (arr A t u)) (len Δ) (len Δ) e′))
...   | nothing = ⊥-elim h

sideW-complete-BK : ∀ k j A t u → wK k j ≡ arr A t u → T (sideW (BK k j) A t u)
sideW-complete-BK k j A t u e =
  ∨-introˡ (subst (λ B → T (isJ (fB (BK k j) B))) e (subst (λ m → T (isJ m)) (sym (fB-eq k j)) tt))

sideW-complete-LK : ∀ k j A t u → lK k j ≡ arr A t u → T (sideW (LK k j) A t u)
sideW-complete-LK k j A t u e =
  ∨-introʳ {isJ (fB (LK k j) (arr A t u))}
    (subst (λ B → T (isJ (fL (LK k j) B))) e (subst (λ m → T (isJ m)) (sym (fL-eq k j)) tt))

------------------------------------------------------------------------
-- WhiskerFree with every hypothesis discharged.

module Inst = CaTTExp.Surface.WhiskerFree sideW closedW side-BK0 side-BK side-LK
                P nv hs valW′ valSound val-BK val-LK

-- EL ⇒ KC for this side condition, with ≈ generated by image equality
-- in F_P and Unit = identity in F_P.
open Inst.Instance public using (kc-from-el)
