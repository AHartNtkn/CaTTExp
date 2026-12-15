------------------------------------------------------------------------
-- The unary family (SigP.varStage, varOp) in the strict chain model, in
-- every cut and every degree (S50 (b), step 3).
--
-- For every cut k, number of variations n, and dimension D at least the
-- moving dimension k+2+n: with a moving cell X of dimension D and the
-- fixed cell G of dimension k+2 (tables that are cells of those
-- dimensions), both boundary terms of the n-th variation, applied to X,
-- evaluate to the composite cut D (along k X G) (resp. along k F Y for
-- the right family). So the two boundaries are equal tables, as the
-- strict reading requires (every comparison is an identity), in every
-- degree, not only in the instances that UnaryRaiseModels checks by
-- computation. No adjacency hypothesis is needed.
--
-- Proof: two "flank" lemmas on tables (a table that agrees with A below
-- level d, on one side at level d, and vanishes above d, composed with A
-- along d on that side gives A back), and induction on n.
------------------------------------------------------------------------
module CaTTExp.Uniform.UnaryRaiseChain where

open import CaTTExp.Prelude
open import Agda.Builtin.String using (String)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
import CaTTExp.Uniform.SigP as S
open S using (Tm; v; paste; dim; face; faceStep; iterS; Stage; stage;
              varStage; sqStage; leftV; rightV; varOp; OpSpec)
open import CaTTExp.Uniform.FreeChain

------------------------------------------------------------------------
-- Arithmetic.

private
  lt-suc : ∀ n → T (n <ℕ suc n)
  lt-suc zero    = tt
  lt-suc (suc n) = lt-suc n

  lt-sucR : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
  lt-sucR zero    b       _ = tt
  lt-sucR (suc a) (suc b) p = lt-sucR a b p

  lt-pred : ∀ a b → T (suc a <ℕ b) → T (a <ℕ b)
  lt-pred a b p = <-trans′ a (suc a) b (lt-suc a) p

  lt-gap : ∀ a i → T (a <ℕ i) → T (i <ℕ suc a) → ⊥
  lt-gap zero    (suc i) _ ()
  lt-gap (suc a) (suc i) p q = lt-gap a i p q

  -- i < suc d and not i < d gives i ≡ d
  lt-suc-cases : ∀ i d → T (i <ℕ suc d) → T (i <ℕ d) ⊎ (i ≡ d)
  lt-suc-cases zero    zero    _ = inj₂ refl
  lt-suc-cases zero    (suc d) _ = inj₁ tt
  lt-suc-cases (suc i) (suc d) p with lt-suc-cases i d p
  ... | inj₁ q = inj₁ q
  ... | inj₂ e = inj₂ (cong suc e)

  +-zeroR : ∀ a → a + 0 ≡ a
  +-zeroR zero    = refl
  +-zeroR (suc a) = cong suc (+-zeroR a)

  +-sucR : ∀ a b → a + suc b ≡ suc (a + b)
  +-sucR zero    b = refl
  +-sucR (suc a) b = cong suc (+-sucR a b)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero    b = sym (+-zeroR b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-sucR b a))

  ∸-suc : ∀ a m → (a ∸ 1) ∸ m ≡ a ∸ suc m
  ∸-suc zero    zero    = refl
  ∸-suc zero    (suc m) = refl
  ∸-suc (suc a) m       = refl


------------------------------------------------------------------------
-- Tables.

-- truncating twice on the same side, the lower one wins
trunc-trunc′ : ∀ a c s X → T (a <ℕ suc c) → trunc a s (trunc c s X) ≗ trunc a s X
trunc-trunc′ a c s X le i b q with ord3 i a
... | LT p = trans (tr-lt a s (trunc c s X) i b q p)
                   (trans (tr-lt c s X i b q (lt-trans-le i a c p le)) (sym (tr-lt a s X i b q p)))
  where
  lt-trans-le : ∀ i a c → T (i <ℕ a) → T (a <ℕ suc c) → T (i <ℕ c)
  lt-trans-le zero    (suc a) (suc c) _ _ = tt
  lt-trans-le (suc i) (suc a) (suc c) p q = lt-trans-le i a c p q
... | EQ refl with lt-suc-cases a c le
...   | inj₁ p = trans (tr-eq a s (trunc c s X) b q) (trans (tr-lt c s X a s q p) (sym (tr-eq a s X b q)))
...   | inj₂ refl = trans (tr-eq a s (trunc a s X) b q) (trans (tr-eq a s X s q) (sym (tr-eq a s X b q)))
trunc-trunc′ a c s X le i b q | GT p = trans (tr-gt a s (trunc c s X) i b q p) (sym (tr-gt a s X i b q p))

trunc-cut : ∀ m s X → trunc m s (cut m X) ≗ cut m X
trunc-cut m s X i b c with ord3 i m
... | LT p = trans (tr-lt m s (cut m X) i b c p) refl
... | EQ refl = trans (tr-eq m s (cut m X) b c) (trans (tr-eq m false X s c) (sym (tr-eq m false X b c)))
... | GT p = trans (tr-gt m s (cut m X) i b c p) (sym (tr-gt m false X i b c p))

cut-cell′ : ∀ D X → Cell D (cut D X)
cut-cell′ D X = cell (λ i b q → sym (trunc-trunc′ D D false X (lt-suc D) i b q))

-- The flank lemmas. B agrees with A below d and on side s at level d,
-- and vanishes above d; A is a cell of dimension D > d.
module Flank (d D : Nat) (A B : Tab) (cA : Cell D A) (dD : T (d <ℕ D))
             (low : ∀ i b c → T (i <ℕ d) → B i b c ≡ A i b c)
             (high : ∀ i b c → T (d <ℕ i) → B i b c ≡ 0) where

  private
    A-top : ∀ b c → A D b c ≡ A D false c
    A-top b c = trans (un cA D b c) (tr-eq D false A b c)
    A-high : ∀ i b c → T (D <ℕ i) → A i b c ≡ 0
    A-high i b c p = trans (un cA i b c) (tr-gt D false A i b c p)

  -- B on the source side: B · A along d
  left-eq : (∀ c → B d false c ≡ A d false c) → D ≡ suc d →
            cut (suc d) (along d B A) ≗ A
  left-eq bd refl i b c with ord3 i d
  ... | LT p = trans (tr-lt (suc d) false (along d B A) i b c (lt-sucR i d p))
                     (trans (al-lt d B A i b c p) (low i b c p))
  ... | EQ refl = trans (tr-lt (suc d) false (along d B A) d b c (lt-suc d)) (trans (al-eq d B A b c) (sel b))
    where sel : ∀ b → (if b then A d b c else B d b c) ≡ A d b c
          sel true  = refl
          sel false = bd c
  ... | GT p with ord3 i (suc d)
  ...   | LT q = ⊥-elim (lt-gap d i p q)
  ...   | EQ refl = trans (tr-eq (suc d) false (along d B A) b c)
                      (trans (al-gt d B A (suc d) false c p)
                        (trans (cong (_+ A (suc d) false c) (high (suc d) false c p))
                          (sym (A-top b c))))
  ...   | GT q = trans (tr-gt (suc d) false (along d B A) i b c q) (sym (A-high i b c q))

  left-lt : (∀ c → B d false c ≡ A d false c) → T (suc d <ℕ D) →
            cut D (along d (cut (suc d) B) A) ≗ A
  left-lt bd sdD i b c with ord3 i d
  ... | LT p = trans (tr-lt D false (along d (cut (suc d) B) A) i b c (<-trans′ i d D p dD))
                     (trans (al-lt d (cut (suc d) B) A i b c p)
                       (trans (tr-lt (suc d) false B i b c (lt-sucR i d p)) (low i b c p)))
  ... | EQ refl = trans (tr-lt D false (along d (cut (suc d) B) A) d b c dD) (trans (al-eq d (cut (suc d) B) A b c) (sel b))
    where sel : ∀ b → (if b then A d b c else cut (suc d) B d b c) ≡ A d b c
          sel true  = refl
          sel false = trans (tr-lt (suc d) false B d false c (lt-suc d)) (bd c)
  ... | GT p with ord3 i D
  ...   | LT q = trans (tr-lt D false (along d (cut (suc d) B) A) i b c q)
                   (trans (al-gt d (cut (suc d) B) A i b c p)
                     (cong (_+ A i b c) (cut-hi i b c p)))
    where cut-hi : ∀ i b c → T (d <ℕ i) → cut (suc d) B i b c ≡ 0
          cut-hi i b c p with ord3 i (suc d)
          ... | LT q′ = ⊥-elim (lt-gap d i p q′)
          ... | EQ refl = trans (tr-eq (suc d) false B b c) (high (suc d) false c p)
          ... | GT q′ = tr-gt (suc d) false B i b c q′
  ...   | EQ refl = trans (tr-eq D false (along d (cut (suc d) B) A) b c)
                      (trans (al-gt d (cut (suc d) B) A D false c p)
                        (trans (cong (_+ A D false c) (cut-hi′ c))
                          (sym (A-top b c))))
    where cut-hi′ : ∀ c → cut (suc d) B D false c ≡ 0
          cut-hi′ c = tr-gt (suc d) false B D false c sdD
  ...   | GT q = trans (tr-gt D false (along d (cut (suc d) B) A) i b c q) (sym (A-high i b c q))

  -- B on the target side: A · B along d
  right-eq : (∀ c → B d true c ≡ A d true c) → D ≡ suc d →
             cut (suc d) (along d A B) ≗ A
  right-eq bd refl i b c with ord3 i d
  ... | LT p = trans (tr-lt (suc d) false (along d A B) i b c (lt-sucR i d p)) (al-lt d A B i b c p)
  ... | EQ refl = trans (tr-lt (suc d) false (along d A B) d b c (lt-suc d)) (trans (al-eq d A B b c) (sel b))
    where sel : ∀ b → (if b then B d b c else A d b c) ≡ A d b c
          sel true  = bd c
          sel false = refl
  ... | GT p with ord3 i (suc d)
  ...   | LT q = ⊥-elim (lt-gap d i p q)
  ...   | EQ refl = trans (tr-eq (suc d) false (along d A B) b c)
                      (trans (al-gt d A B (suc d) false c p)
                        (trans (cong (A (suc d) false c +_) (high (suc d) false c p))
                          (trans (+-zeroR _) (sym (A-top b c)))))
  ...   | GT q = trans (tr-gt (suc d) false (along d A B) i b c q) (sym (A-high i b c q))

  right-lt : (∀ c → B d true c ≡ A d true c) → T (suc d <ℕ D) →
             cut D (along d A (cut (suc d) B)) ≗ A
  right-lt bd sdD i b c with ord3 i d
  ... | LT p = trans (tr-lt D false (along d A (cut (suc d) B)) i b c (<-trans′ i d D p dD)) (al-lt d A (cut (suc d) B) i b c p)
  ... | EQ refl = trans (tr-lt D false (along d A (cut (suc d) B)) d b c dD) (trans (al-eq d A (cut (suc d) B) b c) (sel b))
    where sel : ∀ b → (if b then cut (suc d) B d b c else A d b c) ≡ A d b c
          sel true  = trans (tr-lt (suc d) false B d true c (lt-suc d)) (bd c)
          sel false = refl
  ... | GT p with ord3 i D
  ...   | LT q = trans (tr-lt D false (along d A (cut (suc d) B)) i b c q)
                   (trans (al-gt d A (cut (suc d) B) i b c p)
                     (trans (cong (A i b c +_) (cut-hi i b c p)) (+-zeroR _)))
    where cut-hi : ∀ i b c → T (d <ℕ i) → cut (suc d) B i b c ≡ 0
          cut-hi i b c p with ord3 i (suc d)
          ... | LT q′ = ⊥-elim (lt-gap d i p q′)
          ... | EQ refl = trans (tr-eq (suc d) false B b c) (high (suc d) false c p)
          ... | GT q′ = tr-gt (suc d) false B i b c q′
  ...   | EQ refl = trans (tr-eq D false (along d A (cut (suc d) B)) b c)
                      (trans (al-gt d A (cut (suc d) B) D false c p)
                        (trans (cong (A D false c +_) (tr-gt (suc d) false B D false c sdD))
                          (trans (+-zeroR _) (sym (A-top b c)))))
  ...   | GT q = trans (tr-gt D false (along d A (cut (suc d) B)) i b c q) (sym (A-high i b c q))

------------------------------------------------------------------------
-- More arithmetic.

private
  +∸ : ∀ j a → (j + a) ∸ j ≡ a
  +∸ zero    a = refl
  +∸ (suc j) a = +∸ j a

  +∸′ : ∀ j a → (j + a) ∸ a ≡ j
  +∸′ j a = trans (cong (_∸ a) (+-comm j a)) (+∸ a j)

  split-lt : ∀ j D → T (j <ℕ D) → Σ Nat (λ m → D ≡ j + suc m)
  split-lt zero    (suc D) _ = D , refl
  split-lt (suc j) (suc D) p with split-lt j D p
  ... | m , e = m , cong suc e

  ∸-lt-suc : ∀ c m → T ((c ∸ m) <ℕ suc c)
  ∸-lt-suc zero    zero    = tt
  ∸-lt-suc zero    (suc m) = tt
  ∸-lt-suc (suc c) zero    = lt-suc c
  ∸-lt-suc (suc c) (suc m) = lt-sucR (c ∸ m) (suc c) (∸-lt-suc c m)

------------------------------------------------------------------------
-- Faces and paste in the chain reading.

module UTerms (genTab : Nat → Nat → Tab) (ρ : String → Tab) where
  open Eval genTab

  iter-dim : ∀ m b y → dim (iterS m (faceStep b) y) ≡ dim y ∸ m
  iter-dim zero    b y = refl
  iter-dim (suc m) false y = trans (iter-dim m false (S.sF (dim y) y)) (∸-suc (dim y) m)
  iter-dim (suc m) true  y = trans (iter-dim m true (S.tF (dim y) y)) (∸-suc (dim y) m)

  iter-ev : ∀ m b y → evS ρ (iterS (suc m) (faceStep b) y) ≗ trunc (dim y ∸ suc m) b (evS ρ y)
  iter-ev zero    false y = ≗-refl
  iter-ev zero    true  y = ≗-refl
  iter-ev (suc m) b y =
    ≗-trans (iter-ev m b (faceStep b y))
      (subst (λ e → trunc (dim (faceStep b y) ∸ suc m) b (evS ρ (faceStep b y)) ≗ trunc e b (evS ρ y))
             (∸-suc (dim y) (suc m))
             (≗-trans (≡f b) (trunc-trunc′ ((dim y ∸ 1) ∸ suc m) (dim y ∸ 1) b (evS ρ y) (∸-lt-suc (dim y ∸ 1) (suc m)))))
    where
    ≡f : ∀ b → trunc (dim (faceStep b y) ∸ suc m) b (evS ρ (faceStep b y))
             ≗ trunc ((dim y ∸ 1) ∸ suc m) b (trunc (dim y ∸ 1) b (evS ρ y))
    ≡f false = ≗-refl
    ≡f true  = ≗-refl

  face-v′ : ∀ j m b x → evS ρ (face j b (v (j + suc m) x)) ≗ trunc j b (ρ x)
  face-v′ j m b x =
    subst (λ e → evS ρ (iterS e (faceStep b) (v (j + suc m) x)) ≗ trunc j b (ρ x)) (sym (+∸ j (suc m)))
      (subst (λ e → evS ρ (iterS (suc m) (faceStep b) (v (j + suc m) x)) ≗ trunc e b (ρ x)) (+∸′ j (suc m))
        (iter-ev m b (v (j + suc m) x)))

  face-dim′ : ∀ j m b x → dim (face j b (v (j + suc m) x)) ≡ j
  face-dim′ j m b x =
    trans (iter-dim ((j + suc m) ∸ j) b (v (j + suc m) x))
          (trans (cong ((j + suc m) ∸_) (+∸ j (suc m))) (+∸′ j (suc m)))

  face-v : ∀ j D b x → T (j <ℕ D) → evS ρ (face j b (v D x)) ≗ trunc j b (ρ x)
  face-v j D b x p with split-lt j D p
  ... | m , refl = face-v′ j m b x

  face-dim : ∀ j D b x → T (j <ℕ D) → dim (face j b (v D x)) ≡ j
  face-dim j D b x p with split-lt j D p
  ... | m , refl = face-dim′ j m b x

  -- paste, by the dimensions of its arguments
  paste-eq : ∀ x y p → dim x ≡ p → dim y ≡ p → paste x y ≡ S.comp p x y
  paste-eq x y p ex ey rewrite ex | ey | ==-refl p = refl

  paste-lt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (p <ℕ q) → paste x y ≡ S.lft p q x y
  paste-lt x y p q ex ey pq rewrite ex | ey | lt-ne p q pq | T→≡ pq = refl

  paste-gt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (q <ℕ p) → paste x y ≡ S.rgt q p x y
  paste-gt x y p q ex ey qp rewrite ex | ey | gt-ne p q qp | gt-nlt p q qp = refl

  ev-paste-eq : ∀ x y p → dim x ≡ p → dim y ≡ p →
                evS ρ (paste x y) ≡ cut p (along (p ∸ 1) (evS ρ x) (evS ρ y))
  ev-paste-eq x y p ex ey = cong (evS ρ) (paste-eq x y p ex ey)

  ev-paste-lt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (p <ℕ q) →
                evS ρ (paste x y) ≡ cut q (along (p ∸ 1) (cut p (evS ρ x)) (evS ρ y))
  ev-paste-lt x y p q ex ey pq = cong (evS ρ) (paste-lt x y p q ex ey pq)

  ev-paste-gt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (q <ℕ p) →
                evS ρ (paste x y) ≡ cut p (along (q ∸ 1) (evS ρ x) (cut q (evS ρ y)))
  ev-paste-gt x y p q ex ey qp = cong (evS ρ) (paste-gt x y p q ex ey qp)

  dim-paste-eq : ∀ x y p → dim x ≡ p → dim y ≡ p → dim (paste x y) ≡ p
  dim-paste-eq x y p ex ey = trans (cong dim (paste-eq x y p ex ey)) refl

  dim-paste-lt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (p <ℕ q) → dim (paste x y) ≡ q
  dim-paste-lt x y p q ex ey pq = cong dim (paste-lt x y p q ex ey pq)

  dim-paste-gt : ∀ x y p q → dim x ≡ p → dim y ≡ q → T (q <ℕ p) → dim (paste x y) ≡ p
  dim-paste-gt x y p q ex ey qp = cong dim (paste-gt x y p q ex ey qp)

------------------------------------------------------------------------
-- Comparison facts.

private
  ≡T : ∀ {b} → T b → b ≡ true
  ≡T = T→≡
  lt-s : ∀ n → (n <ℕ suc n) ≡ true
  lt-s n = T→≡ (lt-suc n)
  lt-ss : ∀ n → (n <ℕ suc (suc n)) ≡ true
  lt-ss n = T→≡ (<-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n)))
  nlt-s : ∀ n → (suc n <ℕ n) ≡ false
  nlt-s zero    = refl
  nlt-s (suc n) = nlt-s n
  ne-s : ∀ n → (suc n ==ℕ n) ≡ false
  ne-s zero    = refl
  ne-s (suc n) = ne-s n
  nlt-ss : ∀ n → (suc (suc n) <ℕ n) ≡ false
  nlt-ss zero    = refl
  nlt-ss (suc n) = nlt-ss n
  lt-sst : ∀ n → T (n <ℕ suc (suc n))
  lt-sst n = <-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n))
  ne-ss : ∀ n → (suc (suc n) ==ℕ n) ≡ false
  ne-ss zero    = refl
  ne-ss (suc n) = ne-ss n

------------------------------------------------------------------------
-- The base square, on tables (left input moving): both boundary
-- composites of the square, with the moving cell Z of dimension D ≥
-- k+2 and the fixed cell W of dimension k+2, are cut D (along k Z W).

module BaseL (k D : Nat) (Z W : Tab) (cZ : Cell D Z) (cW : Cell (suc (suc k)) W) where
  private
    K1 K2 : Nat
    K1 = suc k ; K2 = suc (suc k)
    W-top : ∀ b c → W K2 b c ≡ W K2 false c
    W-top b c = trans (un cW K2 b c) (tr-eq K2 false W b c)
    W-hi : ∀ i b c → T (K2 <ℕ i) → W i b c ≡ 0
    W-hi i b c p = trans (un cW i b c) (tr-gt K2 false W i b c p)
    Z-hi : ∀ i b c → T (D <ℕ i) → Z i b c ≡ 0
    Z-hi i b c p = trans (un cZ i b c) (tr-gt D false Z i b c p)
    Z-top : ∀ b c → Z D b c ≡ Z D false c
    Z-top b c = trans (un cZ D b c) (tr-eq D false Z b c)

  C : Tab
  C = cut D (along k Z W)

  P1 P2 Q1 Q2 : Tab
  P1 = cut K2 (along k (cut K1 (trunc K1 false Z)) W)
  P2 = cut D (along k Z (cut K1 (trunc K1 true W)))
  Q1 = cut D (along k Z (cut K1 (trunc K1 false W)))
  Q2 = cut K2 (along k (cut K1 (trunc K1 true Z)) W)

  srcL-eq : D ≡ K2 → cut K2 (along K1 P1 P2) ≗ C
  srcL-eq refl i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k)) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k with b
  ...   | true = refl
  ...   | false = refl
  srcL-eq refl i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k with b
  ...   | true = refl
  ...   | false = refl
  srcL-eq refl i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 =
    trans (cong (λ e → e + (Z K2 false c + 0)) (sym (W-top false c))) (trans (+-comm (W K2 false c) _) (cong (_+ W K2 false c) (+-zeroR _)))
  ... | GT r rewrite gt-nlt i K2 r | gt-ne i K2 r = refl

  srcL-lt : T (K2 <ℕ D) → cut D (along K1 (cut K2 P1) P2) ≗ C
  srcL-lt kD i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k))
                   | ≡T (<-trans′ i K2 D (<-trans′ i k K2 p (lt-sst k)) kD) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k | ≡T (<-trans′ k K2 D (lt-sst k) kD) with b
  ...   | true = refl
  ...   | false = refl
  srcL-lt kD i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k
                      | ≡T (<-trans′ K1 K2 D (lt-suc K1) kD) with b
  ...   | true = refl
  ...   | false = refl
  srcL-lt kD i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 | ≡T kD =
    trans (cong (W K2 false c +_) (+-zeroR _)) (trans (+-comm (W K2 false c) _) (cong (Z K2 b c +_) (sym (W-top b c))))
  ... | GT r with ord3 i D
  ...   | LT s rewrite gt-nlt i K2 r | gt-ne i K2 r | gt-nlt i K1 q | gt-ne i K1 q | gt-nlt i k p | gt-ne i k p | ≡T s =
    trans (+-zeroR _) (sym (trans (cong (Z i b c +_) (W-hi i b c r)) (+-zeroR _)))
  ...   | EQ refl rewrite gt-nlt D K2 r | gt-ne D K2 r | gt-nlt D K1 q | gt-ne D K1 q | gt-nlt D k p | gt-ne D k p | <-irr D | ==-refl D =
    trans (+-zeroR _) (sym (trans (cong (Z D false c +_) (W-hi D false c r)) (+-zeroR _)))
  ...   | GT s rewrite gt-nlt i D s | gt-ne i D s = refl

  tgtL-eq : D ≡ K2 → cut K2 (along K1 Q1 Q2) ≗ C
  tgtL-eq refl i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k)) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k with b
  ...   | true = refl
  ...   | false = refl
  tgtL-eq refl i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k with b
  ...   | true = refl
  ...   | false = refl
  tgtL-eq refl i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 =
    cong (_+ W K2 false c) (+-zeroR _)
  ... | GT r rewrite gt-nlt i K2 r | gt-ne i K2 r = refl

  tgtL-lt : T (K2 <ℕ D) → cut D (along K1 Q1 (cut K2 Q2)) ≗ C
  tgtL-lt kD i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k))
                   | ≡T (<-trans′ i K2 D (<-trans′ i k K2 p (lt-sst k)) kD) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k | ≡T (<-trans′ k K2 D (lt-sst k) kD) with b
  ...   | true = refl
  ...   | false = refl
  tgtL-lt kD i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k
                      | ≡T (<-trans′ K1 K2 D (lt-suc K1) kD) with b
  ...   | true = refl
  ...   | false = refl
  tgtL-lt kD i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 | ≡T kD =
    cong₂ _+_ (+-zeroR _) (sym (W-top b c))
  ... | GT r with ord3 i D
  ...   | LT s rewrite gt-nlt i K2 r | gt-ne i K2 r | gt-nlt i K1 q | gt-ne i K1 q | gt-nlt i k p | gt-ne i k p | ≡T s =
    trans (+-zeroR _) (trans (+-zeroR _) (sym (trans (cong (Z i b c +_) (W-hi i b c r)) (+-zeroR _))))
  ...   | EQ refl rewrite gt-nlt D K2 r | gt-ne D K2 r | gt-nlt D K1 q | gt-ne D K1 q | gt-nlt D k p | gt-ne D k p | <-irr D | ==-refl D =
    trans (+-zeroR _) (trans (+-zeroR _) (sym (trans (cong (Z D false c +_) (W-hi D false c r)) (+-zeroR _))))
  ...   | GT s rewrite gt-nlt i D s | gt-ne i D s = refl

------------------------------------------------------------------------
-- The left family (moving left input), by induction on the number of
-- variations.

private
  lt-plus : ∀ k n → T (k <ℕ suc (k + n))
  lt-plus zero    n = tt
  lt-plus (suc k) n = lt-plus k n

module LeftFamily (genTab : Nat → Nat → Tab) (ρ : String → Tab) (k : Nat)
                  (cW : Cell (suc (suc k)) (ρ "G")) where
  open Eval genTab
  open UTerms genTab ρ

  G : Tm
  G = v (suc (suc k)) "G"
  W : Tab
  W = ρ "G"

  dn : Nat → Nat
  dn n = suc (suc (k + n))

  st : Nat → Stage
  st n = varStage false k n G

  mdim-eq : ∀ n → Stage.mdim (st n) ≡ dn n
  mdim-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  mdim-eq (suc n) = trans (cong suc (mdim-eq n)) (cong (λ e → suc (suc e)) (sym (+-sucR k n)))

  E-ev : ∀ n x → evS ρ (Stage.E (st n) x) ≡ cut (dn n) (along k (evS ρ x) W)
  E-ev zero    x = cong (λ e → cut (suc (suc e)) (along k (evS ρ x) W)) (sym (+-zeroR k))
  E-ev (suc n) x = refl

  E-dim : ∀ n x → dim (Stage.E (st n) x) ≡ suc (dn n)
  E-dim zero    x = cong (λ e → suc (suc (suc e))) (sym (+-zeroR k))
  E-dim (suc n) x = refl

  module AtD (D : Nat) (cZ : Cell D (ρ "X")) where
    Z : Tab
    Z = ρ "X"
    z : Tm
    z = v D "X"
    C : Tab
    C = cut D (along k Z W)

    Bm : Nat → Bool → Tab
    Bm d s = cut d (along k (trunc d s Z) W)

    module Fl (d : Nat) (kd : T (suc k <ℕ d)) (dD : T (d <ℕ D)) where
      k<d : T (k <ℕ d)
      k<d = <-trans′ k (suc k) d (lt-suc k) kd

      low : ∀ s i b c → T (i <ℕ d) → Bm d s i b c ≡ C i b c
      low s i b c p with ord3 i k
      ... | LT q = trans (tr-lt d false (along k (trunc d s Z) W) i b c p)
                     (trans (al-lt k (trunc d s Z) W i b c q)
                       (trans (tr-lt d s Z i b c p)
                         (sym (trans (tr-lt D false (along k Z W) i b c (<-trans′ i d D p dD)) (al-lt k Z W i b c q)))))
      ... | EQ refl = trans (tr-lt d false (along k (trunc d s Z) W) k b c p)
                        (trans (al-eq k (trunc d s Z) W b c)
                          (trans (sel b)
                            (sym (trans (tr-lt D false (along k Z W) k b c (<-trans′ k d D p dD)) (al-eq k Z W b c)))))
        where sel : ∀ b → (if b then W k b c else trunc d s Z k b c) ≡ (if b then W k b c else Z k b c)
              sel true  = refl
              sel false = tr-lt d s Z k false c p
      ... | GT q = trans (tr-lt d false (along k (trunc d s Z) W) i b c p)
                     (trans (al-gt k (trunc d s Z) W i b c q)
                       (trans (cong (_+ W i b c) (tr-lt d s Z i b c p))
                         (sym (trans (tr-lt D false (along k Z W) i b c (<-trans′ i d D p dD)) (al-gt k Z W i b c q)))))

      high : ∀ s i b c → T (d <ℕ i) → Bm d s i b c ≡ 0
      high s i b c p = tr-gt d false (along k (trunc d s Z) W) i b c p

      bd-false : ∀ c → Bm d false d false c ≡ C d false c
      bd-false c = trans (tr-eq d false (along k (trunc d false Z) W) false c)
                     (trans (al-gt k (trunc d false Z) W d false c k<d)
                       (trans (cong (_+ W d false c) (tr-eq d false Z false c))
                         (sym (trans (tr-lt D false (along k Z W) d false c dD) (al-gt k Z W d false c k<d)))))

      W-side : ∀ c → W d false c ≡ W d true c
      W-side c with ord3 d (suc (suc k))
      ... | LT q = ⊥-elim (lt-gap (suc k) d kd q)
      ... | EQ refl = trans (trans (un cW (suc (suc k)) false c) (tr-eq (suc (suc k)) false W false c))
                            (sym (trans (un cW (suc (suc k)) true c) (tr-eq (suc (suc k)) false W true c)))
      ... | GT q = trans (trans (un cW d false c) (tr-gt (suc (suc k)) false W d false c q))
                         (sym (trans (un cW d true c) (tr-gt (suc (suc k)) false W d true c q)))

      bd-true : ∀ c → Bm d true d true c ≡ C d true c
      bd-true c = trans (tr-eq d false (along k (trunc d true Z) W) true c)
                    (trans (al-gt k (trunc d true Z) W d false c k<d)
                      (trans (cong₂ _+_ (tr-eq d true Z false c) (W-side c))
                        (sym (trans (tr-lt D false (along k Z W) d true c dD) (al-gt k Z W d true c k<d)))))

    record Ok (s : Stage) : Set where
      field
        L≗ : evS ρ (Stage.Lf s z) ≗ C
        T≗ : evS ρ (Stage.Tf s z) ≗ C
        Ld : dim (Stage.Lf s z) ≡ D
        Td : dim (Stage.Tf s z) ≡ D
    open Ok

    stepL : ∀ (s : Stage) (h : Tm → Tm) (d : Nat) → Stage.mdim s ≡ d →
            (∀ x → evS ρ (Stage.E s x) ≡ cut d (along k (evS ρ x) W)) →
            (∀ x → dim (Stage.E s x) ≡ suc d) →
            T (suc k <ℕ d) → T (d <ℕ D) → Ok s → Ok (leftV h s)
    stepL s h d refl Eev Edim kd dD ok = record { L≗ = L′ ; T≗ = T′ ; Ld = Ld′ ; Td = Td′ }
      where
      open Fl d kd dD
      e⁻ e⁺ : Tm
      e⁻ = Stage.E s (face d false z)
      e⁺ = Stage.E s (face d true z)
      E≗ : ∀ b → evS ρ (Stage.E s (face d b z)) ≗ Bm d b
      E≗ b i bb c = trans (cong (λ X → X i bb c) (Eev (face d b z)))
                     (trunc-≗ d false (along-≗ k (face-v d D b "X" dD) (≗-refl {W})) i bb c)
      cases = lt-suc-cases (suc d) D dD
      L′ : evS ρ (paste e⁻ (Stage.Tf s z)) ≗ C
      L′ with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq e⁻ (Stage.Tf s z) (suc d) (Edim _) (trans (Td ok) (sym eq))))
                        (≗-trans (trunc-≗ (suc d) false (along-≗ d (E≗ false) (T≗ ok)))
                          (Flank.left-eq d D C (Bm d false) (cut-cell′ D (along k Z W)) dD (low false) (high false) bd-false (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-lt e⁻ (Stage.Tf s z) (suc d) D (Edim _) (Td ok) lt))
                        (≗-trans (trunc-≗ D false (along-≗ d (trunc-≗ (suc d) false (E≗ false)) (T≗ ok)))
                          (Flank.left-lt d D C (Bm d false) (cut-cell′ D (along k Z W)) dD (low false) (high false) bd-false lt))
      T′ : evS ρ (paste (Stage.Lf s z) e⁺) ≗ C
      T′ with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (Stage.Lf s z) e⁺ (suc d) (trans (Ld ok) (sym eq)) (Edim _)))
                        (≗-trans (trunc-≗ (suc d) false (along-≗ d (L≗ ok) (E≗ true)))
                          (Flank.right-eq d D C (Bm d true) (cut-cell′ D (along k Z W)) dD (low true) (high true) bd-true (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-gt (Stage.Lf s z) e⁺ D (suc d) (Ld ok) (Edim _) lt))
                        (≗-trans (trunc-≗ D false (along-≗ d (L≗ ok) (trunc-≗ (suc d) false (E≗ true))))
                          (Flank.right-lt d D C (Bm d true) (cut-cell′ D (along k Z W)) dD (low true) (high true) bd-true lt))
      Ld′ : dim (paste e⁻ (Stage.Tf s z)) ≡ D
      Ld′ with cases
      ... | inj₂ eq = trans (dim-paste-eq e⁻ (Stage.Tf s z) (suc d) (Edim _) (trans (Td ok) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt e⁻ (Stage.Tf s z) (suc d) D (Edim _) (Td ok) lt
      Td′ : dim (paste (Stage.Lf s z) e⁺) ≡ D
      Td′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.Lf s z) e⁺ (suc d) (trans (Ld ok) (sym eq)) (Edim _)) eq
      ... | inj₁ lt = dim-paste-gt (Stage.Lf s z) e⁺ D (suc d) (Ld ok) (Edim _) lt

    baseL : T (suc (suc k) <ℕ suc D) → Ok (st zero)
    baseL h = record { L≗ = L0 ; T≗ = T0 ; Ld = Ld0 ; Td = Td0 }
      where
      K1 K2 : Nat
      K1 = suc k ; K2 = suc (suc k)
      k1D : T (K1 <ℕ D)
      k1D = h
      open BaseL k D Z W cZ cW using (srcL-eq; srcL-lt; tgtL-eq; tgtL-lt)
      ef : ∀ b → evS ρ (face K1 b z) ≗ trunc K1 b Z
      ef b = face-v K1 D b "X" k1D
      df : ∀ b → dim (face K1 b z) ≡ K1
      df b = face-dim K1 D b "X" k1D
      eg : ∀ b → evS ρ (face K1 b G) ≗ trunc K1 b W
      eg b = face-v K1 K2 b "G" (lt-suc K1)
      dg : ∀ b → dim (face K1 b G) ≡ K1
      dg b = face-dim K1 K2 b "G" (lt-suc K1)
      -- the four whiskers
      wf : Bool → Tm
      wf b = paste (face K1 b z) G
      wg : Bool → Tm
      wg b = paste z (face K1 b G)
      wf-ev : ∀ b → evS ρ (wf b) ≗ cut K2 (along k (cut K1 (trunc K1 b Z)) W)
      wf-ev b = ≗-trans (λ i bb c → cong (λ X → X i bb c) (ev-paste-lt (face K1 b z) G K1 K2 (df b) refl (lt-suc K1)))
                        (trunc-≗ K2 false (along-≗ k (trunc-≗ K1 false (ef b)) (≗-refl {W})))
      wf-dim : ∀ b → dim (wf b) ≡ K2
      wf-dim b = dim-paste-lt (face K1 b z) G K1 K2 (df b) refl (lt-suc K1)
      wg-ev : ∀ b → evS ρ (wg b) ≗ cut D (along k Z (cut K1 (trunc K1 b W)))
      wg-ev b = ≗-trans (λ i bb c → cong (λ X → X i bb c) (ev-paste-gt z (face K1 b G) D K1 refl (dg b) k1D))
                        (trunc-≗ D false (along-≗ k (≗-refl {Z}) (trunc-≗ K1 false (eg b))))
      wg-dim : ∀ b → dim (wg b) ≡ D
      wg-dim b = dim-paste-gt z (face K1 b G) D K1 refl (dg b) k1D
      cases = lt-suc-cases K2 D h
      L0 : evS ρ (paste (wf false) (wg true)) ≗ C
      L0 with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (wf false) (wg true) K2 (wf-dim false) (trans (wg-dim true) (sym eq))))
                        (≗-trans (trunc-≗ K2 false (along-≗ K1 (wf-ev false) (wg-ev true))) (srcL-eq (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-lt (wf false) (wg true) K2 D (wf-dim false) (wg-dim true) lt))
                        (≗-trans (trunc-≗ D false (along-≗ K1 (trunc-≗ K2 false (wf-ev false)) (wg-ev true))) (srcL-lt lt))
      T0 : evS ρ (paste (wg false) (wf true)) ≗ C
      T0 with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (wg false) (wf true) K2 (trans (wg-dim false) (sym eq)) (wf-dim true)))
                        (≗-trans (trunc-≗ K2 false (along-≗ K1 (wg-ev false) (wf-ev true))) (tgtL-eq (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-gt (wg false) (wf true) D K2 (wg-dim false) (wf-dim true) lt))
                        (≗-trans (trunc-≗ D false (along-≗ K1 (wg-ev false) (trunc-≗ K2 false (wf-ev true)))) (tgtL-lt lt))
      Ld0 : dim (paste (wf false) (wg true)) ≡ D
      Ld0 with cases
      ... | inj₂ eq = trans (dim-paste-eq (wf false) (wg true) K2 (wf-dim false) (trans (wg-dim true) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt (wf false) (wg true) K2 D (wf-dim false) (wg-dim true) lt
      Td0 : dim (paste (wg false) (wf true)) ≡ D
      Td0 with cases
      ... | inj₂ eq = trans (dim-paste-eq (wg false) (wf true) K2 (trans (wg-dim false) (sym eq)) (wf-dim true)) eq
      ... | inj₁ lt = dim-paste-gt (wg false) (wf true) D K2 (wg-dim false) (wf-dim true) lt

    main : ∀ n → T (dn n <ℕ suc D) → Ok (st n)
    main zero    h = baseL (subst (λ e → T (suc (suc e) <ℕ suc D)) (+-zeroR k) h)
    main (suc n) h = stepL (st n) (λ x → S.opT (S.varT false k (suc n)) x G) (dn n) (mdim-eq n) (E-ev n) (E-dim n)
                       (lt-plus k n) dD (main n (lt-sucR (dn n) D dD))
      where dD : T (dn n <ℕ D)
            dD = subst (λ e → T (suc (suc e) <ℕ suc D)) (+-sucR k n) h

  -- the n-th left variation, as SigP.varOp states it: both boundary
  -- terms and both faces of the head evaluate to the composite
  module _ (n : Nat) (cZ : Cell (dn n) (ρ "X")) where
    private
      ok = AtD.main (dn n) cZ n (lt-suc (dn n))
      ap = OpSpec.applied (varOp false k n)
    open AtD (dn n) cZ using (Ok)

    varL-src : evS ρ (OpSpec.srcO (varOp false k n)) ≗ cut (dn n) (along k (ρ "X") W)
    varL-src = Ok.L≗ ok

    varL-tgt : evS ρ (OpSpec.tgtO (varOp false k n)) ≗ cut (dn n) (along k (ρ "X") W)
    varL-tgt = Ok.T≗ ok

    varL-head : ∀ s → trunc (dn n) s (evS ρ ap) ≗ cut (dn n) (along k (ρ "X") W)
    varL-head s = trunc-cut (dn n) s (along k (ρ "X") W)

    -- the operation's boundary conditions in the chain reading
    varL-sat-src : evS ρ (S.sF (dim ap) ap) ≗ evS ρ (OpSpec.srcO (varOp false k n))
    varL-sat-src = ≗-trans (varL-head false) (≗-sym varL-src)
    varL-sat-tgt : evS ρ (S.tF (dim ap) ap) ≗ evS ρ (OpSpec.tgtO (varOp false k n))
    varL-sat-tgt = ≗-trans (varL-head true) (≗-sym varL-tgt)

------------------------------------------------------------------------
-- The base square with the right input moving: F fixed of dimension
-- k+2, Z moving of dimension D ≥ k+2; both composites are
-- cut D (along k F Z).

module BaseR (k D : Nat) (F Z : Tab) (cF : Cell (suc (suc k)) F) (cZ : Cell D Z) where
  private
    K1 K2 : Nat
    K1 = suc k ; K2 = suc (suc k)
    F-top : ∀ b c → F K2 b c ≡ F K2 false c
    F-top b c = trans (un cF K2 b c) (tr-eq K2 false F b c)
    F-hi : ∀ i b c → T (K2 <ℕ i) → F i b c ≡ 0
    F-hi i b c p = trans (un cF i b c) (tr-gt K2 false F i b c p)

  C : Tab
  C = cut D (along k F Z)

  R1 R2 S1 S2 : Tab
  R1 = cut D (along k (cut K1 (trunc K1 false F)) Z)
  R2 = cut K2 (along k F (cut K1 (trunc K1 true Z)))
  S1 = cut K2 (along k F (cut K1 (trunc K1 false Z)))
  S2 = cut D (along k (cut K1 (trunc K1 true F)) Z)

  srcR-eq : D ≡ K2 → cut K2 (along K1 R1 R2) ≗ C
  srcR-eq refl i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k)) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k with b
  ...   | true = refl
  ...   | false = refl
  srcR-eq refl i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k with b
  ...   | true = refl
  ...   | false = refl
  srcR-eq refl i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 =
    trans (cong (Z K2 false c +_) (+-zeroR _)) (+-comm (Z K2 false c) _)
  ... | GT r rewrite gt-nlt i K2 r | gt-ne i K2 r = refl

  srcR-lt : T (K2 <ℕ D) → cut D (along K1 R1 (cut K2 R2)) ≗ C
  srcR-lt kD i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k))
                   | ≡T (<-trans′ i K2 D (<-trans′ i k K2 p (lt-sst k)) kD) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k | ≡T (<-trans′ k K2 D (lt-sst k) kD) with b
  ...   | true = refl
  ...   | false = refl
  srcR-lt kD i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k
                      | ≡T (<-trans′ K1 K2 D (lt-suc K1) kD) with b
  ...   | true = refl
  ...   | false = refl
  srcR-lt kD i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 | ≡T kD =
    trans (cong (Z K2 b c +_) (trans (+-zeroR _) (sym (F-top b c)))) (+-comm (Z K2 b c) _)
  ... | GT r with ord3 i D
  ...   | LT s rewrite gt-nlt i K2 r | gt-ne i K2 r | gt-nlt i K1 q | gt-ne i K1 q | gt-nlt i k p | gt-ne i k p | ≡T s =
    trans (+-zeroR _) (sym (cong (_+ Z i b c) (F-hi i b c r)))
  ...   | EQ refl rewrite gt-nlt D K2 r | gt-ne D K2 r | gt-nlt D K1 q | gt-ne D K1 q | gt-nlt D k p | gt-ne D k p | <-irr D | ==-refl D =
    trans (+-zeroR _) (sym (cong (_+ Z D false c) (F-hi D false c r)))
  ...   | GT s rewrite gt-nlt i D s | gt-ne i D s = refl

  tgtR-eq : D ≡ K2 → cut K2 (along K1 S1 S2) ≗ C
  tgtR-eq refl i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k)) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k with b
  ...   | true = refl
  ...   | false = refl
  tgtR-eq refl i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k with b
  ...   | true = refl
  ...   | false = refl
  tgtR-eq refl i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 =
    cong (_+ Z K2 false c) (+-zeroR _)
  ... | GT r rewrite gt-nlt i K2 r | gt-ne i K2 r = refl

  tgtR-lt : T (K2 <ℕ D) → cut D (along K1 (cut K2 S1) S2) ≗ C
  tgtR-lt kD i b c with ord3 i k
  ... | LT p rewrite ≡T p | ≡T (<-trans′ i k K1 p (lt-suc k)) | ≡T (<-trans′ i k K2 p (lt-sst k))
                   | ≡T (<-trans′ i K2 D (<-trans′ i k K2 p (lt-sst k)) kD) = refl
  ... | EQ refl rewrite <-irr k | ==-refl k | lt-s k | lt-ss k | ≡T (<-trans′ k K2 D (lt-sst k) kD) with b
  ...   | true = refl
  ...   | false = refl
  tgtR-lt kD i b c | GT p with ord3 i K1
  ... | LT q = ⊥-elim (lt-gap k i p q)
  ... | EQ refl rewrite nlt-s k | ne-s k | <-irr K1 | ==-refl K1 | lt-s K1 | <-irr k | ==-refl k
                      | ≡T (<-trans′ K1 K2 D (lt-suc K1) kD) with b
  ...   | true = refl
  ...   | false = refl
  tgtR-lt kD i b c | GT p | GT q with ord3 i K2
  ... | LT r = ⊥-elim (lt-gap K1 i q r)
  ... | EQ refl rewrite nlt-ss k | ne-ss k | nlt-s K1 | ne-s K1 | <-irr K2 | ==-refl K2 | ≡T kD =
    cong (_+ Z K2 b c) (trans (+-zeroR _) (sym (F-top b c)))
  ... | GT r with ord3 i D
  ...   | LT s rewrite gt-nlt i K2 r | gt-ne i K2 r | gt-nlt i K1 q | gt-ne i K1 q | gt-nlt i k p | gt-ne i k p | ≡T s =
    sym (cong (_+ Z i b c) (F-hi i b c r))
  ...   | EQ refl rewrite gt-nlt D K2 r | gt-ne D K2 r | gt-nlt D K1 q | gt-ne D K1 q | gt-nlt D k p | gt-ne D k p | <-irr D | ==-refl D =
    sym (cong (_+ Z D false c) (F-hi D false c r))
  ...   | GT s rewrite gt-nlt i D s | gt-ne i D s = refl

------------------------------------------------------------------------
-- The right family (moving right input).

module RightFamily (genTab : Nat → Nat → Tab) (ρ : String → Tab) (k : Nat)
                   (cF : Cell (suc (suc k)) (ρ "F")) where
  open Eval genTab
  open UTerms genTab ρ

  Fm : Tm
  Fm = v (suc (suc k)) "F"
  Fv : Tab
  Fv = ρ "F"

  dn : Nat → Nat
  dn n = suc (suc (k + n))

  st : Nat → Stage
  st n = varStage true k n Fm

  mdim-eq : ∀ n → Stage.mdim (st n) ≡ dn n
  mdim-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  mdim-eq (suc n) = trans (cong suc (mdim-eq n)) (cong (λ e → suc (suc e)) (sym (+-sucR k n)))

  E-ev : ∀ n x → evS ρ (Stage.E (st n) x) ≡ cut (dn n) (along k Fv (evS ρ x))
  E-ev zero    x = cong (λ e → cut (suc (suc e)) (along k Fv (evS ρ x))) (sym (+-zeroR k))
  E-ev (suc n) x = refl

  E-dim : ∀ n x → dim (Stage.E (st n) x) ≡ suc (dn n)
  E-dim zero    x = cong (λ e → suc (suc (suc e))) (sym (+-zeroR k))
  E-dim (suc n) x = refl

  module AtD (D : Nat) (cZ : Cell D (ρ "Y")) where
    Z : Tab
    Z = ρ "Y"
    z : Tm
    z = v D "Y"
    C : Tab
    C = cut D (along k Fv Z)

    Bm : Nat → Bool → Tab
    Bm d s = cut d (along k Fv (trunc d s Z))

    module Fl (d : Nat) (kd : T (suc k <ℕ d)) (dD : T (d <ℕ D)) where
      k<d : T (k <ℕ d)
      k<d = <-trans′ k (suc k) d (lt-suc k) kd

      low : ∀ s i b c → T (i <ℕ d) → Bm d s i b c ≡ C i b c
      low s i b c p with ord3 i k
      ... | LT q = trans (tr-lt d false (along k Fv (trunc d s Z)) i b c p)
                     (trans (al-lt k Fv (trunc d s Z) i b c q)
                       (sym (trans (tr-lt D false (along k Fv Z) i b c (<-trans′ i d D p dD)) (al-lt k Fv Z i b c q))))
      ... | EQ refl = trans (tr-lt d false (along k Fv (trunc d s Z)) k b c p)
                        (trans (al-eq k Fv (trunc d s Z) b c)
                          (trans (sel b)
                            (sym (trans (tr-lt D false (along k Fv Z) k b c (<-trans′ k d D p dD)) (al-eq k Fv Z b c)))))
        where sel : ∀ b → (if b then trunc d s Z k b c else Fv k b c) ≡ (if b then Z k b c else Fv k b c)
              sel true  = tr-lt d s Z k true c p
              sel false = refl
      ... | GT q = trans (tr-lt d false (along k Fv (trunc d s Z)) i b c p)
                     (trans (al-gt k Fv (trunc d s Z) i b c q)
                       (trans (cong (Fv i b c +_) (tr-lt d s Z i b c p))
                         (sym (trans (tr-lt D false (along k Fv Z) i b c (<-trans′ i d D p dD)) (al-gt k Fv Z i b c q)))))

      high : ∀ s i b c → T (d <ℕ i) → Bm d s i b c ≡ 0
      high s i b c p = tr-gt d false (along k Fv (trunc d s Z)) i b c p

      bd-false : ∀ c → Bm d false d false c ≡ C d false c
      bd-false c = trans (tr-eq d false (along k Fv (trunc d false Z)) false c)
                     (trans (al-gt k Fv (trunc d false Z) d false c k<d)
                       (trans (cong (Fv d false c +_) (tr-eq d false Z false c))
                         (sym (trans (tr-lt D false (along k Fv Z) d false c dD) (al-gt k Fv Z d false c k<d)))))

      F-side : ∀ c → Fv d false c ≡ Fv d true c
      F-side c with ord3 d (suc (suc k))
      ... | LT q = ⊥-elim (lt-gap (suc k) d kd q)
      ... | EQ refl = trans (trans (un cF (suc (suc k)) false c) (tr-eq (suc (suc k)) false Fv false c))
                            (sym (trans (un cF (suc (suc k)) true c) (tr-eq (suc (suc k)) false Fv true c)))
      ... | GT q = trans (trans (un cF d false c) (tr-gt (suc (suc k)) false Fv d false c q))
                         (sym (trans (un cF d true c) (tr-gt (suc (suc k)) false Fv d true c q)))

      bd-true : ∀ c → Bm d true d true c ≡ C d true c
      bd-true c = trans (tr-eq d false (along k Fv (trunc d true Z)) true c)
                    (trans (al-gt k Fv (trunc d true Z) d false c k<d)
                      (trans (cong₂ _+_ (F-side c) (tr-eq d true Z false c))
                        (sym (trans (tr-lt D false (along k Fv Z) d true c dD) (al-gt k Fv Z d true c k<d)))))

    record Ok (s : Stage) : Set where
      field
        L≗ : evS ρ (Stage.Lf s z) ≗ C
        T≗ : evS ρ (Stage.Tf s z) ≗ C
        Ld : dim (Stage.Lf s z) ≡ D
        Td : dim (Stage.Tf s z) ≡ D
    open Ok

    stepR : ∀ (s : Stage) (h : Tm → Tm) (d : Nat) → Stage.mdim s ≡ d →
            (∀ x → evS ρ (Stage.E s x) ≡ cut d (along k Fv (evS ρ x))) →
            (∀ x → dim (Stage.E s x) ≡ suc d) →
            T (suc k <ℕ d) → T (d <ℕ D) → Ok s → Ok (rightV h s)
    stepR s h d refl Eev Edim kd dD ok = record { L≗ = L′ ; T≗ = T′ ; Ld = Ld′ ; Td = Td′ }
      where
      open Fl d kd dD
      e⁻ e⁺ : Tm
      e⁻ = Stage.E s (face d false z)
      e⁺ = Stage.E s (face d true z)
      E≗ : ∀ b → evS ρ (Stage.E s (face d b z)) ≗ Bm d b
      E≗ b i bb c = trans (cong (λ X → X i bb c) (Eev (face d b z)))
                     (trunc-≗ d false (along-≗ k (≗-refl {Fv}) (face-v d D b "Y" dD)) i bb c)
      cases = lt-suc-cases (suc d) D dD
      L′ : evS ρ (paste (Stage.Lf s z) e⁺) ≗ C
      L′ with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (Stage.Lf s z) e⁺ (suc d) (trans (Ld ok) (sym eq)) (Edim _)))
                        (≗-trans (trunc-≗ (suc d) false (along-≗ d (L≗ ok) (E≗ true)))
                          (Flank.right-eq d D C (Bm d true) (cut-cell′ D (along k Fv Z)) dD (low true) (high true) bd-true (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-gt (Stage.Lf s z) e⁺ D (suc d) (Ld ok) (Edim _) lt))
                        (≗-trans (trunc-≗ D false (along-≗ d (L≗ ok) (trunc-≗ (suc d) false (E≗ true))))
                          (Flank.right-lt d D C (Bm d true) (cut-cell′ D (along k Fv Z)) dD (low true) (high true) bd-true lt))
      T′ : evS ρ (paste e⁻ (Stage.Tf s z)) ≗ C
      T′ with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq e⁻ (Stage.Tf s z) (suc d) (Edim _) (trans (Td ok) (sym eq))))
                        (≗-trans (trunc-≗ (suc d) false (along-≗ d (E≗ false) (T≗ ok)))
                          (Flank.left-eq d D C (Bm d false) (cut-cell′ D (along k Fv Z)) dD (low false) (high false) bd-false (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-lt e⁻ (Stage.Tf s z) (suc d) D (Edim _) (Td ok) lt))
                        (≗-trans (trunc-≗ D false (along-≗ d (trunc-≗ (suc d) false (E≗ false)) (T≗ ok)))
                          (Flank.left-lt d D C (Bm d false) (cut-cell′ D (along k Fv Z)) dD (low false) (high false) bd-false lt))
      Ld′ : dim (paste (Stage.Lf s z) e⁺) ≡ D
      Ld′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.Lf s z) e⁺ (suc d) (trans (Ld ok) (sym eq)) (Edim _)) eq
      ... | inj₁ lt = dim-paste-gt (Stage.Lf s z) e⁺ D (suc d) (Ld ok) (Edim _) lt
      Td′ : dim (paste e⁻ (Stage.Tf s z)) ≡ D
      Td′ with cases
      ... | inj₂ eq = trans (dim-paste-eq e⁻ (Stage.Tf s z) (suc d) (Edim _) (trans (Td ok) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt e⁻ (Stage.Tf s z) (suc d) D (Edim _) (Td ok) lt

    baseR : T (suc (suc k) <ℕ suc D) → Ok (st zero)
    baseR h = record { L≗ = L0 ; T≗ = T0 ; Ld = Ld0 ; Td = Td0 }
      where
      K1 K2 : Nat
      K1 = suc k ; K2 = suc (suc k)
      k1D : T (K1 <ℕ D)
      k1D = h
      open BaseR k D Fv Z cF cZ using (srcR-eq; srcR-lt; tgtR-eq; tgtR-lt)
      ez : ∀ b → evS ρ (face K1 b z) ≗ trunc K1 b Z
      ez b = face-v K1 D b "Y" k1D
      dz : ∀ b → dim (face K1 b z) ≡ K1
      dz b = face-dim K1 D b "Y" k1D
      eF : ∀ b → evS ρ (face K1 b Fm) ≗ trunc K1 b Fv
      eF b = face-v K1 K2 b "F" (lt-suc K1)
      dF : ∀ b → dim (face K1 b Fm) ≡ K1
      dF b = face-dim K1 K2 b "F" (lt-suc K1)
      wF : Bool → Tm
      wF b = paste (face K1 b Fm) z
      wZ : Bool → Tm
      wZ b = paste Fm (face K1 b z)
      wF-ev : ∀ b → evS ρ (wF b) ≗ cut D (along k (cut K1 (trunc K1 b Fv)) Z)
      wF-ev b = ≗-trans (λ i bb c → cong (λ X → X i bb c) (ev-paste-lt (face K1 b Fm) z K1 D (dF b) refl k1D))
                        (trunc-≗ D false (along-≗ k (trunc-≗ K1 false (eF b)) (≗-refl {Z})))
      wF-dim : ∀ b → dim (wF b) ≡ D
      wF-dim b = dim-paste-lt (face K1 b Fm) z K1 D (dF b) refl k1D
      wZ-ev : ∀ b → evS ρ (wZ b) ≗ cut K2 (along k Fv (cut K1 (trunc K1 b Z)))
      wZ-ev b = ≗-trans (λ i bb c → cong (λ X → X i bb c) (ev-paste-gt Fm (face K1 b z) K2 K1 refl (dz b) (lt-suc K1)))
                        (trunc-≗ K2 false (along-≗ k (≗-refl {Fv}) (trunc-≗ K1 false (ez b))))
      wZ-dim : ∀ b → dim (wZ b) ≡ K2
      wZ-dim b = dim-paste-gt Fm (face K1 b z) K2 K1 refl (dz b) (lt-suc K1)
      cases = lt-suc-cases K2 D h
      L0 : evS ρ (paste (wF false) (wZ true)) ≗ C
      L0 with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (wF false) (wZ true) K2 (trans (wF-dim false) (sym eq)) (wZ-dim true)))
                        (≗-trans (trunc-≗ K2 false (along-≗ K1 (wF-ev false) (wZ-ev true))) (srcR-eq (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-gt (wF false) (wZ true) D K2 (wF-dim false) (wZ-dim true) lt))
                        (≗-trans (trunc-≗ D false (along-≗ K1 (wF-ev false) (trunc-≗ K2 false (wZ-ev true)))) (srcR-lt lt))
      T0 : evS ρ (paste (wZ false) (wF true)) ≗ C
      T0 with cases
      ... | inj₂ eq = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-eq (wZ false) (wF true) K2 (wZ-dim false) (trans (wF-dim true) (sym eq))))
                        (≗-trans (trunc-≗ K2 false (along-≗ K1 (wZ-ev false) (wF-ev true))) (tgtR-eq (sym eq)))
      ... | inj₁ lt = ≗-trans (λ i b c → cong (λ X → X i b c) (ev-paste-lt (wZ false) (wF true) K2 D (wZ-dim false) (wF-dim true) lt))
                        (≗-trans (trunc-≗ D false (along-≗ K1 (trunc-≗ K2 false (wZ-ev false)) (wF-ev true))) (tgtR-lt lt))
      Ld0 : dim (paste (wF false) (wZ true)) ≡ D
      Ld0 with cases
      ... | inj₂ eq = trans (dim-paste-eq (wF false) (wZ true) K2 (trans (wF-dim false) (sym eq)) (wZ-dim true)) eq
      ... | inj₁ lt = dim-paste-gt (wF false) (wZ true) D K2 (wF-dim false) (wZ-dim true) lt
      Td0 : dim (paste (wZ false) (wF true)) ≡ D
      Td0 with cases
      ... | inj₂ eq = trans (dim-paste-eq (wZ false) (wF true) K2 (wZ-dim false) (trans (wF-dim true) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt (wZ false) (wF true) K2 D (wZ-dim false) (wF-dim true) lt

    main : ∀ n → T (dn n <ℕ suc D) → Ok (st n)
    main zero    h = baseR (subst (λ e → T (suc (suc e) <ℕ suc D)) (+-zeroR k) h)
    main (suc n) h = stepR (st n) (λ y → S.opT (S.varT true k (suc n)) Fm y) (dn n) (mdim-eq n) (E-ev n) (E-dim n)
                       (lt-plus k n) dD (main n (lt-sucR (dn n) D dD))
      where dD : T (dn n <ℕ D)
            dD = subst (λ e → T (suc (suc e) <ℕ suc D)) (+-sucR k n) h

  module _ (n : Nat) (cZ : Cell (dn n) (ρ "Y")) where
    private
      ok = AtD.main (dn n) cZ n (lt-suc (dn n))
      ap = OpSpec.applied (varOp true k n)
    open AtD (dn n) cZ using (Ok)

    varR-src : evS ρ (OpSpec.srcO (varOp true k n)) ≗ cut (dn n) (along k Fv (ρ "Y"))
    varR-src = Ok.L≗ ok

    varR-tgt : evS ρ (OpSpec.tgtO (varOp true k n)) ≗ cut (dn n) (along k Fv (ρ "Y"))
    varR-tgt = Ok.T≗ ok

    varR-head : ∀ s → trunc (dn n) s (evS ρ ap) ≗ cut (dn n) (along k Fv (ρ "Y"))
    varR-head s = trunc-cut (dn n) s (along k Fv (ρ "Y"))

    varR-sat-src : evS ρ (S.sF (dim ap) ap) ≗ evS ρ (OpSpec.srcO (varOp true k n))
    varR-sat-src = ≗-trans (varR-head false) (≗-sym varR-src)
    varR-sat-tgt : evS ρ (S.tF (dim ap) ap) ≗ evS ρ (OpSpec.tgtO (varOp true k n))
    varR-sat-tgt = ≗-trans (varR-head true) (≗-sym varR-tgt)
