{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Truncation of initial models from recursion alone: groupoid reading.
--
-- Checks the argument of notes/truncation-of-initial-models.md §§2-3, with
-- objects read as types (∞-groupoids) and without axiom K.
--
-- * Part 1 (Lemma F).  Let a : S L → L have a section `out`, for S a finitary
--   polynomial functor, and let ht : L → ℕ satisfy the height recursion.
--   A map h : L → L that commutes with a is the identity.  That a is an
--   equivalence is not needed; only the section is assumed.
--   The proof is recursion on ℕ into partial maps L → Maybe L.
-- * Part 2.  X is the initial algebra of S, K any pointed type.  If the
--   parameters and the set of operations are K-null (every map from K is
--   constant), so is X.  The intended K is the (n+1)-sphere, where K-null is
--   n-truncated; that equivalence is not proved here.
--
-- Function extensionality is a hypothesis, used in Part 2 only.  All types
-- are in the lowest universe.
--
-- Not covered: directed cells (the note uses parallel pairs in place of maps
-- from K), signatures with inverted operations, several sorts.
------------------------------------------------------------------------
module CaTTExp.Descent.TInitDerived where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

private
  variable
    ℓ ℓ′ : Level

_∙_ : {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

sym : {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

ap : {A : Set ℓ} {B : Set ℓ′} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

just-inj : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- The comparison of ℕ, as a map to Bool.
lt : Nat → Nat → Bool
lt m       zero    = false
lt zero    (suc n) = true
lt (suc m) (suc n) = lt m n

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

lt-suc : ∀ m → lt m (suc m) ≡ true
lt-suc zero    = refl
lt-suc (suc m) = lt-suc m

lt-max₁ : ∀ x y m → lt (max x y) m ≡ true → lt x m ≡ true
lt-max₁ zero    y       (suc m) p = refl
lt-max₁ (suc x) zero    (suc m) p = p
lt-max₁ (suc x) (suc y) (suc m) p = lt-max₁ x y m p

lt-max₂ : ∀ x y m → lt (max x y) m ≡ true → lt y m ≡ true
lt-max₂ zero    y       m       p = p
lt-max₂ (suc x) zero    (suc m) p = refl
lt-max₂ (suc x) (suc y) (suc m) p = lt-max₂ x y m p

-- sup of the successors, so that a nullary operation has height 0.
sup : ∀ {n} → Vec Nat n → Nat
sup []       = zero
sup (x ∷ xs) = max (suc x) (sup xs)

------------------------------------------------------------------------
-- Signatures: operations o_j : A_j × X^(k_j) → X.

module _ (J : Set) (k : J → Nat) where

  S : (J → Set) → Set → Set
  S A Y = Σ J λ j → Σ (A j) λ _ → Vec Y (k j)

  Smap : ∀ {A} {Y Z : Set} → (Y → Z) → S A Y → S A Z
  Smap f (j , a , ys) = j , a , map f ys

  ----------------------------------------------------------------------
  -- Part 1.  Lemma F.

  module LemmaF
    (A   : J → Set) (L : Set)
    (a   : S A L → L) (out : L → S A L)
    (a-out : ∀ l → a (out l) ≡ l)
    (ht  : L → Nat)
    (ht-a : ∀ s → ht (a s) ≡ sup (map ht (snd (snd s))))
    where

    all : ∀ {n} → Vec (Maybe L) n → Maybe (Vec L n)
    all [] = just []
    all (nothing ∷ ys) = nothing
    all (just y ∷ ys) with all ys
    ... | nothing = nothing
    ... | just zs = just (y ∷ zs)

    a⊥ : S A (Maybe L) → Maybe L
    a⊥ (j , x , ys) with all ys
    ... | nothing = nothing
    ... | just zs = just (a (j , x , zs))

    -- Recursion on ℕ with values in L → Maybe L.
    r : Nat → L → Maybe L
    r zero    l = nothing
    r (suc m) l = a⊥ (Smap (r m) (out l))

    module _ (h : L → L) (h-a : ∀ s → h (a s) ≡ a (Smap h s)) where

      all-r : ∀ m → (∀ l → lt (ht l) m ≡ true → r m l ≡ just (h l))
            → ∀ {n} (ls : Vec L n) → lt (sup (map ht ls)) (suc m) ≡ true
            → all (map (r m) ls) ≡ just (map h ls)
      all-r m ih []       p = refl
      all-r m ih (l ∷ ls) p
        rewrite ih l (lt-max₁ (suc (ht l)) (sup (map ht ls)) (suc m) p)
              | all-r m ih ls (lt-max₂ (suc (ht l)) (sup (map ht ls)) (suc m) p)
        = refl

      r-h : ∀ m l → lt (ht l) m ≡ true → r m l ≡ just (h l)
      r-h zero    l ()
      r-h (suc m) l p = step (out l) (a-out l)
        where
        step : (s : S A L) → a s ≡ l → a⊥ (Smap (r m) s) ≡ just (h l)
        step s@(j , x , ls) e
          rewrite all-r m (r-h m) ls
                    (ap (λ z → lt z (suc m)) (sym (ht-a s) ∙ ap ht e) ∙ p)
          = ap just (sym (h-a s) ∙ ap h e)

    id-a : ∀ s → a s ≡ a (Smap (λ l → l) s)
    id-a (j , x , ls) = ap (λ v → a (j , x , v)) (sym (map-id ls))
      where
      map-id : ∀ {n} (v : Vec L n) → map (λ l → l) v ≡ v
      map-id []       = refl
      map-id (y ∷ v) = ap (y ∷_) (map-id v)

    -- An endomorphism of the fixed point that commutes with a is the identity.
    lemma-F : (h : L → L) → (∀ s → h (a s) ≡ a (Smap h s)) → ∀ l → h l ≡ l
    lemma-F h h-a l =
      just-inj (sym (r-h h h-a (suc (ht l)) l (lt-suc (ht l)))
                ∙ r-h (λ x → x) id-a (suc (ht l)) l (lt-suc (ht l)))

  ----------------------------------------------------------------------
  -- Part 2.  The initial algebra is K-null when the parameters are.

  module Null
    (funext : {A : Set} {B : A → Set} {f g : (x : A) → B x}
            → (∀ x → f x ≡ g x) → f ≡ g)
    (K : Set) (pt : K)
    (A : J → Set)
    where

    IsNull : Set → Set
    IsNull T = (f : K → T) → (λ _ → f pt) ≡ f

    data X : Set where
      node : S A X → X

    unnode : X → S A X
    unnode (node s) = s

    node-unnode : ∀ x → node (unnode x) ≡ x
    node-unnode (node s) = refl

    mutual
      height : X → Nat
      height (node (j , x , xs)) = sup (heights xs)

      heights : ∀ {n} → Vec X n → Vec Nat n
      heights []       = []
      heights (x ∷ xs) = height x ∷ heights xs

    -- The cotensor L = K → X is a fixed point of S with parameters K → A_j.
    L : Set
    L = K → X

    Â : J → Set
    Â j = K → A j

    unsplit : S Â L → (K → S A X)
    unsplit (j , x , ls) t = j , x t , map (λ l → l t) ls

    a : S Â L → L
    a s t = node (unsplit s t)

    hd : ∀ {n} → Vec X (suc n) → X
    hd (x ∷ _) = x

    tl : ∀ {n} → Vec X (suc n) → Vec X n
    tl (_ ∷ xs) = xs

    vsplit : ∀ {n} → (K → Vec X n) → Vec L n
    vsplit {zero}  g = []
    vsplit {suc n} g = (λ t → hd (g t)) ∷ vsplit (λ t → tl (g t))

    vsplit-β : ∀ {n} (g : K → Vec X n) t → map (λ l → l t) (vsplit g) ≡ g t
    vsplit-β {zero}  g t with g t
    ... | [] = refl
    vsplit-β {suc n} g t =
      ap (hd (g t) ∷_) (vsplit-β (λ u → tl (g u)) t) ∙ η (g t)
      where
      η : (v : Vec X (suc n)) → hd v ∷ tl v ≡ v
      η (x ∷ xs) = refl

    module _ (J-null : IsNull J) (A-null : ∀ j → IsNull (A j)) where

      split′ : (j : J) (g : K → J) → (λ _ → j) ≡ g
             → (b : ∀ t → Σ (A (g t)) λ _ → Vec X (k (g t)))
             → Σ (S Â L) λ s → ∀ t → unsplit s t ≡ (g t , b t)
      split′ j _ refl b =
        (j , (λ t → fst (b t)) , vsplit (λ t → snd (b t)))
        , λ t → ap (λ v → j , fst (b t) , v) (vsplit-β (λ u → snd (b u)) t)

      split : (f : K → S A X) → Σ (S Â L) λ s → ∀ t → unsplit s t ≡ f t
      split f = split′ (fst (f pt)) (λ t → fst (f t)) (J-null _) (λ t → snd (f t))

      out : L → S Â L
      out l = fst (split (λ t → unnode (l t)))

      a-out : ∀ l → a (out l) ≡ l
      a-out l = funext λ t →
        ap node (snd (split (λ u → unnode (l u))) t) ∙ node-unnode (l t)

      -- The height of a K-family is the height at the base point.
      ht : L → Nat
      ht l = height (l pt)

      ht-a : ∀ s → ht (a s) ≡ sup (map ht (snd (snd s)))
      ht-a (j , x , ls) = ap sup (go ls)
        where
        go : ∀ {n} (v : Vec L n) → heights (map (λ l → l pt) v) ≡ map ht v
        go []      = refl
        go (l ∷ v) = ap (height (l pt) ∷_) (go v)

      open LemmaF Â L a out a-out ht ht-a

      -- Replace a family by the constant one at its base point.
      h : L → L
      h l _ = l pt

      h-a : ∀ s → h (a s) ≡ a (Smap h s)
      h-a (j , x , ls) = funext λ t →
        ap node (pair (ap (λ g → g t) (A-null j x)) (go ls t))
        where
        pair : ∀ {y z v w} → y ≡ z → v ≡ w → _≡_ {A = S A X} (j , y , v) (j , z , w)
        pair refl refl = refl
        go : ∀ {n} (v : Vec L n) t → map (λ l → l pt) v ≡ map (λ l → l t) (map h v)
        go []      t = refl
        go (l ∷ v) t = ap (l pt ∷_) (go v t)

      X-null : IsNull X
      X-null = lemma-F h h-a
