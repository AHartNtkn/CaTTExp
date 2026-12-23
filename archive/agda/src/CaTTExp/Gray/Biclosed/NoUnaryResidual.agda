------------------------------------------------------------------------
-- The cardinality step of Theorem N (notes/chapter8-brep.md §2):
-- no object built without chapter 8 can be the residual A\C.
--
-- (Model: ∞-groupoids 𝒮, notes/chapter8-brep.md §7.1; Set is not a model
-- of DESC.  This module covers the 0-truncated objects, which are the
-- same in Set and in 𝒮.)
-- The 0-truncated reading sends every multimap-free object
-- former of the kernel to a construction of bounded size: finite
-- limits, finite colimits and initial algebras of finitary
-- signatures.  So an object term F(A, C) built from A and C with these constructions has
-- at most countably many elements at A := ℕ, C := Bool, while the
-- residual A\C must have the elements of ℕ → Bool.
--
-- What this module checks, for a fragment of those constructions:
--   * Code n: object expressions in n variables built from 0, 1,
--     binary sums, binary products (so finite powers: cotensors by
--     finite sets) and initial algebras μ of polynomial functors
--     (finitary W-types, e.g. ℕ = μX.1+X, lists = μX.1+A×X);
--   * El c ρ: their elements, for an environment ρ of closed codes;
--   * elCover: every El c ρ is covered by a sequence of finite lists
--     (it is countable), proved by enumerating elements by depth;
--   * cantor: ℕ → Bool has no such cover (diagonal argument);
--   * noSurj: so for every code F(A, C) in two variables there is no
--     surjection from El F at (ℕ, Bool) onto ℕ → Bool, in particular
--     no bijection; ℕc and 𝔹c are shown to be ℕ and Bool.
--
-- Not covered here (paper only, in the note): equalizers / subobjects
-- (Hom_X(x, y)), pullbacks, quotients (DESC), and the other kernel
-- formers; for those the note gives the classical cardinality bound.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.NoUnaryResidual where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- Small list and arithmetic library

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : ∀ {a} {A : Set a} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

infix 4 _∈_
data _∈_ {a} {A : Set a} (x : A) : List A → Set a where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

∈-map : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x xs} →
        x ∈ xs → f x ∈ map f xs
∈-map f here      = here
∈-map f (there p) = there (∈-map f p)

∈-++l : ∀ {a} {A : Set a} {x : A} {xs} ys → x ∈ xs → x ∈ xs ++ ys
∈-++l ys here      = here
∈-++l ys (there p) = there (∈-++l ys p)

∈-++r : ∀ {a} {A : Set a} {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++r []       p = p
∈-++r (_ ∷ xs) p = there (∈-++r xs p)

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n k → (m + n) + k ≡ m + (n + k)
+-assoc zero    n k = refl
+-assoc (suc m) n k = cong suc (+-assoc m n k)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

------------------------------------------------------------------------
-- Codes and their elements

infixr 4 _⊕_
infixr 5 _⊠_
data Code : Nat → Set where
  vz  : ∀ {n} → Code (suc n)              -- the most recent variable
  wk  : ∀ {n} → Code n → Code (suc n)     -- skip it
  𝟘 𝟙 : ∀ {n} → Code n
  _⊕_ : ∀ {n} → Code n → Code n → Code n
  _⊠_ : ∀ {n} → Code n → Code n → Code n
  μ   : ∀ {n} → Code (suc n) → Code n     -- initial algebra in the new variable

-- An environment gives each variable a closed meaning: a code with its
-- own environment.  A μ-bound variable is given μ F itself.
mutual
  data Env : Nat → Set where
    []  : Env zero
    _▷_ : ∀ {n} → Env n → Clo → Env (suc n)

  data Clo : Set where
    clo : ∀ {m} → Code m → Env m → Clo

data El : ∀ {n} → Code n → Env n → Set where
  var  : ∀ {n m} {ρ : Env n} {c : Code m} {σ : Env m} →
         El c σ → El vz (ρ ▷ clo c σ)
  skip : ∀ {n} {ρ : Env n} {c : Code n} {k : Clo} →
         El c ρ → El (wk c) (ρ ▷ k)
  unit : ∀ {n} {ρ : Env n} → El 𝟙 ρ
  inl  : ∀ {n} {ρ : Env n} {a b : Code n} → El a ρ → El (a ⊕ b) ρ
  inr  : ∀ {n} {ρ : Env n} {a b : Code n} → El b ρ → El (a ⊕ b) ρ
  pair : ∀ {n} {ρ : Env n} {a b : Code n} → El a ρ → El b ρ → El (a ⊠ b) ρ
  roll : ∀ {n} {ρ : Env n} {F : Code (suc n)} →
         El F (ρ ▷ clo (μ F) ρ) → El (μ F) ρ

------------------------------------------------------------------------
-- Enumeration by depth: lst d c ρ lists the elements of depth ≤ d
-- (depth counts unfoldings of variables and of μ).

prodL : ∀ {n} {ρ : Env n} {a b : Code n} →
        List (El a ρ) → List (El b ρ) → List (El (a ⊠ b) ρ)
prodL []       ys = []
prodL (x ∷ xs) ys = map (pair x) ys ++ prodL xs ys

∈-prod : ∀ {n} {ρ : Env n} {a b : Code n} {x : El a ρ} {y : El b ρ} {xs ys} →
         x ∈ xs → y ∈ ys → pair x y ∈ prodL xs ys
∈-prod {xs = x ∷ xs} {ys} here      q = ∈-++l (prodL xs ys) (∈-map (pair x) q)
∈-prod {xs = x ∷ xs} {ys} (there p) q = ∈-++r (map (pair x) ys) (∈-prod p q)

mutual
  lst : ∀ {n} → Nat → (c : Code n) → (ρ : Env n) → List (El c ρ)
  lst d vz      (ρ ▷ clo c σ) = lstVar d c σ
  lst d (wk c)  (ρ ▷ k)       = map skip (lst d c ρ)
  lst d 𝟘       ρ             = []
  lst d 𝟙       ρ             = unit ∷ []
  lst d (a ⊕ b) ρ             = map inl (lst d a ρ) ++ map inr (lst d b ρ)
  lst d (a ⊠ b) ρ             = prodL (lst d a ρ) (lst d b ρ)
  lst d (μ F)   ρ             = lstMu d F ρ

  lstVar : ∀ {n m} {ρ : Env n} → Nat → (c : Code m) → (σ : Env m) →
           List (El vz (ρ ▷ clo c σ))
  lstVar zero    c σ = []
  lstVar (suc d) c σ = map var (lst d c σ)

  lstMu : ∀ {n} → Nat → (F : Code (suc n)) → (ρ : Env n) → List (El (μ F) ρ)
  lstMu zero    F ρ = []
  lstMu (suc d) F ρ = map roll (lst d F (ρ ▷ clo (μ F) ρ))

-- Every element appears at every depth from some point on.
complete : ∀ {n} {c : Code n} {ρ : Env n} (x : El c ρ) →
           Σ Nat (λ d → ∀ e → x ∈ lst (e + d) c ρ)
complete {c = vz} {ρ ▷ clo c σ} (var y) with complete y
... | d , p = suc d , λ e →
  subst (λ k → var y ∈ lstVar {ρ = ρ} k c σ) (sym (+-suc e d)) (∈-map var (p e))
complete (skip y) with complete y
... | d , p = d , λ e → ∈-map skip (p e)
complete unit = zero , λ e → here
complete {c = a ⊕ b} {ρ} (inl y) with complete y
... | d , p = d , λ e → ∈-++l (map inr (lst (e + d) b ρ)) (∈-map inl (p e))
complete {c = a ⊕ b} {ρ} (inr y) with complete y
... | d , p = d , λ e → ∈-++r (map inl (lst (e + d) a ρ)) (∈-map inr (p e))
complete {c = a ⊠ b} {ρ} (pair x y) with complete x | complete y
... | d₁ , p | d₂ , q = d₁ + d₂ , λ e →
  ∈-prod
    (subst (λ k → x ∈ lst k a ρ)
           (trans (+-assoc e d₂ d₁) (cong (e +_) (+-comm d₂ d₁)))
           (p (e + d₂)))
    (subst (λ k → y ∈ lst k b ρ) (+-assoc e d₁ d₂) (q (e + d₁)))
complete {c = μ F} {ρ} (roll y) with complete y
... | d , p = suc d , λ e →
  subst (λ k → roll y ∈ lstMu k F ρ) (sym (+-suc e d)) (∈-map roll (p e))

------------------------------------------------------------------------
-- Countability as a cover by finite lists

Cover : Set → Set
Cover X = Σ (Nat → List X) (λ L → ∀ x → Σ Nat (λ d → x ∈ L d))

elCover : ∀ {n} (c : Code n) (ρ : Env n) → Cover (El c ρ)
elCover c ρ = (λ d → lst d c ρ) , λ x → fst (complete x) , snd (complete x) zero

Surjective : {X Y : Set} → (X → Y) → Set
Surjective {X} {Y} s = ∀ y → Σ X (λ x → s x ≡ y)

cover-surj : {X Y : Set} → Cover X → (s : X → Y) → Surjective s → Cover Y
cover-surj (L , c) s sur = (λ d → map s (L d)) , λ y →
  let x , e = sur y ; d , p = c x in d , subst (λ z → z ∈ map s (L d)) e (∈-map s p)

------------------------------------------------------------------------
-- Cantor: ℕ → Bool has no cover.  Flatten a cover into a sequence of
-- optional elements, block d taking length (L d) + 1 positions, and
-- diagonalize.

module Flatten {X : Set} (L : Nat → List X) where
  mutual
    seqFrom : Nat → Nat → Maybe X
    seqFrom d zero    = nothing
    seqFrom d (suc n) = walk (L d) d n

    walk : List X → Nat → Nat → Maybe X
    walk []       d n       = seqFrom (suc d) n
    walk (x ∷ xs) d zero    = just x
    walk (x ∷ xs) d (suc n) = walk xs d n

  walk-∈ : ∀ {x xs} d → x ∈ xs → Σ Nat (λ n → walk xs d n ≡ just x)
  walk-∈ d here      = zero , refl
  walk-∈ d (there p) with walk-∈ d p
  ... | n , e = suc n , e

  walk-skip : ∀ xs d k → walk xs d (length xs + k) ≡ seqFrom (suc d) k
  walk-skip []       d k = refl
  walk-skip (x ∷ xs) d k = walk-skip xs d k

  -- anything reached from block d is reached from block 0
  back : ∀ d k → Σ Nat (λ k′ → seqFrom zero k′ ≡ seqFrom d k)
  back zero    k = k , refl
  back (suc d) k with back d (suc (length (L d) + k))
  ... | k′ , e = k′ , trans e (walk-skip (L d) d k)

  reach : ∀ {x} d → x ∈ L d → Σ Nat (λ k → seqFrom zero k ≡ just x)
  reach d p with walk-∈ d p
  ... | n , e with back d (suc n)
  ...   | k , e′ = k , trans e′ e

not-fix : ∀ b → ¬ (not b ≡ b)
not-fix true  ()
not-fix false ()

cong-app : {A B : Set} {f g : A → B} → f ≡ g → ∀ x → f x ≡ g x
cong-app refl x = refl

cantor : ¬ Cover (Nat → Bool)
cantor (L , cov) = not-fix (α k) (sym fixed)
  where
  open Flatten L
  val : Maybe (Nat → Bool) → Nat → Bool
  val nothing  n = false
  val (just f) n = f n
  α : Nat → Bool
  α n = not (val (seqFrom zero n) n)
  hit : Σ Nat (λ k → seqFrom zero k ≡ just α)
  hit = reach (fst (cov α)) (snd (cov α))
  k : Nat
  k = fst hit
  fixed : α k ≡ not (α k)
  fixed = cong (λ m → not (val m k)) (snd hit)

------------------------------------------------------------------------
-- The theorem.  Any code F in two variables, read at A := ℕ, C := Bool,
-- has no surjection onto ℕ → Bool (on paper, these are the elements of
-- the residual A\C in the Set model; that identification is not
-- checked here).  Stronger: at every environment.

noSurjAny : ∀ {n} (F : Code n) (ρ : Env n) (s : El F ρ → (Nat → Bool)) →
            ¬ Surjective s
noSurjAny F ρ s sur = cantor (cover-surj (elCover F ρ) s sur)

ℕc 𝔹c : Code zero
ℕc = μ (𝟙 ⊕ vz)
𝔹c = 𝟙 ⊕ 𝟙

env₂ : Env 2
env₂ = ([] ▷ clo ℕc []) ▷ clo 𝔹c []

noSurj : (F : Code 2) (s : El F env₂ → (Nat → Bool)) → ¬ Surjective s
noSurj F = noSurjAny F env₂

-- ℕc and 𝔹c are ℕ and Bool.
toℕ : El ℕc [] → Nat
toℕ (roll (inl unit))    = zero
toℕ (roll (inr (var n))) = suc (toℕ n)

fromℕ : Nat → El ℕc []
fromℕ zero    = roll (inl unit)
fromℕ (suc n) = roll (inr (var (fromℕ n)))

toℕ-fromℕ : ∀ n → toℕ (fromℕ n) ≡ n
toℕ-fromℕ zero    = refl
toℕ-fromℕ (suc n) = cong suc (toℕ-fromℕ n)

fromℕ-toℕ : ∀ x → fromℕ (toℕ x) ≡ x
fromℕ-toℕ (roll (inl unit))    = refl
fromℕ-toℕ (roll (inr (var n))) = cong (λ m → roll (inr (var m))) (fromℕ-toℕ n)

toB : El 𝔹c [] → Bool
toB (inl unit) = true
toB (inr unit) = false

fromB : Bool → El 𝔹c []
fromB true  = inl unit
fromB false = inr unit

toB-fromB : ∀ b → toB (fromB b) ≡ b
toB-fromB true  = refl
toB-fromB false = refl

fromB-toB : ∀ x → fromB (toB x) ≡ x
fromB-toB (inl unit) = refl
fromB-toB (inr unit) = refl

-- The two variables of env₂ are read as ℕ and Bool: the variable
-- codes wk vz and vz have exactly those elements (mutually inverse maps).
var-A : El (wk vz) env₂ → Nat
var-A (skip (var x)) = toℕ x

fromA : Nat → El (wk vz) env₂
fromA n = skip (var (fromℕ n))

var-A-fromA : ∀ n → var-A (fromA n) ≡ n
var-A-fromA = toℕ-fromℕ

fromA-var-A : ∀ x → fromA (var-A x) ≡ x
fromA-var-A (skip (var x)) = cong (λ m → skip (var m)) (fromℕ-toℕ x)

var-C : El vz env₂ → Bool
var-C (var x) = toB x

fromC : Bool → El vz env₂
fromC b = var (fromB b)

var-C-fromC : ∀ b → var-C (fromC b) ≡ b
var-C-fromC = toB-fromB

fromC-var-C : ∀ x → fromC (var-C x) ≡ x
fromC-var-C (var x) = cong var (fromB-toB x)
