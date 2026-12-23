------------------------------------------------------------------------
-- Ledger S52 (notes/binder-representability.md): the limit form of
-- INIT, taken as the primitive, derives INIT.  1-truncated shadow.
--
-- Context  Δ = (X, a : F X → X)  for an arbitrary covariant source F
-- (only `fmap` is used; no functor laws are assumed).  A model is a
-- carrier A : Set with a : F A → A.  A model morphism (A, a) → (B, b)
-- is h : A → B with h (a x) ≡ b (fmap h x)  (strong: cells are
-- equalities in this shadow).
--
-- `LimForm` is the limit-form rule set of the note (§2), with W any
-- object "over Γ alone" (here: any Set):
--   Λ     (intro)   a family  t : ∀ models → W → A  gives  W → L
--   π     (legs)    one leg  L → A  per model
--   β               π_A (Λ t w) ≡ t A a w
--   η               Λ (λ A a → π_A ∘ f) w ≡ f w
--   Λ-cong (higher) pointwise-equal families give equal maps
--   nat   (cone)    the legs form a cone: for a model morphism h,
--                   h (π_A l) ≡ π_B l
--
-- Derived (Proposition B.1 of the note, Freyd's argument done in the
-- syntax of the rules, with no parametricity beyond the cone rule):
--   alg       the generic model's operation  F L → L
--   J1        π_A is a model morphism from (L, alg) to (A, a)
--   π-gen     the leg at the generic model is the identity
--   J2        every model morphism out of (L, alg) equals π_A pointwise,
--             so any two are equal (INIT-J2)
--
-- Scope and honesty notes.
--   * 1-truncated, one sort, one operation, no cell variables or marks.
--     The (∞,ω) derivation is on paper (note §2); this module checks the
--     order of the steps and that no step uses anything beyond the seven
--     fields (L, Λ, π, β, η, Λ-cong, nat).  Λ and β range over all Agda
--     families; the derivation uses them only at term-definable ones.
--   * `LimForm` is an interface, not a construction: nothing here claims
--     that such an L exists.  Its existence in Set for every F would
--     need impredicativity; the point is only the derivation.
--   * The necessity of `nat` (note §2, Proposition B.2: without it J2
--     fails, by the System F term model) is NOT formalised: Agda's own
--     type theory cannot refute parametricity.
--   * No postulates, `--safe`.
------------------------------------------------------------------------
{-# OPTIONS --safe #-}
module CaTTExp.HIT.LimFormInit where

open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Equality

private
  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

-- A covariant source: only the action on maps is needed.
record Source : Set₁ where
  field
    F    : Set → Set
    fmap : {A B : Set} → (A → B) → F A → F B

module _ (S : Source) where
  open Source S

  IsMorphism : {A B : Set} → (F A → A) → (F B → B) → (A → B) → Set
  IsMorphism a b h = ∀ x → h (a x) ≡ b (fmap h x)

  record LimForm : Set₁ where
    field
      L      : Set
      Λ      : {W : Set} → ((A : Set) → (F A → A) → W → A) → W → L
      π      : (A : Set) → (F A → A) → L → A
      β      : {W : Set} (t : (A : Set) → (F A → A) → W → A)
               (A : Set) (a : F A → A) (w : W) → π A a (Λ t w) ≡ t A a w
      η      : {W : Set} (f : W → L) (w : W) →
               Λ (λ A a → λ v → π A a (f v)) w ≡ f w
      Λ-cong : {W : Set} (t t′ : (A : Set) → (F A → A) → W → A) →
               (∀ A a w → t A a w ≡ t′ A a w) → ∀ w → Λ t w ≡ Λ t′ w
      nat    : {A B : Set} (a : F A → A) (b : F B → B) (h : A → B) →
               IsMorphism a b h → ∀ l → h (π A a l) ≡ π B b l

  module Derive (M : LimForm) where
    open LimForm M

    -- The generic model: W := F L, a term over Δ of type F L → X.
    alg : F L → L
    alg = Λ (λ A a x → a (fmap (π A a) x))

    -- INIT-J1: the leg is a model morphism (by β alone).
    J1 : (A : Set) (a : F A → A) → IsMorphism alg a (π A a)
    J1 A a x = β (λ A a x → a (fmap (π A a) x)) A a x

    -- The leg at the generic model (L, alg) is the identity.
    π-gen : ∀ l → π L alg l ≡ l
    π-gen l =
      trans (sym (η (π L alg) l))
        (trans (Λ-cong (λ A a v → π A a (π L alg v))
                       (λ A a v → π A a v)
                       (λ A a v → nat alg a (π A a) (J1 A a) v) l)
               (η (λ v → v) l))

    -- Every model morphism out of the generic model is the leg.
    unique : {A : Set} (a : F A → A) (h : L → A) →
             IsMorphism alg a h → ∀ l → h l ≡ π A a l
    unique {A} a h hm l =
      trans (cong h (sym (π-gen l))) (nat alg a h hm l)

    -- INIT-J2.
    J2 : {A : Set} (a : F A → A) (h h′ : L → A) →
         IsMorphism alg a h → IsMorphism alg a h′ → ∀ l → h l ≡ h′ l
    J2 a h h′ hm hm′ l = trans (unique a h hm l) (sym (unique a h′ hm′ l))
