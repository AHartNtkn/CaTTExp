------------------------------------------------------------------------
-- Setoid strict ω-categories (ledger E16, increment 1;
-- notes/archive/gray-tensor-agda.md).
--
-- The same single-set definition as CaTTExp.Strict.Omega (Street 1987
-- §1; Steiner 2004 Def. 2.1), with the cells a plain type C carrying an
-- equivalence relation _≈_ in place of ≡:
--   * sₙ, tₙ and composition respect ≈;
--   * x #ₙ y is defined when tₙ x ≈ sₙ y (composability up to ≈), and
--     takes that proof as an argument, so composites stay partial;
--   * every axiom of `ωCat` holds up to ≈.
-- No quotient is formed. This is the form of the hom ω-categories of a
-- FreeAll model (cells: defined terms; ≈: equality of values).
--
-- `fromωCat` reads an `ωCat` as a setoid ω-category with ≈ = ≡.
-- `Functor≈ 𝒜 ℬ` is a strict functor up to ≈ (it respects ≈, sources,
-- targets and composites up to ≈); `_≃F_` is pointwise ≈ of functors.
-- Identities and composites of functors (`idF`, `_∘F_`) and their unit
-- and associativity laws up to ≃F are proved. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.OmegaS where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; _<_; ωCat)
import CaTTExp.Strict.Expr as E

record ωCat≈ : Set₁ where
  infix 4 _≈_
  field
    C       : Set
    _≈_     : C → C → Set
    ≈-refl  : ∀ {x} → x ≈ x
    ≈-sym   : ∀ {x y} → x ≈ y → y ≈ x
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z

    src  : Nat → C → C
    tgt  : Nat → C → C
    comp : ∀ n (x y : C) → tgt n x ≈ src n y → C

    src-cong  : ∀ n {x y} → x ≈ y → src n x ≈ src n y
    tgt-cong  : ∀ n {x y} → x ≈ y → tgt n x ≈ tgt n y
    comp-cong : ∀ n {x x′ y y′} (p : tgt n x ≈ src n y) (p′ : tgt n x′ ≈ src n y′) →
                x ≈ x′ → y ≈ y′ → comp n x y p ≈ comp n x′ y′ p′

    -- (i) boundaries of boundaries
    src-src-< : ∀ {m n} x → m < n → src m (src n x) ≈ src m x
    src-tgt-< : ∀ {m n} x → m < n → src m (tgt n x) ≈ src m x
    tgt-src-< : ∀ {m n} x → m < n → tgt m (src n x) ≈ tgt m x
    tgt-tgt-< : ∀ {m n} x → m < n → tgt m (tgt n x) ≈ tgt m x
    src-src-≥ : ∀ {m n} x → n ≤ m → src m (src n x) ≈ src n x
    tgt-src-≥ : ∀ {m n} x → n ≤ m → tgt m (src n x) ≈ src n x
    src-tgt-≥ : ∀ {m n} x → n ≤ m → src m (tgt n x) ≈ tgt n x
    tgt-tgt-≥ : ∀ {m n} x → n ≤ m → tgt m (tgt n x) ≈ tgt n x

    -- (iii) boundaries of composites
    src-comp : ∀ n x y p → src n (comp n x y p) ≈ src n x
    tgt-comp : ∀ n x y p → tgt n (comp n x y p) ≈ tgt n y
    src-comp-< : ∀ {m n} x y p → m < n → src m (comp n x y p) ≈ src m x
    tgt-comp-< : ∀ {m n} x y p → m < n → tgt m (comp n x y p) ≈ tgt m y
    src-comp-> : ∀ {m n} x y p → n < m → ∀ q → src m (comp n x y p) ≈ comp n (src m x) (src m y) q
    tgt-comp-> : ∀ {m n} x y p → n < m → ∀ q → tgt m (comp n x y p) ≈ comp n (tgt m x) (tgt m y) q

    -- (iv) units
    unit-l : ∀ n x p → comp n (src n x) x p ≈ x
    unit-r : ∀ n x p → comp n x (tgt n x) p ≈ x

    -- (v) associativity
    assoc : ∀ n x y z p q p′ q′ → comp n (comp n x y p) z q ≈ comp n x (comp n y z p′) q′

    -- (vi) interchange
    interchange : ∀ {m n} x y z w → m < n → ∀ p q r r₁ r₂ r₃ →
                  comp m (comp n x y p) (comp n z w q) r ≈ comp n (comp m x z r₁) (comp m y w r₂) r₃

  ≈-reflexive : ∀ {x y} → x ≡ y → x ≈ y
  ≈-reflexive refl = ≈-refl

------------------------------------------------------------------------
-- An ωCat is a setoid ω-category with ≈ = ≡.

fromωCat : ωCat → ωCat≈
fromωCat 𝒞 = record
  { C = C ; _≈_ = _≡_ ; ≈-refl = refl ; ≈-sym = sym ; ≈-trans = trans
  ; src = src ; tgt = tgt ; comp = comp
  ; src-cong = λ n → cong (src n) ; tgt-cong = λ n → cong (tgt n)
  ; comp-cong = λ n p p′ ex ey → B.comp-cong n p p′ ex ey
  ; src-src-< = src-src-< ; src-tgt-< = src-tgt-< ; tgt-src-< = tgt-src-< ; tgt-tgt-< = tgt-tgt-<
  ; src-src-≥ = src-src-≥ ; tgt-src-≥ = tgt-src-≥ ; src-tgt-≥ = src-tgt-≥ ; tgt-tgt-≥ = tgt-tgt-≥
  ; src-comp = src-comp ; tgt-comp = tgt-comp ; src-comp-< = src-comp-< ; tgt-comp-< = tgt-comp-<
  ; src-comp-> = src-comp-> ; tgt-comp-> = tgt-comp->
  ; unit-l = unit-l ; unit-r = unit-r ; assoc = assoc ; interchange = interchange
  }
  where
  open ωCat 𝒞
  module B = CaTTExp.Strict.Omega.Basics 𝒞

------------------------------------------------------------------------
-- Functors up to ≈.

record Functor≈ (𝒜 ℬ : ωCat≈) : Set where
  private
    module A = ωCat≈ 𝒜
    module B = ωCat≈ ℬ
  field
    F      : A.C → B.C
    F-cong : ∀ {x y} → x A.≈ y → F x B.≈ F y
    F-src  : ∀ n x → F (A.src n x) B.≈ B.src n (F x)
    F-tgt  : ∀ n x → F (A.tgt n x) B.≈ B.tgt n (F x)
    F-comp : ∀ n x y p q → F (A.comp n x y p) B.≈ B.comp n (F x) (F y) q

  -- the composability proof of the images, from that of the arguments
  img-ok : ∀ n {x y} → A.tgt n x A.≈ A.src n y → B.tgt n (F x) B.≈ B.src n (F y)
  img-ok n {x} {y} p = B.≈-trans (B.≈-sym (F-tgt n x)) (B.≈-trans (F-cong p) (F-src n y))

open Functor≈ public

infix 4 _≃F_
_≃F_ : ∀ {𝒜 ℬ} → Functor≈ 𝒜 ℬ → Functor≈ 𝒜 ℬ → Set
_≃F_ {𝒜} {ℬ} G H = ∀ x → F G x ≈B F H x
  where open ωCat≈ ℬ renaming (_≈_ to _≈B_)

module _ {𝒜 ℬ : ωCat≈} where
  private module B = ωCat≈ ℬ

  ≃F-refl : ∀ {G : Functor≈ 𝒜 ℬ} → G ≃F G
  ≃F-refl x = B.≈-refl

  ≃F-sym : ∀ {G H : Functor≈ 𝒜 ℬ} → G ≃F H → H ≃F G
  ≃F-sym e x = B.≈-sym (e x)

  ≃F-trans : ∀ {G H K : Functor≈ 𝒜 ℬ} → G ≃F H → H ≃F K → G ≃F K
  ≃F-trans e e′ x = B.≈-trans (e x) (e′ x)

idF : ∀ {𝒜} → Functor≈ 𝒜 𝒜
idF {𝒜} = record
  { F = λ x → x ; F-cong = λ e → e
  ; F-src = λ _ _ → A.≈-refl ; F-tgt = λ _ _ → A.≈-refl
  ; F-comp = λ n x y p q → A.comp-cong n p q A.≈-refl A.≈-refl }
  where module A = ωCat≈ 𝒜

infixr 9 _∘F_
_∘F_ : ∀ {𝒜 ℬ 𝒞} → Functor≈ ℬ 𝒞 → Functor≈ 𝒜 ℬ → Functor≈ 𝒜 𝒞
_∘F_ {𝒜} {ℬ} {𝒞} G H = record
  { F = λ x → F G (F H x)
  ; F-cong = λ e → F-cong G (F-cong H e)
  ; F-src = λ n x → C.≈-trans (F-cong G (F-src H n x)) (F-src G n (F H x))
  ; F-tgt = λ n x → C.≈-trans (F-cong G (F-tgt H n x)) (F-tgt G n (F H x))
  ; F-comp = λ n x y p q →
      C.≈-trans (F-cong G (F-comp H n x y p (img-ok H n p)))
                (F-comp G n (F H x) (F H y) (img-ok H n p) q)
  }
  where module C = ωCat≈ 𝒞

module _ {𝒜 ℬ 𝒞 𝒟 : ωCat≈} where
  private module D = ωCat≈ 𝒟

  ∘F-assoc : ∀ (G : Functor≈ 𝒞 𝒟) (H : Functor≈ ℬ 𝒞) (K : Functor≈ 𝒜 ℬ) →
             (G ∘F H) ∘F K ≃F G ∘F (H ∘F K)
  ∘F-assoc G H K x = D.≈-refl

  ∘F-cong : ∀ {G G′ : Functor≈ 𝒞 𝒟} {H H′ : Functor≈ ℬ 𝒞} →
            G ≃F G′ → H ≃F H′ → (_∘F_ {ℬ} G H) ≃F (G′ ∘F H′)
  ∘F-cong {G} {G′} {H} {H′} eG eH x = D.≈-trans (F-cong G (eH x)) (eG (F H′ x))

module _ {𝒜 ℬ : ωCat≈} (G : Functor≈ 𝒜 ℬ) where
  private module B = ωCat≈ ℬ

  ∘F-idˡ : idF ∘F G ≃F G
  ∘F-idˡ x = B.≈-refl

  ∘F-idʳ : G ∘F idF ≃F G
  ∘F-idʳ x = B.≈-refl

------------------------------------------------------------------------
-- A strict functor of ωCats is a functor up to ≈ of the setoid
-- ω-categories, and postcomposition of functors out of an ωCat.

fromFunctor : ∀ {𝒜 𝒟} → E.Functor 𝒜 𝒟 → Functor≈ (fromωCat 𝒜) (fromωCat 𝒟)
fromFunctor Φ = record
  { F = Φ.F ; F-cong = cong Φ.F ; F-src = Φ.F-src ; F-tgt = Φ.F-tgt ; F-comp = Φ.F-comp }
  where module Φ = E.Functor Φ
