------------------------------------------------------------------------
-- Ledger S44 (notes/marked-init.md): lax recursion, 1-truncated shadow.
--
-- Context  Δ = (X, z : ⊤ → X, s : X → X),  μΔ = ℕ.  A model on a
-- category C is a point y and an endofunctor t.  With z MARKED (strong)
-- and s UNMARKED (lax), a marked-lax morphism ℕ ⇝ (C, y, t) is
--   h : ℕ → Ob C,  φ : h 0 ≅ y  (invertible: z is marked),
--   c n : t (h n) → h (n+1)     (any arrow: s is lax; the lax
--                                orientation w_N ∘ S(h) ⇒ h ∘ w of §1).
-- A cell (h, φ, c) ⇒ (h', φ', c') is θ n : h n → h' n with
--   φ' ∘ θ 0 ≡ φ   and   θ (n+1) ∘ c n ≡ c' n ∘ t(θ n).
--
-- Theorem L for this context (`lax-rec`, `lax-rec-unique`): the strong
-- morphism rec = (tⁿ y, id, id) is an INITIAL object of the category of
-- marked-lax morphisms: there is exactly one cell from rec to any
-- marked-lax morphism.
--
-- Prop F for this context, fully lax (z lax as well, comparison
-- y → h 0): in the model ([1], 0, id) the strict morphism (const 0) and
-- the lax morphism (const 1) are both lax morphisms and are not
-- isomorphic (`two-lax-morphisms`, `not-iso`), so the hom category is not
-- contractible.
--
-- Scope and honesty notes.
--   * 1-truncated: categories with hom-sets; cells are equalities.
--     ℕ is the discrete category, so a functor out of it is a family of
--     objects.  The (∞,ω) theorem and its general proof (the comma model
--     of §2) are on paper, NOT formalised; this module checks the
--     statement for one context.
--   * "Initial" is checked as existence and uniqueness of the cell
--     (pointwise equality of components), which is initiality in a
--     1-category of lax morphisms.
------------------------------------------------------------------------
module CaTTExp.HIT.LaxRec where

open import CaTTExp.Prelude
open import CaTTExp.Descent.CocartLemmas using (Cat; Functor; _≡⟨_⟩_; _∎)

module _ (C : Cat) (y : Cat.Ob C) (t : Functor C C) where
  open Cat C
  open Functor t renaming (F₀ to t₀; F₁ to t₁)

  record LaxMor : Set where
    field
      h     : Nat → Ob
      φ     : Hom (h zero) y
      φ-iso : IsIso φ
      c     : (n : Nat) → Hom (t₀ (h n)) (h (suc n))

  record Cell (L L' : LaxMor) : Set where
    private
      module L  = LaxMor L
      module L' = LaxMor L'
    field
      θ    : (n : Nat) → Hom (L.h n) (L'.h n)
      pt   : L'.φ ∘ θ zero ≡ L.φ
      step : (n : Nat) → θ (suc n) ∘ L.c n ≡ L'.c n ∘ t₁ (θ n)

  iter : Nat → Ob
  iter zero    = y
  iter (suc n) = t₀ (iter n)

  rec : LaxMor
  rec = record
    { h = iter ; φ = id ; φ-iso = record { inv = id ; left = idl _ ; right = idl _ }
    ; c = λ _ → id }

  module _ (L : LaxMor) where
    private module L = LaxMor L
    open IsIso L.φ-iso

    θ : (n : Nat) → Hom (iter n) (L.h n)
    θ zero    = inv
    θ (suc n) = L.c n ∘ t₁ (θ n)

    lax-rec : Cell rec L
    lax-rec = record
      { θ = θ ; pt = right ; step = λ n → idr _ }

    lax-rec-unique : (κ : Cell rec L) (n : Nat) → Cell.θ κ n ≡ θ n
    lax-rec-unique κ zero =
      Cell.θ κ zero                     ≡⟨ sym (idl _) ⟩
      id ∘ Cell.θ κ zero                ≡⟨ cong (_∘ Cell.θ κ zero) (sym left) ⟩
      (inv ∘ L.φ) ∘ Cell.θ κ zero       ≡⟨ assoc _ _ _ ⟩
      inv ∘ (L.φ ∘ Cell.θ κ zero)       ≡⟨ cong (inv ∘_) (Cell.pt κ) ⟩
      inv ∘ id                          ≡⟨ idr _ ⟩
      inv ∎
    lax-rec-unique κ (suc n) =
      Cell.θ κ (suc n)                  ≡⟨ sym (idr _) ⟩
      Cell.θ κ (suc n) ∘ id             ≡⟨ Cell.step κ n ⟩
      L.c n ∘ t₁ (Cell.θ κ n)           ≡⟨ cong (λ u → L.c n ∘ t₁ u) (lax-rec-unique κ n) ⟩
      L.c n ∘ t₁ (θ n) ∎

------------------------------------------------------------------------
-- Prop F, fully lax: two non-isomorphic lax morphisms into [1].

data I2 : Set where
  o l : I2

data Le : I2 → I2 → Set where
  refl-o : Le o o
  o≤l    : Le o l
  refl-l : Le l l

le-id : ∀ {a} → Le a a
le-id {o} = refl-o
le-id {l} = refl-l

le-∘ : ∀ {a b c} → Le b c → Le a b → Le a c
le-∘ refl-o f = f
le-∘ o≤l refl-o = o≤l
le-∘ refl-l f = f

le-prop : ∀ {a b} (f g : Le a b) → f ≡ g
le-prop refl-o refl-o = refl
le-prop o≤l o≤l = refl
le-prop refl-l refl-l = refl

Arrow : Cat
Arrow = record
  { Ob = I2 ; Hom = Le ; id = le-id ; _∘_ = le-∘
  ; idl = λ _ → le-prop _ _ ; idr = λ _ → le-prop _ _
  ; assoc = λ _ _ _ → le-prop _ _ }

-- Fully lax morphisms ℕ ⇝ (Arrow, o, id): comparison o → h 0 and
-- arrows h n → h (n+1).
record FullLax : Set where
  field
    h  : Nat → I2
    c0 : Le o (h zero)
    c  : (n : Nat) → Le (h n) (h (suc n))

two-lax-morphisms : FullLax × FullLax
two-lax-morphisms =
    record { h = λ _ → o ; c0 = refl-o ; c = λ _ → refl-o }
  , record { h = λ _ → l ; c0 = o≤l    ; c = λ _ → refl-l }

-- The first is strict (all comparisons identities); an isomorphism
-- between the two would need an invertible arrow o → l in [1].
not-iso : (f : Le o l) (g : Le l o) → ⊥
not-iso f ()
