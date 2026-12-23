------------------------------------------------------------------------
-- Ledger S44 (notes/marked-init.md): lax recursion, 1-truncated shadow.
--
-- Context  Δ = (X, z : ⊤ → X, s : X → X),  μΔ = ℕ.  A model on a
-- category C is a point y and an endofunctor t.  With z MARKED (strong)
-- and s UNMARKED (lax), a marked-lax morphism ℕ ⇝ (C, y, t) is
--   h : ℕ → Ob C,  φ : h 0 ≅ y  (invertible: z is marked; φ⁻¹ is the
--                                §1 comparison y → h 0),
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
-- y → h 0): in the model ([1], o, id) the strict morphism (const o) and
-- the lax morphism (const l) are both lax morphisms and are not
-- isomorphic (`strict-o`, `lax-l`, `not-iso`), so the hom category is not
-- contractible.
--
-- Scope and honesty notes.
--   * This context satisfies (PW) of spec §9.3 (the source of s is X,
--     right-strong), under which Theorem L holds; outside (PW) the
--     pointwise model fails (CaTTExp.HIT.LaxCotensorPW).
--   * 1-truncated: cells are equalities.
--     ℕ is the discrete category, so a functor out of it is a family of
--     objects.  The (∞,ω) theorem and its general proof (the comma model
--     of §2) are on paper, NOT formalised; this module checks the
--     statement for one context.
--   * "Initial" is checked as existence and uniqueness of the cell
--     (pointwise equality of components), which is initiality in a
--     1-category of lax morphisms.  `Cat` has no hom-set field, so
--     uniqueness is stated componentwise, not as equality of records.
--   * φ is stored as a map h 0 → y; the §1 comparison for the marked
--     point runs y → h 0 and is φ's inverse.
--   * Prop F is checked in the model ([1], o, id) only (t = id, point
--     o), with cells and isomorphisms of fully lax morphisms defined
--     (`FullCell`, `FullIso`) and `not-iso` refuting an isomorphism.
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

-- Cells of fully lax morphisms (the modification condition of §1;
-- in a poset the equations are automatic, so a cell is a family of
-- arrows θ n : h n → h' n).
FullCell : FullLax → FullLax → Set
FullCell L L' = (n : Nat) → Le (FullLax.h L n) (FullLax.h L' n)

-- An isomorphism of fully lax morphisms: cells both ways.  (In a poset
-- the composites are automatically the identity cells.)
FullIso : FullLax → FullLax → Set
FullIso L L' = FullCell L L' × FullCell L' L

-- The strict morphism (const o) and the lax morphism (const l): both
-- are fully lax morphisms into the model ([1], o, id).
strict-o lax-l : FullLax
strict-o = record { h = λ _ → o ; c0 = refl-o ; c = λ _ → refl-o }
lax-l    = record { h = λ _ → l ; c0 = o≤l    ; c = λ _ → refl-l }

-- They are not isomorphic: the inverse cell would need an arrow l → o.
not-iso : FullIso strict-o lax-l → ⊥
not-iso (θ , κ) with κ zero
... | ()

-- There is a (non-invertible) cell from the strict one to the lax one,
-- as Theorem L predicts for the fully lax marking (rec = strict-o is initial).
strict→lax : FullCell strict-o lax-l
strict→lax _ = o≤l
