------------------------------------------------------------------------
-- DES comparisons compose, first level (ledger S66(c);
-- notes/r222-full-kernel.md §4.2, Proposition 4.2, with the step
-- supplied by notes/reviews/r222-square-law-2026-12-22.md §3).
--
-- Setting. For an `inv` 1-cell t : u → v, DES gives a left inverse
-- tˡ : v → u with λ_t : tˡ ; t ⇒ 1. For a change e : t ⇒ t′, the
-- comparison c_e : tˡ ⇒ t′ˡ is determined up to ~ by
--
--   (1)  c_e ▷ t  ~  λ_t ∙ ((t′ˡ ◁ e) ∙ λ_{t′})⁻¹ ,
--
-- because − ▷ t reflects ~ (injective half of Lemma G).
--
-- What is checked here, from the hypotheses listed in `Hom2` and in
-- the module parameters below:
-- * (F1) `composition`: if c₁, c₂, c₁₂ satisfy (1) for e₁ : t ⇒ t′,
--   e₂ : t′ ⇒ t″ and e₁ ∙ e₂, then c₁ ∙ c₂ ~ c₁₂. The proof uses the
--   interchanger of c₂ with e₁, the step the first draft omitted.
-- * (F2) `cells-between-changes`: e ~ e′ gives c_e ~ c_e′, and
--   `cells-between-changes⁻¹`: c_e ~ c_e′ gives e ~ e′.
--
-- Scope (what is assumed, not derived):
-- * The 2-cells over each hom form a groupoid up to an equivalence ~
--   (all cells in play are `inv`, so every cell is given an inverse;
--   this is a superset of the cells that occur, and the laws are the
--   ones `inv` cells satisfy up to `inv` cells).
-- * Whiskering is functorial up to ~ and the interchanger holds up to ~.
--   In the Gray kernel both are `inv` coherences; that they exist is
--   the kernel's FULL/ELid, not proved here.
-- * Lemma G's injective halves enter as the parameters `inj▷` (for − ▷ t)
--   and `inj◁` (for t′ˡ ◁ −), for the particular 1-cells involved. They
--   are the theorem of notes/r222-full-kernel.md §3.4 (FHM, arXiv
--   2406.13240 v3, Lemma 3.2.7 / Theorem 3.2.14), not proved here.
-- * 1-cells are bare indices: no 1-cell laws are used, because only
--   whiskering by single 1-cells occurs.
-- * Only (tˡ, λ) is treated; the mirror case (tʳ, ρ) is not encoded.
-- * The comparisons c₁, c₂, c₁₂ are assumed to exist (implicit arguments
--   with their defining equations); existence is the surjective half of
--   Lemma G, not proved here.
-- * Only the first level: the higher coherence of the comparisons
--   (a coherent functor) and changes that move u and v are not encoded.
------------------------------------------------------------------------
{-# OPTIONS --safe #-}
module CaTTExp.Surface.DESComposition where

record Hom2 : Set₁ where
  infixl 6 _∙_
  infix  4 _~_
  infix  7 _▷_ _◁_
  infix  8 _⁻¹
  field
    Ob   : Set
    F    : Ob → Ob → Set
    _⊙_  : ∀ {a b c} → F a b → F b c → F a c
    C    : ∀ {a b} → F a b → F a b → Set
    _~_  : ∀ {a b} {f g : F a b} → C f g → C f g → Set
    ~refl  : ∀ {a b} {f g : F a b} {x : C f g} → x ~ x
    ~sym   : ∀ {a b} {f g : F a b} {x y : C f g} → x ~ y → y ~ x
    ~trans : ∀ {a b} {f g : F a b} {x y z : C f g} → x ~ y → y ~ z → x ~ z
    idc  : ∀ {a b} {f : F a b} → C f f
    _∙_  : ∀ {a b} {f g h : F a b} → C f g → C g h → C f h
    _⁻¹  : ∀ {a b} {f g : F a b} → C f g → C g f
    ∙-cong : ∀ {a b} {f g h : F a b} {x x′ : C f g} {y y′ : C g h}
           → x ~ x′ → y ~ y′ → x ∙ y ~ x′ ∙ y′
    ⁻¹-cong : ∀ {a b} {f g : F a b} {x y : C f g} → x ~ y → x ⁻¹ ~ y ⁻¹
    assoc : ∀ {a b} {f g h k : F a b} {x : C f g} {y : C g h} {z : C h k}
          → (x ∙ y) ∙ z ~ x ∙ (y ∙ z)
    idl  : ∀ {a b} {f g : F a b} {x : C f g} → idc ∙ x ~ x
    idr  : ∀ {a b} {f g : F a b} {x : C f g} → x ∙ idc ~ x
    invr : ∀ {a b} {f g : F a b} {x : C f g} → x ∙ x ⁻¹ ~ idc
    invl : ∀ {a b} {f g : F a b} {x : C f g} → x ⁻¹ ∙ x ~ idc
    -- right whiskering by a 1-cell, left whiskering by a 1-cell
    _▷_ : ∀ {a b c} {f g : F a b} → C f g → (t : F b c) → C (f ⊙ t) (g ⊙ t)
    _◁_ : ∀ {a b c} (f : F a b) {t t′ : F b c} → C t t′ → C (f ⊙ t) (f ⊙ t′)
    ▷-cong : ∀ {a b c} {f g : F a b} {x y : C f g} {t : F b c}
           → x ~ y → x ▷ t ~ y ▷ t
    ◁-cong : ∀ {a b c} {f : F a b} {t t′ : F b c} {x y : C t t′}
           → x ~ y → f ◁ x ~ f ◁ y
    ▷-∙ : ∀ {a b c} {f g h : F a b} {x : C f g} {y : C g h} {t : F b c}
        → (x ∙ y) ▷ t ~ x ▷ t ∙ y ▷ t
    ◁-∙ : ∀ {a b c} {f : F a b} {t t′ t″ : F b c} {x : C t t′} {y : C t′ t″}
        → f ◁ (x ∙ y) ~ f ◁ x ∙ f ◁ y
    -- the interchanger (Gray: an `inv` cell; here up to ~)
    interchange : ∀ {a b c} {f g : F a b} {t t′ : F b c} {x : C f g} {e : C t t′}
                → x ▷ t ∙ g ◁ e ~ f ◁ e ∙ x ▷ t′

module Groupoid (H : Hom2) where
  open Hom2 H

  module _ {a b} {f g : F a b} where
    infixr 2 _~⟨_⟩_
    infix  3 _∎
    _~⟨_⟩_ : ∀ {y z} (x : C f g) → x ~ y → y ~ z → x ~ z
    _ ~⟨ p ⟩ q = ~trans p q
    _∎ : (x : C f g) → x ~ x
    _ ∎ = ~refl

  cancelˡ : ∀ {a b} {f g h : F a b} {x : C f g} {y : C g h} → x ⁻¹ ∙ (x ∙ y) ~ y
  cancelˡ {x = x} {y} =
    x ⁻¹ ∙ (x ∙ y) ~⟨ ~sym assoc ⟩
    (x ⁻¹ ∙ x) ∙ y ~⟨ ∙-cong invl ~refl ⟩
    idc ∙ y        ~⟨ idl ⟩
    y ∎

  cancelˡ′ : ∀ {a b} {f g h : F a b} {x : C g f} {y : C g h} → x ∙ (x ⁻¹ ∙ y) ~ y
  cancelˡ′ {x = x} {y} =
    x ∙ (x ⁻¹ ∙ y) ~⟨ ~sym assoc ⟩
    (x ∙ x ⁻¹) ∙ y ~⟨ ∙-cong invr ~refl ⟩
    idc ∙ y        ~⟨ idl ⟩
    y ∎

  -- left cancellation
  ∙-injˡ : ∀ {a b} {f g h : F a b} {x : C f g} {y y′ : C g h}
         → x ∙ y ~ x ∙ y′ → y ~ y′
  ∙-injˡ {x = x} {y} {y′} p =
    y              ~⟨ ~sym cancelˡ ⟩
    x ⁻¹ ∙ (x ∙ y)  ~⟨ ∙-cong ~refl p ⟩
    x ⁻¹ ∙ (x ∙ y′) ~⟨ cancelˡ ⟩
    y′ ∎

  -- right cancellation
  ∙-injʳ : ∀ {a b} {f g h : F a b} {x x′ : C f g} {y : C g h}
         → x ∙ y ~ x′ ∙ y → x ~ x′
  ∙-injʳ {x = x} {x′} {y} p =
    x                 ~⟨ ~sym idr ⟩
    x ∙ idc           ~⟨ ∙-cong ~refl (~sym invr) ⟩
    x ∙ (y ∙ y ⁻¹)    ~⟨ ~sym assoc ⟩
    (x ∙ y) ∙ y ⁻¹    ~⟨ ∙-cong p ~refl ⟩
    (x′ ∙ y) ∙ y ⁻¹   ~⟨ assoc ⟩
    x′ ∙ (y ∙ y ⁻¹)   ~⟨ ∙-cong ~refl invr ⟩
    x′ ∙ idc          ~⟨ idr ⟩
    x′ ∎

  -- inverses are unique
  inv-unique : ∀ {a b} {f g : F a b} {x : C f g} {y : C g f}
             → x ∙ y ~ idc → y ~ x ⁻¹
  inv-unique {x = x} {y} p = ∙-injˡ {x = x} (~trans p (~sym invr))

  inv-inv : ∀ {a b} {f g : F a b} {x : C f g} → (x ⁻¹) ⁻¹ ~ x
  inv-inv {x = x} = ~sym (inv-unique invl)

  ⁻¹-inj : ∀ {a b} {f g : F a b} {x y : C f g} → x ⁻¹ ~ y ⁻¹ → x ~ y
  ⁻¹-inj {x = x} {y} p = ~trans (~sym inv-inv) (~trans (⁻¹-cong p) inv-inv)

  inv-∙ : ∀ {a b} {f g h : F a b} {x : C f g} {y : C g h}
        → (x ∙ y) ⁻¹ ~ y ⁻¹ ∙ x ⁻¹
  inv-∙ {x = x} {y} = ~sym (inv-unique (
    (x ∙ y) ∙ (y ⁻¹ ∙ x ⁻¹) ~⟨ assoc ⟩
    x ∙ (y ∙ (y ⁻¹ ∙ x ⁻¹)) ~⟨ ∙-cong ~refl cancelˡ′ ⟩
    x ∙ x ⁻¹                ~⟨ invr ⟩
    idc ∎))

  -- move a factor across: x ∙ z ~ w gives x ~ w ∙ z⁻¹
  move-right : ∀ {a b} {f g h : F a b} {x : C f g} {z : C g h} {w : C f h}
             → x ∙ z ~ w → x ~ w ∙ z ⁻¹
  move-right {x = x} {z} {w} p =
    x              ~⟨ ~sym idr ⟩
    x ∙ idc        ~⟨ ∙-cong ~refl (~sym invr) ⟩
    x ∙ (z ∙ z ⁻¹) ~⟨ ~sym assoc ⟩
    (x ∙ z) ∙ z ⁻¹ ~⟨ ∙-cong p ~refl ⟩
    w ∙ z ⁻¹ ∎

------------------------------------------------------------------------
-- The DES data for three 1-cells t, t′, t″ : u → v, with left inverses
-- and destructor cells λ, and Lemma G's injective halves.

module DES (H : Hom2) where
  open Hom2 H
  open Groupoid H

  module Data
    {u v : Ob} (one : F v v)
    (t t′ t″ : F u v) (tl tl′ tl″ : F v u)
    (λ₀ : C (tl ⊙ t) one) (λ₁ : C (tl′ ⊙ t′) one) (λ₂ : C (tl″ ⊙ t″) one)
    -- Lemma G, injective half of − ▷ t
    (inj▷ : ∀ {f g : F v u} {x y : C f g} → x ▷ t ~ y ▷ t → x ~ y)
    where

    -- (1): c is a comparison for the change e : t ⇒ t′
    Comparison₀₁ : C t t′ → C tl tl′ → Set
    Comparison₀₁ e c = c ▷ t ~ λ₀ ∙ (tl′ ◁ e ∙ λ₁) ⁻¹

    Comparison₁₂ : C t′ t″ → C tl′ tl″ → Set
    Comparison₁₂ e c = c ▷ t′ ~ λ₁ ∙ (tl″ ◁ e ∙ λ₂) ⁻¹

    Comparison₀₂ : C t t″ → C tl tl″ → Set
    Comparison₀₂ e c = c ▷ t ~ λ₀ ∙ (tl″ ◁ e ∙ λ₂) ⁻¹

    --------------------------------------------------------------------
    -- (F1) composition

    composition :
      ∀ {e₁ : C t t′} {e₂ : C t′ t″} {c₁ : C tl tl′} {c₂ : C tl′ tl″} {c₁₂ : C tl tl″}
      → Comparison₀₁ e₁ c₁ → Comparison₁₂ e₂ c₂ → Comparison₀₂ (e₁ ∙ e₂) c₁₂
      → c₁ ∙ c₂ ~ c₁₂
    composition {e₁} {e₂} {c₁} {c₂} {c₁₂} h₁ h₂ h₁₂ = inj▷ (
      (c₁ ∙ c₂) ▷ t                    ~⟨ ▷-∙ ⟩
      c₁ ▷ t ∙ c₂ ▷ t                  ~⟨ ∙-cong h₁ step ⟩
      (λ₀ ∙ (a ∙ λ₁) ⁻¹) ∙ ((a ∙ (λ₁ ∙ X)) ∙ b ⁻¹)
                                       ~⟨ assoc ⟩
      λ₀ ∙ ((a ∙ λ₁) ⁻¹ ∙ ((a ∙ (λ₁ ∙ X)) ∙ b ⁻¹))
                                       ~⟨ ∙-cong ~refl middle ⟩
      λ₀ ∙ (X ∙ b ⁻¹)                  ~⟨ ∙-cong ~refl rhs ⟩
      λ₀ ∙ (tl″ ◁ (e₁ ∙ e₂) ∙ λ₂) ⁻¹   ~⟨ ~sym h₁₂ ⟩
      c₁₂ ▷ t ∎)
      where
        a = tl′ ◁ e₁
        b = tl″ ◁ e₁
        d = tl″ ◁ e₂
        X = (d ∙ λ₂) ⁻¹
        -- the interchanger of c₂ with e₁, solved for c₂ ▷ t
        step : c₂ ▷ t ~ (a ∙ (λ₁ ∙ X)) ∙ b ⁻¹
        step = move-right (~trans interchange (∙-cong ~refl h₂))
        middle : (a ∙ λ₁) ⁻¹ ∙ ((a ∙ (λ₁ ∙ X)) ∙ b ⁻¹) ~ X ∙ b ⁻¹
        middle =
          (a ∙ λ₁) ⁻¹ ∙ ((a ∙ (λ₁ ∙ X)) ∙ b ⁻¹)
            ~⟨ ~sym assoc ⟩
          ((a ∙ λ₁) ⁻¹ ∙ (a ∙ (λ₁ ∙ X))) ∙ b ⁻¹
            ~⟨ ∙-cong (∙-cong ~refl (~sym assoc)) ~refl ⟩
          ((a ∙ λ₁) ⁻¹ ∙ ((a ∙ λ₁) ∙ X)) ∙ b ⁻¹
            ~⟨ ∙-cong cancelˡ ~refl ⟩
          X ∙ b ⁻¹ ∎
        rhs : X ∙ b ⁻¹ ~ (tl″ ◁ (e₁ ∙ e₂) ∙ λ₂) ⁻¹
        rhs =
          X ∙ b ⁻¹             ~⟨ ~sym inv-∙ ⟩
          (b ∙ (d ∙ λ₂)) ⁻¹    ~⟨ ⁻¹-cong (~sym assoc) ⟩
          ((b ∙ d) ∙ λ₂) ⁻¹    ~⟨ ⁻¹-cong (∙-cong (~sym ◁-∙) ~refl) ⟩
          (tl″ ◁ (e₁ ∙ e₂) ∙ λ₂) ⁻¹ ∎

    --------------------------------------------------------------------
    -- (F2) cells between changes

    cells-between-changes :
      ∀ {e e′ : C t t′} {c c′ : C tl tl′}
      → Comparison₀₁ e c → Comparison₀₁ e′ c′ → e ~ e′ → c ~ c′
    cells-between-changes h h′ p = inj▷ (
      ~trans h (~trans (∙-cong ~refl (⁻¹-cong (∙-cong (◁-cong p) ~refl))) (~sym h′)))

    module _ (inj◁ : ∀ {x y : C t t′} → tl′ ◁ x ~ tl′ ◁ y → x ~ y) where
      cells-between-changes⁻¹ :
        ∀ {e e′ : C t t′} {c c′ : C tl tl′}
        → Comparison₀₁ e c → Comparison₀₁ e′ c′ → c ~ c′ → e ~ e′
      cells-between-changes⁻¹ h h′ p =
        inj◁ (∙-injʳ (⁻¹-inj (∙-injˡ
          (~trans (~sym h) (~trans (▷-cong p) h′)))))
