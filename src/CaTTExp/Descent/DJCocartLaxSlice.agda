------------------------------------------------------------------------
-- Ledger S58 (notes/dj-over-l.md §3.2): DJ-cocart_L for every locally
-- posetal 2-category C.
--
-- Setting.  C is a strict 2-category whose 2-cells form a proof-
-- irrelevant preorder `le` on each hom, antisymmetric, with composition
-- monotone in both variables.  For a : C, the lax slice a ↓ C (the
-- comma with the lax cotensor, orientation of spec ch. 2 as in
-- DJLaxCounterexamples) has objects (c, f : a → c) and 1-cells
-- (g, θ) : (c, f) → (c′, f′) with θ : g ∘ f ⇒ f′.  Its 2-cells are
-- 2-cells of C between first components (the compatibility condition
-- is a 2-cell equation, automatic in a locally posetal C).
--
-- Proved here, on the underlying 1-categories, with the classical
-- notion `CocartLemmas.Over.IsCocart`:
--   * lift-cocart : for every (c, f) and g : c → c′, (g, refl) is
--     π-cocartesian, so π has cocartesian lifts of all 1-cells (the
--     2-dimensional universal property follows immediately, see the
--     comment after lift-cocart; it is not a separate lemma);
--   * filler-iso→cocart : every 1-cell (g, θ) whose filler is
--     invertible (g ∘ f ≡ f′; in an antisymmetric C an invertible
--     2-cell is an equality) is π-cocartesian;
--   * cocart→filler-iso : conversely every π-cocartesian 1-cell has
--     invertible filler.
-- Together: the π_a-cocartesian 1-cells are exactly those with
-- invertible filler, for every locally posetal C: DJ-cocart_L's
-- characterisation for global elements (1-cells of a ↓ C), classical
-- notion.  Arbitrary generalised elements X → a ↓ C and the agreement
-- of the classical notion with CF-L's for π_a are on paper (note §3.2).
--
-- Not proved here: that π_a satisfies the full CF-L adjunction data
-- (the note's §3.2 argument), DJ-sec_L and DJ-uni_L (paper, note §5).
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.DJCocartLaxSlice where

open import CaTTExp.Prelude
open import CaTTExp.Descent.CocartLemmas using (Cat; Functor; module Over)

record PosCat : Set₁ where
  infixr 9 _∘_
  field
    Ob    : Set
    Hom   : Ob → Ob → Set
    id    : ∀ {x} → Hom x x
    _∘_   : ∀ {x y z} → Hom y z → Hom x y → Hom x z
    idl   : ∀ {x y} (f : Hom x y) → id ∘ f ≡ f
    idr   : ∀ {x y} (f : Hom x y) → f ∘ id ≡ f
    assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x)
          → (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)
    -- 2-cells
    le      : ∀ {x y} → Hom x y → Hom x y → Set
    le-irr  : ∀ {x y} {f g : Hom x y} (p q : le f g) → p ≡ q
    le-refl : ∀ {x y} {f : Hom x y} → le f f
    le-tr   : ∀ {x y} {f g h : Hom x y} → le f g → le g h → le f h
    le-anti : ∀ {x y} {f g : Hom x y} → le f g → le g f → f ≡ g
    whiskˡ  : ∀ {x y z} (h : Hom y z) {f g : Hom x y} → le f g → le (h ∘ f) (h ∘ g)
    whiskʳ  : ∀ {x y z} {f g : Hom y z} (h : Hom x y) → le f g → le (f ∘ h) (g ∘ h)

module LaxSlice (C : PosCat) (a : PosCat.Ob C) where
  open PosCat C

  ≡→le : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
  ≡→le refl = le-refl

  record SOb : Set where
    constructor _,ₒ_
    field
      c : Ob
      f : Hom a c
  open SOb

  record SHom (X Y : SOb) : Set where
    constructor _,ₕ_
    field
      g : Hom (c X) (c Y)
      θ : le (g ∘ f X) (f Y)
  open SHom

  SHom-≡ : ∀ {X Y} {u v : SHom X Y} → g u ≡ g v → u ≡ v
  SHom-≡ {u = g₁ ,ₕ θ₁} {v = .g₁ ,ₕ θ₂} refl = cong (g₁ ,ₕ_) (le-irr θ₁ θ₂)

  sid : ∀ {X} → SHom X X
  sid {X} = id ,ₕ ≡→le (idl (f X))

  _∘s_ : ∀ {X Y Z} → SHom Y Z → SHom X Y → SHom X Z
  _∘s_ {X} {Y} {Z} (g₂ ,ₕ θ₂) (g₁ ,ₕ θ₁) =
    (g₂ ∘ g₁) ,ₕ le-tr (≡→le (assoc g₂ g₁ (f X))) (le-tr (whiskˡ g₂ θ₁) θ₂)

  Slice : Cat
  Slice = record
    { Ob = SOb ; Hom = SHom ; id = sid ; _∘_ = _∘s_
    ; idl = λ u → SHom-≡ (idl (g u))
    ; idr = λ u → SHom-≡ (idr (g u))
    ; assoc = λ h k l → SHom-≡ (assoc (g h) (g k) (g l))
    }

  Under : Cat
  Under = record
    { Ob = Ob ; Hom = Hom ; id = id ; _∘_ = _∘_
    ; idl = idl ; idr = idr ; assoc = assoc }

  π : Functor Slice Under
  π = record
    { F₀ = c ; F₁ = g ; F-id = refl ; F-∘ = λ _ _ → refl }

  open Over Slice Under π using (IsCocart)

  -- A 1-cell with invertible filler (an equality) is cocartesian.
  filler-iso→cocart : ∀ {X Y} (u : SHom X Y) → g u ∘ f X ≡ f Y → IsCocart u
  filler-iso→cocart {X} {Y} u p = record
    { fact   = λ τ γ q → γ ,ₕ le-tr (≡→le (w τ γ q)) (θ τ)
    ; fact-P = λ τ γ q → refl
    ; fact-∘ = λ τ γ q → SHom-≡ (sym q)
    ; uniq   = λ g₁ g₂ q _ → SHom-≡ q
    }
    where
    -- γ ∘ f Y = γ ∘ (g u ∘ f X) = (γ ∘ g u) ∘ f X = g τ ∘ f X
    w : ∀ {Z} (τ : SHom X Z) (γ : Hom (c Y) (c Z)) → g τ ≡ γ ∘ g u
      → γ ∘ f Y ≡ g τ ∘ f X
    w τ γ q = trans (cong (γ ∘_) (sym p))
              (trans (sym (assoc γ (g u) (f X))) (cong (_∘ f X) (sym q)))

  -- Cocartesian lifts exist for every 1-cell of the base.
  lift : (X : SOb) {c′ : Ob} (γ : Hom (c X) c′) → SHom X (c′ ,ₒ (γ ∘ f X))
  lift X γ = γ ,ₕ le-refl

  lift-cocart : (X : SOb) {c′ : Ob} (γ : Hom (c X) c′) → IsCocart (lift X γ)
  lift-cocart X γ = filler-iso→cocart (lift X γ) refl

  -- 2-dimensional part (not a separate lemma): a 2-cell of the slice
  -- between v, v′ : Y → Z is exactly le (g v) (g v′), so the order on
  -- factorisations is the order on their images under π, and the
  -- bijection of `IsCocart` is an order isomorphism for free.

  -- Conversely, a cocartesian 1-cell has invertible filler.
  cocart→filler-iso : ∀ {X Y} (u : SHom X Y) → IsCocart u → g u ∘ f X ≡ f Y
  cocart→filler-iso {X} {Y} u cu = le-anti (θ u) back
    where
    σ : SHom X (c Y ,ₒ (g u ∘ f X))
    σ = g u ,ₕ le-refl
    k : SHom Y (c Y ,ₒ (g u ∘ f X))
    k = IsCocart.fact cu σ id (sym (idl (g u)))
    kP : g k ≡ id
    kP = IsCocart.fact-P cu σ id (sym (idl (g u)))
    -- θ k : g k ∘ f Y ⇒ g u ∘ f X, and g k = id
    back : le (f Y) (g u ∘ f X)
    back = le-tr (≡→le (trans (sym (idl (f Y))) (cong (_∘ f Y) (sym kP)))) (θ k)
