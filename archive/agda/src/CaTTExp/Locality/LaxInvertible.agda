------------------------------------------------------------------------
-- Lemma L of notes/grpd-locality.md §9.3, strict 2-categories, for
-- lax transformations out of the arrow D¹ = {a → b}:
-- if φ : F ⇒ G is STRICTLY invertible as a lax transformation (there
-- is ψ with ψφ = 1 and φψ = 1 as equalities of components and of
-- naturality cells), then its naturality 2-cell φ_f is invertible.
-- Invertibility up to invertible modifications (an equivalence in
-- Lax(D¹, 𝒞)), the shape closer to the Cat_ω statement, is NOT
-- treated here.  (ledger S51(d)(2))
--
-- The strict 2-category is abstract (`Strict2`).  Its 1-cell laws are
-- propositional equalities, and the 2-cell laws that involve them are
-- stated up to transport (`cast`), as is standard for strict
-- 2-categories in a type theory without definitional 1-cell laws.  UIP
-- (Agda's default K, allowed by --safe) makes transports along equal
-- endpoints coincide.
-- Scope: the arrow D¹, i.e. one naturality cell.  (Unchecked remark:
-- a 1-dimensional domain is the same argument per generating 1-cell.)
-- `Strict2` lists only the laws needed (no interchange); every law
-- holds in every strict 2-category.  Not the
-- (∞, ω) statement (proved in-house at sketch level, notes §9.3′).  No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.LaxInvertible where

open import CaTTExp.Prelude

uip : ∀ {a} {A : Set a} {x y : A} (p q : x ≡ y) → p ≡ q
uip refl refl = refl

cast2 : ∀ {a r} {A : Set a} (R : A → A → Set r) {x x′ y y′ : A} →
        x ≡ x′ → y ≡ y′ → R x y → R x′ y′
cast2 R refl refl r = r

record Strict2 : Set₁ where
  infixr 9 _∘_
  infixr 8 _·_
  field
    Ob   : Set
    _⇒_  : Ob → Ob → Set
    id1  : ∀ {a} → a ⇒ a
    _∘_  : ∀ {a b c} → b ⇒ c → a ⇒ b → a ⇒ c
    assoc : ∀ {a b c d} {h : c ⇒ d} {g : b ⇒ c} {f : a ⇒ b} → h ∘ (g ∘ f) ≡ (h ∘ g) ∘ f
    lid   : ∀ {a b} {f : a ⇒ b} → id1 ∘ f ≡ f
    rid   : ∀ {a b} {f : a ⇒ b} → f ∘ id1 ≡ f

    _⇛_  : ∀ {a b} → a ⇒ b → a ⇒ b → Set
    id2  : ∀ {a b} {f : a ⇒ b} → f ⇛ f
    _·_  : ∀ {a b} {f g h : a ⇒ b} → g ⇛ h → f ⇛ g → f ⇛ h
    _▷_  : ∀ {a b c} (h : b ⇒ c) {f g : a ⇒ b} → f ⇛ g → (h ∘ f) ⇛ (h ∘ g)
    _◁_  : ∀ {z a b} {f g : a ⇒ b} → f ⇛ g → (k : z ⇒ a) → (f ∘ k) ⇛ (g ∘ k)

    -- vertical category
    ·-lid   : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → id2 · α ≡ α
    ·-rid   : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → α · id2 ≡ α
    ·-assoc : ∀ {a b} {f g h i : a ⇒ b} (γ : h ⇛ i) (β : g ⇛ h) (α : f ⇛ g) →
              γ · (β · α) ≡ (γ · β) · α
    -- whiskering is functorial
    ▷-· : ∀ {a b c} (h : b ⇒ c) {f g i : a ⇒ b} (β : g ⇛ i) (α : f ⇛ g) →
          h ▷ (β · α) ≡ (h ▷ β) · (h ▷ α)
    ◁-· : ∀ {z a b} {f g i : a ⇒ b} (β : g ⇛ i) (α : f ⇛ g) (k : z ⇒ a) →
          (β · α) ◁ k ≡ (β ◁ k) · (α ◁ k)
    ▷-id2 : ∀ {a b c} (h : b ⇒ c) {f : a ⇒ b} → h ▷ id2 {f = f} ≡ id2
    ◁-id2 : ∀ {z a b} {f : a ⇒ b} (k : z ⇒ a) → id2 {f = f} ◁ k ≡ id2
    -- whiskering by composites and identities (up to transport)
    ◁◁ : ∀ {y z a b} {f g : a ⇒ b} (α : f ⇛ g) (k : z ⇒ a) (k′ : y ⇒ z) →
         (α ◁ k) ◁ k′ ≡ cast2 _⇛_ assoc assoc (α ◁ (k ∘ k′))
    ▷◁ : ∀ {z a b c} (h : b ⇒ c) {f g : a ⇒ b} (α : f ⇛ g) (k : z ⇒ a) →
         (h ▷ α) ◁ k ≡ cast2 _⇛_ assoc assoc (h ▷ (α ◁ k))
    ▷▷ : ∀ {a b c d} (h : c ⇒ d) (h′ : b ⇒ c) {f g : a ⇒ b} (α : f ⇛ g) →
         h ▷ (h′ ▷ α) ≡ cast2 _⇛_ (sym assoc) (sym assoc) ((h ∘ h′) ▷ α)
    ◁-id1 : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → α ◁ id1 ≡ cast2 _⇛_ (sym rid) (sym rid) α
    ▷-id1 : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → id1 ▷ α ≡ cast2 _⇛_ (sym lid) (sym lid) α

module Lemma (𝒞 : Strict2) where
  open Strict2 𝒞

  cast : ∀ {a b} {f f′ g g′ : a ⇒ b} → f ≡ f′ → g ≡ g′ → f ⇛ g → f′ ⇛ g′
  cast = cast2 _⇛_

  -- heterogeneous equality of 2-cells up to transport
  record _≅_ {a b} {f g f′ g′ : a ⇒ b} (x : f ⇛ g) (y : f′ ⇛ g′) : Set where
    constructor hq
    field
      ef : f ≡ f′
      eg : g ≡ g′
      eq : cast ef eg x ≡ y
  infix 4 _≅_

  ≅-of-≡ : ∀ {a b} {f g : a ⇒ b} {x y : f ⇛ g} → x ≡ y → x ≅ y
  ≅-of-≡ e = hq refl refl e

  ≅-to-≡ : ∀ {a b} {f g : a ⇒ b} {x y : f ⇛ g} → x ≅ y → x ≡ y
  ≅-to-≡ (hq ef eg eq) with uip ef refl | uip eg refl
  ... | refl | refl = eq

  ≅-refl : ∀ {a b} {f g : a ⇒ b} {x : f ⇛ g} → x ≅ x
  ≅-refl = hq refl refl refl

  ≅-sym : ∀ {a b} {f g f′ g′ : a ⇒ b} {x : f ⇛ g} {y : f′ ⇛ g′} → x ≅ y → y ≅ x
  ≅-sym (hq refl refl refl) = hq refl refl refl

  ≅-trans : ∀ {a b} {f g f′ g′ f″ g″ : a ⇒ b} {x : f ⇛ g} {y : f′ ⇛ g′} {z : f″ ⇛ g″} →
            x ≅ y → y ≅ z → x ≅ z
  ≅-trans (hq refl refl refl) (hq refl refl refl) = hq refl refl refl

  cast-≅ : ∀ {a b} {f f′ g g′ : a ⇒ b} (e : f ≡ f′) (e′ : g ≡ g′) (x : f ⇛ g) → cast e e′ x ≅ x
  cast-≅ refl refl x = ≅-refl

  ·-cong : ∀ {a b} {f g h f′ g′ h′ : a ⇒ b} {β : g ⇛ h} {α : f ⇛ g} {β′ : g′ ⇛ h′} {α′ : f′ ⇛ g′} →
           β ≅ β′ → α ≅ α′ → (β · α) ≅ (β′ · α′)
  ·-cong (hq refl refl refl) (hq refl refl refl) = ≅-refl

  ▷-cong : ∀ {a b c} (h : b ⇒ c) {f g f′ g′ : a ⇒ b} {α : f ⇛ g} {α′ : f′ ⇛ g′} →
           α ≅ α′ → (h ▷ α) ≅ (h ▷ α′)
  ▷-cong h (hq refl refl refl) = ≅-refl

  ◁-cong : ∀ {z a b} {f g f′ g′ : a ⇒ b} {α : f ⇛ g} {α′ : f′ ⇛ g′} (k : z ⇒ a) →
           α ≅ α′ → (α ◁ k) ≅ (α′ ◁ k)
  ◁-cong k (hq refl refl refl) = ≅-refl

  -- whiskering by equal 1-cells
  ◁-at : ∀ {z a b} {f g : a ⇒ b} (α : f ⇛ g) {k k′ : z ⇒ a} → k ≡ k′ → (α ◁ k) ≅ (α ◁ k′)
  ◁-at α refl = ≅-refl

  ▷-at : ∀ {a b c} {h h′ : b ⇒ c} {f g : a ⇒ b} (α : f ⇛ g) → h ≡ h′ → (h ▷ α) ≅ (h′ ▷ α)
  ▷-at α refl = ≅-refl

  -- identity 2-cells at equal 1-cells
  id2-≅ : ∀ {a b} {f f′ : a ⇒ b} → f ≡ f′ → id2 {f = f} ≅ id2 {f = f′}
  id2-≅ refl = ≅-refl

  -- the laws in ≅ form
  ◁◁≅ : ∀ {y z a b} {f g : a ⇒ b} (α : f ⇛ g) (k : z ⇒ a) (k′ : y ⇒ z) →
        ((α ◁ k) ◁ k′) ≅ (α ◁ (k ∘ k′))
  ◁◁≅ α k k′ = ≅-trans (≅-of-≡ (◁◁ α k k′)) (cast-≅ _ _ _)

  ▷◁≅ : ∀ {z a b c} (h : b ⇒ c) {f g : a ⇒ b} (α : f ⇛ g) (k : z ⇒ a) →
        ((h ▷ α) ◁ k) ≅ (h ▷ (α ◁ k))
  ▷◁≅ h α k = ≅-trans (≅-of-≡ (▷◁ h α k)) (cast-≅ _ _ _)

  ▷▷≅ : ∀ {a b c d} (h : c ⇒ d) (h′ : b ⇒ c) {f g : a ⇒ b} (α : f ⇛ g) →
        (h ▷ (h′ ▷ α)) ≅ ((h ∘ h′) ▷ α)
  ▷▷≅ h h′ α = ≅-trans (≅-of-≡ (▷▷ h h′ α)) (cast-≅ _ _ _)

  ◁-id1≅ : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → (α ◁ id1) ≅ α
  ◁-id1≅ α = ≅-trans (≅-of-≡ (◁-id1 α)) (cast-≅ _ _ _)

  ▷-id1≅ : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) → (id1 ▷ α) ≅ α
  ▷-id1≅ α = ≅-trans (≅-of-≡ (▷-id1 α)) (cast-≅ _ _ _)

  ------------------------------------------------------------------
  -- Lemma L at the arrow
  module _ {Fa Fb Ga Gb : Ob} (Ff : Fa ⇒ Fb) (Gf : Ga ⇒ Gb)
           (φa : Fa ⇒ Ga) (φb : Fb ⇒ Gb) (φf : (Gf ∘ φa) ⇛ (φb ∘ Ff))
           (ψa : Ga ⇒ Fa) (ψb : Gb ⇒ Fb) (ψf : (Ff ∘ ψa) ⇛ (ψb ∘ Gf)) where

    -- naturality cell of the composite ψφ : F ⇒ F, and of φψ : G ⇒ G
    natψφ : (Ff ∘ (ψa ∘ φa)) ⇛ ((ψb ∘ φb) ∘ Ff)
    natψφ = cast refl assoc (ψb ▷ φf) · cast (sym assoc) (sym assoc) (ψf ◁ φa)

    natφψ : (Gf ∘ (φa ∘ ψa)) ⇛ ((φb ∘ ψb) ∘ Gf)
    natφψ = cast refl assoc (φb ▷ ψf) · cast (sym assoc) (sym assoc) (φf ◁ ψa)

    -- the candidate inverse θ := φb ▷ ψf ◁ φa, retyped
    θ₀ : (φb ∘ ((Ff ∘ ψa) ∘ φa)) ⇛ (φb ∘ ((ψb ∘ Gf) ∘ φa))
    θ₀ = φb ▷ (ψf ◁ φa)

    module _ (ia : ψa ∘ φa ≡ id1) (ib : ψb ∘ φb ≡ id1)
             (ia′ : φa ∘ ψa ≡ id1) (ib′ : φb ∘ ψb ≡ id1)
             (H1 : cast (cong (Ff ∘_) ia) (cong (_∘ Ff) ib) natψφ ≡ cast (sym rid) (sym lid) (id2 {f = Ff}))
             (H2 : cast (cong (Gf ∘_) ia′) (cong (_∘ Gf) ib′) natφψ ≡ cast (sym rid) (sym lid) (id2 {f = Gf})) where

      srcθ : φb ∘ ((Ff ∘ ψa) ∘ φa) ≡ φb ∘ Ff
      srcθ = cong (φb ∘_) (trans (sym assoc) (trans (cong (Ff ∘_) ia) rid))

      tgtθ : φb ∘ ((ψb ∘ Gf) ∘ φa) ≡ Gf ∘ φa
      tgtθ = trans (cong (φb ∘_) (sym assoc)) (trans assoc (trans (cong (_∘ (Gf ∘ φa)) ib′) lid))

      θ : (φb ∘ Ff) ⇛ (Gf ∘ φa)
      θ = cast srcθ tgtθ θ₀

      -- H1, H2 in ≅ form
      H1≅ : natψφ ≅ id2 {f = Ff}
      H1≅ = ≅-trans (≅-sym (cast-≅ _ _ _)) (≅-trans (≅-of-≡ H1) (cast-≅ _ _ _))

      H2≅ : natφψ ≅ id2 {f = Gf}
      H2≅ = ≅-trans (≅-sym (cast-≅ _ _ _)) (≅-trans (≅-of-≡ H2) (cast-≅ _ _ _))

      -- θ · φf = 1 : whisker H2 on the right by φa
      left-inv : θ · φf ≡ id2
      left-inv = ≅-to-≡ chain
        where
        step1 : (natφψ ◁ φa) ≅ id2 {f = Gf ∘ φa}
        step1 = ≅-trans (◁-cong φa H2≅) (≅-of-≡ (◁-id2 φa))
        -- natφψ ◁ φa ≅ (φb ▷ ψf) ◁ φa · (φf ◁ ψa) ◁ φa
        step2 : (natφψ ◁ φa) ≅ (θ · φf)
        step2 = ≅-trans (≅-of-≡ (◁-· _ _ φa))
                  (·-cong (≅-trans (◁-cong φa (cast-≅ _ _ _))
                            (≅-trans (▷◁≅ φb ψf φa) (≅-sym (cast-≅ srcθ tgtθ θ₀))))
                          (≅-trans (◁-cong φa (cast-≅ _ _ _))
                            (≅-trans (◁◁≅ φf ψa φa)
                              (≅-trans (◁-at φf ia) (◁-id1≅ φf)))))
        chain : (θ · φf) ≅ id2 {f = Gf ∘ φa}
        chain = ≅-trans (≅-sym step2) step1

      -- φf · θ = 1 : whisker H1 on the left by φb
      right-inv : φf · θ ≡ id2
      right-inv = ≅-to-≡ chain
        where
        step1 : (φb ▷ natψφ) ≅ id2 {f = φb ∘ Ff}
        step1 = ≅-trans (▷-cong φb H1≅) (≅-of-≡ (▷-id2 φb))
        step2 : (φb ▷ natψφ) ≅ (φf · θ)
        step2 = ≅-trans (≅-of-≡ (▷-· φb _ _))
                  (·-cong (≅-trans (▷-cong φb (cast-≅ _ _ _))
                            (≅-trans (▷▷≅ φb ψb φf)
                              (≅-trans (▷-at φf ib′) (▷-id1≅ φf))))
                          (≅-trans (▷-cong φb (cast-≅ _ _ _)) (≅-sym (cast-≅ srcθ tgtθ θ₀))))
        chain : (φf · θ) ≅ id2 {f = φb ∘ Ff}
        chain = ≅-trans (≅-sym step2) step1
