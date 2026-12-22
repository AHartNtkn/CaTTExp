------------------------------------------------------------------------
-- Lemma F of notes/mark-schemes.md §9.6 (the lid with its filler), in
-- the bicategorical shadow: dimensions m = 1 and m = 2.
--
-- Setting.  A bicategory B: weak 1-cell composition, vertical
-- composition of 2-cells in diagrammatic order, and _≈_ on 2-cells,
-- read as "an invertible 3-cell exists".  In the note the hom is an
-- (∞,∞)-category and _≈_ is data.  That this shadow holds in L is a
-- HYPOTHESIS here (the record Bicat), as is everything about m ≥ 3.
--
-- PROVED, for u with bare bi-invertibility data (a left inverse and a
-- right inverse, unrelated):
--   * kelly      l at a composite (derived from pentagon + triangle);
--   * adjust     a cancellation cell λ′ : u⁻;u ≅ 1 for the RIGHT
--                inverse, with the triangle (the note's τ, in the form
--                of G1: (ρ⁻;u)·(u;λ′) ≈ 1);
--   * zig        the triangle acted on B: the boundary cylinder of the
--                note's Ψ is the identity.  The comparisons of
--                G2 appear here as the axioms a₁, a₂, pent and tri
--                of the record.  In the note they are RC cells on
--                generic contexts, which are not encoded;
--   * ψ          G ≈ u;F′, by acting with ρ⁻ (no inverse cylinder);
--   * lidF₁, lidF₂    Lemma F at m = 1, 2 with fillers;
--   * lidF₂-inv       an invertible F has an invertible lid;
--   * colidF₁, colidF₂  the converse, through the opposite bicategory.
-- NON-VACUITY: a bicategory with a non-identity equivalence u, a
-- non-invertible 2-cell F on which lidF₂ is evaluated, and a λ₀ that
-- fails the triangle, so that the correction to λ′ does work.
--
-- NOT PROVED: Lemma F for m ≥ 3, and the generic cylinder contexts on
-- which RC gives the comparisons of G2.  In particular the claim of
-- step 3 that τ joins the boundary at every face of B at once is NOT
-- TESTED here: at m = 2 the boundary of B consists of objects, and the
-- claim first matters at m = 3.  This file is no evidence for it.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Schemes.ConjLid where

open import CaTTExp.Prelude

record Bicat : Set₁ where
  infixr 6 _·_
  infixr 8 _⨾_
  infix  4 _≈_
  infix  7 _▹_ _◃_
  field
    Ob  : Set
    _⇒_ : Ob → Ob → Set
    Two : ∀ {x y} → x ⇒ y → x ⇒ y → Set
    _≈_ : ∀ {x y} {f g : x ⇒ y} → Two f g → Two f g → Set
    ≈r  : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → α ≈ α
    ≈s  : ∀ {x y} {f g : x ⇒ y} {α β : Two f g} → α ≈ β → β ≈ α
    ≈t  : ∀ {x y} {f g : x ⇒ y} {α β γ : Two f g} → α ≈ β → β ≈ γ → α ≈ γ
    -- vertical structure
    1₂    : ∀ {x y} {f : x ⇒ y} → Two f f
    _·_   : ∀ {x y} {f g h : x ⇒ y} → Two f g → Two g h → Two f h
    ·c    : ∀ {x y} {f g h : x ⇒ y} {α α′ : Two f g} {β β′ : Two g h}
          → α ≈ α′ → β ≈ β′ → α · β ≈ α′ · β′
    idl   : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → 1₂ · α ≈ α
    idr   : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → α · 1₂ ≈ α
    ass   : ∀ {x y} {f g h k : x ⇒ y} {α : Two f g} {β : Two g h} {γ : Two h k}
          → (α · β) · γ ≈ α · (β · γ)
    -- horizontal structure, by whiskering
    I     : ∀ {x} → x ⇒ x
    _⨾_   : ∀ {x y z} → x ⇒ y → y ⇒ z → x ⇒ z
    _▹_   : ∀ {x y z} {f g : x ⇒ y} → Two f g → (h : y ⇒ z) → Two (f ⨾ h) (g ⨾ h)
    _◃_   : ∀ {x y z} (h : x ⇒ y) {f g : y ⇒ z} → Two f g → Two (h ⨾ f) (h ⨾ g)
    ▹c    : ∀ {x y z} {f g : x ⇒ y} {α β : Two f g} {h : y ⇒ z} → α ≈ β → α ▹ h ≈ β ▹ h
    ◃c    : ∀ {x y z} {h : x ⇒ y} {f g : y ⇒ z} {α β : Two f g} → α ≈ β → h ◃ α ≈ h ◃ β
    ▹1    : ∀ {x y z} {f : x ⇒ y} {h : y ⇒ z} → 1₂ {f = f} ▹ h ≈ 1₂
    ◃1    : ∀ {x y z} {h : x ⇒ y} {f : y ⇒ z} → h ◃ 1₂ {f = f} ≈ 1₂
    ▹·    : ∀ {x y z} {f g k : x ⇒ y} {α : Two f g} {β : Two g k} {h : y ⇒ z}
          → (α · β) ▹ h ≈ (α ▹ h) · (β ▹ h)
    ◃·    : ∀ {x y z} {h : x ⇒ y} {f g k : y ⇒ z} {α : Two f g} {β : Two g k}
          → h ◃ (α · β) ≈ (h ◃ α) · (h ◃ β)
    xch   : ∀ {x y z} {f f′ : x ⇒ y} {g g′ : y ⇒ z} {α : Two f f′} {β : Two g g′}
          → (α ▹ g) · (f′ ◃ β) ≈ (f ◃ β) · (α ▹ g′)
    -- associator and unitors, with inverses
    a   : ∀ {x y z w} (f : x ⇒ y) (g : y ⇒ z) (h : z ⇒ w) → Two ((f ⨾ g) ⨾ h) (f ⨾ (g ⨾ h))
    a⁻  : ∀ {x y z w} (f : x ⇒ y) (g : y ⇒ z) (h : z ⇒ w) → Two (f ⨾ (g ⨾ h)) ((f ⨾ g) ⨾ h)
    aa⁻ : ∀ {x y z w} {f : x ⇒ y} {g : y ⇒ z} {h : z ⇒ w} → a f g h · a⁻ f g h ≈ 1₂
    a⁻a : ∀ {x y z w} {f : x ⇒ y} {g : y ⇒ z} {h : z ⇒ w} → a⁻ f g h · a f g h ≈ 1₂
    l   : ∀ {x y} (f : x ⇒ y) → Two (I ⨾ f) f
    l⁻  : ∀ {x y} (f : x ⇒ y) → Two f (I ⨾ f)
    ll⁻ : ∀ {x y} {f : x ⇒ y} → l f · l⁻ f ≈ 1₂
    l⁻l : ∀ {x y} {f : x ⇒ y} → l⁻ f · l f ≈ 1₂
    r   : ∀ {x y} (f : x ⇒ y) → Two (f ⨾ I) f
    r⁻  : ∀ {x y} (f : x ⇒ y) → Two f (f ⨾ I)
    rr⁻ : ∀ {x y} {f : x ⇒ y} → r f · r⁻ f ≈ 1₂
    r⁻r : ∀ {x y} {f : x ⇒ y} → r⁻ f · r f ≈ 1₂
    -- naturality
    a₁  : ∀ {x y z w} {f f′ : x ⇒ y} {g : y ⇒ z} {h : z ⇒ w} {α : Two f f′}
        → ((α ▹ g) ▹ h) · a f′ g h ≈ a f g h · (α ▹ (g ⨾ h))
    a₂  : ∀ {x y z w} {f : x ⇒ y} {g g′ : y ⇒ z} {h : z ⇒ w} {α : Two g g′}
        → ((f ◃ α) ▹ h) · a f g′ h ≈ a f g h · (f ◃ (α ▹ h))
    a₃  : ∀ {x y z w} {f : x ⇒ y} {g : y ⇒ z} {h h′ : z ⇒ w} {α : Two h h′}
        → ((f ⨾ g) ◃ α) · a f g h′ ≈ a f g h · (f ◃ (g ◃ α))
    l-n : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → (I ◃ α) · l g ≈ l f · α
    r-n : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → (α ▹ I) · r g ≈ r f · α
    -- coherence
    tri  : ∀ {x y z} {f : x ⇒ y} {g : y ⇒ z} → a f I g · (f ◃ l g) ≈ r f ▹ g
    pent : ∀ {x y z w v} {f : x ⇒ y} {g : y ⇒ z} {h : z ⇒ w} {k : w ⇒ v}
         → a (f ⨾ g) h k · a f g (h ⨾ k)
         ≈ (a f g h ▹ k) · (a f (g ⨾ h) k · (f ◃ a g h k))

------------------------------------------------------------------------
-- Generic lemmas

module Lemmas (B : Bicat) where
  open Bicat B public

  infix  1 begin_
  infixr 2 _≈⟨_⟩_
  infix  3 _∎
  begin_ : ∀ {x y} {f g : x ⇒ y} {α β : Two f g} → α ≈ β → α ≈ β
  begin p = p
  _≈⟨_⟩_ : ∀ {x y} {f g : x ⇒ y} (α : Two f g) {β γ : Two f g} → α ≈ β → β ≈ γ → α ≈ γ
  α ≈⟨ p ⟩ q = ≈t p q
  _∎ : ∀ {x y} {f g : x ⇒ y} (α : Two f g) → α ≈ α
  α ∎ = ≈r

  module _ {x y : Ob} where
    -- rewrite inside a right-nested composite
    under : ∀ {f g h : x ⇒ y} {α : Two f g} {β β′ : Two g h} → β ≈ β′ → α · β ≈ α · β′
    under = ·c ≈r

    -- α·β ≈ γ, applied at the head of a longer composite
    pull : ∀ {f g h k : x ⇒ y} {α : Two f g} {β : Two g h} {γ : Two f h} {δ : Two h k}
         → α · β ≈ γ → α · (β · δ) ≈ γ · δ
    pull p = ≈t (≈s ass) (·c p ≈r)

    -- a commuting square at the head
    swap : ∀ {f g g′ h k : x ⇒ y} {α : Two f g} {β : Two g h} {γ : Two f g′} {ε : Two g′ h}
           {δ : Two h k} → α · β ≈ γ · ε → α · (β · δ) ≈ γ · (ε · δ)
    swap p = ≈t (pull p) ass

    -- cancellation at the head
    cancel : ∀ {f g k : x ⇒ y} {α : Two f g} {β : Two g f} {δ : Two f k}
           → α · β ≈ 1₂ → α · (β · δ) ≈ δ
    cancel p = ≈t (pull p) idl

  record Inv₂ {x y} {f g : x ⇒ y} (α : Two f g) : Set where
    field
      bwd : Two g f
      fb  : α · bwd ≈ 1₂
      bf  : bwd · α ≈ 1₂
  open Inv₂ public

  module _ {x y : Ob} where
    inv-inv : ∀ {f g : x ⇒ y} {α : Two f g} (i : Inv₂ α) → Inv₂ (bwd i)
    inv-inv {α = α} i = record { bwd = α ; fb = bf i ; bf = fb i }

    infixr 6 _·ᵢ_
    _·ᵢ_ : ∀ {f g h : x ⇒ y} {α : Two f g} {β : Two g h} → Inv₂ α → Inv₂ β → Inv₂ (α · β)
    i ·ᵢ j = record
      { bwd = bwd j · bwd i
      ; fb = ≈t ass (≈t (under (cancel (fb j))) (fb i))
      ; bf = ≈t ass (≈t (under (cancel (bf i))) (bf j)) }

    -- invertible cells are epi and mono
    mono : ∀ {f g h : x ⇒ y} {α : Two f g} {β γ : Two g h} → Inv₂ α → α · β ≈ α · γ → β ≈ γ
    mono i p = ≈t (≈s (cancel (bf i))) (≈t (under p) (cancel (bf i)))

    epi : ∀ {f g h : x ⇒ y} {α : Two g h} {β γ : Two f g} → Inv₂ α → β · α ≈ γ · α → β ≈ γ
    epi i p = ≈t (≈s (≈t ass (≈t (under (fb i)) idr)))
             (≈t (·c p ≈r) (≈t ass (≈t (under (fb i)) idr)))

  ▹ᵢ : ∀ {x y z} {f g : x ⇒ y} {α : Two f g} {h : y ⇒ z} → Inv₂ α → Inv₂ (α ▹ h)
  ▹ᵢ {h = h} i = record { bwd = bwd i ▹ h
    ; fb = ≈t (≈s ▹·) (≈t (▹c (fb i)) ▹1) ; bf = ≈t (≈s ▹·) (≈t (▹c (bf i)) ▹1) }

  ◃ᵢ : ∀ {x y z} {h : x ⇒ y} {f g : y ⇒ z} {α : Two f g} → Inv₂ α → Inv₂ (h ◃ α)
  ◃ᵢ {h = h} i = record { bwd = h ◃ bwd i
    ; fb = ≈t (≈s ◃·) (≈t (◃c (fb i)) ◃1) ; bf = ≈t (≈s ◃·) (≈t (◃c (bf i)) ◃1) }

  aᵢ : ∀ {x y z w} {f : x ⇒ y} {g : y ⇒ z} {h : z ⇒ w} → Inv₂ (a f g h)
  aᵢ = record { bwd = a⁻ _ _ _ ; fb = aa⁻ ; bf = a⁻a }
  lᵢ : ∀ {x y} {f : x ⇒ y} → Inv₂ (l f)
  lᵢ = record { bwd = l⁻ _ ; fb = ll⁻ ; bf = l⁻l }
  rᵢ : ∀ {x y} {f : x ⇒ y} → Inv₂ (r f)
  rᵢ = record { bwd = r⁻ _ ; fb = rr⁻ ; bf = r⁻r }

  -- I ◃ – is faithful
  I◃-faithful : ∀ {x y} {f g : x ⇒ y} {α β : Two f g} → I ◃ α ≈ I ◃ β → α ≈ β
  I◃-faithful p = mono lᵢ (≈t (≈s l-n) (≈t (·c p ≈r) l-n))

  -- the unitor at a composite
  kelly : ∀ {x y z} {f : x ⇒ y} {g : y ⇒ z} → a I f g · l (f ⨾ g) ≈ l f ▹ g
  kelly {f = f} {g} = I◃-faithful (mono (▹ᵢ aᵢ ·ᵢ aᵢ) (begin
      ((a I I f ▹ g) · a I (I ⨾ f) g) · (I ◃ (a I f g · l (f ⨾ g)))
        ≈⟨ under ◃· ⟩
      ((a I I f ▹ g) · a I (I ⨾ f) g) · ((I ◃ a I f g) · (I ◃ l (f ⨾ g)))
        ≈⟨ pull (≈t ass (≈s pent)) ⟩
      (a (I ⨾ I) f g · a I I (f ⨾ g)) · (I ◃ l (f ⨾ g))
        ≈⟨ ≈t ass (under tri) ⟩
      a (I ⨾ I) f g · (r I ▹ (f ⨾ g))
        ≈⟨ ≈s a₁ ⟩
      ((r I ▹ f) ▹ g) · a I f g
        ≈⟨ ·c (≈t (▹c (≈s tri)) ▹·) ≈r ⟩
      ((a I I f ▹ g) · ((I ◃ l f) ▹ g)) · a I f g
        ≈⟨ ≈t ass (≈t (under a₂) (≈s ass)) ⟩
      ((a I I f ▹ g) · a I (I ⨾ f) g) · (I ◃ (l f ▹ g)) ∎))

  ------------------------------------------------------------------
  -- Bare bi-invertibility data for a 1-cell

  record Equiv {x y} (u : x ⇒ y) : Set where
    field
      uˡ uʳ : y ⇒ x
      lam   : Two (uˡ ⨾ u) I
      lam-i : Inv₂ lam
      rho   : Two (u ⨾ uʳ) I
      rho-i : Inv₂ rho

  -- one inverse u⁻, with cancellation cells and no triangle
  module OneInverse {x y} {u : x ⇒ y} {u⁻ : y ⇒ x}
                    {λ₀ : Two (u⁻ ⨾ u) I} (λ₀ᵢ : Inv₂ λ₀)
                    {ρ : Two (u ⨾ u⁻) I} (ρᵢ : Inv₂ ρ) where

    -- the action of a cancellation cell ν : u⁻;u → 1 on B
    act : (ν : Two (u⁻ ⨾ u) I) → ∀ {z} (B′ : y ⇒ z) → Two (u⁻ ⨾ (u ⨾ B′)) B′
    act ν B′ = a⁻ u⁻ u B′ · ((ν ▹ B′) · l B′)

    act-i : ∀ {ν} → Inv₂ ν → ∀ {z} {B′ : y ⇒ z} → Inv₂ (act ν B′)
    act-i i = inv-inv aᵢ ·ᵢ (▹ᵢ i ·ᵢ lᵢ)

    act-n : ∀ {ν z} {B₀ B₁ : y ⇒ z} {β : Two B₀ B₁}
          → (u⁻ ◃ (u ◃ β)) · act ν B₁ ≈ act ν B₀ · β
    act-n {ν} {β = β} = mono aᵢ (begin
      a _ _ _ · ((u⁻ ◃ (u ◃ β)) · (a⁻ _ _ _ · ((ν ▹ _) · l _)))
        ≈⟨ swap (≈s a₃) ⟩
      ((u⁻ ⨾ u) ◃ β) · (a _ _ _ · (a⁻ _ _ _ · ((ν ▹ _) · l _)))
        ≈⟨ under (cancel aa⁻) ⟩
      ((u⁻ ⨾ u) ◃ β) · ((ν ▹ _) · l _)
        ≈⟨ swap (≈s xch) ⟩
      (ν ▹ _) · ((I ◃ β) · l _)
        ≈⟨ under l-n ⟩
      (ν ▹ _) · (l _ · β)
        ≈⟨ ≈s ass ⟩
      ((ν ▹ _) · l _) · β
        ≈⟨ ≈s (cancel aa⁻) ⟩
      a _ _ _ · (a⁻ _ _ _ · (((ν ▹ _) · l _) · β))
        ≈⟨ under (≈s ass) ⟩
      a _ _ _ · (act ν _ · β) ∎)

    -- the action of ρ⁻ : 1 → u;u⁻ on X (the cylinder of G1)
    coact : ∀ {z} (X : x ⇒ z) → Two X (u ⨾ (u⁻ ⨾ X))
    coact X = l⁻ X · ((bwd ρᵢ ▹ X) · a u u⁻ X)

    coact-i : ∀ {z} {X : x ⇒ z} → Inv₂ (coact X)
    coact-i = inv-inv lᵢ ·ᵢ (▹ᵢ (inv-inv ρᵢ) ·ᵢ aᵢ)

    coact-n : ∀ {z} {X Y : x ⇒ z} {G : Two X Y}
            → G · coact Y ≈ coact X · (u ◃ (u⁻ ◃ G))
    coact-n {G = G} = mono lᵢ (begin
      l _ · (G · (l⁻ _ · ((bwd ρᵢ ▹ _) · a _ _ _)))
        ≈⟨ swap (≈s l-n) ⟩
      (I ◃ G) · (l _ · (l⁻ _ · ((bwd ρᵢ ▹ _) · a _ _ _)))
        ≈⟨ under (cancel ll⁻) ⟩
      (I ◃ G) · ((bwd ρᵢ ▹ _) · a _ _ _)
        ≈⟨ swap (≈s xch) ⟩
      (bwd ρᵢ ▹ _) · (((u ⨾ u⁻) ◃ G) · a _ _ _)
        ≈⟨ under a₃ ⟩
      (bwd ρᵢ ▹ _) · (a _ _ _ · (u ◃ (u⁻ ◃ G)))
        ≈⟨ ≈s ass ⟩
      ((bwd ρᵢ ▹ _) · a _ _ _) · (u ◃ (u⁻ ◃ G))
        ≈⟨ ≈s (cancel ll⁻) ⟩
      l _ · (l⁻ _ · (((bwd ρᵢ ▹ _) · a _ _ _) · (u ◃ (u⁻ ◃ G))))
        ≈⟨ under (≈s ass) ⟩
      l _ · (coact _ · (u ◃ (u⁻ ◃ G))) ∎)

    -- u ◃ – and u⁻ ◃ – are faithful
    u-faithful : ∀ {z} {X Y : y ⇒ z} {α β : Two X Y} → u ◃ α ≈ u ◃ β → α ≈ β
    u-faithful p = mono (act-i λ₀ᵢ) (≈t (≈s act-n) (≈t (·c (◃c p) ≈r) act-n))

    u⁻-faithful : ∀ {z} {X Y : x ⇒ z} {α β : Two X Y} → u⁻ ◃ α ≈ u⁻ ◃ β → α ≈ β
    u⁻-faithful p = epi coact-i (≈t coact-n (≈t (under (◃c p)) (≈s coact-n)))

    -- u ◃ – is full (used only to correct λ₀)
    pre : ∀ {z} {X Y : y ⇒ z} → Two (u ⨾ X) (u ⨾ Y) → Two X Y
    pre G = bwd (act-i λ₀ᵢ) · ((u⁻ ◃ G) · act λ₀ _)

    pre-eq : ∀ {z} {X Y : y ⇒ z} (G : Two (u ⨾ X) (u ⨾ Y)) → u ◃ pre G ≈ G
    pre-eq G = u⁻-faithful (epi (act-i λ₀ᵢ) (≈t act-n (cancel (fb (act-i λ₀ᵢ)))))

    -- the corrected cancellation cell
    target : Two (u ⨾ (u⁻ ⨾ u)) (u ⨾ I)
    target = a⁻ u u⁻ u · ((ρ ▹ u) · (l u · r⁻ u))

    target-i : Inv₂ target
    target-i = inv-inv aᵢ ·ᵢ (▹ᵢ ρᵢ ·ᵢ (lᵢ ·ᵢ inv-inv rᵢ))

    λ′ : Two (u⁻ ⨾ u) I
    λ′ = pre target

    λ′ᵢ : Inv₂ λ′
    λ′ᵢ = record
      { bwd = pre (bwd target-i)
      ; fb = u-faithful (≈t ◃· (≈t (·c (pre-eq _) (pre-eq _)) (≈t (fb target-i) (≈s ◃1))))
      ; bf = u-faithful (≈t ◃· (≈t (·c (pre-eq _) (pre-eq _)) (≈t (bf target-i) (≈s ◃1)))) }

    -- τ composed with the cancellation ρ⁻·ρ ≈ 1:
    -- (ρ⁻;u)·(u;λ′) is the identity of u, up to unitors
    adjust : (bwd ρᵢ ▹ u) · (a u u⁻ u · ((u ◃ λ′) · r u)) ≈ l u
    adjust = begin
      (bwd ρᵢ ▹ u) · (a u u⁻ u · ((u ◃ λ′) · r u))
        ≈⟨ under (under (·c (pre-eq target) ≈r)) ⟩
      (bwd ρᵢ ▹ u) · (a u u⁻ u · (target · r u))
        ≈⟨ under (≈t (under ass) (cancel aa⁻)) ⟩
      (bwd ρᵢ ▹ u) · (((ρ ▹ u) · (l u · r⁻ u)) · r u)
        ≈⟨ under (≈t ass (under (≈t ass (≈t (under r⁻r) idr)))) ⟩
      (bwd ρᵢ ▹ u) · ((ρ ▹ u) · l u)
        ≈⟨ cancel (≈t (≈s ▹·) (≈t (▹c (bf ρᵢ)) ▹1)) ⟩
      l u ∎

    -- The triangle acted on B.  Its left side is the boundary cylinder
    -- of Ψ at B: coact at u;B, then u ◃ (the action of λ′ on B).
    zig : ∀ {z} {B′ : y ⇒ z} → coact (u ⨾ B′) · (u ◃ act λ′ B′) ≈ 1₂
    zig {B′ = B′} = mono (aᵢ ·ᵢ lᵢ) (begin
      (a I u B′ · l _) · (coact (u ⨾ B′) · (u ◃ act λ′ B′))
        ≈⟨ ≈t ass (under (≈t (under ass) (cancel ll⁻))) ⟩
      a I u B′ · (((bwd ρᵢ ▹ (u ⨾ B′)) · a u u⁻ (u ⨾ B′)) · (u ◃ act λ′ B′))
        ≈⟨ under ass ⟩
      a I u B′ · ((bwd ρᵢ ▹ (u ⨾ B′)) · (a u u⁻ (u ⨾ B′) · (u ◃ act λ′ B′)))
        ≈⟨ swap (≈s a₁) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · (a (u ⨾ u⁻) u B′ · (a u u⁻ (u ⨾ B′) · (u ◃ act λ′ B′)))
        ≈⟨ under (≈t (pull pent) (≈t ass (under ass))) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · ((a u u⁻ u ▹ B′) · (a u (u⁻ ⨾ u) B′ · ((u ◃ a u⁻ u B′) · (u ◃ act λ′ B′))))
        ≈⟨ under (under (under (≈t (≈s ◃·) (≈t (◃c (cancel aa⁻)) ◃·)))) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · ((a u u⁻ u ▹ B′) · (a u (u⁻ ⨾ u) B′ · ((u ◃ (λ′ ▹ B′)) · (u ◃ l B′))))
        ≈⟨ under (under (swap (≈s a₂))) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · ((a u u⁻ u ▹ B′) · (((u ◃ λ′) ▹ B′) · (a u I B′ · (u ◃ l B′))))
        ≈⟨ under (under (under tri)) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · ((a u u⁻ u ▹ B′) · (((u ◃ λ′) ▹ B′) · (r u ▹ B′)))
        ≈⟨ under (under (≈s ▹·)) ⟩
      ((bwd ρᵢ ▹ u) ▹ B′) · ((a u u⁻ u ▹ B′) · (((u ◃ λ′) · r u) ▹ B′))
        ≈⟨ ≈t (under (≈s ▹·)) (≈s ▹·) ⟩
      ((bwd ρᵢ ▹ u) · (a u u⁻ u · ((u ◃ λ′) · r u))) ▹ B′
        ≈⟨ ▹c adjust ⟩
      l u ▹ B′
        ≈⟨ ≈s kelly ⟩
      a I u B′ · l _
        ≈⟨ ≈s idr ⟩
      (a I u B′ · l _) · 1₂ ∎)

    -- Step 2 of the note: the lid of u⁻;G along the action of λ′
    lid : ∀ {z} {B₀ B₁ : y ⇒ z} → Two (u ⨾ B₀) (u ⨾ B₁) → Two B₀ B₁
    lid G = bwd (act-i λ′ᵢ) · ((u⁻ ◃ G) · act λ′ _)

    -- its filler Φ
    Φ : ∀ {z} {B₀ B₁ : y ⇒ z} (G : Two (u ⨾ B₀) (u ⨾ B₁))
      → (u⁻ ◃ G) · act λ′ B₁ ≈ act λ′ B₀ · lid G
    Φ G = ≈s (cancel (fb (act-i λ′ᵢ)))

    -- Step 3: G ≈ u ◃ F′.  Ψ is the action of ρ⁻ on G followed by
    -- u ◃ Φ; its boundary is the identity by zig.
    ψ : ∀ {z} {B₀ B₁ : y ⇒ z} (G : Two (u ⨾ B₀) (u ⨾ B₁)) → G ≈ u ◃ lid G
    ψ {B₀ = B₀} {B₁} G = begin
      G
        ≈⟨ ≈s (≈t (under zig) idr) ⟩
      G · (coact _ · (u ◃ act λ′ B₁))
        ≈⟨ swap coact-n ⟩
      coact _ · ((u ◃ (u⁻ ◃ G)) · (u ◃ act λ′ B₁))
        ≈⟨ under (≈t (≈s ◃·) (≈t (◃c (Φ G)) ◃·)) ⟩
      coact _ · ((u ◃ act λ′ B₀) · (u ◃ lid G))
        ≈⟨ cancel zig ⟩
      u ◃ lid G ∎

    lid-i : ∀ {z} {B₀ B₁ : y ⇒ z} {G : Two (u ⨾ B₀) (u ⨾ B₁)} → Inv₂ G → Inv₂ (lid G)
    lid-i i = inv-inv (act-i λ′ᵢ) ·ᵢ (◃ᵢ i ·ᵢ act-i λ′ᵢ)

  ------------------------------------------------------------------
  -- From bi-invertibility data to one inverse: uʳ;u ≅ 1

  module Bi {x y} {u : x ⇒ y} (e : Equiv u) where
    open Equiv e

    -- uʳ;u → (uˡ;u);(uʳ;u) → uˡ;(u;(uʳ;u)) → uˡ;((u;uʳ);u) → uˡ;(1;u) → uˡ;u → 1
    λ₀ᵢ : Σ (Two (uʳ ⨾ u) I) Inv₂
    λ₀ᵢ = _ , (inv-inv lᵢ ·ᵢ (▹ᵢ (inv-inv lam-i) ·ᵢ (aᵢ ·ᵢ
               (◃ᵢ (inv-inv aᵢ) ·ᵢ (◃ᵢ (▹ᵢ rho-i) ·ᵢ (◃ᵢ lᵢ ·ᵢ lam-i))))))

    open OneInverse (snd λ₀ᵢ) rho-i public

  ------------------------------------------------------------------
  -- Lemma F.  The cylinder over ∂D¹ is (u, v); over ∂D² it adds the
  -- invertible θ⁻ : A⁻;v ≅ u;B⁻ and θ⁺ : A⁺;v ≅ u;B⁺.

  lidF₁ : ∀ {x y z w} {u : x ⇒ y} (e : Equiv u) (v : z ⇒ w) (F : x ⇒ z)
        → Σ (y ⇒ w) (λ F′ → Σ (Two (F ⨾ v) (u ⨾ F′)) Inv₂)
  lidF₁ e v F = (Equiv.uʳ e ⨾ (F ⨾ v)) , Bi.coact e (F ⨾ v) , Bi.coact-i e

  module Two-dim {x y z w} {u : x ⇒ y} (e : Equiv u) {v : z ⇒ w}
                 {A⁻ A⁺ : x ⇒ z} {B⁻ B⁺ : y ⇒ w}
                 {θ⁻ : Two (A⁻ ⨾ v) (u ⨾ B⁻)} (i⁻ : Inv₂ θ⁻)
                 {θ⁺ : Two (A⁺ ⨾ v) (u ⨾ B⁺)} (i⁺ : Inv₂ θ⁺) where
    open Bi e

    -- Step 1
    G : Two A⁻ A⁺ → Two (u ⨾ B⁻) (u ⨾ B⁺)
    G F = bwd i⁻ · ((F ▹ v) · θ⁺)

    -- Steps 2–4
    lidF₂ : (F : Two A⁻ A⁺) → Σ (Two B⁻ B⁺) (λ F′ → (F ▹ v) · θ⁺ ≈ θ⁻ · (u ◃ F′))
    lidF₂ F = lid (G F) , ≈t (≈s (cancel (fb i⁻))) (under (ψ (G F)))

    lidF₂-inv : (F : Two A⁻ A⁺) → Inv₂ F → Inv₂ (fst (lidF₂ F))
    lidF₂-inv F i = lid-i (inv-inv i⁻ ·ᵢ (▹ᵢ i ·ᵢ i⁺))

------------------------------------------------------------------------
-- The converse, through the opposite bicategory (1-cells reversed)

op : Bicat → Bicat
op B = record
  { Ob = Ob ; _⇒_ = λ x y → y ⇒ x ; Two = Two ; _≈_ = _≈_
  ; ≈r = ≈r ; ≈s = ≈s ; ≈t = ≈t ; 1₂ = 1₂ ; _·_ = _·_ ; ·c = ·c
  ; idl = idl ; idr = idr ; ass = ass
  ; I = I ; _⨾_ = λ f g → g ⨾ f
  ; _▹_ = λ α h → h ◃ α ; _◃_ = λ h α → α ▹ h
  ; ▹c = ◃c ; ◃c = ▹c ; ▹1 = ◃1 ; ◃1 = ▹1 ; ▹· = ◃· ; ◃· = ▹·
  ; xch = ≈s xch
  ; a = λ f g h → a⁻ h g f ; a⁻ = λ f g h → a h g f ; aa⁻ = a⁻a ; a⁻a = aa⁻
  ; l = r ; l⁻ = r⁻ ; ll⁻ = rr⁻ ; l⁻l = r⁻r
  ; r = l ; r⁻ = l⁻ ; rr⁻ = ll⁻ ; r⁻r = l⁻l
  ; a₁ = flip a₃ ; a₂ = flip a₂ ; a₃ = flip a₁
  ; l-n = r-n ; r-n = l-n
  ; tri = ≈t (under (≈s tri)) (cancel a⁻a)
  ; pent = λ {_} {_} {_} {_} {_} {f} {g} {h} {k} →
      mono (aᵢ {f = k ⨾ h} {g} {f} ·ᵢ aᵢ {f = k} {h} {g ⨾ f})
        (≈t (≈t ass (≈t (under (cancel aa⁻)) aa⁻))
            (≈s (≈t (·c pent ≈r) (≈t ass (≈t (under ass)
              (≈t (under (under (cancel (≈t (≈s ◃·) (≈t (◃c aa⁻) ◃1)))))
              (≈t (under (cancel aa⁻)) (≈t (≈s ▹·) (≈t (▹c aa⁻) ▹1)))))))))
  }
  where
  open Lemmas B
  -- a naturality square of a, read for a⁻
  flip : ∀ {x y z w} {f f′ : x ⇒ y} {g g′ : y ⇒ z} {h h′ : z ⇒ w}
         {α : Two ((f ⨾ g) ⨾ h) ((f′ ⨾ g′) ⨾ h′)} {β : Two (f ⨾ (g ⨾ h)) (f′ ⨾ (g′ ⨾ h′))}
       → α · a f′ g′ h′ ≈ a f g h · β → β · a⁻ f′ g′ h′ ≈ a⁻ f g h · α
  flip p = mono aᵢ (≈t (≈s ass) (≈t (·c (≈s p) ≈r)
             (≈t ass (≈t (under aa⁻) (≈t idr (≈s (cancel aa⁻)))))))

module Converse (B : Bicat) where
  open Lemmas B
  private module O = Lemmas (op B)

  op-inv : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → Inv₂ α → O.Inv₂ α
  op-inv i = record { bwd = bwd i ; fb = fb i ; bf = bf i }

  un-inv : ∀ {x y} {f g : x ⇒ y} {α : Two f g} → O.Inv₂ α → Inv₂ α
  un-inv i = record { bwd = O.bwd i ; fb = O.fb i ; bf = O.bf i }

  op-equiv : ∀ {x y} {v : x ⇒ y} → Equiv v → O.Equiv v
  op-equiv e = record { uˡ = uʳ ; uʳ = uˡ ; lam = rho ; lam-i = op-inv rho-i
                      ; rho = lam ; rho-i = op-inv lam-i }
    where open Equiv e

  colidF₁ : ∀ {x y z w} (u : x ⇒ y) {v : z ⇒ w} (e : Equiv v) (F′ : y ⇒ w)
          → Σ (x ⇒ z) (λ F → Σ (Two (F ⨾ v) (u ⨾ F′)) Inv₂)
  colidF₁ u e F′ with O.lidF₁ (op-equiv e) u F′
  ... | F , φ , i = F , O.bwd i , un-inv (O.inv-inv i)

  colidF₂ : ∀ {x y z w} {u : x ⇒ y} {v : z ⇒ w} (e : Equiv v)
              {A⁻ A⁺ : x ⇒ z} {B⁻ B⁺ : y ⇒ w}
              {θ⁻ : Two (A⁻ ⨾ v) (u ⨾ B⁻)} (i⁻ : Inv₂ θ⁻)
              {θ⁺ : Two (A⁺ ⨾ v) (u ⨾ B⁺)} (i⁺ : Inv₂ θ⁺)
          → (F′ : Two B⁻ B⁺) → Σ (Two A⁻ A⁺) (λ F → (F ▹ v) · θ⁺ ≈ θ⁻ · (u ◃ F′))
  colidF₂ e i⁻ i⁺ F′
    with O.Two-dim.lidF₂ (op-equiv e) (op-inv (inv-inv i⁻)) (op-inv (inv-inv i⁺)) F′
  ... | F , p = F , mono (inv-inv i⁻)
                  (≈t (≈t (≈s ass) (≈t (·c (≈s p) ≈r) (≈t ass (≈t (under (bf i⁺)) idr))))
                      (≈s (cancel (bf i⁻))))

------------------------------------------------------------------------
-- Non-vacuity.  One object; 1-cells ℤ/2 (Bool with xor); a 2-cell
-- f → g is a proof of f ≡ g with a label in ℕ × ℤ/2, added
-- componentwise.  The ℕ part gives non-invertible cells, and the ℤ/2
-- part an invertible cell that is not the identity.

module Model where
  xor : Bool → Bool → Bool
  xor false b = b
  xor true false = true
  xor true true  = false

  xa : ∀ f g h → xor (xor f g) h ≡ xor f (xor g h)
  xa false g h = refl
  xa true false h = refl
  xa true true false = refl
  xa true true true = refl

  xr : ∀ f → xor f false ≡ f
  xr false = refl
  xr true = refl

  +0 : ∀ n → n + 0 ≡ n
  +0 zero = refl
  +0 (suc n) = cong suc (+0 n)
  +s : ∀ m n → m + suc n ≡ suc (m + n)
  +s zero n = refl
  +s (suc m) n = cong suc (+s m n)
  +comm : ∀ m n → m + n ≡ n + m
  +comm zero n = sym (+0 n)
  +comm (suc m) n = trans (cong suc (+comm m n)) (sym (+s n m))
  +ass : ∀ m n k → (m + n) + k ≡ m + (n + k)
  +ass zero n k = refl
  +ass (suc m) n k = cong suc (+ass m n k)

  xcomm : ∀ f g → xor f g ≡ xor g f
  xcomm false g = sym (xr g)
  xcomm true false = refl
  xcomm true true = refl

  L : Set
  L = Nat × Bool

  infixr 6 _⊕_
  _⊕_ : L → L → L
  (m , a) ⊕ (n , b) = m + n , xor a b

  0L : L
  0L = 0 , false

  ⊕0 : ∀ a → a ⊕ 0L ≡ a
  ⊕0 (m , a) = cong₂ _,_ (+0 m) (xr a)
  ⊕comm : ∀ a b → a ⊕ b ≡ b ⊕ a
  ⊕comm (m , a) (n , b) = cong₂ _,_ (+comm m n) (xcomm a b)
  ⊕ass : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
  ⊕ass (m , a) (n , b) (k , c) = cong₂ _,_ (+ass m n k) (xa a b c)

  Tw : Bool → Bool → Set
  Tw f g = (f ≡ g) × L

  M : Bicat
  M = record
    { Ob = ⊤ ; _⇒_ = λ _ _ → Bool ; Two = Tw ; _≈_ = λ α β → snd α ≡ snd β
    ; ≈r = refl ; ≈s = sym ; ≈t = trans
    ; 1₂ = refl , 0L
    ; _·_ = λ α β → trans (fst α) (fst β) , snd α ⊕ snd β
    ; ·c = cong₂ _⊕_ ; idl = refl ; idr = ⊕0 _
    ; ass = λ {_} {_} {_} {_} {_} {_} {α} → ⊕ass (snd α) _ _
    ; I = false ; _⨾_ = xor
    ; _▹_ = λ α h → cong (λ f → xor f h) (fst α) , snd α
    ; _◃_ = λ h α → cong (xor h) (fst α) , snd α
    ; ▹c = λ p → p ; ◃c = λ p → p ; ▹1 = refl ; ◃1 = refl ; ▹· = refl ; ◃· = refl
    ; xch = λ {_} {_} {_} {_} {_} {_} {_} {α} → ⊕comm (snd α) _
    ; a = λ f g h → xa f g h , 0L ; a⁻ = λ f g h → sym (xa f g h) , 0L
    ; aa⁻ = refl ; a⁻a = refl
    ; l = λ f → refl , 0L ; l⁻ = λ f → refl , 0L ; ll⁻ = refl ; l⁻l = refl
    ; r = λ f → xr f , 0L ; r⁻ = λ f → sym (xr f) , 0L ; rr⁻ = refl ; r⁻r = refl
    ; a₁ = ⊕0 _ ; a₂ = ⊕0 _ ; a₃ = ⊕0 _ ; l-n = ⊕0 _ ; r-n = ⊕0 _
    ; tri = refl ; pent = refl }

  open Lemmas M

  -- the non-identity 1-cell is an equivalence
  -- with a left cancellation cell of label (0 , true)
  e : Equiv {tt} {tt} true
  e = record { uˡ = true ; uʳ = true
             ; lam = refl , (0 , true)
             ; lam-i = record { bwd = refl , (0 , true) ; fb = refl ; bf = refl }
             ; rho = refl , 0L ; rho-i = record { bwd = refl , 0L ; fb = refl ; bf = refl } }

  -- One inverse u⁻ = true with the cells λ₀ := lam and ρ := rho of e.
  -- They are invertible, but λ₀ fails the triangle `adjust`, and the
  -- corrected λ′ is a different cell.  (Bi.λ₀ᵢ e, the cell that Bi
  -- builds, happens to satisfy the triangle in this model.)
  module One = OneInverse {tt} {tt} {true} {true} (Equiv.lam-i e) (Equiv.rho-i e)

  λ₀-fails : ¬ (_≈_ {tt} {tt} ((bwd (Equiv.rho-i e) ▹ true)
                 · (a true true true · ((true ◃ Equiv.lam e) · r true))) (l true))
  λ₀-fails ()

  λ′-differs : ¬ (_≈_ {tt} {tt} One.λ′ (Equiv.lam e))
  λ′-differs ()

  F : Two {tt} {tt} false false
  F = refl , (1 , false)

  F-not-inv : ¬ Inv₂ F
  F-not-inv i with fb i
  ... | ()

  -- F ▹ v between the two copies of false ⨾ true = true ⨾ false
  θ : Two {tt} {tt} (false ⨾ true) (true ⨾ false)
  θ = refl , 0L

  θᵢ : Inv₂ θ
  θᵢ = record { bwd = refl , 0L ; fb = refl ; bf = refl }

  -- the lid of F along the cylinder (true, true, θ, θ) has the label of F
  lid-label : snd (fst (Two-dim.lidF₂ e {v = true} {A⁻ = false} {A⁺ = false}
                                     {B⁻ = false} {B⁺ = false} θᵢ θᵢ F)) ≡ (1 , false)
  lid-label = refl

  -- so an invertible lid would invert F: the lid is not invertible
  lid-not-inv : ¬ Inv₂ (fst (Two-dim.lidF₂ e {v = true} {A⁻ = false} {A⁺ = false}
                                           {B⁻ = false} {B⁺ = false} θᵢ θᵢ F))
  lid-not-inv i with fb i
  ... | ()
