------------------------------------------------------------------------
-- The uniform introduction rule (GRPD-intro) of notes/grpd-locality.md
-- §9.1, and derivations of per-former clauses from it (§9.2), over an
-- abstract interface.  (ledger S51(d)(2))
--
-- Interface (`Iface`): objects, cells of level m of 𝒦(X, C)
-- (`Cell X C m`), the invertibility predicate `Inv`, and the
-- universal properties used: binary products (pairing, projections,
-- η, invertibility of a pair from its components), the terminal
-- object (every cell into ⊤ is invertible, from ⊤'s uni), and the
-- transposition of cells into a hom object Hom_C(a, b) into cells of
-- one level higher into C (probe-pair row + end collapse, §5.2),
-- reflecting invertibility.
--
-- The mark (`GrpdRule`): an abstract predicate `grpd C k` with
--   use   : grpd C k → every cell of level ≥ k of every 𝒦(X, C) is Inv
--           ((OBJ-k));
--   intro : (∀ X (c : Cell X C k) → Inv c) → grpd C k
--           ((GRPD-intro): one level, generic X).
-- These are HYPOTHESES (the proposed rules).  Together they make
-- single-level and all-level invertibility equivalent; in Cat_ω that
-- reduces (sketch, note §9.3) to the genericity step X′ = X ⊗ Dʲ with
-- the collapse q, plus Lemma L (strict D¹ shadow: LaxInvertible.agda;
-- (∞, ω) case proved in-house at sketch level, independently checked:
-- notes/grpd-locality.md §9.3′).
-- PROVED from them: (T-lim) for ⊤ and binary products, (T-hom) for
-- grpd (Hom_C(a,b) grpd_k from C grpd_{k+1}), and the entailment
-- grpd_k ⇒ grpd_{k′} for k ≤ k′.  Each is an intro instance whose
-- witness is built from use rules at the parts.
-- Scope: 1-truncated bookkeeping of the derivations (cells and an
-- invertibility predicate, no higher coherence); grpd only (trunc has
-- the same shape with fillers); products as the limit instance.
-- Binary products have no cone cells, so T-lim× uses `use` only at its
-- own level and does NOT exercise the substantive part of §9.2's
-- (T-lim) (cone cells needing higher-level fills at the vertices);
-- `cum` is the only derivation that uses `use` above the base level.
-- k = 0 is allowed here as a harmless extra (grpd_k is used for k ≥ 1).
-- `nonvacuous` at the end gives a model with a non-invertible cell in
-- which GrpdRule holds.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.GrpdIntro where

open import CaTTExp.Prelude

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n _ = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

record Iface : Set₁ where
  field
    Ob   : Set
    Cell : Ob → Ob → Nat → Set
    Inv  : ∀ {X C m} → Cell X C m → Set
    -- terminal object
    ⊤o     : Ob
    ⊤-inv  : ∀ {X m} (c : Cell X ⊤o m) → Inv c
    -- binary products
    _⊠_    : Ob → Ob → Ob
    π₁     : ∀ {X A B m} → Cell X (A ⊠ B) m → Cell X A m
    π₂     : ∀ {X A B m} → Cell X (A ⊠ B) m → Cell X B m
    pair-inv : ∀ {X A B m} (c : Cell X (A ⊠ B) m) → Inv (π₁ c) → Inv (π₂ c) → Inv c
    -- hom objects (endpoints implicit) and transposition
    Hom    : Ob → Ob
    up     : ∀ {X C m} → Cell X (Hom C) m → Cell X C (suc m)
    up-refl : ∀ {X C m} (c : Cell X (Hom C) m) → Inv (up c) → Inv c

module _ (𝕀 : Iface) where
  open Iface 𝕀

  Use : Ob → Nat → Set
  Use C k = ∀ {X m} → k ≤ m → (c : Cell X C m) → Inv c

  Prem : Ob → Nat → Set
  Prem C k = ∀ {X} (c : Cell X C k) → Inv c

  record GrpdRule : Set₁ where
    field
      grpd  : Ob → Nat → Set
      use   : ∀ {C k} → grpd C k → Use C k
      intro : ∀ {C k} → Prem C k → grpd C k

  module Derived (ℝ : GrpdRule) where
    open GrpdRule ℝ

    -- (T-unit) at ⊤, for every k
    T-unit : ∀ k → grpd ⊤o k
    T-unit k = intro ⊤-inv

    -- (T-lim) at binary products
    T-lim× : ∀ {A B k} → grpd A k → grpd B k → grpd (A ⊠ B) k
    T-lim× ga gb = intro λ c → pair-inv c (use ga ≤-refl (π₁ c)) (use gb ≤-refl (π₂ c))

    -- (T-hom): C grpd_{k+1} ⟹ Hom_C(a, b) grpd_k
    T-hom : ∀ {C k} → grpd C (suc k) → grpd (Hom C) k
    T-hom gc = intro λ c → up-refl c (use gc ≤-refl (up c))

    -- entailment grpd_k ⇒ grpd_{k′} for k ≤ k′
    cum : ∀ {C k k′} → k ≤ k′ → grpd C k → grpd C k′
    cum p gc = intro λ c → use gc p c

-- non-vacuity: Ob = Nat, one cell at each level, Inv at (C, m) is C ≤ m,
-- ⊤ = 0, ⊠ = max (mx), Hom = pred; grpd C k := C ≤ k
module NonVacuous where
  mx : Nat → Nat → Nat
  mx zero n = n
  mx (suc m) zero = suc m
  mx (suc m) (suc n) = suc (mx m n)

  pred′ : Nat → Nat
  pred′ zero = zero
  pred′ (suc n) = n

  mx-lub : ∀ {a b c} → a ≤ c → b ≤ c → mx a b ≤ c
  mx-lub {zero} p q = q
  mx-lub {suc a} {zero} p q = p
  mx-lub {suc a} {suc b} (s≤s p) (s≤s q) = s≤s (mx-lub p q)

  le-l : ∀ a b → a ≤ mx a b
  le-l zero b = z≤n
  le-l (suc a) zero = ≤-refl
  le-l (suc a) (suc b) = s≤s (le-l a b)

  le-r : ∀ a b → b ≤ mx a b
  le-r zero b = ≤-refl
  le-r (suc a) zero = z≤n
  le-r (suc a) (suc b) = s≤s (le-r a b)

  pred-le : ∀ {C m} → C ≤ suc m → pred′ C ≤ m
  pred-le {zero} p = z≤n
  pred-le {suc C} (s≤s p) = p

  model : Iface
  model = record
    { Ob = Nat ; Cell = λ _ _ _ → ⊤ ; Inv = λ {X} {C} {m} _ → C ≤ m
    ; ⊤o = zero ; ⊤-inv = λ _ → z≤n
    ; _⊠_ = mx ; π₁ = λ _ → tt ; π₂ = λ _ → tt
    ; pair-inv = λ _ p q → mx-lub p q
    ; Hom = pred′ ; up = λ _ → tt ; up-refl = λ _ p → pred-le p }

  rule : GrpdRule model
  rule = record
    { grpd = λ C k → C ≤ k
    ; use = λ gc km _ → ≤-trans gc km
    ; intro = λ pr → pr {zero} tt }

  -- a non-invertible cell: object 1 at level 0
  not-inv : ¬ (Iface.Inv model {zero} {suc zero} {zero} tt)
  not-inv ()
