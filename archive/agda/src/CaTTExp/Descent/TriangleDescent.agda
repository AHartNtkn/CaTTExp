------------------------------------------------------------------------
-- Ledger S59 (notes/dj-over-l.md §14; researcher answer
-- notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md,
-- round 2, Q1(b)): all-map descent with *cartesian* comparisons fails
-- at a partially lax marking.
--
-- The index is one unmarked arrow I → 1.  Its oriented colimit is the
-- free directed triangle S: objects 0, 1, 2, generating arrows
-- a : 0 → 1, p : 0 → 2, q : 1 → 2, the composite q a, and one
-- non-identity 2-cell p ⇒ q a.  Take E = S and E′ = S × D² over S, so a
-- map E → E′ over S is a map S → D².
--
-- Proved (no postulates):
--   * F : a 2-functor S → D² (locally posetal, so its 2-cell clause is
--     the existence of the image 2-cell) with a ↦ g, p ↦ f, q ↦ 1₁;
--     its image of the filler is α : f ⇒ g.
--   * not-cartesian : F's restriction is not cartesian descent data:
--     the cartesian comparison along the edge, with the sides F p, F q
--     prescribed by the restriction, needs the naturality square
--     F q ∘ F a ≡ F p, i.e. g ≡ f, which fails.
--   * lax-ok : the same square holds laxly, F p ≤ F q ∘ F a (it is α);
--     this is the Gray reading, which fails for a different example
--     (`Descent/GraySquare`).
-- Not encoded: that the restriction's comparison sides are F p and F q
-- (the oriented colimit's cone, paper), and the counts 8 versus 6 with
-- variable legs (checked by the answer's script and by hand in the
-- verification).
------------------------------------------------------------------------
module CaTTExp.Descent.TriangleDescent where

open import CaTTExp.Prelude

-- The triangle S (locally posetal; only the cells that occur).
data O : Set where
  s0 s1 s2 : O

data SH : O → O → Set where
  sid : ∀ {x} → SH x x
  a   : SH s0 s1
  p   : SH s0 s2
  q   : SH s1 s2
  qa  : SH s0 s2

_∘S_ : ∀ {x y z} → SH y z → SH x y → SH x z
sid ∘S h = h
a   ∘S sid = a
p   ∘S sid = p
q   ∘S sid = q
qa  ∘S sid = qa
q   ∘S a = qa

data SLe : ∀ {x y} → SH x y → SH x y → Set where
  srefl : ∀ {x y} {h : SH x y} → SLe h h
  fill  : SLe p qa

-- The target D².
data Tg : Set where
  t0 t1 : Tg

data DH : Tg → Tg → Set where
  did : ∀ {x} → DH x x
  f g : DH t0 t1

_∘D_ : ∀ {x y z} → DH y z → DH x y → DH x z
did ∘D h = h
f ∘D did = f
g ∘D did = g

data DLe : ∀ {x y} → DH x y → DH x y → Set where
  drefl : ∀ {x y} {h : DH x y} → DLe h h
  α     : DLe f g

-- The map F : S → D².
F₀ : O → Tg
F₀ s0 = t0
F₀ s1 = t1
F₀ s2 = t1

F₁ : ∀ {x y} → SH x y → DH (F₀ x) (F₀ y)
F₁ sid = did
F₁ a = g
F₁ p = f
F₁ q = did
F₁ qa = g

F-∘ : ∀ {x y z} (k : SH y z) (h : SH x y) → F₁ (k ∘S h) ≡ F₁ k ∘D F₁ h
F-∘ sid h = refl
F-∘ a sid = refl
F-∘ p sid = refl
F-∘ q sid = refl
F-∘ qa sid = refl
F-∘ q a = refl

F-2 : ∀ {x y} {h k : SH x y} → SLe h k → DLe (F₁ h) (F₁ k)
F-2 srefl = drefl
F-2 fill = α

-- The image of the filler is α (non-invertible).
filler-image : DLe (F₁ p) (F₁ (q ∘S a))
filler-image = F-2 fill

f≢g : ¬ (f ≡ g)
f≢g ()

-- Cartesian comparison with the prescribed sides: a commuting square.
not-cartesian : ¬ (F₁ q ∘D F₁ a ≡ F₁ p)
not-cartesian e = f≢g (sym e)

-- The lax (Gray) square holds.
lax-ok : DLe (F₁ p) (F₁ q ∘D F₁ a)
lax-ok = α
