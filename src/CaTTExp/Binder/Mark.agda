------------------------------------------------------------------------
-- Marks on context entries: inv, ps, and grpd_k on objects
-- (notes/invertibility-markings.md §1.2, the marks of
-- CaTTExp.Gray.Marks), and the truncation C : ⋆^{≤n} on objects (spec
-- §9.1, T-var), written `mtrunc k` for n = k − 2 (n ≥ −2). A type of
-- their own, so that every instance of the binder kernel shares it.
--
-- The binder kernel does not interpret marks. A marked entry
-- Γ ▸[ ms ] A constrains what may be substituted for it: each mark
-- m ∈ ms must hold of the substituted term, as decided by the kernel's
-- `mark` parameter (CaTTExp.Binder.TypingWith).
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Binder.Mark where

-- The blocks of a gap mark: P is the inputs at, …, at + pl − 1 and Q
-- the next ql inputs (spec §8.1: consecutive nonempty blocks, so
-- pl, ql ≥ 1 for a meaningful mark; singleton blocks are pl = ql = 1).
record Gap : Set where
  constructor gap
  field
    at pl ql : Nat

_==G_ : Gap → Gap → Bool
gap a p q ==G gap a′ p′ q′ = (a ==ℕ a′) ∧ ((p ==ℕ p′) ∧ (q ==ℕ q′))

private
  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

  ∧T : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧T {true} _ q = q

==G-sound : ∀ g h → T (g ==G h) → g ≡ h
==G-sound (gap a p q) (gap a′ p′ q′) e =
  let (ea , r) = T∧ {a ==ℕ a′} e
      (ep , eq) = T∧ {p ==ℕ p′} r in
  cong₂ (λ x y → y x) (==ℕ-sound q q′ eq)
    (cong₂ (λ x y → λ z → gap x y z) (==ℕ-sound a a′ ea) (==ℕ-sound p p′ ep))

==G-refl : ∀ g → T (g ==G g)
==G-refl (gap a p q) = ∧T {a ==ℕ a} (==ℕ-refl a) (∧T {p ==ℕ p} (==ℕ-refl p) (==ℕ-refl q))

data Mark : Set where
  minv mps : Mark
  mgrpd    : Nat → Mark
  mtrunc   : Nat → Mark
  -- The gap mark mix(P|Q) of spec §8.1 on a multimap read as a map
  -- ⟪S₀ … S_{k−1}⟫ → B (CaTTExp.Binder.BrepMM): see `Gap` below.
  -- Its reading is the kernel's `mark` parameter, like every other
  -- mark (notes/groupoid-core.md §1.11).
  mmix     : Gap → Mark

_==M_ : Mark → Mark → Bool
minv    ==M minv    = true
mps     ==M mps     = true
mgrpd k ==M mgrpd l = k ==ℕ l
mtrunc k ==M mtrunc l = k ==ℕ l
mmix g   ==M mmix h   = g ==G h
_       ==M _       = false

==M-sound : ∀ m n → T (m ==M n) → m ≡ n
==M-sound minv      minv      _ = refl
==M-sound mps       mps       _ = refl
==M-sound (mgrpd k) (mgrpd l) p = cong mgrpd (==ℕ-sound k l p)
==M-sound (mtrunc k) (mtrunc l) p = cong mtrunc (==ℕ-sound k l p)
==M-sound (mmix g)   (mmix h)   p = cong mmix (==G-sound g h p)

_==Ms_ : List Mark → List Mark → Bool
[]       ==Ms []       = true
(m ∷ ms) ==Ms (n ∷ ns) = (m ==M n) ∧ (ms ==Ms ns)
_        ==Ms _        = false

==Ms-sound : ∀ ms ns → T (ms ==Ms ns) → ms ≡ ns
==Ms-sound []       []       _ = refl
==Ms-sound (m ∷ ms) (n ∷ ns) p with m ==M n in e
... | true = cong₂ _∷_ (==M-sound m n (subst T (sym e) tt)) (==Ms-sound ms ns p)

==M-refl : ∀ m → T (m ==M m)
==M-refl minv      = tt
==M-refl mps       = tt
==M-refl (mgrpd k) = ==ℕ-refl k
==M-refl (mtrunc k) = ==ℕ-refl k
==M-refl (mmix g)   = ==G-refl g

==Ms-refl : ∀ ms → T (ms ==Ms ms)
==Ms-refl []       = tt
==Ms-refl (m ∷ ms) with m ==M m | ==M-refl m
... | true | _ = ==Ms-refl ms

-- Membership.
_∈M_ : Mark → List Mark → Bool
m ∈M []       = false
m ∈M (n ∷ ns) = (m ==M n) ∨ (m ∈M ns)
