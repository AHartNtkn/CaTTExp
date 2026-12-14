------------------------------------------------------------------------
-- Positive Boolean formulas over an arbitrary set of atoms, their
-- evaluation, and monotonicity.  Used to state that the kernel's mark
-- rules are clause lists with positive bodies (ledger S37(c),
-- notes/unified-engine.md §2): a clause concludes a mark when a
-- positive formula over atoms "argument w has mark m" holds, with the
-- head data entering only as Boolean constants (`gd`).
------------------------------------------------------------------------
module CaTTExp.PosFormula (Atom : Set) where

open import CaTTExp.Prelude

infixr 6 _∧ᵖ_
infixr 5 _∨ᵖ_

data Pos : Set where
  yes no    : Pos
  atom      : Atom → Pos
  _∧ᵖ_ _∨ᵖ_ : Pos → Pos → Pos

evalP : (Atom → Bool) → Pos → Bool
evalP f yes      = true
evalP f no       = false
evalP f (atom a) = f a
evalP f (p ∧ᵖ q) = evalP f p ∧ evalP f q
evalP f (p ∨ᵖ q) = evalP f p ∨ evalP f q

-- A head-data guard: a Boolean constant, never an atom.
gd : Bool → Pos → Pos
gd b p = if b then p else no

anyP allP : {A : Set} → (A → Pos) → List A → Pos
anyP f []       = no
anyP f (x ∷ xs) = f x ∨ᵖ anyP f xs
allP f []       = yes
allP f (x ∷ xs) = f x ∧ᵖ allP f xs

gd-eval : ∀ f b p → evalP f (gd b p) ≡ (b ∧ evalP f p)
gd-eval f true  p = refl
gd-eval f false p = refl

∧-true : ∀ b → (b ∧ true) ≡ b
∧-true true  = refl
∧-true false = refl

∧-assoc : ∀ a b c → ((a ∧ b) ∧ c) ≡ (a ∧ (b ∧ c))
∧-assoc true  b c = refl
∧-assoc false b c = refl

-- gd b yes evaluates to b.
gd-yes : ∀ f b → evalP f (gd b yes) ≡ b
gd-yes f b = trans (gd-eval f b yes) (∧-true b)

private
  ∧-elimˡ : ∀ a {b} → T (a ∧ b) → T a
  ∧-elimˡ true  _ = tt
  ∧-elimʳ : ∀ a {b} → T (a ∧ b) → T b
  ∧-elimʳ true  x = x
  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ y = y
  ∨-inl : ∀ {a} b → T a → T (a ∨ b)
  ∨-inl {true} b _ = tt
  ∨-inr : ∀ a {b} → T b → T (a ∨ b)
  ∨-inr true  _ = tt
  ∨-inr false y = y

-- Positive formulas are monotone in the valuation.
evalP-mono : ∀ {f g} → (∀ a → T (f a) → T (g a)) → ∀ p →
             T (evalP f p) → T (evalP g p)
evalP-mono h yes      x = x
evalP-mono h no       x = x
evalP-mono h (atom a) x = h a x
evalP-mono {f} h (p ∧ᵖ q) x =
  ∧-intro (evalP-mono h p (∧-elimˡ (evalP f p) x))
          (evalP-mono h q (∧-elimʳ (evalP f p) x))
evalP-mono {f} {g} h (p ∨ᵖ q) x with evalP f p in ep
... | true  = ∨-inl (evalP g q) (evalP-mono h p (subst T (sym ep) tt))
... | false = ∨-inr (evalP g p) (evalP-mono h q x)
