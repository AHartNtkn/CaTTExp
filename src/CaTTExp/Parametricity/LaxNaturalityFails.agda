------------------------------------------------------------------------
-- Ledger S46 (notes/parametricity.md §3).
--
-- Naive "every term is natural in its variables along lax cylinders"
-- is false for the non-coherence heads.  Two independent witnesses,
-- both machine-checked on finite posets / finite sets (no postulates):
--
--   (A) Strict pullbacks.  The cospan  ⊤ --f--> C <--g-- ⊤  is the
--       context of a strict pullback lim(A,B,C,f,g).  Take the minus
--       diagram constant at ⊤ (pullback ⊤) and the plus diagram
--       A⁺ = B⁺ = ⊤, C⁺ = [1] = {b0 < b1}, f⁺ = b0, g⁺ = b1 (pullback
--       ∅).  The cylinder with A↑ = B↑ = id and C↑ = const b0 is a lax
--       transformation: its f-square commutes and its g-square has the
--       non-invertible cell  C↑ g⁻ = b0 ≤ b1 = g⁺ B↑.  A naturality map
--       lim⁻ → lim⁺ would be a map ⊤ → ∅.  The mirror cylinder
--       (C↑ = const b1, lax cell on the f-square) refutes the opposite
--       orientation, so no choice of lax/oplax convention rescues it.
--       No cylinder with both squares equalities exists for these
--       diagrams (no-tight-cylinder).  The positive direction (tight
--       cylinders make strict limits natural) is NOT encoded; see
--       notes/parametricity.md §5.
--
--   (B) Internal homs are contravariant.  For the object term [A, B]
--       with A selected (A↑ : A⁻ → A⁺) and B fixed: A⁻ = ∅, A⁺ = ⊤,
--       B = ∅.  Then [A⁻, B] = [∅, ∅] is inhabited and [A⁺, B] =
--       [⊤, ∅] is empty, so no map [A⁻,B] → [A⁺,B] exists at all,
--       natural or not.
--
-- What is NOT encoded: that posets/sets sit inside Cat_ω as the
-- relevant 0- and 1-truncated objects, and that strict pullbacks and
-- exponentials of sets/posets are the ones computed here (standard);
-- that ≤2 is a partial order beyond the reflexivity/transitivity
-- lemmas below (antisymmetry is not needed); and that the components
-- A↑ = B↑ = id_⊤ (written out below) are the only maps ⊤ → ⊤, so the
-- squares listed are all the data of the lax transformation.
------------------------------------------------------------------------
module CaTTExp.Parametricity.LaxNaturalityFails where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- (A) Strict pullbacks are not natural along lax cylinders.

data Two : Set where
  b0 b1 : Two

_≤2_ : Two → Two → Bool
b0 ≤2 _  = true
b1 ≤2 b0 = false
b1 ≤2 b1 = true

≤2-refl : (x : Two) → T (x ≤2 x)
≤2-refl b0 = tt
≤2-refl b1 = tt

≤2-trans : (x y z : Two) → T (x ≤2 y) → T (y ≤2 z) → T (x ≤2 z)
≤2-trans b0 _  _  _ _ = tt
≤2-trans b1 b1 b1 _ _ = tt

-- A cospan of posets with apex-free legs ⊤ → C ← ⊤ (A = B = ⊤).
-- Strict pullback of  f : ⊤ → C ,  g : ⊤ → C  is { tt | f tt ≡ g tt }.
Pullback : {C : Set} (f g : ⊤ → C) → Set
Pullback f g = Σ ⊤ (λ a → Σ ⊤ (λ b → f a ≡ g b))

-- Minus diagram: everything ⊤.
f⁻ g⁻ : ⊤ → ⊤
f⁻ _ = tt
g⁻ _ = tt

lim⁻ : Pullback f⁻ g⁻
lim⁻ = tt , tt , refl

-- Plus diagram: C⁺ = [1], f⁺ = b0, g⁺ = b1.
f⁺ g⁺ : ⊤ → Two
f⁺ _ = b0
g⁺ _ = b1

lim⁺-empty : ¬ Pullback f⁺ g⁺
lim⁺-empty (_ , _ , ())

-- The cylinder.  A↑ = B↑ = id_⊤, C↑ = const b0.
A↑ B↑ : ⊤ → ⊤
A↑ x = x
B↑ x = x

C↑ : ⊤ → Two
C↑ _ = b0

-- Lax squares in the orientation  C↑ ∘ h⁻ ≤ h⁺ ∘ A↑/B↑  for h = f, g.
f-square : T (C↑ (f⁻ tt) ≤2 f⁺ (A↑ tt))
f-square = tt

-- The f-square in fact commutes.
f-square-tight : C↑ (f⁻ tt) ≡ f⁺ (A↑ tt)
f-square-tight = refl

g-square : T (C↑ (g⁻ tt) ≤2 g⁺ (B↑ tt))
g-square = tt

-- ... and the g-square is genuinely lax: it is not an equality.
g-square-not-tight : ¬ (C↑ (g⁻ tt) ≡ g⁺ tt)
g-square-not-tight ()

-- The naturality component lim⁻ → lim⁺ cannot exist.
no-lim↑ : ¬ (Pullback f⁻ g⁻ → Pullback f⁺ g⁺)
no-lim↑ h = lim⁺-empty (h lim⁻)

-- Mirror cylinder for the opposite orientation  h⁺ ∘ id ≤ C↑' ∘ h⁻ :
-- C↑' = const b1.  Both squares exist (f's is the lax one), and the
-- target pullback is the same empty one.
C↑' : ⊤ → Two
C↑' _ = b1

f-square' : T (f⁺ tt ≤2 C↑' (f⁻ tt))
f-square' = tt

g-square' : T (g⁺ tt ≤2 C↑' (g⁻ tt))
g-square' = tt

f-square'-not-tight : ¬ (f⁺ tt ≡ C↑' (f⁻ tt))
f-square'-not-tight ()

-- ... while the mirror g-square commutes.
g-square'-tight : g⁺ tt ≡ C↑' (g⁻ tt)
g-square'-tight = refl

-- Tightness is exactly what fails: no constant C↑ makes both squares
-- equalities (it would force b0 ≡ b1).
no-tight-cylinder : (c : Two) → ¬ ((c ≡ f⁺ tt) × (c ≡ g⁺ tt))
no-tight-cylinder c (p , q) with trans (sym p) q
... | ()

------------------------------------------------------------------------
-- (B) The internal hom is contravariant in its first argument.

A⁻ A⁺ B : Set
A⁻ = ⊥
A⁺ = ⊤
B  = ⊥

-- Aᵘ : A⁻ → A⁺ exists (the cylinder on the variable A).
Aᵘ : A⁻ → A⁺
Aᵘ ()

hom⁻ : A⁻ → B          -- [∅, ∅] is inhabited
hom⁻ ()

hom⁺-empty : ¬ (A⁺ → B)  -- [⊤, ∅] is empty
hom⁺-empty h with h tt
... | ()

no-hom↑ : ¬ ((A⁻ → B) → (A⁺ → B))
no-hom↑ k = hom⁺-empty (k hom⁻)

-- The contravariant map exists, as it must: precompose with A↑.
hom↓ : (A⁺ → B) → (A⁻ → B)
hom↓ k a = k (Aᵘ a)
