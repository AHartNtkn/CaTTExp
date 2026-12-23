------------------------------------------------------------------------
-- One triangle does not make an adjunction in general (spec §9.2, CF-1;
-- notes/reviews/desc-by-construction-check-2026-12-22.md §5;
-- notes/reviews/comparison-triangles-check-2026-12-22.md §4).
--
-- CF-1 states half-adjoint data: ℓ, an invertible unit η, a counit ε, and
-- one triangle τ_ℓ : εℓ ∘ ℓη ≅ 1. The other triangle τ_r is derived, by an
-- argument special to CF-1 (the connection squares of the marked
-- cotensor). This module shows that the special argument is needed: for
-- a general functor r, data (ℓ, η, ε, τ_ℓ) with η invertible need not have
-- τ_r, and ℓ need not be left adjoint to r.
--
-- B: one object ∗ with End = {1, e}, e ∘ e = e.
-- C: objects b, c; End(b) = {1, e}; Hom(b, c) = {m}; End(c) = {1}; m ∘ e = m.
-- r : C → B sends e, m ↦ e. ℓ : B → C sends ∗ ↦ b, e ↦ e. rℓ = 1, η = 1.
-- ε : ℓr ⇒ 1 has ε_b = 1, ε_c = m.
--
-- Proved (by computation on the finite categories):
--   * r-functor, ℓ-functor : composition is preserved;
--   * ε-natural : ε is natural at every arrow of C;
--   * τℓ : ε_{ℓ∗} ∘ ℓ(η_∗) ≡ 1;
--   * not-τr : r(ε_c) ∘ η_{rc} ≢ 1;
--   * not-adjoint : Hom_C(ℓ∗, c) has one element and Hom_B(∗, r c) has two,
--     so no map between them is surjective (in particular f ↦ r f ∘ η is
--     not: not-surjective). So ℓ ⊣ r fails for every choice of unit.
-- Not stated as lemmas: associativity and identity laws of ∘B, ∘C, and
-- identity preservation by r, ℓ (immediate by case split).
--
-- Scope: the positive half, τ_r for CF-1's r^♮, is argued in the two
-- reviews above and is not formalized here (ledger S59 (E)).
------------------------------------------------------------------------
module CaTTExp.Descent.HalfAdjointGeneral where

open import CaTTExp.Prelude

-- B
data BA : Set where
  b1 be : BA

_∘B_ : BA → BA → BA
b1 ∘B y  = y
be ∘B b1 = be
be ∘B be = be

-- C
data CO : Set where
  ob oc : CO

data CA : CO → CO → Set where
  c1b : CA ob ob
  ce  : CA ob ob
  cm  : CA ob oc
  c1c : CA oc oc

_∘C_ : ∀ {x y z} → CA y z → CA x y → CA x z
c1b ∘C g   = g
ce  ∘C c1b = ce
ce  ∘C ce  = ce
cm  ∘C c1b = cm
cm  ∘C ce  = cm
c1c ∘C g   = g

idC : ∀ x → CA x x
idC ob = c1b
idC oc = c1c

-- r : C → B
r : ∀ {x y} → CA x y → BA
r c1b = b1
r ce  = be
r cm  = be
r c1c = b1

r-functor : ∀ {x y z} (f : CA y z) (g : CA x y) → r (f ∘C g) ≡ r f ∘B r g
r-functor c1b c1b = refl
r-functor c1b ce  = refl
r-functor ce  c1b = refl
r-functor ce  ce  = refl
r-functor cm  c1b = refl
r-functor cm  ce  = refl
r-functor c1c cm  = refl
r-functor c1c c1c = refl

-- ℓ : B → C (∗ ↦ b)
ℓ : BA → CA ob ob
ℓ b1 = c1b
ℓ be = ce

ℓ-functor : ∀ f g → ℓ (f ∘B g) ≡ ℓ f ∘C ℓ g
ℓ-functor b1 b1 = refl
ℓ-functor b1 be = refl
ℓ-functor be b1 = refl
ℓ-functor be be = refl

-- rℓ = 1 on arrows, so η = 1 is natural and invertible.
rℓ-id : ∀ f → r (ℓ f) ≡ f
rℓ-id b1 = refl
rℓ-id be = refl

-- ε : ℓr ⇒ 1 (ℓr sends every object to b)
ε : ∀ x → CA ob x
ε ob = c1b
ε oc = cm

ε-natural : ∀ {x y} (f : CA x y) → ε y ∘C ℓ (r f) ≡ f ∘C ε x
ε-natural c1b = refl
ε-natural ce  = refl
ε-natural cm  = refl
ε-natural c1c = refl

-- τ_ℓ : ε_{ℓ∗} ∘ ℓ(η_∗) ≡ 1, with η_∗ = 1.
τℓ : ε ob ∘C ℓ b1 ≡ idC ob
τℓ = refl

-- τ_r fails: r(ε_c) ∘ η_{rc} = e.
not-τr : ¬ ((r (ε oc) ∘B b1) ≡ b1)
not-τr ()

-- Hom counts: Hom_C(ℓ∗, c) = {m}, Hom_B(∗, r c) = {1, e}.
homC-bc-unique : ∀ (f g : CA ob oc) → f ≡ g
homC-bc-unique cm cm = refl

homB-two : ¬ (b1 ≡ be)
homB-two ()

-- So f ↦ r(f) ∘ η : Hom_C(ℓ∗, c) → Hom_B(∗, r c) is not surjective: the
-- only f is m, with r m ∘ 1 = e, so the identity b1 is missed.
not-surjective : ∀ (f : CA ob oc) → ¬ (r f ∘B b1 ≡ b1)
not-surjective cm ()

-- No map Hom_C(ℓ∗, c) → Hom_B(∗, r c) is surjective (1 vs 2 elements),
-- so ℓ ⊣ r fails for every choice of unit, not only for η.
not-adjoint : ∀ (θ : CA ob oc → BA) → Σ BA (λ y → ∀ f → ¬ (θ f ≡ y))
not-adjoint θ with θ cm in eq
... | b1 = be , λ { cm e → homB-two (trans (sym eq) e) }
... | be = b1 , λ { cm e → homB-two (sym (trans (sym eq) e)) }
