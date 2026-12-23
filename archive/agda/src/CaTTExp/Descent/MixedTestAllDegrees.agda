------------------------------------------------------------------------
-- Ledger S59 (A) (notes/dj-over-l.md §13; researcher answer
-- notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md,
-- Response 2 §6): testing the mixed cells of a lax cell between maps of
-- cocartesian fibrations only at cocartesian 1-arrows is too weak; the
-- test is needed at every distinguished cell.
--
-- The example.  X = 0 ↓ D² (D² the walking 2-cell α : f ⇒ g : 0 → 1).
-- Besides identities X has the radial arrows r : o → F, s : o → G
-- (cocartesian), the vertical arrow k : F → G, the composite k r, and
-- one non-identity 2-cell b : k r ⇒ s (cartesian, so distinguished in
-- degree 2).  B is the one-object locally posetal 2-category whose hom
-- is the monoidal poset x < e with composition min and unit e.  Vertical
-- lax transformations between the two vertex maps X → S × ΣB are
-- functors X → B (suspension quotient of X ⊗ I; paper, Response 2 §6),
-- i.e. images of r, s, k in {x, e} with b's image the 2-cell
-- min(k, r) ≤ s.  Under that correspondence the mixed cell at an arrow
-- is the arrow's image, and the mixed cell at b is b's image.
--
-- Proved (no postulates):
--   * arrow-test-two : exactly two transformations pass the 1-arrow test
--     (r, s sent to the invertible e): k ↦ e and k ↦ x;
--   * full-test-one  : exactly one also has invertible mixed cell at b
--     (s ≤ min(k, r) as well): k ↦ e;
--   * inequivalent   : the two have different images of k.  That this
--     makes them inequivalent is a paper step: an invertible modification
--     conjugates images by invertible elements, and the only invertible
--     element of B's hom is e (`inv-e`), so it would force equal images.
-- Not encoded: the correspondence of lax transformations with functors
-- X → B, and the general theorem (Response 2 (1)); both are paper.
------------------------------------------------------------------------
module CaTTExp.Descent.MixedTestAllDegrees where

open import CaTTExp.Prelude

data M : Set where
  x e : M

min : M → M → M
min e m = m
min x _ = x

data _≤_ : M → M → Set where
  x≤ : ∀ {m} → x ≤ m
  e≤e : e ≤ e

-- Invertible elements of the monoid (M, min, e).
Inv : M → Set
Inv m = Σ M (λ n → min m n ≡ e)

inv-e : ∀ {m} → Inv m → m ≡ e
inv-e {e} _ = refl
inv-e {x} (_ , ())

-- A functor X → B: images of r, s, k, with b's image a 2-cell.
record Tr : Set where
  constructor tr
  field
    ir is ik : M
    ib       : min ik ir ≤ is
open Tr

ArrowTest : Tr → Set
ArrowTest t = Inv (ir t) × Inv (is t)

-- Mixed cell at b invertible: b's image is an identity, i.e. the
-- reverse 2-cell exists too (antisymmetric hom poset).
FullTest : Tr → Set
FullTest t = ArrowTest t × (is t ≤ min (ik t) (ir t))

tEE : Tr
tEE = tr e e e e≤e

tEX : Tr
tEX = tr e e x x≤

arrow-ee : ArrowTest tEE
arrow-ee = (e , refl) , (e , refl)

arrow-ex : ArrowTest tEX
arrow-ex = (e , refl) , (e , refl)

-- Exactly two pass the arrow test.
data _⊎′_ (A B : Set) : Set where
  inl : A → A ⊎′ B
  inr : B → A ⊎′ B

arrow-test-two : ∀ t → ArrowTest t → (ik t ≡ e × ir t ≡ e × is t ≡ e)
                                  ⊎′ (ik t ≡ x × ir t ≡ e × is t ≡ e)
arrow-test-two (tr ir is e ib) (pr , ps) = inl (refl , inv-e pr , inv-e ps)
arrow-test-two (tr ir is x ib) (pr , ps) = inr (refl , inv-e pr , inv-e ps)

full-ee : FullTest tEE
full-ee = arrow-ee , e≤e

full-test-one : ∀ t → FullTest t → ik t ≡ e
full-test-one (tr e e e ib) _ = refl
full-test-one (tr e e x ib) (_ , ())
full-test-one (tr x is k ib) (((_ , ()) , _) , _)
full-test-one (tr e x k ib) ((_ , (_ , ())) , _)

full-ex-fails : ¬ FullTest tEX
full-ex-fails (_ , ())

-- An isomorphism of transformations (an invertible modification):
-- invertible comparison cells at each generator, which in this
-- antisymmetric locally posetal setting are equalities of images.
inequivalent : ¬ (ik tEE ≡ ik tEX)
inequivalent ()
