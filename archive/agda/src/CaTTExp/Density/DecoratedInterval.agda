------------------------------------------------------------------------
-- The smallest instance of the decorated countermodel to globe density
-- (ledger S64(c⁗)(ix)(c); notes/groupoid-core.md §1.8, §1.10; answer
-- conjectures/answered/globe-density-derivability-analysis-2026-12-22
-- §5).
--
-- A decorated category is a category with a class of arrows. In the
-- model, the image of the internal globe evaluation of W = (A, P) is
-- A^♭ = (A, identities only) → W, the identity underneath. (D) asks
-- this map to have an inverse. At the interval I with its edge
-- distinguished (I^♯) there is not even a section: a class-preserving
-- functor s : I^♯ → I^♭ with arrows s a ⇄ a in both directions at each
-- object (weaker than s ≅ id, natural or not) must send the edge to a
-- distinguished arrow of I^♭, i.e. an identity, while it goes from
-- s 0 ≅ 0 to s 1 ≅ 1 and I is gaunt.
--
-- Checked here: I's arrows and composition (unit and associativity laws
-- are not stated), its two decorations, that the identity I^♭ → I^♯
-- preserves classes, and `noSection`. Not checked here:
--   * that the decorated categories model the formers (argument level,
--     review notes/archive/reviews/globe-density-response-2026-12-22.md);
--   * the reduction "a section of the image map Im_W(ev_W) → W gives a
--     section of I^♭ → I^♯ over I^♯" (answer §5; it needs only that
--     the image's evaluation lifts through I^♭, not formula (3)), and
--     so that the identity I^♭ → I^♯ is the image map;
--   * anything beyond strict 1-categories and functors: the model is
--     cut down to them, and s ≅ id is replaced by an objectwise pair of
--     arrows in I (a weakening of the hypothesis).
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Density.DecoratedInterval where

-- Objects 0 (false) and 1 (true).
Ob : Set
Ob = Bool

data Hom : Ob → Ob → Set where
  idI : ∀ {a} → Hom a a
  edge : Hom false true

_∘I_ : ∀ {a b c} → Hom b c → Hom a b → Hom a c
idI  ∘I f   = f
edge ∘I idI = edge

-- Arrows in both directions (an isomorphism, without the inverse laws,
-- which the proof does not need).
record Iso (a b : Ob) : Set where
  field
    to   : Hom a b
    from : Hom b a

-- I is gaunt: isomorphic objects are equal (no arrow 1 → 0).
gaunt : ∀ {a b} → Iso a b → a ≡ b
gaunt {false} {false} _ = refl
gaunt {true}  {true}  _ = refl
gaunt {false} {true}  i with Iso.from i
... | ()
gaunt {true}  {false} i with Iso.to i
... | ()

-- Functors I → I. Preservation of composition is left out on purpose:
-- the proof does not use it (nor f-id), so the hypothesis is weaker and
-- the theorem stronger.
record Functor : Set where
  field
    fo   : Ob → Ob
    fa   : ∀ {a b} → Hom a b → Hom (fo a) (fo b)
    f-id : ∀ {a} → fa (idI {a}) ≡ idI

-- The two decorations: every arrow (♯), identities only (♭).
data Flat : ∀ {a b} → Hom a b → Set where
  flat : ∀ {a} → Flat (idI {a})

Sharp : ∀ {a b} → Hom a b → Set
Sharp _ = ⊤

-- A functor I^X → I^Y preserves classes.
Preserves : (∀ {a b} → Hom a b → Set) → (∀ {a b} → Hom a b → Set) → Functor → Set
Preserves X Y F = ∀ {a b} (f : Hom a b) → X f → Y (Functor.fa F f)

-- The image map I^♭ → I^♯ (the identity) preserves classes.
idF : Functor
idF = record { fo = λ a → a ; fa = λ f → f ; f-id = refl }

image-map : Preserves Flat Sharp idF
image-map _ _ = tt

-- A flat arrow is an endo-arrow.
flat-endo : ∀ {a b} {f : Hom a b} → Flat f → a ≡ b
flat-endo flat = refl

-- No section of I^♭ → I^♯: no class-preserving s : I^♯ → I^♭ with
-- s ≅ id objectwise.
noSection : (s : Functor) → (∀ a → Iso (Functor.fo s a) a) → Preserves Sharp Flat s → ⊥
noSection s α p = contra (trans (sym (gaunt (α false))) (trans (flat-endo (p edge tt)) (gaunt (α true))))
  where
  contra : false ≡ true → ⊥
  contra ()
