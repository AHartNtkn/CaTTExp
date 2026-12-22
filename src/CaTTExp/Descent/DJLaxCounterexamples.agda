------------------------------------------------------------------------
-- Ledger S58 (notes/dj-over-l.md §2–§4).  Three finite counterexamples
-- showing that, over L (cells between maps are lax), the definition of
-- cocartesian fibration in spec §9.2 and the statement of DJ in §9.4
-- do not survive as written.
--
-- The model.  𝒢 = strict 2-categories, strict 2-functors, lax natural
-- transformations and modifications, enriched over the lax Gray
-- tensor.  Every example below is a *locally posetal* 2-category with
-- an antisymmetric order on each hom: 2-cells are a decidable relation
-- `le`, at most one between two 1-cells, and an invertible 2-cell is
-- an identity.  In such a 2-category every equation between 2-cells
-- holds, so the axioms of 2-functors on 2-cells, of lax
-- transformations (compatibility of the naturality cells with
-- composition, identities and 2-cells) and of modifications reduce to
-- the *existence* of the 2-cells involved.  Only those existence
-- conditions, and the equations between 1-cells, are checked here.
--
-- Orientation (spec ch. 2, §2.1): the interchanger runs
-- (f◁β);(α▷g′) → (α▷g);(f′◁β).  Read in 𝒢 this gives
--   * a 1-cell of the lax cotensor [D¹, E] from ζ₁ to ζ₂ (arrows of E)
--     is a pair (u, ū) with a 2-cell  ū ∘ ζ₁ ⇒ ζ₂ ∘ u;
--   * the naturality cell of a lax transformation ε : F ⇒ G at a
--     1-cell V : x → y runs  G V ∘ ε_x ⇒ ε_y ∘ F V.
-- Part 1 checks (const-adj) that with this orientation the expected
-- structure "identity arrows" is a left adjoint for E → ⊤, which is a
-- sanity check of the orientation.
--
-- Part 1 (§2 of the note).  For E → ⊤ the comparison r of spec §9.2 is
--   s : [D¹, E] → E (source).  Over L a "left adjoint with invertible
--   unit" is a lax adjunction (its counit is a lax transformation).  In
--   a four-arrow locally posetal E (the full sub-2-category on [0] and
--   [1] of categories with a chosen initial object and functors
--   preserving it) s has two such left adjoints, `const-adj` (lifts are
--   identities) and `spurious-adj`, which sends [1] to the non-
--   invertible arrow λ : [1] → [0].  They are not isomorphic
--   (`not-iso`), so the §9.2 definition does not determine the
--   cocartesian 2-cells, and lifts of identities need not be
--   invertible.  The repaired definition of the note (counit
--   components are pseudo squares) holds for `const-adj` and fails for
--   `spurious-adj` (`const-repaired`, `spurious-not-repaired`).
--
-- Part 2 (§3).  In the lax slice 0 ↓ D² of the walking 2-cell
--   α : f ⇒ g : 0 → 1, the 1-cell (1₁, α) : (1, f) → (1, g) lies over
--   an identity and is not invertible, so it is not cocartesian for any
--   structure whose cocartesian cells have the classical 1-dimensional
--   universal property (which the repaired definition gives in a
--   locally posetal antisymmetric E).  So "every 2-cell into a ↓ C is
--   π_a-cocartesian" (DJ-cocart as stated) is false over L.
--
-- Part 3 (§4).  E = the collage over D¹ of ⊤ → BM, M = ({e, x}, max)
--   with e ≤ x.  The map h : 0↓D¹ (≅ D¹) → E over D¹ sends the arrow to
--   the cocartesian arrow e.  The identity at ι extends to two distinct,
--   non-isomorphic vertical lax transformations h ⇒ h (`two-ext`,
--   `ext-not-iso`), so DJ-uni ("extends uniquely") is false for lax
--   cells.  Among extensions whose naturality cell at the cocartesian
--   arrow is invertible (here: an identity) there is exactly one
--   (`pseudo-unique`).
--
-- No postulates; everything is decided by evaluation on finite data.
------------------------------------------------------------------------
module CaTTExp.Descent.DJLaxCounterexamples where

open import CaTTExp.Prelude
open import CaTTExp.Descent.CocartLemmas using (Cat; Functor; module Over)

------------------------------------------------------------------------
-- Finite enumeration helpers.

data _∈_ {A : Set} (a : A) : List A → Set where
  here  : ∀ {xs} → a ∈ (a ∷ xs)
  there : ∀ {y xs} → a ∈ xs → a ∈ (y ∷ xs)

allL : {A : Set} → (A → Bool) → List A → Bool
allL p []       = true
allL p (x ∷ xs) = p x ∧ allL p xs

allL-sound : {A : Set} (p : A → Bool) {xs : List A} {a : A}
           → T (allL p xs) → a ∈ xs → T (p a)
allL-sound p {x ∷ xs} h here      = ∧-fst {p x} h
allL-sound p {x ∷ xs} h (there m) = allL-sound p (∧-snd {p x} h) m

imp : Bool → Bool → Bool
imp true  b = b
imp false _ = true

imp-mp : ∀ {a b} → T (imp a b) → T a → T b
imp-mp {true} h _ = h

T-irr : ∀ {b} (p q : T b) → p ≡ q
T-irr {true} tt tt = refl

------------------------------------------------------------------------
-- Part 1.  E: objects P = [0] (just 0) and I = [1] (0 → 1).
--   z   : P → I   picks 0
--   lam : I → P   the unique functor
--   k   : I → I   constant at 0;   2-cell  k ⇒ idI  (0 → x)
-- Every functor preserves the chosen initial object 0.

module Part1 where

  data Ob : Set where P I : Ob

  data Hom : Ob → Ob → Set where
    idP : Hom P P
    z   : Hom P I
    lam : Hom I P
    idI : Hom I I
    k   : Hom I I

  id : ∀ {x} → Hom x x
  id {P} = idP
  id {I} = idI

  infixr 9 _∘_
  _∘_ : ∀ {x y w} → Hom y w → Hom x y → Hom x w
  idP ∘ f   = f
  idI ∘ f   = f
  g   ∘ idP = g
  g   ∘ idI = g
  z   ∘ lam = k
  lam ∘ z   = idP
  lam ∘ k   = lam
  k   ∘ z   = z
  k   ∘ k   = k

  eqH : ∀ {x y} → Hom x y → Hom x y → Bool
  eqH idP idP = true
  eqH z   z   = true
  eqH lam lam = true
  eqH idI idI = true
  eqH k   k   = true
  eqH idI k   = false
  eqH k   idI = false

  -- 2-cells: identities and k ⇒ idI.
  le : ∀ {x y} → Hom x y → Hom x y → Bool
  le k idI = true
  le f g   = eqH f g

  obs : List Ob
  obs = P ∷ I ∷ []

  ob-complete : (x : Ob) → x ∈ obs
  ob-complete P = here
  ob-complete I = there here

  homs : (x y : Ob) → List (Hom x y)
  homs P P = idP ∷ []
  homs P I = z ∷ []
  homs I P = lam ∷ []
  homs I I = idI ∷ k ∷ []

  hom-complete : ∀ {x y} (f : Hom x y) → f ∈ homs x y
  hom-complete idP = here
  hom-complete z   = here
  hom-complete lam = here
  hom-complete idI = here
  hom-complete k   = there here

  -- Quantifiers over objects and homs, decided by evaluation.
  ∀O : (Ob → Bool) → Bool
  ∀O p = allL p obs

  ∀H : ∀ {x y} → (Hom x y → Bool) → Bool
  ∀H {x} {y} p = allL p (homs x y)

  ∀O-sound : ∀ {p} → T (∀O p) → (x : Ob) → T (p x)
  ∀O-sound {p} h x = allL-sound p h (ob-complete x)

  ∀H-sound : ∀ {x y} {p : Hom x y → Bool} → T (∀H p) → (f : Hom x y) → T (p f)
  ∀H-sound {p = p} h f = allL-sound p h (hom-complete f)

  ----------------------------------------------------------------------
  -- E is a locally posetal 2-category: category laws, `le` a partial
  -- order (reflexive, transitive, antisymmetric) and composition monotone
  -- in both variables (the last two by evaluation).

  E-idl : ∀ {x y} (f : Hom x y) → id ∘ f ≡ f
  E-idl idP = refl
  E-idl z = refl
  E-idl lam = refl
  E-idl idI = refl
  E-idl k = refl
  E-idr : ∀ {x y} (f : Hom x y) → f ∘ id ≡ f
  E-idr idP = refl
  E-idr z = refl
  E-idr lam = refl
  E-idr idI = refl
  E-idr k = refl
  E-assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b) → (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)
  E-assoc idP idP f = refl
  E-assoc idP lam f = refl
  E-assoc idI z f = refl
  E-assoc idI idI f = refl
  E-assoc idI k f = refl
  E-assoc z idP idP = refl
  E-assoc z idP lam = refl
  E-assoc z lam idI = refl
  E-assoc z lam z = refl
  E-assoc z lam k = refl
  E-assoc lam z idP = refl
  E-assoc lam z lam = refl
  E-assoc lam idI idI = refl
  E-assoc lam idI z = refl
  E-assoc lam idI k = refl
  E-assoc lam k idI = refl
  E-assoc lam k z = refl
  E-assoc lam k k = refl
  E-assoc k z idP = refl
  E-assoc k z lam = refl
  E-assoc k idI idI = refl
  E-assoc k idI z = refl
  E-assoc k idI k = refl
  E-assoc k k idI = refl
  E-assoc k k z = refl
  E-assoc k k k = refl

  -- boolean whiskering E-monotonicity check
  E-mono : Bool
  E-mono = ∀O λ a → ∀O λ b → ∀O λ c →
    ∀H {a} {b} λ f → ∀H {a} {b} λ f' → ∀H {b} {c} λ g → ∀H {b} {c} λ g' →
     imp (le f f' ∧ le g g') (le (g ∘ f) (g' ∘ f'))
  E-mono-ok : T E-mono
  E-mono-ok = tt
  -- antisymmetry / transitivity
  E-po : Bool
  E-po = ∀O λ a → ∀O λ b → ∀H {a} {b} λ f → ∀H {a}{b} λ g → ∀H {a}{b} λ h →
    imp (le f g ∧ le g h) (le f h) ∧ imp (le f g ∧ le g f) (eqH f g) ∧ le f f
  E-po-ok : T E-po
  E-po-ok = tt

  ----------------------------------------------------------------------
  -- A left adjoint of s : [D¹, E] → E with identity unit, in the thin
  -- reading.  ℓ x = ℓ0 x : x → L x;  ℓ u = (u, ℓ1t u);  the counit at
  -- an arrow ζ : x → y is the square (id_x, εt ζ) from ℓ0 x to ζ.
  -- `sℓ = 1` holds on the nose (sources are x and u), so the unit is the
  -- identity; the second triangle identity (sε ∘ ηs = 1) holds because
  -- the source component of every ε_ζ is an identity.

  record LaxLeftAdj : Set where
    field
      L    : Ob → Ob
      ℓ0   : (x : Ob) → Hom x (L x)
      ℓ1t  : ∀ {x x'} → Hom x x' → Hom (L x) (L x')
      εt   : ∀ {x y} → Hom x y → Hom (L x) y
      -- ℓ u is a lax square from ℓ0 x to ℓ0 x'
      ℓ-sq   : ∀ {x x'} (u : Hom x x') → T (le (ℓ1t u ∘ ℓ0 x) (ℓ0 x' ∘ u))
      -- ℓ is a strict 2-functor
      ℓ-id   : ∀ {x} → ℓ1t (id {x}) ≡ id
      ℓ-∘    : ∀ {x y w} (g : Hom y w) (f : Hom x y) → ℓ1t (g ∘ f) ≡ ℓ1t g ∘ ℓ1t f
      ℓ-mono : ∀ {x x'} (u u' : Hom x x') → T (le u u') → T (le (ℓ1t u) (ℓ1t u'))
      -- ε_ζ is a lax square from ℓ0 x to ζ
      ε-sq   : ∀ {x y} (ζ : Hom x y) → T (le (εt ζ ∘ ℓ0 x) (ζ ∘ id))
      -- lax naturality of ε at every square V = (u, ū) : ζ₁ → ζ₂ :
      --   V ∘ ε_ζ₁ ⇒ ε_ζ₂ ∘ ℓ(sV);  source parts u ∘ id = id ∘ u, target
      --   parts ū ∘ εt ζ₁ ⇒ εt ζ₂ ∘ ℓ1t u.
      ε-nat  : ∀ {a b a' b'} (ζ₁ : Hom a b) (ζ₂ : Hom a' b') (u : Hom a a') (ū : Hom b b')
             → T (le (ū ∘ ζ₁) (ζ₂ ∘ u))
             → T (le (ū ∘ εt ζ₁) (εt ζ₂ ∘ ℓ1t u))
      -- first triangle identity: ε at ℓ0 x is the identity square
      tri    : ∀ x → εt (ℓ0 x) ≡ id

  -- One clause of the repaired condition CF-L of the note (§2.3): every
  -- counit component is a pseudo square (its 2-cell is invertible, here:
  -- an equality).  It is necessary for CF-L, so `spurious-not-repaired`
  -- shows spurious fails CF-L; `const-repaired` checks only this clause
  -- (the other clauses for const are argued in the note).
  Repaired : LaxLeftAdj → Set
  Repaired A = ∀ {x y} (ζ : Hom x y) → εt ζ ∘ ℓ0 x ≡ ζ
    where open LaxLeftAdj A

  ----------------------------------------------------------------------
  -- Boolean versions of the quantified fields, checked by evaluation.

  module NatCheck (L : Ob → Ob) (ℓ1t : ∀ {x x'} → Hom x x' → Hom (L x) (L x'))
                  (εt : ∀ {x y} → Hom x y → Hom (L x) y) where
    body : ∀ {a b a' b'} → Hom a b → Hom a' b' → Hom a a' → Hom b b' → Bool
    body ζ₁ ζ₂ u ū = imp (le (ū ∘ ζ₁) (ζ₂ ∘ u)) (le (ū ∘ εt ζ₁) (εt ζ₂ ∘ ℓ1t u))
    c3 : ∀ {a b a' b'} → Hom a b → Hom a' b' → Hom a a' → Bool
    c3 ζ₁ ζ₂ u = ∀H (body ζ₁ ζ₂ u)
    c2 : ∀ {a b a' b'} → Hom a b → Hom a' b' → Bool
    c2 {a} {b} {a'} {b'} ζ₁ ζ₂ = ∀H {a} {a'} (c3 ζ₁ ζ₂)
    c1 : ∀ {a b a' b'} → Hom a b → Bool
    c1 {a} {b} {a'} {b'} ζ₁ = ∀H {a'} {b'} (c2 ζ₁)
    d4 : Ob → Ob → Ob → Ob → Bool
    d4 a b a' b' = ∀H {a} {b} (c1 {a} {b} {a'} {b'})
    d3 : Ob → Ob → Ob → Bool
    d3 a b a' = ∀O (d4 a b a')
    d2 : Ob → Ob → Bool
    d2 a b = ∀O (d3 a b)
    d1 : Ob → Bool
    d1 a = ∀O (d2 a)
    allOK : Bool
    allOK = ∀O d1

    sound : T allOK → ∀ {a b a' b'} (ζ₁ : Hom a b) (ζ₂ : Hom a' b') (u : Hom a a') (ū : Hom b b')
          → T (le (ū ∘ ζ₁) (ζ₂ ∘ u)) → T (le (ū ∘ εt ζ₁) (εt ζ₂ ∘ ℓ1t u))
    sound h {a} {b} {a'} {b'} ζ₁ ζ₂ u ū =
      imp-mp (∀H-sound' (body ζ₁ ζ₂ u) (∀H-sound' (c3 ζ₁ ζ₂) (∀H-sound' (c2 ζ₁)
        (∀H-sound' (c1 {a} {b} {a'} {b'}) (∀O-sound' (d4 a b a') (∀O-sound' (d3 a b)
          (∀O-sound' (d2 a) (∀O-sound' d1 h a) b) a') b') ζ₁) ζ₂) u) ū)
      where
      ∀O-sound' : (p : Ob → Bool) → T (∀O p) → (x : Ob) → T (p x)
      ∀O-sound' p h x = allL-sound p h (ob-complete x)
      ∀H-sound' : ∀ {x y} (p : Hom x y → Bool) → T (∀H p) → (f : Hom x y) → T (p f)
      ∀H-sound' p h f = allL-sound p h (hom-complete f)

  ----------------------------------------------------------------------
  -- (a) const: lifts are identities.

  module Const where
    L : Ob → Ob
    L x = x
    ℓ0 : (x : Ob) → Hom x (L x)
    ℓ0 x = id
    ℓ1t : ∀ {x x'} → Hom x x' → Hom (L x) (L x')
    ℓ1t u = u
    εt : ∀ {x y} → Hom x y → Hom (L x) y
    εt ζ = ζ

    nat-ok : T (NatCheck.allOK L (λ {a} {a'} → ℓ1t {a} {a'}) (λ {a} {b} → εt {a} {b}))
    nat-ok = tt

  const-adj : LaxLeftAdj
  const-adj = record
    { L = Const.L ; ℓ0 = Const.ℓ0 ; ℓ1t = Const.ℓ1t ; εt = Const.εt
    ; ℓ-sq   = λ { idP → tt ; z → tt ; lam → tt ; idI → tt ; k → tt }
    ; ℓ-id   = λ { {P} → refl ; {I} → refl }
    ; ℓ-∘    = λ g f → refl
    ; ℓ-mono = λ u u' h → h
    ; ε-sq   = λ { idP → tt ; z → tt ; lam → tt ; idI → tt ; k → tt }
    ; ε-nat  = NatCheck.sound Const.L (λ {a} {a'} → Const.ℓ1t {a} {a'}) (λ {a} {b} → Const.εt {a} {b}) Const.nat-ok
    ; tri    = λ { P → refl ; I → refl }
    }

  ----------------------------------------------------------------------
  -- (b) spurious: ℓ I = lam : I → P, ℓ P = idP;  m_P = idP, m_I = z.

  module Spurious where
    L : Ob → Ob
    L x = P
    ℓ0 : (x : Ob) → Hom x (L x)
    ℓ0 P = idP
    ℓ0 I = lam
    ℓ1t : ∀ {x x'} → Hom x x' → Hom (L x) (L x')
    ℓ1t u = idP
    m : (x : Ob) → Hom P x
    m P = idP
    m I = z
    εt : ∀ {x y} → Hom x y → Hom (L x) y
    εt {x} ζ = ζ ∘ m x

    nat-ok : T (NatCheck.allOK L (λ {a} {a'} → ℓ1t {a} {a'}) (λ {a} {b} → εt {a} {b}))
    nat-ok = tt

  spurious-adj : LaxLeftAdj
  spurious-adj = record
    { L = Spurious.L ; ℓ0 = Spurious.ℓ0 ; ℓ1t = Spurious.ℓ1t ; εt = Spurious.εt
    ; ℓ-sq   = λ { idP → tt ; z → tt ; lam → tt ; idI → tt ; k → tt }
    ; ℓ-id   = λ { {P} → refl ; {I} → refl }
    ; ℓ-∘    = λ g f → refl
    ; ℓ-mono = λ u u' h → tt
    ; ε-sq   = λ { idP → tt ; z → tt ; lam → tt ; idI → tt ; k → tt }
    ; ε-nat  = NatCheck.sound Spurious.L (λ {a} {a'} → Spurious.ℓ1t {a} {a'}) (λ {a} {b} → Spurious.εt {a} {b}) Spurious.nat-ok
    ; tri    = λ { P → refl ; I → refl }
    }

  ----------------------------------------------------------------------
  -- The two lifts of the identity at I are not isomorphic objects of
  -- [D¹, E]: an invertible square from lam : I → P to idI : I → I has an
  -- invertible target component P → I, and P ≇ I.

  P≇I : (f : Hom P I) (g : Hom I P) → ¬ (f ∘ g ≡ idI)
  P≇I z lam ()

  record IsoSq {a b a' b'} (ζ₁ : Hom a b) (ζ₂ : Hom a' b') : Set where
    field
      u   : Hom a a'
      ū   : Hom b b'
      ū⁻  : Hom b' b
      sq  : T (le (ū ∘ ζ₁) (ζ₂ ∘ u))
      inv : ū ∘ ū⁻ ≡ id

  not-iso : ¬ IsoSq (LaxLeftAdj.ℓ0 spurious-adj I) (LaxLeftAdj.ℓ0 const-adj I)
  not-iso i = P≇I (IsoSq.ū i) (IsoSq.ū⁻ i) (IsoSq.inv i)

  -- The identity unit is shared: both are left adjoints of the same s
  -- with sℓ = 1.  The lift of id_I under spurious-adj is not invertible:
  lift-of-id-not-invertible : (g : Hom P I) → ¬ (g ∘ LaxLeftAdj.ℓ0 spurious-adj I ≡ idI)
  lift-of-id-not-invertible z ()

  const-repaired : Repaired const-adj
  const-repaired idP = refl
  const-repaired z   = refl
  const-repaired lam = refl
  const-repaired idI = refl
  const-repaired k   = refl

  spurious-not-repaired : ¬ Repaired spurious-adj
  spurious-not-repaired r with r idI
  ... | ()

------------------------------------------------------------------------
-- Part 2.  A cocartesian arrow over an identity (more generally over an
-- isomorphism) is invertible, for the classical 1-dimensional notion of
-- CocartLemmas.Over.

module _ (E Bs : Cat) (F : Functor E Bs) where
  open Cat E
  private module Bc = Cat Bs
  open Functor F
  open Over E Bs F using (IsCocart)

  cocart-over-iso : ∀ {e e'} (χ : Hom e e') (r : Bc.Hom (F₀ e') (F₀ e))
                  → r Bc.∘ F₁ χ ≡ Bc.id → F₁ χ Bc.∘ r ≡ Bc.id
                  → IsCocart χ → IsIso χ
  cocart-over-iso χ r rl rr c = record
    { inv   = χ⁻
    ; left  = IsCocart.fact-∘ c id r p
    ; right = IsCocart.uniq c (χ ∘ χ⁻) id q₁ q₂
    }
    where
    p : F₁ id ≡ r Bc.∘ F₁ χ
    p = trans F-id (sym rl)
    χ⁻ = IsCocart.fact c id r p
    q₁ : F₁ (χ ∘ χ⁻) ≡ F₁ id
    q₁ = trans (F-∘ χ χ⁻)
         (trans (cong (λ w → F₁ χ Bc.∘ w) (IsCocart.fact-P c id r p))
         (trans rr (sym F-id)))
    q₂ : (χ ∘ χ⁻) ∘ χ ≡ id ∘ χ
    q₂ = trans (assoc χ χ⁻ χ)
         (trans (cong (λ w → χ ∘ w) (IsCocart.fact-∘ c id r p))
         (trans (idr χ) (sym (idl χ))))

module Part2 where

  -- The underlying 1-category of D²: two parallel arrows f, g : 0 → 1.
  data POb : Set where p0 p1 : POb
  data PHom : POb → POb → Set where
    pid0 : PHom p0 p0
    pid1 : PHom p1 p1
    f g  : PHom p0 p1

  _∘P_ : ∀ {x y w} → PHom y w → PHom x y → PHom x w
  pid0 ∘P h = h
  pid1 ∘P h = h
  f ∘P pid0 = f
  g ∘P pid0 = g

  Par : Cat
  Par = record
    { Ob = POb ; Hom = PHom
    ; id = λ { {p0} → pid0 ; {p1} → pid1 }
    ; _∘_ = _∘P_
    ; idl = λ { pid0 → refl ; pid1 → refl ; f → refl ; g → refl }
    ; idr = λ { pid0 → refl ; pid1 → refl ; f → refl ; g → refl }
    ; assoc = λ { pid0 pid0 pid0 → refl ; pid1 pid1 pid1 → refl
                ; pid1 f pid0 → refl ; pid1 g pid0 → refl
                ; f pid0 pid0 → refl ; g pid0 pid0 → refl
                ; pid1 pid1 f → refl ; pid1 pid1 g → refl }
    }

  -- The lax slice 0 ↓ D² with the orientation of the header: a 1-cell
  -- (c, k) → (c', k') is u : c → c' with a 2-cell  u ∘ k ⇒ k'.  Its
  -- objects are (0, id) = s0, (1, f) = sf, (1, g) = sg; the 1-cells are
  -- listed exhaustively (the only 2-cell of D² is α : f ⇒ g):
  --   s0 → sf : u = f            (g ⇒ f does not exist)
  --   s0 → sg : u = f (via α), u = g
  --   sf → sg : u = id₁ (via α)  — this is (1₁, α)
  --   sg → sf : none
  data SOb : Set where s0 sf sg : SOb
  data SHom : SOb → SOb → Set where
    i0 : SHom s0 s0
    if : SHom sf sf
    ig : SHom sg sg
    ff : SHom s0 sf
    fg : SHom s0 sg
    gg : SHom s0 sg
    αc : SHom sf sg

  _∘S_ : ∀ {x y w} → SHom y w → SHom x y → SHom x w
  i0 ∘S h  = h
  if ∘S h  = h
  ig ∘S h  = h
  ff ∘S i0 = ff
  fg ∘S i0 = fg
  gg ∘S i0 = gg
  αc ∘S if = αc
  αc ∘S ff = fg   -- id₁ ∘ f = f, 2-cell α ∘ id_f

  Slice : Cat
  Slice = record
    { Ob = SOb ; Hom = SHom
    ; id = λ { {s0} → i0 ; {sf} → if ; {sg} → ig }
    ; _∘_ = _∘S_
    ; idl = λ { i0 → refl ; if → refl ; ig → refl ; ff → refl ; fg → refl ; gg → refl ; αc → refl }
    ; idr = λ { i0 → refl ; if → refl ; ig → refl ; ff → refl ; fg → refl ; gg → refl ; αc → refl }
    ; assoc = assocS
    }
    where
    assocS : ∀ {w x y v} (h : SHom y v) (k : SHom x y) (l : SHom w x)
           → (h ∘S k) ∘S l ≡ h ∘S (k ∘S l)
    assocS i0 k l = refl
    assocS if k l = refl
    assocS ig k l = refl
    assocS ff i0 i0 = refl
    assocS fg i0 i0 = refl
    assocS gg i0 i0 = refl
    assocS αc if if = refl
    assocS αc if ff = refl
    assocS αc ff i0 = refl

  -- π : 0 ↓ D² → D² on underlying 1-categories.
  π : Functor Slice Par
  π = record
    { F₀ = λ { s0 → p0 ; sf → p1 ; sg → p1 }
    ; F₁ = λ { i0 → pid0 ; if → pid1 ; ig → pid1 ; ff → f ; fg → f ; gg → g ; αc → pid1 }
    ; F-id = λ { {s0} → refl ; {sf} → refl ; {sg} → refl }
    ; F-∘ = λ { i0 _ → refl ; if _ → refl ; ig _ → refl
              ; ff i0 → refl ; fg i0 → refl ; gg i0 → refl
              ; αc if → refl ; αc ff → refl }
    }

  -- (1₁, α) lies over an identity and is not invertible (no 1-cell
  -- sg → sf), hence is not π-cocartesian.
  αc-over-id : Functor.F₁ π αc ≡ pid1
  αc-over-id = refl

  no-back : ¬ SHom sg sf
  no-back ()

  αc-not-cocart : ¬ Over.IsCocart Slice Par π αc
  αc-not-cocart c = no-back (Cat.IsIso.inv i)
    where i = cocart-over-iso Slice Par π αc pid1 refl refl c

------------------------------------------------------------------------
-- Part 3.  The collage E over D¹ of ⊤ → BM, M = ({e, x}, max), e ≤ x.
--   objects s (over 0) and b (over 1);  E(s,s) = {ids},  E(s,b) = M,
--   E(b,b) = M (composition max),  E(b,s) = ∅.
-- 2-cells: m ⇒ m' iff m ≤ m' in E(s,b) and E(b,b).  max is monotone.

module Part3 where

  data M : Set where e x : M

  _⊗_ : M → M → M
  e ⊗ m = m
  x ⊗ m = x

  leM : M → M → Bool
  leM e _ = true
  leM x x = true
  leM x e = false

  -- e ∈ E(s,b) is cocartesian over the arrow 0 → 1: precomposition
  -- with it, E(b,b) → E(s,b), m ↦ m ⊗ e, is a bijection that preserves
  -- and reflects the order (and E(b,s) = ∅ matches E(1,0) = ∅ in D¹).
  pre-e-bij : (m : M) → m ⊗ e ≡ m
  pre-e-bij e = refl
  pre-e-bij x = refl

  -- h : D¹ → E sends 0 ↦ s, 1 ↦ b, the arrow ↦ e (cocartesian).  A
  -- vertical lax transformation ρ : h ⇒ h has ρ_0 = ids (the only
  -- endo of s) and ρ_1 = m ∈ E(b,b) (every element lies over id₁);
  -- its naturality cell at the arrow (orientation of the header,
  -- h(t) ∘ ρ_0 ⇒ ρ_1 ∘ h(t)) is the 2-cell  e ⇒ m ⊗ e.
  record VertLax : Set where
    field
      m   : M
      nat : T (leM e (m ⊗ e))

  -- Both restrict at ι = 0 to the identity ids (ρ_0 is forced).
  ext-e ext-x : VertLax
  ext-e = record { m = e ; nat = tt }
  ext-x = record { m = x ; nat = tt }

  two-ext : ¬ (VertLax.m ext-e ≡ VertLax.m ext-x)
  two-ext ()

  -- An invertible modification ext-e ≅ ext-x would need 2-cells e ⇒ x
  -- and x ⇒ e in E(b,b); the second does not exist.
  ext-not-iso : ¬ (T (leM (VertLax.m ext-e) (VertLax.m ext-x))
                 × T (leM (VertLax.m ext-x) (VertLax.m ext-e)))
  ext-not-iso (_ , ())

  -- Existence of the pseudo extension (with uniqueness below: exactly one).
  pseudo-exists : e ≡ VertLax.m ext-e ⊗ e
  pseudo-exists = refl

  -- Extensions whose naturality cell at the cocartesian arrow is
  -- invertible (here: an equality e = m ⊗ e) are unique.
  pseudo-unique : (ρ : VertLax) → e ≡ VertLax.m ρ ⊗ e → VertLax.m ρ ≡ e
  pseudo-unique record { m = e } _ = refl
  pseudo-unique record { m = x } ()

------------------------------------------------------------------------
-- Part 4 (notes/archive/reviews/dj-over-l-2026-12-16.md §3; ledger S58).  The
-- uniqueness clause of DJ-uni_L as first stated (for maps that preserve
-- cocartesian cells pointwise and along pseudo squares) fails: there
-- are h₀, h₁ : 0 ↓ D² → E over D² agreeing at ι with NO vertical lax
-- transformation h₀ ⇒ h₁ extending 1_s.
--
-- Checked here: E's composition table and its order on homs
-- (the 2-category laws of E are checked exhaustively in the Python
-- script, not here), h₀ and h₁ are monotone functors on the
-- slice of Part 2 that agree at ι and lie over D², and no vertical lax
-- transformation h₀ ⇒ h₁ exists (its naturality cell at (1₁, α) would be
-- A₁ ⇒ A₀).  NOT checked here (exhaustive Python check,
-- scripts/s58/dj_uni_lax_counterexample.py): that E → D² satisfies CF-L
-- with a unique lift structure, and that h₀, h₁ preserve cocartesian
-- cells in the sense of spec §9.2.

module Part4 where
  open Part2 using (SOb; s0; sf; sg; SHom; i0; if; ig; ff; fg; gg; αc; _∘S_)

  data EOb : Set where s tf tg : EOb
  data EHom : EOb → EOb → Set where
    ids : EHom s s
    idf : EHom tf tf
    idg : EHom tg tg
    pf  : EHom s tf
    a0 a1 q : EHom s tg
    A0 A1 : EHom tf tg

  _∘E_ : ∀ {x y z} → EHom y z → EHom x y → EHom x z
  ids ∘E h = h
  idf ∘E h = h
  idg ∘E h = h
  pf  ∘E ids = pf
  a0  ∘E ids = a0
  a1  ∘E ids = a1
  q   ∘E ids = q
  A0  ∘E idf = A0
  A1  ∘E idf = A1
  A0  ∘E pf  = a0
  A1  ∘E pf  = a1

  -- 2-cells: a0 ≤ a1 ≤ q, a0 ≤ q, A0 ≤ A1, and identities.
  leE : ∀ {x y} → EHom x y → EHom x y → Bool
  leE a0 a1 = true
  leE a0 q  = true
  leE a1 q  = true
  leE A0 A1 = true
  leE ids ids = true
  leE idf idf = true
  leE idg idg = true
  leE pf pf = true
  leE a0 a0 = true
  leE a1 a1 = true
  leE q q = true
  leE A0 A0 = true
  leE A1 A1 = true
  leE _ _ = false

  -- Whiskering is monotone where it matters: A0 ≤ A1 gives a0 ≤ a1.
  whisk-ok : T (leE (A0 ∘E pf) (A1 ∘E pf))
  whisk-ok = tt

  -- h₀, h₁ on objects and 1-cells of the slice.
  hO : SOb → EOb
  hO s0 = s
  hO sf = tf
  hO sg = tg

  h : (i : Bool) → ∀ {X Y} → SHom X Y → EHom (hO X) (hO Y)
  h i i0 = ids
  h i if = idf
  h i ig = idg
  h i ff = pf
  h i gg = q
  h false αc = A0
  h true  αc = A1
  h false fg = a0
  h true  fg = a1

  -- Functoriality on every composable pair of the slice (the only
  -- non-identity composite is αc ∘ ff = fg).
  h-∘ : ∀ i {X Y Z} (k : SHom Y Z) (l : SHom X Y) → h i (k ∘S l) ≡ (h i k ∘E h i l)
  h-∘ i i0 l = refl
  h-∘ i if l = refl
  h-∘ i ig l = refl
  h-∘ i ff i0 = refl
  h-∘ false fg i0 = refl
  h-∘ true  fg i0 = refl
  h-∘ i gg i0 = refl
  h-∘ false αc if = refl
  h-∘ true  αc if = refl
  h-∘ false αc ff = refl
  h-∘ true  αc ff = refl

  -- Monotone on the only non-identity 2-cell of the slice, fg ⇒ gg.
  h-mono : ∀ i → T (leE (h i fg) (h i gg))
  h-mono false = tt
  h-mono true  = tt

  -- E → D² (underlying 1-categories of Part 2's Par) and h_i over D².
  pO : EOb → Part2.POb
  pO s = Part2.p0
  pO tf = Part2.p1
  pO tg = Part2.p1
  pH : ∀ {x y} → EHom x y → Part2.PHom (pO x) (pO y)
  pH ids = Part2.pid0
  pH idf = Part2.pid1
  pH idg = Part2.pid1
  pH pf = Part2.f
  pH a0 = Part2.f
  pH a1 = Part2.f
  pH q  = Part2.g
  pH A0 = Part2.pid1
  pH A1 = Part2.pid1

  -- π ∘ h_i = π on 1-cells, stated per pair of objects so that both
  -- sides have the same (definitional) type.
  Over : Bool → ∀ {X Y} → SHom X Y → Set
  Over i {s0} {s0} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {s0} {sf} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {s0} {sg} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {sf} {sf} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {sf} {sg} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {sg} {sg} k = pH (h i k) ≡ Functor.F₁ Part2.π k
  Over i {sf} {s0} ()
  Over i {sg} {s0} ()
  Over i {sg} {sf} ()

  over-D² : ∀ i {X Y} (k : SHom X Y) → Over i k
  over-D² i i0 = refl
  over-D² i if = refl
  over-D² i ig = refl
  over-D² i ff = refl
  over-D² i gg = refl
  over-D² false αc = refl
  over-D² true  αc = refl
  over-D² false fg = refl
  over-D² true  fg = refl

  -- The vertical endomorphism homs are singletons, so components of a
  -- vertical transformation h₀ ⇒ h₁ are forced.
  forced-s : (k : EHom s s) → k ≡ ids
  forced-s ids = refl
  forced-f : (k : EHom tf tf) → k ≡ idf
  forced-f idf = refl
  forced-g : (k : EHom tg tg) → k ≡ idg
  forced-g idg = refl

  -- Agree at ι = s0 (both send it to s, and i0 to ids).
  agree-ι : hO s0 ≡ s
  agree-ι = refl

  -- A vertical lax transformation κ : h₀ ⇒ h₁: components are vertical
  -- endomorphisms (E(s,s), E(tf,tf), E(tg,tg) are singletons, so the
  -- components are forced, `forced-*`), and the naturality cell at each
  -- non-identity 1-cell V : X → Y of the slice (fg = αc ∘ ff is included,
  -- redundantly) runs  h₁ V ∘ κ_X ⇒ κ_Y ∘ h₀ V.  This depends on the
  -- orientation of the header: in the opposite one the extension exists
  -- (compare ext-10).
  record VertLax04 : Set where
    field
      nat-ff : T (leE (h true ff ∘E ids) (idf ∘E h false ff))
      nat-gg : T (leE (h true gg ∘E ids) (idg ∘E h false gg))
      nat-fg : T (leE (h true fg ∘E ids) (idg ∘E h false fg))
      nat-αc : T (leE (h true αc ∘E idf) (idg ∘E h false αc))

  no-extension : ¬ VertLax04
  no-extension κ = VertLax04.nat-αc κ

  -- The other direction exists (identity components), but it is not
  -- invertible although ρ = 1_s is.
  record VertLax10 : Set where
    field
      nat-ff : T (leE (h false ff ∘E ids) (idf ∘E h true ff))
      nat-gg : T (leE (h false gg ∘E ids) (idg ∘E h true gg))
      nat-fg : T (leE (h false fg ∘E ids) (idg ∘E h true fg))
      nat-αc : T (leE (h false αc ∘E idf) (idg ∘E h true αc))

  ext-10 : VertLax10
  ext-10 = record { nat-ff = tt ; nat-gg = tt ; nat-fg = tt ; nat-αc = tt }

  -- Its component at αc is the 2-cell A0 ⇒ A1, which is not invertible
  -- (no A1 ⇒ A0), so ext-10 is not an invertible transformation.
  ext-10-not-inv : ¬ T (leE A1 A0)
  ext-10-not-inv ()
