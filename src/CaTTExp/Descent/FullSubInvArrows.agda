------------------------------------------------------------------------
-- Ledger S64(c) (notes/universe-classifiers.md §3).  The object of
-- cocartesian maps between two fibrations needs the *full* sub-object
-- of the lax arrow object [D¹, Y] on the invertible arrows.  The kernel
-- forms "the invertible arrows" by a marked cotensor, the cotensor by
-- the walking isomorphism J (equivalently the partially lax limit of
-- chapter 6 with the generating cell marked).  This module checks, in
-- locally posetal 2-categories with lax transformations (the 2-truncated
-- shape of the kernel's ambient), that the two differ on 1-cells:
--
--   * restrict-pseudo : for any locally posetal, antisymmetric Y, a lax
--     transformation between two functors J → Y restricts, along the
--     generating arrow u of J, to a *pseudo* square of [D¹, Y] (its
--     filler is invertible, here an equality).  This is the general
--     fact: lax naturality at an invertible arrow is invertible.
--
--   * full-has-lax : in the walking 2-cell Y = (f ⇒ g : 0 → 1) there
--     is a lax square between the identity arrows 1₀ and 1₁ (which are
--     invertible) whose filler is not invertible.  It is a 1-cell of
--     the full sub-object of [D¹, Y] on invertible arrows, and by
--     restrict-pseudo it is not the restriction of any 1-cell of [J, Y].
--
-- So the marked cotensor gives the cocartesian maps with *pseudo*
-- cells only; the full sub-object (all lax cells, which is what
-- Gepner–Heine's Fun^{oplax,cocart} has) is not that limit.
--
-- Orientation.  One convention throughout: the naturality cell of a
-- lax transformation c : F ⇒ G at V : p → q is G V ∘ c_p ⇒ c_q ∘ F V,
-- and a 1-cell of [D¹, Y] = Fun_lax(D¹, Y) from ζ₁ : x₁ → y₁ to
-- ζ₂ : x₂ → y₂ is such a transformation read at the generating arrow:
-- (u, ū, Σ : ζ₂ ∘ u ⇒ ū ∘ ζ₁).  (The header of DJLaxCounterexamples
-- writes the square filler the other way round; the two readings are
-- mirror images and every statement here holds in both, since
-- restrict-pseudo proves an equality.)  No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.FullSubInvArrows where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)

------------------------------------------------------------------------
-- Part 1: restriction of a transformation between functors out of J.

module Restrict (Y : PosCat) where
  open PosCat Y

  ≡→le : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
  ≡→le refl = le-refl

  -- A functor J → Y: two objects and mutually inverse arrows.
  record JFun : Set where
    field
      a b  : Ob
      u    : Hom a b
      v    : Hom b a
      vu   : v ∘ u ≡ id
      uv   : u ∘ v ≡ id
  open JFun

  -- A lax transformation F ⇒ G between functors J → Y: components at
  -- the two objects and lax naturality cells at u and at v.
  record JTr (F G : JFun) : Set where
    field
      ca  : Hom (a F) (a G)
      cb  : Hom (b F) (b G)
      nu  : le (u G ∘ ca) (cb ∘ u F)
      nv  : le (v G ∘ cb) (ca ∘ v F)
  open JTr

  -- Its restriction along u is the square (ca, cb, nu) of [D¹, Y] from
  -- u F to u G (filler nu : u G ∘ ca ⇒ cb ∘ u F).  The filler is
  -- invertible: cb ∘ u F ≤ u G ∘ ca as well, from the cell at v.
  restrict-pseudo : ∀ {F G} (c : JTr F G) → u G ∘ ca c ≡ cb c ∘ u F
  restrict-pseudo {F} {G} c = le-anti (nu c) back
    where
      -- whisker nv by u G on the left and u F on the right
      step : le (u G ∘ ((v G ∘ cb c) ∘ u F)) (u G ∘ ((ca c ∘ v F) ∘ u F))
      step = whiskˡ (u G) (whiskʳ (u F) (nv c))
      lhs : u G ∘ ((v G ∘ cb c) ∘ u F) ≡ cb c ∘ u F
      lhs = trans (cong (u G ∘_) (assoc (v G) (cb c) (u F)))
            (trans (sym (assoc (u G) (v G) (cb c ∘ u F)))
            (trans (cong (_∘ (cb c ∘ u F)) (uv G)) (idl (cb c ∘ u F))))
      rhs : u G ∘ ((ca c ∘ v F) ∘ u F) ≡ u G ∘ ca c
      rhs = cong (u G ∘_) (trans (assoc (ca c) (v F) (u F))
            (trans (cong (ca c ∘_) (vu F)) (idr (ca c))))
      back : le (cb c ∘ u F) (u G ∘ ca c)
      back = le-tr (≡→le (sym lhs)) (le-tr step (≡→le rhs))

------------------------------------------------------------------------
-- Part 2: the walking 2-cell has a non-pseudo square between
-- invertible arrows.

data O : Set where
  o0 o1 : O

data H : O → O → Set where
  i0 : H o0 o0
  i1 : H o1 o1
  f g : H o0 o1

idH : ∀ {x} → H x x
idH {o0} = i0
idH {o1} = i1

_∙_ : ∀ {x y z} → H y z → H x y → H x z
i0 ∙ k = k
i1 ∙ k = k
f ∙ i0 = f
g ∙ i0 = g

data Le : ∀ {x y} → H x y → H x y → Set where
  rfl : ∀ {x y} {h : H x y} → Le h h
  fg  : Le f g

Le-irr : ∀ {x y} {h k : H x y} (p q : Le h k) → p ≡ q
Le-irr rfl rfl = refl
Le-irr fg  fg  = refl

Le-tr : ∀ {x y} {h k l : H x y} → Le h k → Le k l → Le h l
Le-tr rfl q = q
Le-tr fg rfl = fg

Le-anti : ∀ {x y} {h k : H x y} → Le h k → Le k h → h ≡ k
Le-anti rfl _ = refl
Le-anti fg ()

Wk : PosCat
Wk = record
  { Ob = O ; Hom = H ; id = idH ; _∘_ = _∙_
  ; idl = idl′ ; idr = idr′ ; assoc = assoc′
  ; le = Le ; le-irr = Le-irr ; le-refl = rfl ; le-tr = Le-tr
  ; le-anti = Le-anti ; whiskˡ = wl ; whiskʳ = wr }
  where
    idl′ : ∀ {x y} (h : H x y) → idH ∙ h ≡ h
    idl′ i0 = refl
    idl′ i1 = refl
    idl′ f = refl
    idl′ g = refl
    idr′ : ∀ {x y} (h : H x y) → h ∙ idH ≡ h
    idr′ i0 = refl
    idr′ i1 = refl
    idr′ f = refl
    idr′ g = refl
    assoc′ : ∀ {w x y z} (h : H y z) (k : H x y) (l : H w x)
           → (h ∙ k) ∙ l ≡ h ∙ (k ∙ l)
    assoc′ i0 i0 i0 = refl
    assoc′ i1 i1 i1 = refl
    assoc′ i1 i1 f = refl
    assoc′ i1 i1 g = refl
    assoc′ i1 f i0 = refl
    assoc′ i1 g i0 = refl
    assoc′ f i0 i0 = refl
    assoc′ g i0 i0 = refl
    wl : ∀ {x y z} (h : H y z) {k l : H x y} → Le k l → Le (h ∙ k) (h ∙ l)
    wl h rfl = rfl
    wl i1 fg = fg
    wr : ∀ {x y z} {k l : H y z} (h : H x y) → Le k l → Le (k ∙ h) (l ∙ h)
    wr h rfl = rfl
    wr i0 fg = fg

-- A 1-cell of [D¹, Wk] from 1₀ to 1₁: (u, ū, Σ : 1₁ ∘ u ⇒ ū ∘ 1₀),
-- the same orientation as JTr.nu.
record Sq : Set where
  field
    u ū : H o0 o1
    Σc  : Le (i1 ∙ u) (ū ∙ i0)
open Sq

-- Both endpoints are invertible arrows (identities), so this square is
-- a 1-cell of the full sub-object on invertible arrows.  Its filler
-- f ⇒ g is not invertible.
lax-sq : Sq
lax-sq = record { u = f ; ū = g ; Σc = fg }

full-has-lax : ¬ (i1 ∙ u lax-sq ≡ ū lax-sq ∙ i0)
full-has-lax ()

-- Hence it is not the restriction of a 1-cell of [J, Wk] between the
-- functors constant at the identity arrows: every such restriction is
-- pseudo.
module RW = Restrict Wk

const0 const1 : RW.JFun
const0 = record { a = o0 ; b = o0 ; u = i0 ; v = i0 ; vu = refl ; uv = refl }
const1 = record { a = o1 ; b = o1 ; u = i1 ; v = i1 ; vu = refl ; uv = refl }

not-from-J : (c : RW.JTr const0 const1)
           → RW.JTr.ca c ≡ u lax-sq → RW.JTr.cb c ≡ ū lax-sq → ⊥
not-from-J c pa pb =
  full-has-lax (trans (cong (i1 ∙_) (sym pa))
               (trans (RW.restrict-pseudo c) (cong (_∙ i0) pb)))

-- The lax naturality at u alone does not exclude it: (f, g) satisfies
-- the type of JTr.nu.  It is the cell at the inverse v that does.
nu-ok : Le (i1 ∙ u lax-sq) (ū lax-sq ∙ i0)
nu-ok = Σc lax-sq
