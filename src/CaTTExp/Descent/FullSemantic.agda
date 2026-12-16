------------------------------------------------------------------------
-- Ledger S64(c″) (spec §6.8, notes/full-subobjects.md §2): semantics of
-- the former FULL-inv in locally posetal 2-categories (the 2-truncated
-- shape of the kernel's ambient, as in FullSubInvArrows).
--
--   * `Full L P`: for a locally posetal 2-category L and a property P
--     of its objects, the full sub-2-category on the objects with P.
--     FULL-uni holds at every level that exists here:
--       - level 0: a 2-functor h : W → L whose objects all satisfy P
--         factors as ι ∘ ⟨h⟩ = h (`eps₀`, `eps₁`, strict); for P
--         proposition-valued every factorisation agrees with ⟨h⟩ on
--         objects (`uniq₀`), and on 1-cells ι is the identity (`uniq₁`),
--         so ⟨h⟩ is determined. The level-1 and level-2 statements below
--         hold by construction (ι is the identity on homs).;
--       - level 1 (ι fully faithful on 1-cells of Fun_lax(W, –)): lax
--         transformations F ⇒ G : W → Full L P are exactly lax
--         transformations ι F ⇒ ι G (`lowerTr`, `liftTr`, inverse to
--         each other on components);
--       - level 2: modifications are componentwise 2-cells of L, so they
--         agree as well (`lowerMod`, `liftMod`).
--   * Instance Inv(Y): `Arrow Y` is the lax arrow object [D¹, Y] (objects
--     the 1-cells of Y, 1-cells the lax squares, 2-cells pairs of
--     2-cells), and `InvY Y := Full (Arrow Y) (λ ζ → ζ invertible)`.
--     Its objects and 1-cells are InvNotMarkedCotensor's InvOb and ISq
--     (`toInvOb`, `fromInvOb`, `toISq`, `fromISq`). In the walking
--     2-cell it contains FullSubInvArrows' lax square (`lax-in-InvY`),
--     whose filler is not invertible: the 1-cell the marked limit lacks.
--   * Schematic instance Map^cc (M and κ abstract): for any locally posetal 2-category M of maps over
--     a base and a comparison 2-cell κ_F : s F ⇒ t F for each object F
--     (the mate of `universe-classifiers.md` §3.1), `MapCC M κ :=
--     Full M (κ_F invertible)`. Its 1-cells are all 1-cells of M
--     (`mapcc-cells-all`): Gepner–Heine's Fun^{oplax,cocart}, not the
--     pseudo object. That κ_F is invertible iff F preserves cocartesian
--     1-cells is `dj-over-l.md` §9.3, on paper, not checked here.
--
-- What this does not check: the ω-dimensional statement (cells of
-- every dimension), which is §2.2's paper argument (objects of Dⁿ ⊗ W
-- are pairs of objects), and anything about the syntax (that is
-- CaTTExp.Binder.Full and FullExamples). No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.FullSemantic where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)
import CaTTExp.Descent.FullSubInvArrows as FSI
import CaTTExp.Descent.InvNotMarkedCotensor as INM

------------------------------------------------------------------------
-- 2-functors and lax transformations between locally posetal
-- 2-categories.

record PFun (W L : PosCat) : Set where
  private
    module W = PosCat W
    module L = PosCat L
  field
    F₀   : W.Ob → L.Ob
    F₁   : ∀ {x y} → W.Hom x y → L.Hom (F₀ x) (F₀ y)
    F-id : ∀ {x} → F₁ (W.id {x}) ≡ L.id
    F-∘  : ∀ {x y z} (g : W.Hom y z) (f : W.Hom x y) → F₁ (g W.∘ f) ≡ F₁ g L.∘ F₁ f
    F-le : ∀ {x y} {f g : W.Hom x y} → W.le f g → L.le (F₁ f) (F₁ g)
open PFun

_∘F_ : ∀ {V W L} → PFun W L → PFun V W → PFun V L
_∘F_ {V} {W} {L} G F = record
  { F₀ = λ x → F₀ G (F₀ F x)
  ; F₁ = λ f → F₁ G (F₁ F f)
  ; F-id = trans (cong (F₁ G) (F-id F)) (F-id G)
  ; F-∘ = λ g f → trans (cong (F₁ G) (F-∘ F g f)) (F-∘ G (F₁ F g) (F₁ F f))
  ; F-le = λ p → F-le G (F-le F p) }

record LaxTr {W L : PosCat} (F G : PFun W L) : Set where
  private
    module W = PosCat W
    module L = PosCat L
  field
    c   : ∀ w → L.Hom (F₀ F w) (F₀ G w)
    nat : ∀ {w w′} (f : W.Hom w w′) → L.le (F₁ G f L.∘ c w) (c w′ L.∘ F₁ F f)
open LaxTr

-- A modification between two lax transformations: componentwise 2-cells.
Mod : ∀ {W L : PosCat} {F G : PFun W L} → LaxTr F G → LaxTr F G → Set
Mod {W} {L} α β = ∀ w → PosCat.le L (c α w) (c β w)

------------------------------------------------------------------------
-- FULL.

module Full (L : PosCat) (P : PosCat.Ob L → Set) where
  private module L = PosCat L

  record FOb : Set where
    constructor _,ₚ_
    field
      ob : L.Ob
      pr : P ob
  open FOb public

  FullC : PosCat
  FullC = record
    { Ob = FOb ; Hom = λ a b → L.Hom (ob a) (ob b) ; id = L.id ; _∘_ = L._∘_
    ; idl = L.idl ; idr = L.idr ; assoc = L.assoc
    ; le = L.le ; le-irr = L.le-irr ; le-refl = L.le-refl ; le-tr = L.le-tr
    ; le-anti = L.le-anti ; whiskˡ = L.whiskˡ ; whiskʳ = L.whiskʳ }

  ι : PFun FullC L
  ι = record { F₀ = ob ; F₁ = λ f → f ; F-id = refl ; F-∘ = λ _ _ → refl ; F-le = λ p → p }

  fob-≡ : (∀ x (p q : P x) → p ≡ q) → ∀ {a b : FOb} → ob a ≡ ob b → a ≡ b
  fob-≡ Pprop {x ,ₚ p} {.x ,ₚ q} refl = cong (x ,ₚ_) (Pprop x p q)

  -- (FULL-mark) every object of FullC satisfies P after ι.
  mark : ∀ (a : FOb) → P (F₀ ι a)
  mark a = pr a

  -- (FULL-uni), level 0.
  module _ {W : PosCat} (h : PFun W L) (prem : ∀ w → P (F₀ h w)) where
    intro : PFun W FullC
    intro = record
      { F₀ = λ w → F₀ h w ,ₚ prem w ; F₁ = F₁ h ; F-id = F-id h
      ; F-∘ = F-∘ h ; F-le = F-le h }

    eps₀ : ∀ w → F₀ (ι ∘F intro) w ≡ F₀ h w
    eps₀ w = refl

    eps₁ : ∀ {x y} (f : PosCat.Hom W x y) → F₁ (ι ∘F intro) f ≡ F₁ h f
    eps₁ f = refl

    -- uniqueness: any factorisation agrees with intro on objects (up to
    -- the proof of P, which is the only datum ι forgets) and on
    -- 1-cells; 2-cells are a property.
    -- when P is proposition-valued, a factorisation agrees with intro
    -- on objects
    uniq₀ : (∀ x (p q : P x) → p ≡ q)
          → ∀ (f : PFun W FullC) → (∀ w → F₀ (ι ∘F f) w ≡ F₀ h w)
          → ∀ w → F₀ f w ≡ F₀ intro w
    uniq₀ Pprop f p w = fob-≡ Pprop (p w)

  -- On 1-cells ι is the identity (F₁ (ι ∘F f) k is F₁ f k by
  -- definition), so a factorisation is determined on 1-cells by ι ∘ f.
  uniq₁ : ∀ {W : PosCat} (f : PFun W FullC) {x y} (k : PosCat.Hom W x y)
        → F₁ (ι ∘F f) k ≡ F₁ f k
  uniq₁ f k = refl

  -- Level 1: ι is fully faithful on lax transformations.
  module _ {W : PosCat} {F G : PFun W FullC} where
    lowerTr : LaxTr F G → LaxTr (ι ∘F F) (ι ∘F G)
    lowerTr α = record { c = c α ; nat = nat α }

    liftTr : LaxTr (ι ∘F F) (ι ∘F G) → LaxTr F G
    liftTr α = record { c = c α ; nat = nat α }

    lift-lower : ∀ (α : LaxTr F G) w → c (liftTr (lowerTr α)) w ≡ c α w
    lift-lower α w = refl

    lower-lift : ∀ (α : LaxTr (ι ∘F F) (ι ∘F G)) w → c (lowerTr (liftTr α)) w ≡ c α w
    lower-lift α w = refl

    -- Level 2: modifications.
    lowerMod : ∀ {α β : LaxTr F G} → Mod α β → Mod (lowerTr α) (lowerTr β)
    lowerMod m = m

    liftMod : ∀ {α β : LaxTr (ι ∘F F) (ι ∘F G)} → Mod α β → Mod (liftTr α) (liftTr β)
    liftMod m = m

------------------------------------------------------------------------
-- The lax arrow object [D¹, Y].

module Arrow (Y : PosCat) where
  open PosCat Y

  ≡→le : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
  ≡→le refl = le-refl

  record AOb : Set where
    constructor arw
    field
      s t : Ob
      ζ   : Hom s t
  open AOb public

  -- a lax square (u, ū, Σ : ζ₂ ∘ u ⇒ ū ∘ ζ₁), the orientation of
  -- FullSubInvArrows and InvNotMarkedCotensor
  record ASq (a b : AOb) : Set where
    constructor sq
    field
      u  : Hom (s a) (s b)
      ū  : Hom (t a) (t b)
      Σc : le (ζ b ∘ u) (ū ∘ ζ a)
  open ASq public

  sq-≡ : ∀ {a b} {p q : ASq a b} → u p ≡ u q → ū p ≡ ū q → p ≡ q
  sq-≡ {p = sq u₁ ū₁ Σ₁} {q = sq .u₁ .ū₁ Σ₂} refl refl = cong (sq u₁ ū₁) (le-irr Σ₁ Σ₂)

  sid : ∀ {a} → ASq a a
  sid {a} = sq id id (≡→le (trans (idr (ζ a)) (sym (idl (ζ a)))))

  _∘q_ : ∀ {a b c} → ASq b c → ASq a b → ASq a c
  _∘q_ {a} {b} {c} (sq u₂ ū₂ Σ₂) (sq u₁ ū₁ Σ₁) =
    sq (u₂ ∘ u₁) (ū₂ ∘ ū₁)
      (le-tr (≡→le (sym (assoc (ζ c) u₂ u₁)))
      (le-tr (whiskʳ u₁ Σ₂)
      (le-tr (≡→le (assoc ū₂ (ζ b) u₁))
      (le-tr (whiskˡ ū₂ Σ₁)
             (≡→le (sym (assoc ū₂ ū₁ (ζ a))))))))

  Le2 : ∀ {a b} → ASq a b → ASq a b → Set
  Le2 p q = le (u p) (u q) × le (ū p) (ū q)

  ArrowC : PosCat
  ArrowC = record
    { Ob = AOb ; Hom = ASq ; id = sid ; _∘_ = _∘q_
    ; idl = λ p → sq-≡ (idl (u p)) (idl (ū p))
    ; idr = λ p → sq-≡ (idr (u p)) (idr (ū p))
    ; assoc = λ h g f → sq-≡ (assoc (u h) (u g) (u f)) (assoc (ū h) (ū g) (ū f))
    ; le = Le2
    ; le-irr = λ { (a , b) (c , d) → cong₂ _,_ (le-irr a c) (le-irr b d) }
    ; le-refl = le-refl , le-refl
    ; le-tr = λ { (a , b) (c , d) → le-tr a c , le-tr b d }
    ; le-anti = λ { (a , b) (c , d) → sq-≡ (le-anti a c) (le-anti b d) }
    ; whiskˡ = λ h (a , b) → whiskˡ (u h) a , whiskˡ (ū h) b
    ; whiskʳ = λ h (a , b) → whiskʳ (u h) a , whiskʳ (ū h) b }

------------------------------------------------------------------------
-- Instance: Inv(Y) := Full([D¹, Y]; ζ ↦ ζ invertible).

module InvInstance (Y : PosCat) where
  open PosCat Y
  open Arrow Y
  open INM.Iso Y using (IsIso)
  module IO = INM.InvOf Y

  InvY : PosCat
  InvY = Full.FullC ArrowC (λ a → IsIso (ζ a))

  open Full ArrowC (λ a → IsIso (ζ a)) using (FOb; _,ₚ_; ob; pr)

  -- Its objects are InvNotMarkedCotensor's InvOb …
  toInvOb : FOb → IO.InvOb
  toInvOb (arw x y h ,ₚ i) = record { x = x ; y = y ; h = h ; inv = i }

  fromInvOb : IO.InvOb → FOb
  fromInvOb P = arw (IO.x P) (IO.y P) (IO.h P) ,ₚ IO.inv P

  to-from : ∀ P → toInvOb (fromInvOb P) ≡ P
  to-from P = refl

  from-to : ∀ a → fromInvOb (toInvOb a) ≡ a
  from-to (arw x y h ,ₚ i) = refl

  -- … and its 1-cells are all the lax squares ISq, with no condition.
  toISq : ∀ {a b} → PosCat.Hom InvY a b → IO.ISq (toInvOb a) (toInvOb b)
  toISq {arw _ _ _ ,ₚ _} {arw _ _ _ ,ₚ _} (sq u ū Σ) = record { u = u ; ū = ū ; Σc = Σ }

  fromISq : ∀ {a b} → IO.ISq (toInvOb a) (toInvOb b) → PosCat.Hom InvY a b
  fromISq {arw _ _ _ ,ₚ _} {arw _ _ _ ,ₚ _} q = sq (IO.u q) (IO.ū q) (IO.Σc q)

  from-toSq : ∀ {a b} (p : PosCat.Hom InvY a b) → fromISq {a} {b} (toISq p) ≡ p
  from-toSq {arw _ _ _ ,ₚ _} {arw _ _ _ ,ₚ _} (sq u ū Σ) = refl

-- In the walking 2-cell, Inv contains the lax square with
-- non-invertible filler f ⇒ g between the identities 1₀ and 1₁.
module WkInstance where
  open InvInstance FSI.Wk
  open Arrow FSI.Wk
  open Full ArrowC (λ a → INM.Iso.IsIso FSI.Wk (ζ a)) using (_,ₚ_)

  one₀ one₁ : PosCat.Ob InvY
  one₀ = arw FSI.o0 FSI.o0 FSI.i0 ,ₚ (FSI.i0 , refl , refl)
  one₁ = arw FSI.o1 FSI.o1 FSI.i1 ,ₚ (FSI.i1 , refl , refl)

  lax-in-InvY : PosCat.Hom InvY one₀ one₁
  lax-in-InvY = sq FSI.f FSI.g FSI.fg

  -- its filler is not invertible (in this antisymmetric Y, not an
  -- equality); that it is therefore no 1-cell of the marked cotensor
  -- [J, Y] is FullSubInvArrows' `not-from-J`, cited, not re-proved
  lax-not-pseudo : ¬ (FSI.i1 FSI.∙ u lax-in-InvY ≡ ū lax-in-InvY FSI.∙ FSI.i0)
  lax-not-pseudo ()

------------------------------------------------------------------------
-- Instance: Map^cc := Full(Map_C(E, E′); F ↦ κ_F invertible).

module MapCCInstance (M K : PosCat) (a₀ b₀ : PosCat.Ob K)
  (s t : PosCat.Ob M → PosCat.Hom K a₀ b₀)
  (κ : ∀ F → PosCat.le K (s F) (t F)) where
  -- κ_F is invertible iff the reverse 2-cell exists (K locally posetal)
  KInv : PosCat.Ob M → Set
  KInv F = PosCat.le K (t F) (s F)

  MapCC : PosCat
  MapCC = Full.FullC M KInv

  -- every 1-cell of M between cocartesian maps is a 1-cell of Map^cc:
  -- the lax morphisms are all there, not only the pseudo ones
  mapcc-cells-all : ∀ (F G : Full.FOb M KInv)
                  → PosCat.Hom MapCC F G ≡ PosCat.Hom M (Full.FOb.ob F) (Full.FOb.ob G)
  mapcc-cells-all F G = refl
