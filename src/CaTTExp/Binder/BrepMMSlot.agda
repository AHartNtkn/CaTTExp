------------------------------------------------------------------------
-- The slot-action coherence of the list-extended kernel (ledger S40(e1);
-- spec §8.0, §9.3 (E1); notes/chapter8-brep-agda.md §6).
--
-- CaTTExp.Binder.BrepMM reads a multimap (S₁, …, S_k ▸ T) as a map
-- ⟪S₁ … S_k⟫ → T and one-slot planar substitution as the former
-- ⟪L, f, R⟫, with no laws. In chapter 8 planar substitution is
-- substitution in a judgment, so its laws hold on the nose. The kernel
-- has no definitional equalities (standard 5), so here each law is a
-- pair of cells, one in each direction, as BREP's β and η are. This
-- module adds them beside BrepMM's formers (kept as `mm`):
--
--   former              arguments                          type
--   ⟪L, α, R⟫  (sc a n b k)  L, Φ, S, R; a k-cell α between   the image cell, between
--                       maps ⟪Φ⟫ → S, with its boundary    the images of the
--                       tower (k ≥ 1)                       boundary, at every level
--   nest (sn …)         L₁, L₂, Φ, S, R₂, S′, R₁;          ⟪L₁, ⟪L₂, f, R₂⟫ ; g, R₁⟫  ⇒
--                       f : ⟪Φ⟫ → S, g : ⟪L₂, S, R₂⟫ → S′   ⟪L₁L₂, f, R₂R₁⟫ ; ⟪L₁, g, R₁⟫  (and back)
--   unit (su …)         L, S, R                            ⟪L, 1_S, R⟫ ⇒ 1_⟪L,S,R⟫  (and back)
--   swap (si …)         L, Φ, S, M, Ψ, S′, R;              ⟪L, f, MΨR⟫ ; ⟪LSM, g, R⟫  ⇒
--                       f : ⟪Φ⟫ → S, g : ⟪Ψ⟫ → S′           ⟪LΦM, g, R⟫ ; ⟪L, f, MS′R⟫  (and back)
--
-- `nest` is associativity of planar substitution. Its case L₂ = R₂ = []
-- is functoriality of the slot action in f, and with L₁ = R₁ = [] it is
-- an identity, so it requires |L₁| + |R₁| ≥ 1. `swap` is the
-- interchange of two disjoint slots. `unit` is the action on an
-- identity. Together with ⟪L, α, R⟫ these are the laws of a planar
-- multicategory, read as cells, up to cells and without their
-- coherences.
--
-- Intended model and the side condition on ⟪L, α, R⟫. Read ⟪L⟫ as the
-- Gray tensor of the list in Cat_ω. A kernel k-cell between maps X → Z
-- is lax, a map X ⊗ Dᵏ → Z (the time slot last, chapter 8 §8.1). For
-- R = [] the image L ⊗ α : L ⊗ Φ ⊗ Dᵏ → L ⊗ S is again such a cell
-- (A ⊗ – is 2-functorial on lax cells, spec §8.4). For R nonempty,
-- α ⊗ R would need Φ ⊗ R ⊗ Dᵏ → S ⊗ R from Φ ⊗ Dᵏ → S, which does not
-- exist for a lax α (– ⊗ B is 2-functorial on oplax cells only). So
-- with R nonempty every tower cell of level ≥ 1 must be marked inv in
-- the arity: an invertible lax cell inverts all its atoms, so it is
-- also an oplax cell (by the invertibility criterion of
-- notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md,
-- Q1), and – ⊗ R applies [argued, not checked independently]. `nest`,
-- `unit` and `swap` are laws on 1-cells and hold on the nose in this
-- model, since ⊗ is a functor; their cells are identities there.
--
-- Scope and honesty notes.
--   * Each law is a former with a type, given in both directions, like
--     β and β⁻. The laws making each pair inverse are not encoded. Nor
--     are the higher coherences between the laws (pentagon-like ones
--     for `nest`, `nest` against `swap`, and the action of the laws on
--     cells). They are what a full encoding of planar substitution up
--     to invertible cells needs at higher levels. Open (ledger S40(e1)).
--   * The cells carry no inv mark. That each is invertible is witnessed
--     by its reverse former, whose inverse laws are not encoded. A mark
--     clause marking them inv (like CaTTExp.Binder.LamInvMark for β/η)
--     is not added here.
--   * ⟪L, α, R⟫ is functorial only through these formers: its
--     compatibility with composition of cells and with the cell
--     formers of CaTT (interchange with whiskering) is not encoded.
--   * These formers are not part of CaTTExp.Kernel's combined
--     signature (neither are BrepMM's): the examples use this module's
--     own signature.
--   * That the result types are well formed is not proved; it is
--     checked on examples (CaTTExp.Binder.BrepMMSlotExamples).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepMM
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepMMSlot where

------------------------------------------------------------------------
-- Formers.

data SF : Set where
  mm : MF → SF
  sc : Nat → Nat → Nat → Nat → SF                 -- ⟪L, α, R⟫: |L|, |Φ|, |R|, k
  sn : Nat → Nat → Nat → Nat → Nat → Bool → SF    -- nest: |L₁| |L₂| |Φ| |R₂| |R₁|, direction
  su : Nat → Nat → Bool → SF                      -- unit: |L| |R|, direction
  si : Nat → Nat → Nat → Nat → Nat → Bool → SF    -- swap: |L| |Φ| |M| |Ψ| |R|, direction

private
  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

  _==b_ : Bool → Bool → Bool
  true  ==b true  = true
  false ==b false = true
  _     ==b _     = false

  ==b-sound : ∀ x y → T (x ==b y) → x ≡ y
  ==b-sound true  true  _ = refl
  ==b-sound false false _ = refl

  -- Equality of lists of numbers.
  _==ns_ : List Nat → List Nat → Bool
  []       ==ns []       = true
  (x ∷ xs) ==ns (y ∷ ys) = (x ==ℕ y) ∧ (xs ==ns ys)
  _        ==ns _        = false

  ==ns-sound : ∀ xs ys → T (xs ==ns ys) → xs ≡ ys
  ==ns-sound []       []       _ = refl
  ==ns-sound (x ∷ xs) (y ∷ ys) h =
    let (h₁ , h₂) = T∧ {x ==ℕ y} h in cong₂ _∷_ (==ℕ-sound x y h₁) (==ns-sound xs ys h₂)

-- A former's numeric data, for its decidable equality.
code : SF → Nat × List Nat
code (mm _)              = 0 , []
code (sc a n b k)        = 1 , (a ∷ n ∷ b ∷ k ∷ [])
code (sn a c n d b x)    = 2 , (a ∷ c ∷ n ∷ d ∷ b ∷ (if x then 1 else 0) ∷ [])
code (su a b x)          = 3 , (a ∷ b ∷ (if x then 1 else 0) ∷ [])
code (si a n m p b x)    = 4 , (a ∷ n ∷ m ∷ p ∷ b ∷ (if x then 1 else 0) ∷ [])

_==SF_ : SF → SF → Bool
mm x             ==SF mm y             = x ==MF y
sc a n b k       ==SF sc a′ n′ b′ k′   = (a ∷ n ∷ b ∷ k ∷ []) ==ns (a′ ∷ n′ ∷ b′ ∷ k′ ∷ [])
sn a c n d b x   ==SF sn a′ c′ n′ d′ b′ x′ =
  ((a ∷ c ∷ n ∷ d ∷ b ∷ []) ==ns (a′ ∷ c′ ∷ n′ ∷ d′ ∷ b′ ∷ [])) ∧ (x ==b x′)
su a b x         ==SF su a′ b′ x′      = ((a ∷ b ∷ []) ==ns (a′ ∷ b′ ∷ [])) ∧ (x ==b x′)
si a n m p b x   ==SF si a′ n′ m′ p′ b′ x′ =
  ((a ∷ n ∷ m ∷ p ∷ b ∷ []) ==ns (a′ ∷ n′ ∷ m′ ∷ p′ ∷ b′ ∷ [])) ∧ (x ==b x′)
_                ==SF _                = false

==SF-sound : ∀ x y → T (x ==SF y) → x ≡ y
==SF-sound (mm x) (mm y) h = cong mm (==MF-sound x y h)
==SF-sound (sc a n b k) (sc a′ n′ b′ k′) h with ==ns-sound (a ∷ n ∷ b ∷ k ∷ []) (a′ ∷ n′ ∷ b′ ∷ k′ ∷ []) h
... | refl = refl
==SF-sound (sn a c n d b x) (sn a′ c′ n′ d′ b′ x′) h
  with T∧ {(a ∷ c ∷ n ∷ d ∷ b ∷ []) ==ns (a′ ∷ c′ ∷ n′ ∷ d′ ∷ b′ ∷ [])} h
... | h₁ , h₂ with ==ns-sound (a ∷ c ∷ n ∷ d ∷ b ∷ []) (a′ ∷ c′ ∷ n′ ∷ d′ ∷ b′ ∷ []) h₁ | ==b-sound x x′ h₂
... | refl | refl = refl
==SF-sound (su a b x) (su a′ b′ x′) h with T∧ {(a ∷ b ∷ []) ==ns (a′ ∷ b′ ∷ [])} h
... | h₁ , h₂ with ==ns-sound (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) h₁ | ==b-sound x x′ h₂
... | refl | refl = refl
==SF-sound (si a n m p b x) (si a′ n′ m′ p′ b′ x′) h
  with T∧ {(a ∷ n ∷ m ∷ p ∷ b ∷ []) ==ns (a′ ∷ n′ ∷ m′ ∷ p′ ∷ b′ ∷ [])} h
... | h₁ , h₂ with ==ns-sound (a ∷ n ∷ m ∷ p ∷ b ∷ []) (a′ ∷ n′ ∷ m′ ∷ p′ ∷ b′ ∷ []) h₁ | ==b-sound x x′ h₂
... | refl | refl = refl

limSF : SF → Maybe P.Ctx
limSF (mm x) = limMF x
limSF _      = nothing

lstSF : SF → Maybe Nat
lstSF (mm x) = lstMF x
lstSF _      = nothing

resSF : SF → Maybe Bool
resSF (mm x) = resMF x
resSF _      = nothing

------------------------------------------------------------------------
-- The construction.

module SlotConstruction (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K SF
  open MMConstructionG K SF _==K_ ==K-sound _==SF_ ==SF-sound
         (λ b → mm (old b)) (λ k → mm (lst k)) (λ a n b → mm (act a n b))
         (λ k s n → mm (rsd k s n)) top? shape limSF lstSF resSF public
  module D = Des.DesConstruction K SF (λ d → mm (dz d))

  ----------------------------------------------------------------------
  -- The identity on an object and the composite of two maps.

  subOf : List Tm → Sub
  subOf []       = ⟨⟩
  subOf (x ∷ xs) = go (⟨⟩ ,ₛ x) xs
    where
    go : Sub → List Tm → Sub
    go acc []       = acc
    go acc (y ∷ ys) = go (acc ,ₛ y) ys

  idT : Tm → Tm
  idT S = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ S)

  -- f then g, for f : A → B, g : B → C.
  cmp : Tm → Tm → Tm → Tm → Tm → Tm
  cmp A B C f g = comp f (arr ⋆ A B) C g

  ----------------------------------------------------------------------
  -- ⟪L, α, R⟫ on a k-cell (k ≥ 1). The arity: the objects of L, Φ, S, R
  -- (N of them), then the boundary tower s₀ t₀ … s_{k-1} t_{k-1} and
  -- the top cell α.

  module CellAct (a n b : Nat) where
    N : Nat
    N = a + n + suc b

    Ls Φs Rs : List Tm
    Ls = bvRange 0 a
    Φs = bvRange a n
    Rs = bvRange (a + n + 1) b

    S : Tm
    S = bvar 0 (a + n)

    sAt tAt : Nat → Tm
    sAt j = bvar 0 (N + (j + j))
    tAt j = bvar 0 (N + suc (j + j))

    topAt : Nat → Tm
    topAt k = bvar 0 (N + (k + k))

    -- The type of a level-j cell of the tower (level 0: maps ⟪Φ⟫ → S).
    lvTy : Nat → Ty
    lvTy zero    = arr ⋆ (lstT Φs) S
    lvTy (suc j) = arr (lvTy j) (sAt j) (tAt j)

    -- With R nonempty, every cell of level ≥ 1 in the tower must be inv
    -- (see the header: – ⊗ R acts on oplax cells, not on lax ones).
    ms : Nat → List Mark
    ms j = if (0 <ℕ b) ∧ (0 <ℕ j) then minv ∷ [] else []

    -- The arity at k.
    tower : Nat → Ctx
    tower zero    = objs N
    tower (suc j) = tower j ▸[ ms j ] lvTy j ▸[ ms j ] lvTy j

    arity : Nat → Ctx
    arity k = tower k ▸[ ms k ] lvTy k

    -- The arguments of the level-j image of v: the objects, the tower
    -- below j, and v.
    towerArgs : Nat → Sub
    towerArgs zero    = (subOf (bvRange 0 N))
    towerArgs (suc j) = towerArgs j ,ₛ sAt j ,ₛ tAt j

    -- The image of a level-j term v (whose tower is the arity's).
    img : Nat → Tm → Tm
    img zero    v = actT Ls Φs S Rs v
    img (suc j) v = bnd (sc a n b (suc j)) 0 ε (towerArgs (suc j) ,ₛ v)

    imgTy : Nat → Ty
    imgTy zero    = arr ⋆ (lstT (Ls ++ Φs ++ Rs)) (lstT (Ls ++ S ∷ Rs))
    imgTy (suc j) = arr (imgTy j) (img j (sAt j)) (img j (tAt j))

  ----------------------------------------------------------------------
  -- nest: L₁ L₂ Φ S R₂ S′ R₁, then f, g.

  module Nest (a₁ a₂ n b₂ b₁ : Nat) where
    iS iS′ N : Nat
    iS  = a₁ + a₂ + n
    iS′ = iS + suc b₂
    N   = iS′ + suc b₁

    L₁ L₂ Φs R₂ R₁ : List Tm
    L₁ = bvRange 0 a₁
    L₂ = bvRange a₁ a₂
    Φs = bvRange (a₁ + a₂) n
    R₂ = bvRange (suc iS) b₂
    R₁ = bvRange (suc iS′) b₁

    S S′ f g : Tm
    S  = bvar 0 iS
    S′ = bvar 0 iS′
    f  = bvar 0 N
    g  = bvar 0 (suc N)

    arity : Ctx
    arity = objs N ▸ arr ⋆ (lstT Φs) S ▸ arr ⋆ (lstT (L₂ ++ S ∷ R₂)) S′

    src tgt : Tm
    src = lstT (L₁ ++ L₂ ++ Φs ++ R₂ ++ R₁)
    tgt = lstT (L₁ ++ S′ ∷ R₁)

    lhs rhs : Tm
    lhs = actT L₁ (L₂ ++ Φs ++ R₂) S′ R₁
            (cmp (lstT (L₂ ++ Φs ++ R₂)) (lstT (L₂ ++ S ∷ R₂)) S′ (actT L₂ Φs S R₂ f) g)
    rhs = cmp src (lstT (L₁ ++ L₂ ++ S ∷ R₂ ++ R₁)) tgt
            (actT (L₁ ++ L₂) Φs S (R₂ ++ R₁) f) (actT L₁ (L₂ ++ S ∷ R₂) S′ R₁ g)

    resTy : Bool → Ty
    resTy true  = arr (arr ⋆ src tgt) lhs rhs
    resTy false = arr (arr ⋆ src tgt) rhs lhs

  ----------------------------------------------------------------------
  -- unit: L S R.

  module Unit (a b : Nat) where
    Ls Rs : List Tm
    Ls = bvRange 0 a
    Rs = bvRange (suc a) b

    S : Tm
    S = bvar 0 a

    arity : Ctx
    arity = objs (a + suc b)

    obj lhs rhs : Tm
    obj = lstT (Ls ++ S ∷ Rs)
    lhs = actT Ls (S ∷ []) S Rs (idT S)
    rhs = idT obj

    resTy : Bool → Ty
    resTy true  = arr (arr ⋆ obj obj) lhs rhs
    resTy false = arr (arr ⋆ obj obj) rhs lhs

  ----------------------------------------------------------------------
  -- swap: L Φ S M Ψ S′ R, then f, g.

  module Swap (a n m p b : Nat) where
    iS iS′ N : Nat
    iS  = a + n
    iS′ = suc iS + m + p
    N   = iS′ + suc b

    Ls Φs Ms Ψs Rs : List Tm
    Ls = bvRange 0 a
    Φs = bvRange a n
    Ms = bvRange (suc iS) m
    Ψs = bvRange (suc iS + m) p
    Rs = bvRange (suc iS′) b

    S S′ f g : Tm
    S  = bvar 0 iS
    S′ = bvar 0 iS′
    f  = bvar 0 N
    g  = bvar 0 (suc N)

    arity : Ctx
    arity = objs N ▸ arr ⋆ (lstT Φs) S ▸ arr ⋆ (lstT Ψs) S′

    src tgt : Tm
    src = lstT (Ls ++ Φs ++ Ms ++ Ψs ++ Rs)
    tgt = lstT (Ls ++ S ∷ Ms ++ S′ ∷ Rs)

    lhs rhs : Tm
    lhs = cmp src (lstT (Ls ++ S ∷ Ms ++ Ψs ++ Rs)) tgt
            (actT Ls Φs S (Ms ++ Ψs ++ Rs) f) (actT (Ls ++ S ∷ Ms) Ψs S′ Rs g)
    rhs = cmp src (lstT (Ls ++ Φs ++ Ms ++ S′ ∷ Rs)) tgt
            (actT (Ls ++ Φs ++ Ms) Ψs S′ Rs g) (actT Ls Φs S (Ms ++ S′ ∷ Rs) f)

    resTy : Bool → Ty
    resTy true  = arr (arr ⋆ src tgt) lhs rhs
    resTy false = arr (arr ⋆ src tgt) rhs lhs

  ----------------------------------------------------------------------
  -- The interface.

  slotSide : SF → Nat → Ctx → Bool
  slotSide (mm (old b))      y Tel = side b y Tel
  slotSide (mm (lst k))      y Tel = lstSide k y Tel
  slotSide (mm (act a n b))  y Tel = actSide a n b y Tel
  slotSide (mm (rsd k sh n)) y Tel = rside k sh n y Tel
  slotSide (mm (dz d))       y Tel = D.side d y Tel
  slotSide (sc a n b k)      y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (0 <ℕ a + b) ∧ (0 <ℕ k)
  slotSide (sn a₁ _ _ _ b₁ _) y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (0 <ℕ a₁ + b₁)
  slotSide (su a b _)        y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (0 <ℕ a + b)
  slotSide (si _ _ _ _ _ _)  y Tel = (y ==ℕ 0) ∧ isε Tel

  slotArgs : SF → Nat → Ctx → Ctx
  slotArgs (mm (old b))      y Tel = args b y Tel
  slotArgs (mm (lst k))      y Tel = objs k
  slotArgs (mm (act a n b))  y Tel = actArgs a n b
  slotArgs (mm (rsd k sh n)) y Tel = rargs k sh n y Tel
  slotArgs (mm (dz d))       y Tel = D.args d y Tel
  slotArgs (sc a n b k)      y Tel = CellAct.arity a n b k
  slotArgs (sn a₁ a₂ n b₂ b₁ _) y Tel = Nest.arity a₁ a₂ n b₂ b₁
  slotArgs (su a b _)        y Tel = Unit.arity a b
  slotArgs (si a n m p b _)  y Tel = Swap.arity a n m p b

  slotRes : SF → Nat → Ctx → Ty
  slotRes (mm (old b))      y Tel = res b y Tel
  slotRes (mm (lst k))      y Tel = ⋆
  slotRes (mm (act a n b))  y Tel = actRes a n b
  slotRes (mm (rsd k sh n)) y Tel = rres k sh n y Tel
  slotRes (mm (dz d))       y Tel = D.res d y Tel
  slotRes (sc a n b k)      y Tel = CellAct.imgTy a n b k
  slotRes (sn a₁ a₂ n b₂ b₁ d) y Tel = Nest.resTy a₁ a₂ n b₂ b₁ d
  slotRes (su a b d)        y Tel = Unit.resTy a b d
  slotRes (si a n m p b d)  y Tel = Swap.resTy a n m p b d

  ----------------------------------------------------------------------
  -- The laws as terms at given arguments.

  cellActT : List Tm → List Tm → Tm → List Tm → Nat → Sub → Tm
  cellActT L Φ S R k tw =
    bnd (sc (lengthL L) (lengthL Φ) (lengthL R) k) 0 ε ((subOf (L ++ Φ ++ S ∷ R)) ++ₛ tw)

  nestT : Bool → List Tm → List Tm → List Tm → Tm → List Tm → Tm → List Tm → Tm → Tm → Tm
  nestT d L₁ L₂ Φ S R₂ S′ R₁ f g =
    bnd (sn (lengthL L₁) (lengthL L₂) (lengthL Φ) (lengthL R₂) (lengthL R₁) d) 0 ε
        ((subOf (L₁ ++ L₂ ++ Φ ++ S ∷ R₂ ++ S′ ∷ R₁)) ,ₛ f ,ₛ g)

  unitLawT : Bool → List Tm → Tm → List Tm → Tm
  unitLawT d L S R = bnd (su (lengthL L) (lengthL R) d) 0 ε (subOf (L ++ S ∷ R))

  swapT : Bool → List Tm → List Tm → Tm → List Tm → List Tm → Tm → List Tm → Tm → Tm → Tm
  swapT d L Φ S M Ψ S′ R f g =
    bnd (si (lengthL L) (lengthL Φ) (lengthL M) (lengthL Ψ) (lengthL R) d) 0 ε
        ((subOf (L ++ Φ ++ S ∷ M ++ Ψ ++ S′ ∷ R)) ,ₛ f ,ₛ g)

------------------------------------------------------------------------
-- The signature.

record SBase : Set₁ where
  field
    K         : Set
    _==K_     : K → K → Bool
    ==K-sound : ∀ k l → T (k ==K l) → k ≡ l
    ty        : K → Syntax.Ty K SF
    Valid     : K → Set
    valid?    : (k : K) → Maybe (Valid k)
    top?      : K → Bool

slotSig : SBase → (P.Ctx → Maybe P.Ctx) → Signature
slotSig b shape = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; B         = SF
  ; _==B_     = _==SF_
  ; ==B-sound = ==SF-sound
  ; ty        = ty
  ; Valid     = Valid
  ; valid?    = valid?
  ; bside     = SlotConstruction.slotSide K _==K_ ==K-sound top? shape
  ; bargs     = SlotConstruction.slotArgs K _==K_ ==K-sound top? shape
  ; bres      = SlotConstruction.slotRes K _==K_ ==K-sound top? shape
  }
  where open SBase b
