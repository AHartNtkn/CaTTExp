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
--   Λ on cells (rl n)   residual BREP's Λ telescope for A\C   Λα : Λ∂⁻α → Λ∂⁺α, every level
--                       (apex of n objects) with a cell body
--                       α between maps ⟪A, Φ⟫ → C
--   β on cells (rb n d) the same, α : u ⇒ v a 2-cell          (⟪A, Λα⟫ ▹ e^ℓ) ∗₁ β_v ⇛ β_u ∗₁ α
--                                                          (and back)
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
-- Q1), and – ⊗ R applies; collapsing every level of the tower is needed and sufficient (independently checked: notes/reviews/multimap-interpretation-2026-12-22.md, A2). `nest`,
-- `unit` and `swap` are laws on 1-cells and hold on the nose in this
-- model, since ⊗ is a functor; their cells are identities there.
--
-- (SLOT-coh) (module SlotCoh, former `pc`; notes/slot-coherence.md):
-- `coh` for planar substitution on bare planar pasting contexts, its
-- side condition decided in the free strict monoidal category on the
-- context's nodes. `nest`, `unit` and `swap`, both directions, are its
-- instances with the same telescope and type
-- (CaTTExp.Binder.BrepMMSlotCohExamples), and so are their inverse
-- laws and higher coherences; `sn`, `su` and `si` are kept only for
-- that comparison. The first two scope notes below are about them.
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
--   * Λ and β on cells (rl, rb; ledger S40(e4)) are for the left
--     residual only, with Δ empty: for C/A a lax cell of maps
--     ⟪Φ⟫ → C/A is a multimap (Φ, D¹, A ▸ C), with the time slot before
--     A, so it is not a cell of ⟪Φ, A⟫ → C (see ResCell). β is given at
--     2-cell bodies only; η on cells, β at bodies of dimension ≥ 3, the
--     inverse laws, and the cone rule on cells are not encoded, and the
--     cells carry no inv mark.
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
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepMMSlot where

------------------------------------------------------------------------
-- Formers.

data SF : Set where
  mm : MF → SF
  sc : Nat → Nat → Nat → Nat → SF                 -- ⟪L, α, R⟫: |L|, |Φ|, |R|, k
  sn : Nat → Nat → Nat → Nat → Nat → Bool → SF    -- nest: |L₁| |L₂| |Φ| |R₂| |R₁|, direction
  su : Nat → Nat → Bool → SF                      -- unit: |L| |R|, direction
  si : Nat → Nat → Nat → Nat → Nat → Bool → SF    -- swap: |L| |Φ| |M| |Ψ| |R|, direction
  rl : Nat → SF                                   -- Λ on cell bodies for A\C: |Φ|
  rb : Nat → Bool → SF                            -- β on 2-cell bodies for A\C: |Φ|, direction
  pc : SF                                         -- (SLOT-coh): coherence of planar substitution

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
code (rl n)              = 5 , (n ∷ [])
code (rb n x)            = 6 , (n ∷ (if x then 1 else 0) ∷ [])
code pc                  = 7 , []

_==SF_ : SF → SF → Bool
mm x             ==SF mm y             = x ==MF y
sc a n b k       ==SF sc a′ n′ b′ k′   = (a ∷ n ∷ b ∷ k ∷ []) ==ns (a′ ∷ n′ ∷ b′ ∷ k′ ∷ [])
sn a c n d b x   ==SF sn a′ c′ n′ d′ b′ x′ =
  ((a ∷ c ∷ n ∷ d ∷ b ∷ []) ==ns (a′ ∷ c′ ∷ n′ ∷ d′ ∷ b′ ∷ [])) ∧ (x ==b x′)
su a b x         ==SF su a′ b′ x′      = ((a ∷ b ∷ []) ==ns (a′ ∷ b′ ∷ [])) ∧ (x ==b x′)
si a n m p b x   ==SF si a′ n′ m′ p′ b′ x′ =
  ((a ∷ n ∷ m ∷ p ∷ b ∷ []) ==ns (a′ ∷ n′ ∷ m′ ∷ p′ ∷ b′ ∷ [])) ∧ (x ==b x′)
rl n             ==SF rl n′            = n ==ℕ n′
rb n x           ==SF rb n′ x′         = (n ==ℕ n′) ∧ (x ==b x′)
pc               ==SF pc               = true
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
==SF-sound (rl n) (rl n′) h = cong rl (==ℕ-sound n n′ h)
==SF-sound (rb n x) (rb n′ x′) h with T∧ {n ==ℕ n′} h
... | h₁ , h₂ = cong₂ rb (==ℕ-sound n n′ h₁) (==b-sound x x′ h₂)
==SF-sound pc pc _ = refl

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
  open ConstructionT K SF (λ _ → mm (old (brep kAll badΘ))) top? (λ _ → false) using (𝕊c)
  import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
  open Syntax.Equality K SF _==K_ ==K-sound _==SF_ ==SF-sound using () renaming (_==Ty_ to _≈Ty_)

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
  -- Λ and β on cells for the left residual A\C (shape [(1,0)]), with an
  -- apex of n objects and Δ empty. The telescope is residual BREP's Λ
  -- telescope (A, C, the n apex objects, one body tag), with a body α
  -- that is a cell (dimension ≥ 1) between maps ⟪A, Φ⟫ → C:
  --
  --   rl n     Λα : Λ∂⁻α → Λ∂⁺α, at every level (Λ at a map is rsd's Λ);
  --   rb n d   for a 2-cell α : u ⇒ v,
  --              β_α : (⟪A, Λα⟫ ▹ e^ℓ) ∗₁ β_v  ⇛  β_u ∗₁ α   (d = true)
  --            and back, Brep's β on 2-cell bodies read through ⟪A, –⟫.
  --
  -- Only the left residual: a kernel (lax) cell of maps ⟪Φ⟫ → C/A is a
  -- multimap (Φ, D¹, A ▸ C), with the time slot before A (spec §8.3, "a
  -- time slot in Φ stays in its gap"), not a cell of ⟪Φ, A⟫ → C. So Λ on
  -- lax cells is sound for \ only.

  module ResCell (n : Nat) (Tel : Ctx) where
    shp : Shape
    shp = (1 , 0) ∷ []

    baseTy : Ty → Ty
    baseTy ⋆                     = ⋆
    baseTy (arr ⋆ s t)           = arr ⋆ s t
    baseTy (arr (arr B a b) s t) = baseTy (arr B a b)

    TelB : Ty → Tm → Ctx
    TelB B v = dropR 1 Tel ▸ tag B v

    lamAt : Ty → Tm → Tm
    lamAt ⋆         v = bnd (mm (rsd rLam shp n)) 0 (TelB ⋆ v) ⟨⟩
    lamAt (arr ⋆ s t) v = bnd (mm (rsd rLam shp n)) 0 (TelB (arr ⋆ s t) v) ⟨⟩
    lamAt (arr (arr B a b) s t) v = bnd (rl n) 0 (TelB (arr (arr B a b) s t) v) ⟨⟩

    module WithParts (p : RParts) where
      Φs : List Tm
      Φs = mapL snd (RParts.Φ p)
      all′ : Tm
      all′ = allR shp (RParts.Tθ p)

      lamTy : Ty → Ty
      lamTy ⋆                     = ⋆
      lamTy (arr ⋆ s t)           = arr ⋆ (lstT Φs) all′
      lamTy (arr (arr B a b) s t) = arr (lamTy (arr B a b)) (lamAt (arr B a b) s) (lamAt (arr B a b) t)

      sideAt : Entry → Ty → Bool
      sideAt e A = (RParts.m p ==ℕ 0) ∧ (lengthL (entL e) ==ℕ 1) ∧ isNil (entR e) ∧
                   allL objFree (RParts.Φ p) ∧ (1 <ℕ dim A) ∧
                   allL (λ { (B , t) → bbTy 0 0 B ∧ bbTm 0 0 t }) (RParts.tags p) ∧
                   (baseTy A ≈Ty arr ⋆ (srcAt e Φs) (entT e))

      -- β on a 2-cell body α : u ⇒ v between maps X → C, X = ⟪A, Φ⟫.
      betaCellTy : Bool → Entry → Ty → Tm → Ty
      betaCellTy d e (arr (arr ⋆ X c) u v) α =
        let a   = nthOr 0 (entL e)
            B   = arr ⋆ X c
            Λu  = lamAt B u
            Λv  = lamAt B v
            Λα  = bnd (rl n) 0 Tel ⟨⟩
            XA  = lstT (a ∷ all′ ∷ [])
            aU  = actT (a ∷ []) Φs all′ [] Λu
            aV  = actT (a ∷ []) Φs all′ [] Λv
            eℓ  = legR shp (RParts.Tθ p) 0 ⟨⟩
            cl  = bnd (sc 1 n 0 1) 0 ε ((subOf (a ∷ Φs ++ all′ ∷ [])) ,ₛ Λu ,ₛ Λv ,ₛ Λα)
            xu  = cmp X XA c aU eℓ
            xv  = cmp X XA c aV eℓ
            wr  = Cy.rwT 0 1 cl (arr (arr ⋆ X XA) aU aV) c eℓ
            βu  = bnd (mm (rsd rBeta shp n)) 0 (TelB B u) ⟨⟩
            βv  = bnd (mm (rsd rBeta shp n)) 0 (TelB B v) ⟨⟩
            l   = Cy.rwT 1 0 wr (arr (arr ⋆ X c) xu xv) v βv
            r   = Cy.rwT 1 0 βu (arr (arr ⋆ X c) xu u) v α
        in if d then arr (arr (arr ⋆ X c) xu v) l r else arr (arr (arr ⋆ X c) xu v) r l
      betaCellTy _ _ _ _ = ⋆

    rcSide : Bool → Bool
    rcSide two with rparts rLam shp n Tel
    ... | nothing = false
    ... | just p  with RParts.ents p | RParts.rest p
    ...   | e ∷ [] | (A , _) ∷ [] = WithParts.sideAt p e A ∧ (not two ∨ (dim A ==ℕ 2))
    ...   | _      | _            = false

    resL : Ty
    resL with rparts rLam shp n Tel
    ... | nothing = ⋆
    ... | just p  with RParts.rest p
    ...   | (A , _) ∷ [] = WithParts.lamTy p A
    ...   | _            = ⋆

    resB : Bool → Ty
    resB d with rparts rLam shp n Tel
    ... | nothing = ⋆
    ... | just p  with RParts.ents p | RParts.rest p
    ...   | e ∷ [] | (A , α) ∷ [] = WithParts.betaCellTy p d e A α
    ...   | _      | _            = ⋆


  ----------------------------------------------------------------------
  -- (SLOT-coh), the coherence former of planar substitution, on bare
  -- planar pasting contexts (notes/slot-coherence.md §2).
  --
  -- The telescope is Π ▸ A. Π is a bare planar pasting context: object
  -- entries ⋆ and node entries ⟪x₁ … xₙ⟫ → y (n ≥ 0) between object
  -- entries. A = arr B s u is the coherence's type over Π. The former is
  -- `coh` for planar substitution: its arguments instantiate Π and its
  -- type is A. The side condition sees only Π and A:
  --   * Π ▸ A is closed (no variable of the surrounding context);
  --   * s, u and B are built from Π's variables, list objects, slot
  --     actions ⟪L, –, R⟫, CaTT/L coherences and (SLOT-coh) itself;
  --   * at the lowest level of A, the two maps s₀, u₀ : X → Y have the
  --     same image in the free strict monoidal category on Π's nodes
  --     (a planar forest: every map there is a tensor of planar trees,
  --     since each node has one output), and each uses every variable
  --     of Π (Finster–Mimram's fullness, read on the image).
  -- Over a bare Π every cell term is built from invertible coherences,
  -- so the condition at higher levels is the one at the lowest level;
  -- this is the coherence case of chapter 2's side condition, with
  -- 𝔉(Γ) replaced by the free planar multicategory on Π. No operation
  -- case is admitted (a bare Π has no cells), and no cell entries.
  module SlotCoh where
    data Tr : Set where
      wire : Nat → Tr
      node : Nat → List Tr → Tr

    mutual
      _==Tr_ : Tr → Tr → Bool
      wire x    ==Tr wire y    = x ==ℕ y
      node j ts ==Tr node k us = (j ==ℕ k) ∧ (ts ==Trs us)
      _         ==Tr _         = false

      _==Trs_ : List Tr → List Tr → Bool
      []       ==Trs []       = true
      (t ∷ ts) ==Trs (u ∷ us) = (t ==Tr u) ∧ (ts ==Trs us)
      _        ==Trs _        = false

    -- An entry of Π: an object, or a node ⟪xs⟫ → y.
    data Kd : Set where
      ob : Kd
      nd : List Nat → Nat → Kd

    lookupK : List Kd → Nat → Maybe Kd
    lookupK []       _       = nothing
    lookupK (k ∷ ks) zero    = just k
    lookupK (k ∷ ks) (suc i) = lookupK ks i

    isOb : List Kd → Nat → Bool
    isOb ks j with lookupK ks j
    ... | just ob = true
    ... | _       = false

    objVar : List Kd → Tm → Maybe Nat
    objVar ks (bvar zero j) = if isOb ks j then just j else nothing
    objVar ks _             = nothing

    objVars : List Kd → Sub → Maybe (List Nat)
    objVars ks ⟨⟩       = just []
    objVars ks (σ ,ₛ t) = objVars ks σ >>= λ xs → objVar ks t >>= λ x → just (xs ++ (x ∷ []))

    domOf : List Kd → Tm → Maybe (List Nat)
    domOf ks (bnd (mm (lst k)) zero ε σ) = objVars ks σ
    domOf ks t = objVar ks t >>= λ x → just (x ∷ [])

    entryK : List Kd → Ty → Maybe Kd
    entryK ks ⋆           = just ob
    entryK ks (arr ⋆ X Y) = domOf ks X >>= λ xs → objVar ks Y >>= λ y → just (nd xs y)
    entryK ks _           = nothing

    kindsOf : Ctx → Maybe (List Kd)
    kindsOf ε               = just []
    kindsOf (Π ▸[ [] ] A)   = kindsOf Π >>= λ ks → entryK ks A >>= λ k → just (ks ++ (k ∷ []))
    kindsOf (Π ▸[ _ ∷ _ ] A) = nothing

    -- Object terms, flattened (lists nest).
    mutual
      flatObj : List Kd → Tm → Maybe (List Nat)
      flatObj ks (bvar zero j) = if isOb ks j then just (j ∷ []) else nothing
      flatObj ks (bnd (mm (lst k)) zero ε σ) = flatSub ks σ
      flatObj ks _ = nothing

      flatSub : List Kd → Sub → Maybe (List Nat)
      flatSub ks ⟨⟩       = just []
      flatSub ks (σ ,ₛ t) = flatSub ks σ >>= λ xs → flatObj ks t >>= λ ys → just (xs ++ ys)

    wires : List Nat → List Tr
    wires []       = []
    wires (x ∷ xs) = wire x ∷ wires xs

    -- Composition of forests: F then G plugs F's trees into G's wires.
    mutual
      plugT : Tr → List Tr → Maybe (Tr × List Tr)
      plugT (wire x)    []       = nothing
      plugT (wire x)    (t ∷ ts) = just (t , ts)
      plugT (node j cs) ts       = plugF cs ts >>= λ r → just (node j (fst r) , snd r)

      plugF : List Tr → List Tr → Maybe (List Tr × List Tr)
      plugF []       ts = just ([] , ts)
      plugF (c ∷ cs) ts = plugT c ts >>= λ r → plugF cs (snd r) >>= λ r′ → just (fst r ∷ fst r′ , snd r′)

    compose : List Tr → List Tr → Maybe (List Tr)
    compose F G = plugF G F >>= λ r → if isNil (snd r) then just (fst r) else nothing

    -- A slot action's arguments ⟪L ++ Φ ++ S ∷ R ++ f⟫, split off its
    -- last b + 1 entries (R and f) and its first a entries (L).
    takeEnd : Nat → Sub → Sub × Sub      -- (all but the last b, the last b)
    takeEnd zero    σ        = σ , ⟨⟩
    takeEnd (suc b) ⟨⟩       = ⟨⟩ , ⟨⟩
    takeEnd (suc b) (σ ,ₛ t) = let r = takeEnd b σ in fst r , (snd r ,ₛ t)

    lenS : Sub → Nat
    lenS ⟨⟩       = 0
    lenS (σ ,ₛ _) = suc (lenS σ)

    -- Images of maps over Π.
    mutual
      img : List Kd → Tm → Maybe (List Tr)
      img ks (bvar zero j) with lookupK ks j
      ... | just (nd xs y) = just (node j (wires xs) ∷ [])
      ... | _              = nothing
      img ks (bnd (mm (act a n b)) zero ε (σ ,ₛ f)) =
        let r = takeEnd b σ ; l = takeEnd (lenS (fst r) ∸ a) (fst r) in
        flatSub ks (fst l) >>= λ Ls → flatSub ks (snd r) >>= λ Rs → img ks f >>= λ F →
        just (wires Ls ++ (F ++ wires Rs))
      img ks (coh Δ (arr ⋆ _ _) σ) = chain ks Δ σ
      img ks _ = nothing

      -- A one-dimensional coherence is the composite of its chain.
      chain : List Kd → Ctx → Sub → Maybe (List Tr)
      chain ks (ε ▸[ _ ] ⋆) (⟨⟩ ,ₛ t)       = flatObj ks t >>= λ xs → just (wires xs)
      chain ks (Δ ▸[ _ ] ⋆) (σ ,ₛ t)        = chain ks Δ σ
      chain ks (Δ ▸[ _ ] arr ⋆ _ _) (σ ,ₛ t) = chain ks Δ σ >>= λ F → img ks t >>= λ G → compose F G
      chain ks _ _ = nothing

    kdObjs : Maybe Kd → List Nat
    kdObjs (just (nd xs y)) = y ∷ xs
    kdObjs _                = []

    mutual
      usedT : List Kd → Tr → List Nat
      usedT ks (wire x)    = x ∷ []
      usedT ks (node j cs) = j ∷ (kdObjs (lookupK ks j) ++ usedF ks cs)

      usedF : List Kd → List Tr → List Nat
      usedF ks []       = []
      usedF ks (t ∷ ts) = usedT ks t ++ usedF ks ts

    upto : Nat → List Nat
    upto zero    = []
    upto (suc n) = upto n ++ (n ∷ [])

    lenL : ∀ {a} {X : Set a} → List X → Nat
    lenL []       = 0
    lenL (_ ∷ xs) = suc (lenL xs)

    orNil : Maybe (List Nat) → List Nat
    orNil (just xs) = xs
    orNil nothing   = []

    full : List Kd → List Tr → Tm → Tm → Bool
    full ks F X Y = all (λ i → elem i (usedF ks F ++ (orNil (flatObj ks X) ++ orNil (flatObj ks Y))))
                        (upto (lenL ks))

    -- The terms the former's type may be built from.
    mutual
      okTm : Tm → Bool
      okTm (bvar zero _)                  = true
      okTm (coh _ _ σ)                    = okSub σ
      okTm (bnd (mm (lst _)) zero ε σ)    = okSub σ
      okTm (bnd (mm (act _ _ _)) zero ε σ) = okSub σ
      okTm (bnd pc zero _ σ)              = okSub σ
      okTm _                              = false

      okSub : Sub → Bool
      okSub ⟨⟩       = true
      okSub (σ ,ₛ t) = okSub σ ∧ okTm t

    okTy : Ty → Bool
    okTy ⋆           = true
    okTy (arr B s u) = okTy B ∧ okTm s ∧ okTm u

    -- The two maps at the lowest level of a cell type, with their hom.
    lowest : Ty → Tm → Tm → Maybe (Tm × (Tm × (Tm × Tm)))
    lowest ⋆             s u = nothing
    lowest (arr ⋆ X Y)   s u = just (X , (Y , (s , u)))
    lowest (arr B s′ u′) s u = lowest B s′ u′

    sameImg : List Kd → Tm → Tm → Maybe (List Tr) → Maybe (List Tr) → Bool
    sameImg ks X Y (just F) (just G) = (F ==Trs G) ∧ full ks F X Y ∧ full ks G X Y
    sameImg ks X Y _        _        = false

    atBottom : List Kd → Maybe (Tm × (Tm × (Tm × Tm))) → Bool
    atBottom ks (just (X , (Y , (s , u)))) = sameImg ks X Y (img ks s) (img ks u)
    atBottom ks nothing                    = false

    sideA : Maybe (List Kd) → Ty → Bool
    sideA (just ks) (arr B s u) = okTy B ∧ okTm s ∧ okTm u ∧ atBottom ks (lowest B s u)
    sideA _         _           = false

    shSide : Ctx → Bool
    shSide ε             = false
    shSide (Π ▸[ ms ] A) = isNil ms ∧ isNil (fvTel (Π ▸[ ms ] A)) ∧ sideA (kindsOf Π) A

    shArgs : Ctx → Ctx
    shArgs ε            = ε
    shArgs (Π ▸[ _ ] _) = Π

    shRes : Ctx → Ty
    shRes ε            = ⋆
    shRes (_ ▸[ _ ] A) = A

  -- (SLOT-coh) at a telescope Π ▸ A and arguments.
  slotCohT : Ctx → Ty → Sub → Tm
  slotCohT Π A σ = bnd pc 0 (Π ▸ A) σ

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
  slotSide (rl n)            y Tel = (y ==ℕ 0) ∧ ResCell.rcSide n Tel false
  slotSide (rb n _)          y Tel = (y ==ℕ 0) ∧ ResCell.rcSide n Tel true
  slotSide pc                y Tel = (y ==ℕ 0) ∧ SlotCoh.shSide Tel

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
  slotArgs (rl _)            y Tel = ε
  slotArgs (rb _ _)          y Tel = ε
  slotArgs pc                y Tel = SlotCoh.shArgs Tel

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
  slotRes (rl n)            y Tel = ResCell.resL n Tel
  slotRes (rb n d)          y Tel = ResCell.resB n Tel d
  slotRes pc                y Tel = SlotCoh.shRes Tel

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
