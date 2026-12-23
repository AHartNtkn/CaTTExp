------------------------------------------------------------------------
-- FULL, comprehension of an object by a mark judgment at its points
-- (spec §6.8, ledger S64(c″), S64(c‴); notes/full-subobjects.md §2,
-- notes/full-any-mark.md), as binder heads beside BREP
-- (CaTTExp.Binder.Brep). FULL-inv is the case of the mark list [inv].
--
-- The rule. Over Γ: an object L, the terminal object T (a constant
-- with `top?`, or a closed former occurrence with `topB?`; no instance
-- sets topB? yet), a term c(x)
-- over a point x : T → L, and a list ms of
-- marks (the marks of c's telescope entry: Full(L; x. c ms)). Then
--
--   former   telescope                         type
--   full     T, L, x, c^ms                      ⋆                      (FULL-form)
--   ι        T, L, x, c^ms                      full → L               (FULL-form)
--   intro    T, L, x, c^ms, W, h, w, π…         W → full, for a map    (FULL-uni)
--                                               h : W → L; for a k-cell
--                                               h between maps, the
--                                               k-cell ⟨h⟩ between their
--                                               intros (ι is full on
--                                               cells: fully faithful)
--   ε        T, L, x, c^ms, W, h, w, π          ι ∘ ⟨h⟩ ⇒ h            (FULL-uni)
--   lift     T, L, x, c^ms, W, u, u′, α [, π_α] u ⇒ u′, for parallel    (FULL-lift)
--                                               k-cells u, u′ into full
--                                               and α : ι·u ⇒ ι·u′; with
--                                               π_α (α inv) it is inv
--   E        (as lift)                          ι·ᾱ ⇛ α, inv           (FULL-lift)
--   mk_n     (⋆)^ms                              the type of its last   (encoding device,
--                                               argument               see below)
--
-- η is not a former: η_f is the lift of ε_{ι∘f}, with triangle E
-- (etaOf, etaTriOf below; at maps). There are no primitive ε⁻, η⁻ or
-- inverse-law formers: the inverses are (DES)'s (ledger S83).
--
-- c may be any term: a cell term, a map, or an object term (then ms
-- holds object marks). Which judgments `c(p) m` hold is the mark
-- judgment's business, not the former's.
--
-- FULL-uni's premise is the mark judgment  Γ, w : T → W ⊢ c(g ∘ w) m
-- (m ∈ ms) at each base map g of h, for the generic point w (an entry
-- of intro's telescope). It is checked by the KERNEL's mark judgment,
-- in Γ extended by the telescope, through one telescope entry π per
-- base map:
--
--   π_g  :=  tag A (mk_n^ms(∂A, c(g ∘ w))),     A the type of c(g ∘ w)
--
-- where mk_n^ms is the mark-ascription former: its arguments are a
-- disk Dⁿ (the boundary of A, then the cell) whose top entry carries
-- the marks ms, and its type is the type of the cell. The binder rule
-- types the telescope in Γ ⧺ (opened telescope) and the argument rule
-- checks every mark of a marked argument entry with the kernel's mark
-- parameter, so typing π_g is exactly the premise, judged in the
-- context Γ, T, L, x, c, W, h, w with Γ's marks visible. The side
-- condition only checks that the π entries are the canonical ones (a
-- syntactic match). mk is semantically the identity on its last
-- argument; it is an encoding of the judgment form `Γ ⊢ t m` as a
-- typing premise, not a kernel former, and nothing reads it.
--
-- (FULL-mark) c(p) m for every m ∈ ms and every point p : T → L that
-- factors through ι (the domain T is checked: a map W → L through ι
-- with W ≠ T is not a point): p = u ; v with v = ι or v itself such a composite (any
-- bracketing whose last factor is ι). It is a clause of the mark
-- judgment (`fullMarks`), as (UNI-inv) is for uni
-- (CaTTExp.Binder.UniMark).
--
-- As in Brep, data over Γ are passed as tag entries `tag A t = t →_A t`
-- of the telescope; the kernel's telescope premise types them.
--
-- Scope and honesty notes.
--   * The premise is decided by whatever mark judgment the kernel
--     instance uses. The instance `fullMark` below has rule (MARK)
--     for the variables of Γ and of the telescope, (FULL-mark), and the
--     head marks of ε, E and the inv lift; it has no coherence
--     clauses. CaTTExp.Binder.FullBG runs FULL under the kernel's mark
--     judgment on binder syntax (CaTTExp.Gray.MarksBG, chapter 3's
--     clauses), with FULL-mark as MarksBG's term hook; FullBGExamples
--     shows premises needing (COH) accepted there and rejected under
--     `fullMark`. The encoding accepts a premise exactly when the given
--     mark judgment derives it at the canonical π entries (not proved
--     as a theorem; by construction of the telescope check).
--   * ε is on maps and on cells of every dimension (on cells: the
--     naturality cylinder along ε, as Brep's β on cells), and the lift
--     on k-cells for every k; FullCellsExamples checks ε on 2- and
--     3-cells and the lift on 2-cells. The derived η is at maps only:
--     η on cells (the lift of a conjugate) is not encoded. Selectors
--     y ≥ 2 of the lift are the same inv variant as y = 1.
--   * BinderLaws for this interface: CaTTExp.Binder.FullLaws (side,
--     args, res commute with locally closed substitutions) and
--     CaTTExp.Binder.FullScope (res is scoped), generic in the
--     injection of FULL's formers; FULL-mark's stability under
--     substitution: CaTTExp.Binder.FullMarkStable. CaTTExp.Binder.FullOnly
--     assembles them for CaTT + FULL alone under MarksBG (MarkSub and
--     MarkRen). For Sig below (BREP + FULL) the laws at BREP's formers
--     are BREP's (ledger S52 (b1)); MarkRen/MarkSub for `fullMark`
--     itself are not proved. The certified checker
--     (CaTTExp.Binder.CheckWith) is sound for any interface and mark
--     function, which is what the examples use.
--   * Coherences built here (composites `comp`) have pure, head-free
--     contexts and types; heads occur only in their substitutions, as
--     the head-free coherence-type restriction (ledger S68) requires.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
open import CaTTExp.Binder.LimHeads using (module PureEmb)
open import CaTTExp.Binder.Brep using (BF; _==BF_; ==BF-sound; Base; module BrepConstruction; noSrcO; limSrcO; SrcO)
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.Comprehension using (module Comprehension)

module CaTTExp.Binder.Full where

------------------------------------------------------------------------
-- Formers.

data FKind : Set where
  kFull kIota kIntro kEps kMk : FKind
  kLift kLiftE : FKind   -- (FULL-lift): the lift ᾱ and its comparison E_α

fcode : FKind → Nat
fcode kFull  = 0
fcode kIota  = 1
fcode kIntro = 2
fcode kEps   = 3
fcode kMk    = 4
fcode kLift  = 5
fcode kLiftE = 6

_==F_ : FKind → FKind → Bool
a ==F b = fcode a ==ℕ fcode b

==F-sound : ∀ a b → T (a ==F b) → a ≡ b
==F-sound kFull  kFull  _ = refl
==F-sound kIota  kIota  _ = refl
==F-sound kIntro kIntro _ = refl
==F-sound kEps   kEps   _ = refl
==F-sound kMk    kMk    _ = refl
==F-sound kLift  kLift  _ = refl
==F-sound kLiftE kLiftE _ = refl

------------------------------------------------------------------------
-- The construction, over constants K and any former set B into which
-- FULL's formers inject.

module FullConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : FKind → B) (top? : K → Bool) (topB? : B → Bool) (invH : B → Nat → Bool) where

  open Syntax K B
  open PureEmb K B
  open Comprehension K B _==K_ ==K-sound _==B_ ==B-sound (inj kMk) public

  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_; _==Ctx_ to _≈Ctx_)

  ----------------------------------------------------------------------
  -- The base telescope T, L, x, c^ms and its parts.

  record Base4 : Set where
    constructor b4
    field
      Tob Lob : Tm
      A   : Ty      -- the type of c
      c   : Tm
      ms  : List Mark   -- the marks judged of c

  -- ⊤: a constant named by top?, or a closed former occurrence named by
  -- topB? (such as lim_ε, as INIT's ConstructionT allows)
  isTop : Tm → Bool
  isTop (cst k)           = top? k
  isTop (bnd b zero ε ⟨⟩) = topB? b
  isTop _                 = false

  -- c may be any term over Γ and x (a cell, a map or an object term);
  -- the mark judgment decides which of its marks can hold.
  b4M : Maybe (Ty × Tm) → Maybe (Ty × Tm) → Ty → Maybe (Ty × Tm) → List Mark → Maybe Base4
  b4M (just (⋆ , T′)) (just (⋆ , L′)) xA (just (A′ , c′)) ms =
    if isTop T′ ∧ overΓ L′ ∧ (xA ≈Ty arr ⋆ T′ L′) ∧
       bvTy 0 onlyX A′ ∧ bvTm 0 onlyX c′
    then just (b4 T′ L′ A′ c′ ms) else nothing
  b4M _ _ _ _ _ = nothing

  base4E : List (List Mark × Ty) → Maybe Base4
  base4E (([] , tT) ∷ ([] , tL) ∷ ([] , xA) ∷ (ms , tc) ∷ _) = b4M (untag tT) (untag tL) xA (untag tc) ms
  base4E _ = nothing

  base4 : Ctx → Maybe Base4
  base4 Tel = base4E (entries Tel)

  fullOf iotaOf : Ctx → Tm
  fullOf Tb = bnd (inj kFull) 0 Tb ⟨⟩
  iotaOf Tb = bnd (inj kIota) 0 Tb ⟨⟩

  -- c(s) and its type: the property term at the point s.
  at : Base4 → Tm → Tm
  at b s = opTm 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) (Base4.c b)

  atTy : Base4 → Tm → Ty
  atTy b s = opTy 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) (Base4.A b)

  ----------------------------------------------------------------------
  -- (FULL-mark): the marks of t that hold because t is c(s) for a point
  -- s that ends in the ι of c's own telescope.

  isIota : Tm → Maybe Ctx
  isIota (bnd b zero Tb ⟨⟩) = if b ==B inj kIota then just Tb else nothing
  isIota _                  = nothing

  -- s = u ; v (a composite, read off comp's layout) with v = ι or v
  -- itself such a composite: the ι it ends in.
  endsInIota : Tm → Maybe Ctx
  endsInIota = endsIn isIota

  -- s is a point: its domain (the first entry of comp's sphere) is ⊤.
  isPoint : Base4 → Tm → Bool
  isPoint b (coh _ _ (⟨⟩ ,ₛ a ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _)) = a ≈Tm Base4.Tob b
  isPoint b _ = false

  -- The marks (FULL-mark) gives t: those of every telescope c^ms such
  -- that t is c(s) for a point s ending in that telescope's ι.
  fullAt : Tm → Tm → List Mark
  fullAt t s with endsInIota s
  ... | nothing = []
  ... | just Tb with base4 Tb
  ...   | nothing = []
  ...   | just b  = if isPoint b s ∧ (t ≈Tm at b s) then Base4.ms b else []

  fullMarksOf : Tm → List Mark
  fullMarksOf t = concatMapL (fullAt t) (subTms t)

  -- m holds of t by (FULL-mark).
  fullInst : Mark → Tm → Bool
  fullInst m t = m ∈M fullMarksOf t


  headInv : Tm → Bool
  headInv (bnd b y _ _) = invH b y
  headInv _             = false

  ----------------------------------------------------------------------
  -- Layout of the longer telescopes.

  -- the maps at the base of a cell type over W → L, for a body h
  baseMaps : Ty → Tm → List Tm
  baseMaps ⋆                       h = []
  baseMaps (arr ⋆ _ _)             h = h ∷ []
  baseMaps (arr (arr ⋆ _ _) a b)   h = a ∷ b ∷ []
  baseMaps (arr (arr (arr A x y) a b) _ _) h = baseMaps (arr (arr A x y) a b) a

  base1 : Ty → Ty
  base1 ⋆                     = ⋆
  base1 (arr ⋆ s t)           = arr ⋆ s t
  base1 (arr (arr A a b) _ _) = base1 (arr A a b)

  wGen : Tm
  wGen = bvar 0 6

  -- the generic point w followed by g : W → L
  wThen : Base4 → Tm → Tm → Tm
  wThen b W g = comp wGen (arr ⋆ (Base4.Tob b) W) (Base4.Lob b) g

  -- π_g: FULL-uni's premise c(g ∘ w) ms, as a telescope entry.
  premEntry : Base4 → Tm → Tm → Ty
  premEntry b W g =
    tag (atTy b (wThen b W g)) (mkOf (Base4.ms b) (atTy b (wThen b W g)) (at b (wThen b W g)))

  premEntries : Base4 → Tm → List Tm → List (List Mark × Ty)
  premEntries b W []       = []
  premEntries b W (g ∷ gs) = ([] , premEntry b W g) ∷ premEntries b W gs

  _≈Es_ : List (List Mark × Ty) → List (List Mark × Ty) → Bool
  []             ≈Es []             = true
  ((ms , A) ∷ es) ≈Es ((ns , B) ∷ fs) = (ms ==Ms ns) ∧ (A ≈Ty B) ∧ (es ≈Es fs)
  _              ≈Es _              = false

  record Ext : Set where
    constructor ext
    field
      b  : Base4
      Tb : Ctx
      W  : Tm
      Bh : Ty     -- the type of the body h (or of f for η)
      h  : Tm

  -- T, L, x, c, W, h, w, π…   (intro, ε): the π entries must be
  -- the premise entries at the base maps of h.
  ext7U : Base4 → Ctx → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Ty → List (List Mark × Ty) → Maybe Ext
  ext7U b Tb (just (⋆ , W′)) (just (B′ , h′)) wA πs =
    if overΓ W′ ∧ overΓTy B′ ∧ overΓ h′ ∧ (base1 B′ ≈Ty arr ⋆ W′ (Base4.Lob b)) ∧
       (wA ≈Ty arr ⋆ (Base4.Tob b) W′) ∧ (πs ≈Es premEntries b W′ (baseMaps B′ h′))
    then just (ext b Tb W′ B′ h′) else nothing
  ext7U _ _ _ _ _ _ = nothing

  ext7M : Maybe Base4 → Ctx → List (List Mark × Ty) → Maybe Ext
  ext7M (just b) Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , th) ∷ ([] , wA) ∷ πs) =
    ext7U b Tb (untag tW) (untag th) wA πs
  ext7M _ _ _ = nothing

  ext7 : Ctx → Maybe Ext
  ext7 Tel = ext7M (base4 Tel) (takeC 4 Tel) (entries Tel)

  -- g ▹ ι for g : A a map or cell over W → Full, and its type.
  whTm : Ctx → Base4 → Tm → Ty → Tm
  whTm Tb b g ⋆           = g
  whTm Tb b g (arr ⋆ s t) = comp g (arr ⋆ s t) (Base4.Lob b) (iotaOf Tb)
  whTm Tb b g A@(arr (arr _ _ _) _ _) = Cy.rwT 0 (dim A ∸ 1) g A (Base4.Lob b) (iotaOf Tb)

  whTy : Ctx → Base4 → Ty → Ty
  whTy Tb b ⋆           = ⋆
  whTy Tb b (arr ⋆ s _) = arr ⋆ s (Base4.Lob b)
  whTy Tb b (arr A@(arr _ _ _) s t) = arr (whTy Tb b A) (whTm Tb b s A) (whTm Tb b t A)

  -- T, L, x, c, W, u, u′, α [, π_α]     (FULL-lift: ᾱ and E_α).
  -- u, u′ are parallel k-cells into Full (maps W → Full at k = 0) and
  -- α : ι·u ⇒ ι·u′ (α's type is checked to be whTy of u ⇒ u′). At
  -- y = 0 there is no further entry: the rule has no premise. At y ≥ 1
  -- the last entry is π_α := mk^[inv](α), the premise "α inv", judged
  -- by the kernel's mark judgment like FULL-uni's π entries; this
  -- variant is marked inv (LIFT-inv). The Ext read off has body type
  -- u ⇒ u′ (the lift's type) and body α.
  liftPrem : Nat → Ty → Tm → List (List Mark × Ty)
  liftPrem zero    Bα α = []
  liftPrem (suc _) Bα α = ([] , tag Bα (mkOf (BM.minv ∷ []) Bα α)) ∷ []

  extLU : Nat → Base4 → Ctx → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Maybe (Ty × Tm) →
          List (List Mark × Ty) → Maybe Ext
  extLU y b Tb (just (⋆ , W′)) (just (Bu , u)) (just (Bu′ , u′)) (just (Bα , α)) πs =
    if overΓ W′ ∧ overΓTy Bu ∧ overΓ u ∧ overΓ u′ ∧ overΓ α ∧ (Bu ≈Ty Bu′) ∧
       (base1 Bu ≈Ty arr ⋆ W′ (fullOf Tb)) ∧ (Bα ≈Ty whTy Tb b (arr Bu u u′)) ∧
       (πs ≈Es liftPrem y Bα α)
    then just (ext b Tb W′ (arr Bu u u′) α) else nothing
  extLU _ _ _ _ _ _ _ _ = nothing

  extLM : Nat → Maybe Base4 → Ctx → List (List Mark × Ty) → Maybe Ext
  extLM y (just b) Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , tu) ∷ ([] , tu′) ∷ ([] , tα) ∷ πs) =
    extLU y b Tb (untag tW) (untag tu) (untag tu′) (untag tα) πs
  extLM _ _ _ _ = nothing

  extL : Nat → Ctx → Maybe Ext
  extL y Tel = extLM y (base4 Tel) (takeC 4 Tel) (entries Tel)

  ----------------------------------------------------------------------
  -- The side condition. FULL-uni's premise is not decided here: it is
  -- the typing of the π entries (see the header).

  side : FKind → Nat → Ctx → Bool
  side kFull  y Tel = (y ==ℕ 0) ∧ (len Tel ==ℕ 4) ∧ is-just (base4 Tel)
  side kIota  y Tel = side kFull y Tel
  side kIntro y Tel = (y ==ℕ 0) ∧ is-just (ext7 Tel)
  side kEps   y Tel = side kIntro y Tel
  side kLift  y Tel = is-just (extL y Tel)
  side kLiftE y Tel = side kLift y Tel
  side kMk    y Tel = is-just (marksOf Tel)

  args : FKind → Nat → Ctx → Ctx
  argsMk : Nat → Maybe (List Mark) → Ctx
  argsMk y (just ms) = diskArgs y ms
  argsMk y nothing   = ε

  args kMk y Tel = argsMk y (marksOf Tel)
  args _   y Tel = ε

  ----------------------------------------------------------------------
  -- Result types.

  wEntry : Base4 → Tm → Ty
  wEntry b W = arr ⋆ (Base4.Tob b) W

  introTelOf : Ctx → Base4 → Tm → Ty → Tm → Ctx
  introTelOf Tb b W B h = addAll (Tb ▸ tag ⋆ W ▸ tag B h ▸ wEntry b W) (premEntries b W (baseMaps B h))

  introOf : Ctx → Base4 → Tm → Ty → Tm → Tm
  introOf Tb b W B h = bnd (inj kIntro) 0 (introTelOf Tb b W B h) ⟨⟩

  -- the type of ⟨h⟩ for a body h : B
  liftF : Ctx → Base4 → Tm → Ty → Ty
  liftF Tb b W ⋆                     = ⋆
  liftF Tb b W (arr ⋆ _ _)           = arr ⋆ W (fullOf Tb)
  liftF Tb b W (arr (arr A a₁ a₂) s t) =
    arr (liftF Tb b W (arr A a₁ a₂)) (introOf Tb b W (arr A a₁ a₂) s) (introOf Tb b W (arr A a₁ a₂) t)

  ----------------------------------------------------------------------
  -- ε on cells: the naturality cylinder of the body along ε (as BREP's
  -- β on cells, CaTTExp.Binder.Brep's BetaCyl). For a body h of type
  -- A, a k-cell over W → L, the datum is
  --
  --   minus copy  ⟨–⟩ (on maps and cells; W ↦ W, L ↦ Full),
  --   plus copy   the body itself,
  --   cylinders   L ↦ ι, and each iterated boundary g of h (a body of
  --               lower dimension) ↦ ε_g; W untouched.
  --
  -- So at a map, ε_h : ι ∘ ⟨h⟩ ⇒ h (the rule), and at a 2-cell
  -- α : a ⇒ b between maps,
  --
  --   ε_α : (⟨α⟩ ▹ ι) ∗₁ ε_b  ⇛  ε_a ∗₁ α,
  --
  -- and so on with the nested whiskers of Raw in every dimension.

  epsAt : Ctx → Base4 → Tm → Ty → Tm → Tm
  epsAt Tb b W B t = bnd (inj kEps) 0 (introTelOf Tb b W B t) ⟨⟩

  module EpsCyl (Tb : Ctx) (b : Base4) (W : Tm) where

    cylOf : Tm → Ty → Tm
    cylOf t ⋆           = iotaOf Tb
    cylOf t (arr B a c) = epsAt Tb b W (arr B a c) t

    mmT : Tm → Ty → Tm
    mmT t ⋆           = t
    mmT t (arr B a c) = introOf Tb b W (arr B a c) t

    mutual
      Pε : Nat → Tm → Ty → Tm
      Pε zero    t A = mmT t A
      Pε (suc k) t A =
        Cy.rwI k (dim A) (Pε k t A) (TPε k A) (Lε k (Cy.tgtAt k A) (Cy.baseAt k A))
               (cylOf (Cy.tgtAt k A) (Cy.baseAt k A)) true

      TPε : Nat → Ty → Ty
      TPε zero    A           = liftF Tb b W A
      TPε (suc k) ⋆           = ⋆
      TPε (suc k) (arr A s u) =
        if k ==ℕ dim A
        then arr (TPε k A) (Pε k s A) (Lε k u A)
        else arr (TPε (suc k) A) (Pε (suc k) s A) (Pε (suc k) u A)

      Lε : Nat → Tm → Ty → Tm
      Lε zero    t A = t
      Lε (suc k) t A =
        Cy.lwI k (dim A) (cylOf (Cy.srcAt k A) (Cy.baseAt k A)) (Pε k (Cy.srcAt k A) (Cy.baseAt k A))
               (Lε k t A) (TLε k A) (not (k ==ℕ 0))

      TLε : Nat → Ty → Ty
      TLε zero    A           = A
      TLε (suc k) ⋆           = ⋆
      TLε (suc k) (arr A s u) =
        if k ==ℕ dim A
        then arr (TPε k A) (Pε k s A) (Lε k u A)
        else arr (TLε (suc k) A) (Lε (suc k) s A) (Lε (suc k) u A)

    epsTy : Tm → Ty → Ty
    epsTy h A = arr (TPε (dim A) A) (Pε (dim A) h A) (Lε (dim A) h A)

  -- ε at a body h : B (a map or a cell over W → L).
  epsCell : Ctx → Base4 → Tm → Ty → Tm → Ty
  epsCell Tb b W B h =
    if 1 <ℕ dim B then EpsCyl.epsTy Tb b W h B
    else arr (arr ⋆ W (Base4.Lob b)) (comp (introOf Tb b W B h) (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb)) h

  ----------------------------------------------------------------------
  -- η, derived (spec §6.8; ledger S83). η is not a former: η_f is the
  -- lift of ε_{ι∘f} : ι·⟨ι ∘ f⟩ ⇒ ι·f, at the premise variant y = 1
  -- (ε is inv), so it is a cell ⟨ι ∘ f⟩ ⇒ f, inv by (LIFT-inv), and its
  -- triangle ι·η_f ⇛ ε_{ι∘f} is the comparison E. (Chosen
  -- independently of ε, η could be twisted by a central automorphism
  -- with no triangle: CaTTExp.FullTwist.) Here at maps f : W → Full;
  -- on cells it is the lift of a conjugate (not encoded). There are no
  -- primitive inverses ε⁻, η⁻: they are (DES)'s.

  etaTel : Ctx → Base4 → Tm → Tm → Ctx
  etaTel Tb b W f =
    Tb ▸ tag ⋆ W ▸ tag BuF u ▸ tag BuF f ▸ tag Bα e ▸ tag Bα (mkOf (BM.minv ∷ []) Bα e)
    where
    BuF = arr ⋆ W (fullOf Tb)
    h   = whTm Tb b f BuF
    u   = introOf Tb b W (arr ⋆ W (Base4.Lob b)) h
    Bα  = whTy Tb b (arr BuF u f)
    e   = epsAt Tb b W (arr ⋆ W (Base4.Lob b)) h

  etaOf etaTriOf : Ctx → Base4 → Tm → Tm → Tm
  etaOf    Tb b W f = bnd (inj kLift)  1 (etaTel Tb b W f) ⟨⟩
  etaTriOf Tb b W f = bnd (inj kLiftE) 1 (etaTel Tb b W f) ⟨⟩

  ----------------------------------------------------------------------
  -- The result types of the formers.

  resIota : Ctx → Maybe Base4 → Ty
  resIota Tel (just b) = arr ⋆ (fullOf Tel) (Base4.Lob b)
  resIota Tel nothing  = ⋆

  -- a result built from an Ext
  onExt : (Ctx → Base4 → Tm → Ty → Tm → Ty) → Maybe Ext → Ty
  onExt F (just (ext b Tb W B h)) = F Tb b W B h
  onExt F nothing                 = ⋆

  liftF′ : Ctx → Base4 → Tm → Ty → Tm → Ty
  liftF′ Tb b W B h = liftF Tb b W B

  -- the lift ᾱ : u ⇒ u′ (B = u ⇒ u′), and E_α : ι·l ⇛ α for the lift l
  liftTy : Ctx → Base4 → Tm → Ty → Tm → Ty
  liftTy Tb b W B α = B

  cmpTy : Tm → Ctx → Base4 → Tm → Ty → Tm → Ty
  cmpTy l Tb b W B α = arr (whTy Tb b B) (whTm Tb b l B) α

  res : FKind → Nat → Ctx → Ty
  res kFull  y Tel = ⋆
  res kIota  y Tel = resIota Tel (base4 Tel)
  res kIntro y Tel = onExt liftF′ (ext7 Tel)
  res kEps   y Tel = onExt epsCell (ext7 Tel)
  res kLift  y Tel = onExt liftTy (extL y Tel)
  res kLiftE y Tel = onExt (cmpTy (bnd (inj kLift) y Tel ⟨⟩)) (extL y Tel)
  res kMk    y Tel = dtyB y

------------------------------------------------------------------------
-- The signature: BREP's formers and FULL's, over a Brep base.

data FB : Set where
  bB : BF → FB
  fB : FKind → FB

_==FB_ : FB → FB → Bool
bB a ==FB bB b = a ==BF b
fB a ==FB fB b = a ==F b
_    ==FB _    = false

==FB-sound : ∀ a b → T (a ==FB b) → a ≡ b
==FB-sound (bB a) (bB b) p = cong bB (==BF-sound a b p)
==FB-sound (fB a) (fB b) p = cong fB (==F-sound a b p)

module Sig (base : Base) (shape : P.Ctx → Maybe P.Ctx) where
  open Base base using (K; _==K_; ==K-sound; top?)

  module BC = BrepConstruction K FB _==K_ ==K-sound _==FB_ ==FB-sound bB top? shape (noSrcO bB)
  -- ε and E are inv (FULL-uni, FULL-lift), and so is the lift at its
  -- premise variant y ≥ 1, whose premise is α inv (LIFT-inv): a
  -- head-mark clause.
  epsEta : FB → Nat → Bool
  epsEta (fB kEps)   _ = true
  epsEta (fB kLift)  y = not (y ==ℕ 0)
  epsEta (fB kLiftE) _ = true
  epsEta _          _ = false

  module FC = FullConstruction K FB _==K_ ==K-sound _==FB_ ==FB-sound fB top? (λ _ → false) epsEta

  -- Constants: the base's types are over BF; re-embed them over FB.
  module Re where
    module S0 = Syntax K BF
    module S1 = Syntax K FB
    mutual
      reTy : S0.Ty → S1.Ty
      reTy S0.⋆           = S1.⋆
      reTy (S0.arr A t u) = S1.arr (reTy A) (reTm t) (reTm u)

      reTm : S0.Tm → S1.Tm
      reTm (S0.var i)       = S1.var i
      reTm (S0.bvar d i)    = S1.bvar d i
      reTm (S0.coh Γ A σ)   = S1.coh (reCtx Γ) (reTy A) (reSub σ)
      reTm (S0.cst k)       = S1.cst k
      reTm (S0.bnd b y Δ σ) = S1.bnd (bB b) y (reCtx Δ) (reSub σ)

      reCtx : S0.Ctx → S1.Ctx
      reCtx S0.ε             = S1.ε
      reCtx (Γ S0.▸[ ms ] A) = reCtx Γ S1.▸[ ms ] reTy A

      reSub : S0.Sub → S1.Sub
      reSub S0.⟨⟩       = S1.⟨⟩
      reSub (σ S0.,ₛ t) = reSub σ S1.,ₛ reTm t

  bside : FB → Nat → Syntax.Ctx K FB → Bool
  bside (bB b) = BC.side b
  bside (fB k) = FC.side k

  bargs : FB → Nat → Syntax.Ctx K FB → Syntax.Ctx K FB
  bargs (bB b) = BC.args b
  bargs (fB k) = FC.args k

  bres : FB → Nat → Syntax.Ctx K FB → Syntax.Ty K FB
  bres (bB b) = BC.res b
  bres (fB k) = FC.res k

  𝕊 : Signature
  𝕊 = record
    { K         = K
    ; _==K_     = _==K_
    ; ==K-sound = ==K-sound
    ; B         = FB
    ; _==B_     = _==FB_
    ; ==B-sound = ==FB-sound
    ; ty        = λ k → Re.reTy (Base.ty base k)
    ; Valid     = Base.Valid base
    ; valid?    = Base.valid? base
    ; bside     = bside
    ; bargs     = bargs
    ; bres      = bres
    }

  open Signature 𝕊 using (Ctx; Tm; varMark)

  -- The mark judgment: (MARK) for variables, (FULL-mark) for points
  -- through ι, and the head-mark clause for ε, E and the inv lift.
  fullMark : Ctx → BM.Mark → Tm → Bool
  fullMark Γ m t = varMark Γ m t ∨ FC.fullInst m t ∨ (isInv m ∧ FC.headInv t)
    where
    isInv : BM.Mark → Bool
    isInv BM.minv = true
    isInv _       = false
