------------------------------------------------------------------------
-- BREP, representability with a binder (ledger S52 (b),
-- notes/binder-representability.md §1), as an instance of the binder
-- interface (CaTTExp.Binder.Signature).
--
-- The schema. Over Γ, a bound part Δ (a positive telescope in the sense
-- of CaTTExp.Binder.Init, whose operation sources may also be finite
-- limits of sorts, `positiveK` below; or empty) and a cone target Φ: a pure diagram
-- context Θ and a substitution θ : Θ over Γ, Δ. Φ(W) is the cone
-- context Cone(Θ; W)[θ], with the cone shape a parameter `shape` (as in
-- CaTTExp.Binder.LimHeads). The formers, each carrying Θ:
--
--   former   arguments            type
--   ∀        none                 ⋆                                   (BREP-form)
--   π_g      a model σ : Δ        cell g of Φ(∀Δ.Φ)[σ], the earlier
--                                 cells being π_0 … π_{g-1} at σ     (BREP-leg)
--   Λ        none                 W → ∀Δ.Φ, for a body c : Φ(W)
--                                 over Γ, Δ (any Θ); for Θ = pt also
--                                 on cells: a k-cell body α between
--                                 bodies gives Λα : Λ∂⁻α → Λ∂⁺α      (BREP-intro, higher)
--   β, β⁻    a model σ            π_σ ∘ Λc ⇒ c[σ]  and back; for a   (BREP-β,
--                                 cell body, the cylinder of the     higher)
--                                 body along β (below)
--   η, η⁻    none                 Λ(π_{X,Δ} ∘ f) ⇒ f  and back; for a (BREP-η)
--                                 2-cell body, its cylinder along η
--   cone,    two models σ, τ and  h_T ∘ π_σ ⇒ π_τ  and back          (BREP-cone)
--   cone⁻    a model morphism
--            h : σ → τ (INIT's
--            cylinders; see the
--            scope notes on
--            "strong")
--
-- (composition written as in the note: g ∘ f is "f then g"; in the
-- syntax it is the whisker coherence rwT 0 0 f _ _ g of
-- CaTTExp.Binder.Cyl.) Here pt = (a : ⋆) is the one-object diagram, so
-- Φ(W) = (W → T) with T := θ_a, the case Φ = X_i of INIT among others.
-- β, η, the cone rule and Λ on cells are stated for pt only; β (and
-- β⁻) on maps and on cells of every dimension; see the scope notes.
--
-- How bodies are passed. A binder's arguments live in the surrounding
-- context, but Λ's body c lives over Γ, Δ. The binder occurrence
-- `bnd b y Tel ts` already has a telescope over Γ, Δ, so the data over
-- Γ, Δ are written there, after Δ, as *tag entries*
--
--   tag A t  :=  t →_A t      (an entry whose type is the endo-arrow of t)
--
-- The kernel's telescope premise (Γ ⧺ openTel Tel ⊢ctx) then types each
-- tagged term: tag A t is a well-formed type over Γ, Δ, earlier tags
-- iff t : A there. The side condition reads the terms back from the
-- tags, decides that they have the types the rule asks (A compared
-- syntactically with the type computed from Θ, θ, W and earlier body
-- cells), that no tag mentions the variable of a tag (they are data,
-- not variables), and that W and f mention no variable of Δ ("over Γ
-- alone"). The telescope of every occurrence is
--
--   Δ ⧺ θ-tags                                (∀, π, cone, cone⁻)
--   Δ ⧺ θ-tags ▸ tag ⋆ W ▸ body tags          (Λ, β, β⁻)
--   Δ ⧺ θ-tags ▸ tag ⋆ W ▸ tag (W → ∀Δ.Φ) f   (η, η⁻; or a 2-cell
--                                              f₀ ⇒ f₁ of such maps)
--
-- and the split point is computed from Θ and the former, so the former
-- determines which entries are Δ. The bound model context is Δ alone:
-- models (arguments of π, β, cone) inhabit Δ, never the tags.
--
-- Scope and honesty notes.
--   * General Θ: ∀, the legs π_g and Λ (dimension 0) are stated for any
--     diagram with a valid cone shape. β, η and the cone rule for a
--     general Θ compare cones (π_σ ∘ Λc and c[σ] are cones, and their
--     comparison needs the action of maps on cones and boundary
--     corrections at higher cone cells); β and the cone rule are not
--     encoded here. η is, for Δ empty and Θ of dimension ≤ 1 (objects
--     and arrows between objects), at a map f : W → ∀Θ: its type is
--     Λ(cone of f) ⇒ f, the cone with components f ; π_g at objects and
--     (f ◃ π_g) ∗₁ assoc′(f, π_x, θ_g) at arrows g : x → y (`EtaLim`,
--     the native checker's term; ledger S77(e), seam K-I21). η on cells
--     and η at diagrams with 2-cells are not encoded there.
--     For Δ empty, ∀ and π are CaTTExp.Binder.LimHeads' lim and
--     universal cone (CaTTExp.Binder.BrepLim); BREP also has Λ at every
--     Θ (dimension 0, without β/η, so it does not give uni) and the
--     full Λ, β, η at pt, which LimHeads lacks.
--   * β on cells (ledger S52 (b3)): for a k-cell body α (k ≥ 2), β_α is
--     the naturality cylinder of α along β (BetaCyl below): at a 2-cell
--     α : a ⇒ b, (Λα ▹ π_σ) ∗₁ β_b ⇛ β_a ∗₁ α. This is what J1 at a
--     cell variable needs (CaTTExp.Binder.BrepInit). η on a 2-cell
--     γ : f₀ ⇒ f₁ between maps W → ∀Δ.Φ is likewise its cylinder along
--     η, Λ(γ ▹ π_X) ∗₁ η_{f₁} ⇛ η_{f₀} ∗₁ γ (η⁻ the reverse); it is
--     what transferring a cell through η needs (uni_y). η on cells of
--     dimension ≥ 3 and the cone rule on cells are not encoded (the
--     cone rule's compatibility with cells is (C2), BrepCoh). That the
--     cylinder type is well formed is not
--     proved (BinderLaws, b1); it is checked on examples of dimension
--     2 and 3 (BrepExamples, BrepInitExamples; η on a 2-cell in
--     BrepCohDesExamples, well formed, not compared with a fixed type).
--   * Targets. A strict fragment of the note's target condition: θ
--     sends each object of Θ to a sort of Δ or to an object mentioning
--     no variable of Δ (INIT's `tgtOK`). Finite-limit targets such as
--     Hom_X or X × X, though expressible here as a nested ∀(), are not
--     admitted.
--     For the cone rule, h_T is h's component at the sort T, or is
--     omitted when T mentions no variable of Δ (as the cylinders of
--     CaTTExp.Binder.Cyl omit an untouched factor).
--   * Invertibility. β, η and the cone cells are given as pairs (as
--     CaTTExp.Ops.Nat gives uniq, uniq⁻); the laws making each pair
--     inverse, and the coherence clause of BREP-cone (compatibility with
--     composition of model morphisms and with β), are not encoded.
--   * Model morphisms are INIT's: the naturality cylinders of
--     CaTTExp.Binder.Cyl, so the cone rule needs every entry of Δ good
--     (`okBelow`), as INIT's uni does. The note's cone rule is along
--     *strong* morphisms (invertible structure cells). Two readings
--     are given: `args` puts no inv mark on the cylinder cells, so lax
--     h is accepted as well (the coherence and type-preservation
--     developments use it, at the `varMark` mark parameter); `argsS`
--     puts the inv mark premise on every structure cell (entries of
--     positive dimension), the strong cone rule of the spec, which the
--     integrated kernel uses (CaTTExp.Kernel; seam K-I22).
--   * BREP-mark (marks of the generic model) is the mark judgment's
--     business, as for INIT (ledger S26d/e); not encoded.
--   * The stability laws (BinderLaws) for this interface are not proved
--     here; the certified checker (CaTTExp.Binder.CheckWith) is sound
--     for any interface, which is what the examples use.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; module ConstructionT)
open import CaTTExp.Binder.LimHeads using (module PureEmb)
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.Brep where

------------------------------------------------------------------------
-- Formers.

data Kind : Set where
  kAll kLeg kLam kBeta kBetaI kEta kEtaI kCone kConeI kLamC kBetaC kBetaCI kLamU kBetaU : Kind

kcode : Kind → Nat
kcode kAll   = 0
kcode kLeg   = 1
kcode kLam   = 2
kcode kBeta  = 3
kcode kBetaI = 4
kcode kEta   = 5
kcode kEtaI  = 6
kcode kCone  = 7
kcode kConeI = 8
kcode kLamC  = 9
kcode kBetaC  = 10
kcode kBetaCI = 11
kcode kLamU   = 12
kcode kBetaU  = 13

private
  kdecode : Nat → Kind
  kdecode 0 = kAll
  kdecode 1 = kLeg
  kdecode 2 = kLam
  kdecode 3 = kBeta
  kdecode 4 = kBetaI
  kdecode 5 = kEta
  kdecode 6 = kEtaI
  kdecode 7 = kCone
  kdecode 8 = kConeI
  kdecode 9 = kLamC
  kdecode 10 = kBetaC
  kdecode 11 = kBetaCI
  kdecode 12 = kLamU
  kdecode _ = kBetaU

  kdecode-code : ∀ k → kdecode (kcode k) ≡ k
  kdecode-code kAll   = refl
  kdecode-code kLeg   = refl
  kdecode-code kLam   = refl
  kdecode-code kBeta  = refl
  kdecode-code kBetaI = refl
  kdecode-code kEta   = refl
  kdecode-code kEtaI  = refl
  kdecode-code kCone  = refl
  kdecode-code kConeI = refl
  kdecode-code kLamC  = refl
  kdecode-code kBetaC  = refl
  kdecode-code kBetaCI = refl
  kdecode-code kLamU   = refl
  kdecode-code kBetaU  = refl

-- A former: its kind and the diagram Θ.
data BF : Set where
  brep : Kind → P.Ctx → BF

_==BF_ : BF → BF → Bool
brep k Θ ==BF brep l Ξ = (kcode k ==ℕ kcode l) ∧ (Θ P.==Ctx Ξ)

==BF-sound : ∀ a b → T (a ==BF b) → a ≡ b
==BF-sound (brep k Θ) (brep l Ξ) p with kcode k ==ℕ kcode l in e
... | true =
  cong₂ brep
    (trans (sym (kdecode-code k))
      (trans (cong kdecode (==ℕ-sound _ _ (subst T (sym e) tt))) (kdecode-code l)))
    (P.==Ctx-sound Θ Ξ p)

-- The one-object diagram.
pt : P.Ctx
pt = P.ε P.▸ P.⋆

isPt : P.Ctx → Bool
isPt Θ = Θ P.==Ctx pt

-- The diagram of a lim former (∀ at Θ), for `BrepConstruction`'s
-- `lim?` when B is BF itself.
limBF : BF → Maybe P.Ctx
limBF (brep kAll Θ) = just Θ
limBF _             = nothing

-- An ill-formed diagram (its arrow mentions a variable out of scope).
badΘ : P.Ctx
badΘ = P.ε P.▸ P.arr P.⋆ (P.var 0) (P.var 0)

------------------------------------------------------------------------
-- Operation sources beyond the sorts (spec §9.3; ledger S77(k), S77(m)).
-- A former set may propose that a former is a lim (its diagram), a
-- list ⟪–⟫ of k objects, or a cotensor (left P\S or right S/P); the
-- builders give the formers the source action needs (the list, the
-- slot action ⟪L, –, R⟫, residual BREP's ∀, Λ (cut) and leg at the
-- shapes [(1,0)] and [(0,1)]). Every proposal is confirmed by `_==B_`
-- against the builder before it is used, so a wrong oracle can only
-- reject.

record SrcO (B : Set) : Set where
  field
    lim?    : B → Maybe P.Ctx
    lst?    : B → Maybe Nat
    res?    : B → Maybe Bool
    lstB    : Nat → B
    slotB   : Nat → Nat → Nat → B
    resAllB : Bool → B
    resLamB : Bool → B
    resLegB : Bool → B

-- Only lims (with `λ _ → nothing`: INIT's sources only).
limSrcO : ∀ {B : Set} → (BF → B) → (B → Maybe P.Ctx) → SrcO B
limSrcO inj l = record
  { lim? = l ; lst? = λ _ → nothing ; res? = λ _ → nothing
  ; lstB = λ _ → bad ; slotB = λ _ _ _ → bad
  ; resAllB = λ _ → bad ; resLamB = λ _ → bad ; resLegB = λ _ → bad }
  where bad = inj (brep kAll badΘ)

noSrcO : ∀ {B : Set} → (BF → B) → SrcO B
noSrcO inj = limSrcO inj (λ _ → nothing)

------------------------------------------------------------------------
-- The construction, over constants K (with a test for ⊤) and any set B
-- of formers into which BREP's inject.

module BrepConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (src : SrcO B) where

  open SrcO src
  open Syntax K B
  open PureEmb K B

  -- INIT's positivity check, sorts and model-morphism cylinders. Only
  -- the functions listed are used; none of them mentions INIT's
  -- formers, so the injection given to ConstructionT is never used. It
  -- sends every INIT former to ∀ at an ill-formed diagram (`badΘ`), so
  -- that a leak would be rejected by `shapeOK`, not accepted.
  open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
    using (𝕊c; positive; sorts; srt; mTm; mTy; tgtOK; okBelow; entryTy; basedIn; isTop?; hasInv; invSrc; hdrOK;
           base; marksOKAt; basedOK; goodTy;
           bvPre; bvFrom; ⟪_⟫; allSel; Datum; datum; cylTy)
  import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy

  -- Syntactic equality.
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_)

  ----------------------------------------------------------------------
  -- Tags.

  tag : Ty → Tm → Ty
  tag A t = arr A t t

  -- Both endpoints must be the same term, so a tag is t →_A t.
  untag : Ty → Maybe (Ty × Tm)
  untag ⋆           = nothing
  untag (arr A t u) = if t ≈Tm u then just (A , t) else nothing


  ----------------------------------------------------------------------
  -- Telescope helpers.

  dropR : Nat → Ctx → Ctx
  dropR zero    Δ           = Δ
  dropR (suc n) ε           = ε
  dropR (suc n) (Δ ▸[ _ ] _) = dropR n Δ

  -- The last n entries, left to right, with their marks.
  lastN : Nat → Ctx → List (List Mark × Ty)
  lastN zero    Δ             = []
  lastN (suc n) ε             = []
  lastN (suc n) (Δ ▸[ ms ] A) = lastN n Δ ++ ((ms , A) ∷ [])

  pdropR : Nat → P.Ctx → P.Ctx
  pdropR zero    Γ         = Γ
  pdropR (suc k) P.ε       = P.ε
  pdropR (suc k) (Γ P.▸ _) = pdropR k Γ

  nth : ∀ {A : Set} → Nat → List A → Maybe A
  nth n       []       = nothing
  nth zero    (x ∷ _)  = just x
  nth (suc n) (_ ∷ xs) = nth n xs

  take : ∀ {A : Set} → Nat → List A → List A
  take zero    xs       = []
  take (suc n) []       = []
  take (suc n) (x ∷ xs) = x ∷ take n xs

  drop : ∀ {A : Set} → Nat → List A → List A
  drop zero    xs       = xs
  drop (suc n) []       = []
  drop (suc n) (x ∷ xs) = drop n xs

  lengthL : ∀ {A : Set} → List A → Nat
  lengthL []       = 0
  lengthL (_ ∷ xs) = suc (lengthL xs)

  mapL : ∀ {A C : Set} → (A → C) → List A → List C
  mapL f []       = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

  allL : ∀ {A : Set} → (A → Bool) → List A → Bool
  allL f []       = true
  allL f (x ∷ xs) = f x ∧ allL f xs

  -- A list of entries is all tags (unmarked); their types and terms.
  untagAll : List (List Mark × Ty) → Maybe (List (Ty × Tm))
  untagAll []              = just []
  untagAll (([] , A) ∷ es) = untag A >>= λ p → untagAll es >>= λ ps → just (p ∷ ps)
  untagAll ((_ ∷ _ , _) ∷ es) = nothing

  ----------------------------------------------------------------------
  -- Bound variables of the binder at depth d, other than entries below m.

  mutual
    bbTy : Nat → Nat → Ty → Bool
    bbTy d m ⋆           = true
    bbTy d m (arr A t u) = bbTy d m A ∧ bbTm d m t ∧ bbTm d m u

    bbTm : Nat → Nat → Tm → Bool
    bbTm d m (var _)       = true
    bbTm d m (bvar e j)    = not (e ==ℕ d) ∨ (j <ℕ m)
    bbTm d m (coh _ _ σ)   = bbSub d m σ
    bbTm d m (cst _)       = true
    bbTm d m (bnd _ _ Δ σ) = bbTel (suc d) m Δ ∧ bbSub d m σ

    bbTel : Nat → Nat → Ctx → Bool
    bbTel d m ε             = true
    bbTel d m (Δ ▸[ _ ] A) = bbTel d m Δ ∧ bbTy d m A

    bbSub : Nat → Nat → Sub → Bool
    bbSub d m ⟨⟩       = true
    bbSub d m (σ ,ₛ t) = bbSub d m σ ∧ bbTm d m t

  -- A tag mentions no bound variable but entries below m.
  bbTag : Nat → Ty × Tm → Bool
  bbTag m (A , t) = bbTy 0 m A ∧ bbTm 0 m t

  ----------------------------------------------------------------------
  -- Layout.

  -- Number of cells of the cone over Θ (0 if the shape is undefined).
  ncells : P.Ctx → Nat
  ncells Θ with shape Θ
  ... | just Kc = P.len Kc ∸ suc (P.len Θ)
  ... | nothing = 0

  -- Number of trailing tag entries.
  ntags : Kind → P.Ctx → Nat
  ntags kAll   Θ = P.len Θ
  ntags kLeg   Θ = P.len Θ
  ntags kCone  Θ = P.len Θ
  ntags kConeI Θ = P.len Θ
  ntags kLam   Θ = P.len Θ + suc (ncells Θ)
  ntags kBeta  Θ = P.len Θ + suc (ncells Θ)
  ntags kBetaI Θ = P.len Θ + suc (ncells Θ)
  ntags kEta   Θ = P.len Θ + 2
  ntags kEtaI  Θ = P.len Θ + 2
  ntags kLamC  Θ = P.len Θ + suc (ncells Θ + (ncells Θ + ncells Θ))
  ntags kBetaC  Θ = P.len Θ + suc (ncells Θ + (ncells Θ + ncells Θ))
  ntags kBetaCI Θ = P.len Θ + suc (ncells Θ + (ncells Θ + ncells Θ))
  ntags kLamU   Θ = P.len Θ + 4
  ntags kBetaU  Θ = P.len Θ + 4

  record Parts : Set where
    field
      Δ   : Ctx            -- the bound part
      Tθ  : Ctx            -- Δ ⧺ θ-tags (the telescope of ∀ and π)
      m   : Nat            -- len Δ
      θs  : List Tm        -- θ, one term per entry of Θ
      θA  : List Ty        -- the types of the θ-tags
      rest : List (Ty × Tm) -- the remaining tags (W, bodies, f)
      tags : List (Ty × Tm)

  parts : Kind → P.Ctx → Ctx → Maybe Parts
  parts k Θ Tel =
    let n = ntags k Θ in
    if n <ℕ suc (len Tel)
    then (untagAll (lastN n Tel) >>= λ ts →
          just (record
            { Δ    = dropR n Tel
            ; Tθ   = dropR (n ∸ P.len Θ) Tel
            ; m    = len Tel ∸ n
            ; θs   = mapL snd (take (P.len Θ) ts)
            ; θA   = mapL fst (take (P.len Θ) ts)
            ; rest = drop (P.len Θ) ts
            ; tags = ts
            }))
    else nothing

  ----------------------------------------------------------------------
  -- Terms built from the parts.

  -- ∀Δ.Φ, with the telescope Δ ⧺ θ-tags.
  allTm : P.Ctx → Ctx → Tm
  allTm Θ Tθ = bnd (inj (brep kAll Θ)) 0 Tθ ⟨⟩

  legTm : P.Ctx → Ctx → Nat → Sub → Tm
  legTm Θ Tθ g σ = bnd (inj (brep kLeg Θ)) g Tθ σ

  -- The legs 0 … g-1 at the arguments σ.
  legsBelow : P.Ctx → Ctx → Nat → Sub → List Tm
  legsBelow Θ Tθ zero    σ = []
  legsBelow Θ Tθ (suc g) σ = legsBelow Θ Tθ g σ ++ (legTm Θ Tθ g σ ∷ [])

  -- f then g, for f : a → b (type C), g : b → z.
  comp : Tm → Ty → Tm → Tm → Tm
  comp f C z g = Cy.rwT 0 0 f C z g

  -- Λ at Θ = pt of a body t : A (A over W → T), telescope Tθ ▸ W.
  lamOf : Ctx → Tm → Ty → Tm → Tm
  lamOf Tθ W A t = bnd (inj (brep kLam pt)) 0 (Tθ ▸ tag ⋆ W ▸ tag A t) ⟨⟩

  -- The type of Λα for a body α : A, A a cell type over W → T.
  liftTy : Ctx → Tm → Tm → Ty → Ty
  liftTy Tθ W all′ ⋆                = ⋆
  liftTy Tθ W all′ (arr ⋆ s t)      = arr ⋆ W all′
  liftTy Tθ W all′ (arr (arr A a b) s t) =
    arr (liftTy Tθ W all′ (arr A a b)) (lamOf Tθ W (arr A a b) s) (lamOf Tθ W (arr A a b) t)

  -- The dimension-1 base of a cell type.
  base1 : Ty → Ty
  base1 ⋆                     = ⋆
  base1 (arr ⋆ s t)           = arr ⋆ s t
  base1 (arr (arr A a b) _ _) = base1 (arr A a b)

  -- Cell g of the cone shape over Θ, its pure type.
  cellP : P.Ctx → Nat → Maybe P.Ty
  cellP Θ g = shape Θ >>= λ Kc → P.lookup Kc (suc (P.len Θ + g))

  cellTy : P.Ctx → Nat → List Tm → Ty
  cellTy Θ g ts with cellP Θ g
  ... | just A  = peTy A [ ⟪ ts ⟫ ]ty
  ... | nothing = ⋆

  ----------------------------------------------------------------------
  -- β on cells: the cylinder of the body along β (the note's "(higher)"
  -- line). For a body c of type A, a k-cell over W → T (k ≥ 1), the
  -- β cell at c is the naturality cylinder of CaTTExp.Binder.Cyl for
  -- the datum
  --
  --   minus copy  Λ (on maps and cells; W ↦ W, T ↦ ∀Δ.Φ),
  --   plus copy   the body itself (at the arguments σ),
  --   cylinders   T ↦ π_σ, and each iterated boundary b of c (a body
  --               of lower dimension) ↦ β at b; W untouched.
  --
  -- So at a map, β_c : Λc ; π_σ ⇒ c (the rule above), and at a cell
  -- α : a ⇒ b between maps,
  --
  --   β_α : (Λα ▹ π_σ) ∗₁ β_b  ⇛  β_a ∗₁ α,
  --
  -- and so on with the nested whiskers of Raw in every dimension. This
  -- is Cyl's P/L recursion with the selection and the minus copy above
  -- (Cyl's own `cyl` would send a coherence boundary to a K₁ filler;
  -- here every boundary is a body and goes to its β cell).

  module BetaCyl (Tθ : Ctx) (W all′ πσ : Tm) (σ : Sub) where

    betaAt : Ty → Tm → Tm
    betaAt B t = bnd (inj (brep kBeta pt)) 0 (Tθ ▸ tag ⋆ W ▸ tag B t) σ

    -- The cylinder of a boundary of type B: π_σ at the object T, β at a
    -- body.
    cylOf : Tm → Ty → Tm
    cylOf t ⋆           = πσ
    cylOf t (arr B a b) = betaAt (arr B a b) t

    mmT : Tm → Ty → Tm
    mmT t ⋆           = t
    mmT t (arr B a b) = lamOf Tθ W (arr B a b) t

    mutual
      Pβ : Nat → Tm → Ty → Tm
      Pβ zero    t A = mmT t A
      Pβ (suc k) t A =
        Cy.rwI k (dim A) (Pβ k t A) (TPβ k A) (Lβ k (Cy.tgtAt k A) (Cy.baseAt k A))
               (cylOf (Cy.tgtAt k A) (Cy.baseAt k A)) true

      TPβ : Nat → Ty → Ty
      TPβ zero    A           = liftTy Tθ W all′ A
      TPβ (suc k) ⋆           = ⋆
      TPβ (suc k) (arr A s u) =
        if k ==ℕ dim A
        then arr (TPβ k A) (Pβ k s A) (Lβ k u A)
        else arr (TPβ (suc k) A) (Pβ (suc k) s A) (Pβ (suc k) u A)

      Lβ : Nat → Tm → Ty → Tm
      Lβ zero    t A = t
      Lβ (suc k) t A =
        Cy.lwI k (dim A) (cylOf (Cy.srcAt k A) (Cy.baseAt k A)) (Pβ k (Cy.srcAt k A) (Cy.baseAt k A))
               (Lβ k t A) (TLβ k A) (not (k ==ℕ 0))

      TLβ : Nat → Ty → Ty
      TLβ zero    A           = A
      TLβ (suc k) ⋆           = ⋆
      TLβ (suc k) (arr A s u) =
        if k ==ℕ dim A
        then arr (TPβ k A) (Pβ k s A) (Lβ k u A)
        else arr (TLβ (suc k) A) (Lβ (suc k) s A) (Lβ (suc k) u A)

    -- β at a body c : A, and β⁻ (the same cell reversed).
    betaTy betaITy : Tm → Ty → Ty
    betaTy  c A = arr (TPβ (dim A) A) (Pβ (dim A) c A) (Lβ (dim A) c A)
    betaITy c A = arr (TPβ (dim A) A) (Lβ (dim A) c A) (Pβ (dim A) c A)

  ----------------------------------------------------------------------
  -- The side condition.

  -- Θ's shape is valid (as for lim): Θ and the cone context are
  -- well-formed pure contexts and the cone context starts with Θ, c : ⋆.
  shapeOK : P.Ctx → Bool
  shapeOK Θ with shape Θ
  ... | just Kc =
    is-just (P.checkCtx Θ) ∧ is-just (P.checkCtx Kc) ∧
    (suc (P.len Θ) <ℕ suc (P.len Kc)) ∧
    (pdropR (P.len Kc ∸ suc (P.len Θ)) Kc P.==Ctx (Θ P.▸ P.⋆))
  ... | nothing = false

  -- Operation sources (spec §9.3; ledger S77(k), seam K-I16). INIT's
  -- `positive` takes a source that is a sort or mentions no variable
  -- of Δ. BREP also takes finite limits built from these: a source
  -- S = lim_{Θ′}(θ′) (∀ at Θ′ with an empty bound part, so its
  -- telescope is exactly the θ′-tags) whose object components are
  -- again such sources and whose components at arrows and cells of Θ′
  -- mention Δ at most through coherences over sorts (identities of X,
  -- id(id(X)), …: P_n(X), Ar(X) = lim{x y f | X, X, id(X)}), or not at
  -- all (X × X, X × A). Inside S's telescope the variables of Δ sit
  -- one binder deeper, so the check runs at a depth d.
  --
  -- `lim?` proposes the diagram of a former; the proposal is only
  -- used after `b ==B inj (brep kAll Θ′)` confirms it, so a wrong
  -- `lim?` can only reject. With `lim? = λ _ → nothing` this is INIT's
  -- check (`srcK 0 m S` is then `srcOK m S`).
  isSortAt : Nat → Nat → Tm → Bool
  isSortAt d m (bvar e j) = (e ==ℕ d) ∧ (j <ℕ m)
  isSortAt d m _          = false

  -- S77(m) widens the class to spec §9.3's: besides finite limits, a
  -- source may be a colimit (an initial model μ(Y, o_j : S_j → Y, …)
  -- at pt, X a parameter: each S_j again a source, other entries free
  -- of Δ; U ⊗ V is the μ with one operation from the list ⟪U, V⟫), a
  -- list ⟪S₁ … S_k⟫ of sources, or a cotensor P\S, S/P by an object P
  -- free of Δ.
  mutual
    srcK : Nat → Nat → Tm → Bool
    srcK d m S = (isSortAt d m S ∨ not (mTm d S)) ∨ (limSrc d m S ∨ (muSrc d m S ∨ (lstSrc d m S ∨ resSrc d m S)))

    limSrc : Nat → Nat → Tm → Bool
    limSrc d m (bnd b zero Tel ⟨⟩) with lim? b
    ... | just Θ′ = ((b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)) ∧ limTel d m Tel
    ... | nothing = false
    limSrc d m _ = false

    -- The θ′-tags t →_A t: objects (A = ⋆) are sources, other
    -- components are coherences over sorts (one binder deeper).
    limTel : Nat → Nat → Ctx → Bool
    limTel d m ε                        = true
    limTel d m (Tel ▸[ _ ] arr ⋆ t _)   = limTel d m Tel ∧ srcK (suc d) m t
    limTel d m (Tel ▸[ _ ] arr (arr A a b) t _) = limTel d m Tel ∧ natK (suc d) m t
    limTel d m (Tel ▸[ _ ] ⋆)           = false

    natK : Nat → Nat → Tm → Bool
    natK d m t = not (mTm d t) ∨ cohK d m t

    cohK : Nat → Nat → Tm → Bool
    cohK d m (coh _ _ γ) = cohSub d m γ
    cohK d m _           = false

    cohSub : Nat → Nat → Sub → Bool
    cohSub d m ⟨⟩       = true
    cohSub d m (γ ,ₛ t) = cohSub d m γ ∧ (isSortAt d m t ∨ natK d m t)

    -- A colimit: ∀ at pt over Δ′ = (Y : ⋆, …) ▸ tag ⋆ Y with one sort.
    muSrc : Nat → Nat → Tm → Bool
    muSrc d m (bnd b zero Tel ⟨⟩) with lim? b
    ... | just Θ′ = ((b ==B inj (brep kAll Θ′)) ∧ isPt Θ′) ∧ muTel d m Tel
    ... | nothing = false
    muSrc d m _ = false

    muTel : Nat → Nat → Ctx → Bool
    muTel d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero zero)) = muEnts d m Δ′
    muTel d m _ = false

    -- Entries of Δ′: the sort first, then operations into Y whose
    -- sources are sources (in X; Y is Δ′'s own positivity), anything
    -- else free of Δ.
    muEnts : Nat → Nat → Ctx → Bool
    muEnts d m ε                                    = false
    muEnts d m (ε ▸[ _ ] ⋆)                         = true
    muEnts d m ((_ ▸[ _ ] _) ▸[ _ ] ⋆)              = false
    muEnts d m (Δ′ ▸[ _ ] arr ⋆ w (bvar zero zero)) = muEnts d m Δ′ ∧ srcK (suc d) m w
    muEnts d m (Δ′ ▸[ _ ] A)                        = muEnts d m Δ′ ∧ not (mTy (suc d) A)

    -- A list ⟪S₁ … S_k⟫ (its items are arguments, at the same depth).
    lstSrc : Nat → Nat → Tm → Bool
    lstSrc d m (bnd b zero Tel ts) with lst? b
    ... | just k = (b ==B lstB k) ∧ lstBody d m Tel ts
    ... | nothing = false
    lstSrc d m _ = false

    lstBody : Nat → Nat → Ctx → Sub → Bool
    lstBody d m ε ts = srcSub d m ts
    lstBody d m _ ts = false

    srcSub : Nat → Nat → Sub → Bool
    srcSub d m ⟨⟩       = true
    srcSub d m (ts ,ₛ t) = srcSub d m ts ∧ srcK d m t

    -- A cotensor, its telescope tag ⋆ P ▸ tag ⋆ S (both shapes).
    resSrc : Nat → Nat → Tm → Bool
    resSrc d m (bnd b zero Tel ts) with res? b
    ... | just l = (b ==B resAllB l) ∧ resBody d m Tel ts
    ... | nothing = false
    resSrc d m _ = false

    resBody : Nat → Nat → Ctx → Sub → Bool
    resBody d m ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) ⟨⟩ = not (mTm (suc d) p) ∧ srcK (suc d) m c
    resBody d m _ _ = false

  -- An operation marked inv (kernel-soundness.md §34.5; spec §9.3,
  -- "Positive contexts", the paragraph on marks; native `limit_src`):
  -- its source and its target are each ⊤ (a constant), a sort over no
  -- base, or a finite limit of these (lim_{Θ′} with object components
  -- again such, arrow components as in `limTel`, so the empty limit is
  -- ⊤). This is the subset of the spec's condition that INIT's
  -- `invOK` admits, extended by finite limits; it is stricter than the
  -- spec for homs, cotensors and sorts over a base (where the spec reads
  -- the source in the slice over the target's base). Cells marked inv
  -- and sort marks over a base are INIT's (`invSrc`, `hdrOK`).
  sortFreeK : Nat → Nat → Ctx → Tm → Bool
  sortFreeK d m Δ (bvar e j) = ((e ==ℕ d) ∧ (j <ℕ m)) ∧ not (basedIn m Δ j)
  sortFreeK d m Δ _          = false

  mutual
    invSrcK : Nat → Nat → Ctx → Tm → Bool
    invSrcK d m Δ S = (isTop? S ∨ sortFreeK d m Δ S) ∨ limInvK d m Δ S

    limInvK : Nat → Nat → Ctx → Tm → Bool
    limInvK d m Δ (bnd b zero Tel ⟨⟩) with lim? b
    ... | just Θ′ = ((b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)) ∧ limInvTel d m Δ Tel
    ... | nothing = false
    limInvK d m Δ _ = false

    limInvTel : Nat → Nat → Ctx → Ctx → Bool
    limInvTel d m Δ ε                              = true
    limInvTel d m Δ (Tel ▸[ _ ] arr ⋆ t _)         = limInvTel d m Δ Tel ∧ invSrcK (suc d) m Δ t
    limInvTel d m Δ (Tel ▸[ _ ] arr (arr A a b) t _) = limInvTel d m Δ Tel ∧ natK (suc d) m t
    limInvTel d m Δ (Tel ▸[ _ ] ⋆)                 = false

  invTyK : Nat → Ctx → Ty → Bool
  invTyK m Δ (arr ⋆ S T₀) = invSrcK 0 m Δ S ∧ invSrcK 0 m Δ T₀
  invTyK m Δ A            = invSrc m Δ A

  invOKK : Nat → Ctx → List Mark → Ty → Bool
  invOKK m Δ ms A = not (hasInv ms) ∨ invTyK m Δ A

  okBaseK : Nat → Maybe (Tm × Tm) → Bool
  okBaseK m nothing        = false
  okBaseK m (just (S , T)) = srcK 0 m S ∧ tgtOK m T

  posFromK : Nat → Ctx → Bool
  posFromK m ε             = true
  posFromK m (Δ ▸[ ms ] A) = posFromK m Δ ∧ marksOKAt m (len Δ) ms ∧ (invOKK m Δ ms A ∧ hdrOK m Δ A) ∧ ((len Δ <ℕ m) ∨ okBaseK m (base A))

  -- INIT's `positive`, with these sources.
  positiveK : Ctx → Bool
  positiveK Δ = ((0 <ℕ sorts Δ) ∧ posFromK (sorts Δ) Δ) ∧ basedOK Δ

  -- Δ is empty or positive. (The cone rule needs more of Δ: every entry
  -- good for its cylinders, or an operation whose limit source has an
  -- action on maps, `okBelowK` below.)
  boundOK : Ctx → Bool
  boundOK ε = true
  boundOK Δ = positiveK Δ

  ----------------------------------------------------------------------
  -- The source action (seam K-I17). The cone rule's model-morphism
  -- component at an operation o : S → X is a cell o⁻ ; h ⇒ S(h) ; o⁺
  -- (INIT's cylinder, `Cy.cylTy`, with S(h) for the cylinder of S).
  -- INIT's cylinders give a binder term no cylinder, so for a limit
  -- source S = lim_{Θ′}(θ′) the action is built here, as the native
  -- checker's `src_action` builds it:
  --
  --   S(h) = Λ_{S⁻}(c_j)_j : S⁻ → S⁺   (Λ over Θ′),
  --   c_j  = π_j ; h_k     at an object component X_k,
  --          π_j ; T(h)    at an object component T that is again a limit
  --                        mentioning Δ,
  --          π_j           at a component free of Δ (objects, arrows, cells).
  --
  -- The class (`actOK`) is the native one: object components are sorts,
  -- Δ-free, or again such limits, and the other components are Δ-free
  -- (the native checker refuses arrows that mention X, e.g. id(X) in
  -- Ar(X): their cone cells are not built). The cone's side condition
  -- (`okBelowK`) accepts an operation into a sort with such a source;
  -- the Λ's own side condition and the kernel's typing of the cone's
  -- argument context decide the rest.

  shN : Nat → Tm → Tm
  shN zero    t = t
  shN (suc n) t = shTm 0 (shN n t)

  -- A confirmed lim occurrence: its diagram and telescope.
  limOcc : Tm → Maybe (P.Ctx × Ctx)
  limOcc (bnd b zero Tel ⟨⟩) with lim? b
  ... | just Θ′ = if (b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′) then just (Θ′ , Tel) else nothing
  ... | nothing = nothing
  limOcc _ = nothing

  tagTm : Ty → Tm
  tagTm (arr _ t _) = t
  tagTm ⋆           = Cy.junk

  tagsOf : Ctx → List Tm
  tagsOf ε             = []
  tagsOf (Tel ▸[ _ ] A) = tagsOf Tel ++ (tagTm A ∷ [])

  telOf : Tm → Ctx
  telOf (bnd _ _ Tel _) = Tel
  telOf _               = ε

  -- Lowering by one binder (the inverse of shTm on terms that do not
  -- mention the binder's own variables, bvar c _).
  mutual
    lowTm : Nat → Tm → Tm
    lowTm c (var i)       = var i
    lowTm c (bvar e j)    = if e <ℕ c then bvar e j else bvar (e ∸ 1) j
    lowTm c (coh Γ A σ)   = coh Γ A (lowSub c σ)
    lowTm c (cst k)       = cst k
    lowTm c (bnd b y Δ σ) = bnd b y (lowTel (suc c) Δ) (lowSub c σ)

    lowTy : Nat → Ty → Ty
    lowTy c ⋆           = ⋆
    lowTy c (arr A t u) = arr (lowTy c A) (lowTm c t) (lowTm c u)

    lowTel : Nat → Ctx → Ctx
    lowTel c ε             = ε
    lowTel c (Δ ▸[ ms ] A) = lowTel c Δ ▸[ ms ] lowTy c A

    lowSub : Nat → Sub → Sub
    lowSub c ⟨⟩       = ⟨⟩
    lowSub c (σ ,ₛ t) = lowSub c σ ,ₛ lowTm c t

  dropθ : Ctx → Ctx
  dropθ (Δ ▸[ _ ] _) = Δ
  dropθ ε            = ε

  resC : Tm → Tm
  resC (bnd _ _ (_ ▸[ _ ] arr _ c _) _) = c
  resC _                                 = Cy.junk

  isNilL : List Tm → Bool
  isNilL [] = true
  isNilL _  = false

  -- ⟪xs⟫ with ⟪x⟫ := x (BrepMM's lstT).
  lstK : List Tm → Tm
  lstK (x ∷ []) = x
  lstK xs       = bnd (lstB (lengthL xs)) 0 ε ⟪ xs ⟫

  -- A cotensor's evaluation inputs: (P, P\S) or (S/P, P).
  lstK2 : Bool → Tm → Tm → Tm
  lstK2 true  p r = lstK (p ∷ r ∷ [])
  lstK2 false p r = lstK (r ∷ p ∷ [])

  -- A confirmed colimit (∀ at pt): its telescope Δ′ ▸ tag ⋆ Y.
  muOcc : Tm → Maybe Ctx
  muOcc (bnd b zero Tel ⟨⟩) with lim? b
  ... | just Θ′ = if ((b ==B inj (brep kAll Θ′)) ∧ isPt Θ′) ∧ muShape Tel then just Tel else nothing
    where
    muShape : Ctx → Bool
    muShape (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero zero)) = 1 <ℕ suc (len Δ′)
    muShape _ = false
  ... | nothing = nothing
  muOcc _ = nothing

  -- An entry of a binder's telescope with the binder's sort (bvar 0 0)
  -- replaced by M, moved out of the binder (M is outside it).
  instY : Tm → Tm → Tm
  instY M w = lowTm 0 (opTm 0 (⟨⟩ ,ₛ shTm 0 M) w)

  -- The generic model of a binder: bvar 0 0, …, bvar 0 (k - 1).
  bvSub : Nat → Sub
  bvSub zero    = ⟨⟩
  bvSub (suc k) = bvSub k ,ₛ bvar 0 k

  -- id(x), and the unitors ru(f) : f ; id(y) ⇒ f, ru'(f) : f ⇒ f ; id(y)
  -- (the native canonical heads).
  srcId : Tm → Tm
  srcId x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

  srcRuΘ : Ctx
  srcRuΘ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  srcRuF : Tm
  srcRuF = comp (var 2) (arr ⋆ (var 0) (var 1)) (var 1) (srcId (var 1))

  srcRu srcRu′ : Tm → Tm → Tm → Tm
  srcRu  x y f = coh srcRuΘ (arr (arr ⋆ (var 0) (var 1)) srcRuF (var 2)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)
  srcRu′ x y f = coh srcRuΘ (arr (arr ⋆ (var 0) (var 1)) (var 2) srcRuF) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)

  srcIdArg : Tm → Maybe Tm
  srcIdArg (coh Γ A (⟨⟩ ,ₛ x)) = if coh Γ A ⟨⟩ ≈Tm coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) ⟨⟩ then just x else nothing
  srcIdArg _ = nothing

  -- The identity of a sort at depth d.
  srcIdOfSort : Nat → Nat → Tm → Bool
  srcIdOfSort d m t with srcIdArg t
  ... | just x  = isSortAt d m x
  ... | nothing = false

  -- A confirmed list: its items.
  lstOcc : Tm → Maybe Sub
  lstOcc (bnd b zero ε ts) with lst? b
  ... | just k = if b ==B lstB k then just ts else nothing
  ... | nothing = nothing
  lstOcc _ = nothing

  -- A confirmed cotensor: left or right, P and S.
  resOcc : Tm → Maybe (Bool × (Tm × Tm))
  resOcc (bnd b zero ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) ⟨⟩) with res? b
  ... | just l = if b ==B resAllB l then just (l , (p , c)) else nothing
  ... | nothing = nothing
  resOcc _ = nothing

  subList : Sub → List Tm
  subList ⟨⟩       = []
  subList (ts ,ₛ t) = subList ts ++ (t ∷ [])

  -- The class with an action (`actOK`, the native one, S77(m)): an
  -- object component or item is a sort, free of Δ, or again such a
  -- source; a limit's other components are free of Δ (the native
  -- checker refuses arrows that mention X); a colimit's entries other
  -- than its sort are operations into Y whose sources are in the class
  -- both in X and, where they mention Y, in Y (the action on Y is the
  -- recursion into the generic model); a cotensor's P is free of Δ.
  mutual
    actOK : Nat → Nat → Tm → Bool
    actOK d m S@(bnd b zero Tel ⟨⟩) =
      ((is-just (limOcc S) ∧ actTel d m Tel) ∨ (is-just (muOcc S) ∧ muActOK d m Tel)) ∨ resActOK d m S
    actOK d m _                     = false

    actTel : Nat → Nat → Ctx → Bool
    actTel d m ε                                = true
    actTel d m (Tel ▸[ _ ] arr ⋆ t _)           = actTel d m Tel ∧ itemOK (suc d) m t
    actTel d m (Tel ▸[ _ ] arr (arr _ _ _) t _) = actTel d m Tel ∧ (not (mTm (suc d) t) ∨ srcIdOfSort (suc d) m t)
    actTel d m (Tel ▸[ _ ] ⋆)                   = false

    itemOK : Nat → Nat → Tm → Bool
    itemOK d m t = (isSortAt d m t ∨ not (mTm d t)) ∨ actOK d m t

    muActOK : Nat → Nat → Ctx → Bool
    muActOK d m (Δ′ ▸[ _ ] _) = muEntsOK d m Δ′
    muActOK d m ε             = false

    muEntsOK : Nat → Nat → Ctx → Bool
    muEntsOK d m ε                                    = false
    muEntsOK d m (ε ▸[ _ ] ⋆)                         = true
    muEntsOK d m ((_ ▸[ _ ] _) ▸[ _ ] ⋆)              = false
    muEntsOK d m (Δ′ ▸[ _ ] arr ⋆ w (bvar zero zero)) =
      muEntsOK d m Δ′ ∧ ((itemOK (suc d) m w ∨ lstOK (suc d) m w) ∧ (not (mTm 0 w) ∨ itemOK 0 1 w))
    muEntsOK d m (Δ′ ▸[ _ ] _)                        = false

    lstOK : Nat → Nat → Tm → Bool
    lstOK d m t@(bnd _ zero ε ts) = is-just (lstOcc t) ∧ itemsOK d m ts
    lstOK d m _                    = false

    itemsOK : Nat → Nat → Sub → Bool
    itemsOK d m ⟨⟩        = true
    itemsOK d m (ts ,ₛ t) = itemsOK d m ts ∧ itemOK d m t

    resActOK : Nat → Nat → Tm → Bool
    resActOK d m S@(bnd _ zero ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) ⟨⟩) =
      is-just (resOcc S) ∧ (not (mTm (suc d) p) ∧ (isSortAt (suc d) m c ∨ actOK (suc d) m c))
    resActOK d m _ = false

  -- actTm D d S S⁻ S⁺: S at depth d (its components see Δ as bvar (d+1)),
  -- S⁻ and S⁺ its two copies (opened by D's mm and mp); the result is
  -- S(h) : S⁻ → S⁺ at depth d. As the native `src_action` builds it:
  --
  --   lim    Λ_{S⁻}(c_j)_j over Θ′, c_j = π_j ; T(h), or π_j if T is free of Δ;
  --   colim  rec(M⁻; M⁺, m_j) with m_j = S_j(h) ; o_j, or o_j when S_j
  --          is free of Δ, o_j = Λ_{M⁺}(g_j) M⁺'s generic operation j;
  --          for a list S_j the composite is the native mcomp: the slot
  --          actions ⟪L, T(h), R⟫ item by item, left to right;
  --   P\S    cut_ℓ(ev_ℓ ; S(h)), and S/P with the right row.
  mutual
    actN : Nat → Datum → Nat → Tm → Tm → Tm → Tm
    actN zero D d S S⁻ S⁺ = Cy.junk
    actN (suc n) D d S@(bnd b zero Tel ⟨⟩) S⁻ S⁺ with limOcc S | muOcc S | resOcc S
    ... | just (Θ′ , _) | _ | _ =
      bnd (inj (brep kLam Θ′)) 0 (tagAll (telOf S⁺ ▸ tag ⋆ W) bs) ⟨⟩
      where
      W : Tm
      W = shTm 0 S⁻
      bs : List (Ty × Tm)
      bs = actBodies n D d Θ′ W (telOf W) (tagsOf (telOf S⁺)) Tel (telOf S⁻) (telOf S⁺)
      tagAll : Ctx → List (Ty × Tm) → Ctx
      tagAll T []             = T
      tagAll T ((A , c) ∷ cs) = tagAll (T ▸ tag A c) cs
    ... | nothing | just _ | _ = muAct n D d S⁺ Tel (telOf S⁻) (telOf S⁺)
    ... | nothing | nothing | just (l , _) = resAct n D d l Tel S⁻ S⁺
    ... | nothing | nothing | nothing = Cy.junk
    actN (suc n) D d _ S⁻ S⁺ = Cy.junk

    muAct : Nat → Datum → Nat → Tm → Ctx → Ctx → Ctx → Tm
    muAct n D d S⁺ (Δ ▸[ _ ] _) T⁻ T⁺ =
      bnd (inj (brep kLeg pt)) 0 T⁻ (muModel n D d S⁺ T⁺ Δ (dropθ T⁻) (dropθ T⁺))
    muAct n D d S⁺ ε T⁻ T⁺ = Cy.junk

    resAct : Nat → Datum → Nat → Bool → Ctx → Tm → Tm → Tm
    resAct n D d l ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) S⁻ S⁺ =
      bnd (resLamB l) 0 ((((ε ▸ tag ⋆ p) ▸ tag ⋆ c⁺) ▸ tag ⋆ R) ▸ tag (arr ⋆ (lstK2 l p R) c⁺) bt) ⟨⟩
      where
      -- c⁻, c⁺ and p sit one binder deep; S⁻ is moved in (R)
      c⁻ c⁺ R : Tm
      c⁻ = resC S⁻
      c⁺ = resC S⁺
      R  = shTm 0 S⁻
      ev : Tm
      ev = bnd (resLegB l) 0 ((ε ▸ tag ⋆ (shTm 0 p)) ▸ tag ⋆ (shTm 0 c⁻)) ⟨⟩
      bt : Tm
      bt = comp ev (arr ⋆ (lstK2 l p R) c⁻) c⁺ (itemAct n D (suc d) c c⁻ c⁺)
    resAct n D d l _ S⁻ S⁺ = Cy.junk

    actBodies : Nat → Datum → Nat → P.Ctx → Tm → Ctx → List Tm → Ctx → Ctx → Ctx → List (Ty × Tm)
    actBodies n D d Θ′ W L⁻ θs⁺ (Tel ▸[ _ ] A) (T₁ ▸[ _ ] A₁) (T₃ ▸[ _ ] A₃) =
      bs ++ ((cellTy Θ′ (len Tel) (θs⁺ ++ (W ∷ mapL snd bs)) , actCell n D d Θ′ L⁻ (len Tel) W π A (tagTm A₁) (tagTm A₃)) ∷ [])
      where
      bs : List (Ty × Tm)
      bs = actBodies n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃
      π : Tm
      π = bnd (inj (brep kLeg Θ′)) (len Tel) L⁻ ⟨⟩
    actBodies n D d Θ′ W L⁻ θs⁺ _ _ _ = []

    actCell : Nat → Datum → Nat → P.Ctx → Ctx → Nat → Tm → Tm → Ty → Tm → Tm → Tm
    actCell n D d Θ′ L⁻ g W π (arr ⋆ t _) t⁻ t⁺ =
      if mTm (suc d) t then comp π (arr ⋆ W t⁻) t⁺ (itemAct n D (suc d) t t⁻ t⁺) else π
    actCell n D d Θ′ L⁻ g W π (arr (arr _ _ _) t _) t⁻ t⁺ =
      if mTm (suc d) t then idCell n D d Θ′ L⁻ g W π t t⁻ t⁺ else π
    actCell n D d Θ′ L⁻ g W π _ t⁻ t⁺ = π

    -- At a diagram arrow f : x → y that is the identity of a sort, with
    -- π_f : π_y ⇒ π_x ; id(C) and h the sort's component (native
    -- `src_action`): ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru'(π_x ; h), the
    -- whiskers rwT 0 1 and the vertical composites rwT 1 0.
    idCell : Nat → Datum → Nat → P.Ctx → Ctx → Nat → Tm → Tm → Tm → Tm → Tm → Tm
    idCell n D d Θ′ L⁻ g W π t t⁻ t⁺ with P.lookup Θ′ g | srcIdArg t | srcIdArg t⁻ | srcIdArg t⁺
    ... | just (P.arr P.⋆ (P.var xi) (P.var yi)) | just c | just c⁻ | just c⁺ =
      Cy.rwT 1 0 s12 (arr (arr ⋆ W c⁺) (comp πy (arr ⋆ W c⁻) c⁺ h) pxh) (comp pxh (arr ⋆ W c⁺) c⁺ (srcId c⁺)) s3
      where
      h πx πy pxid pxh s1 s2 s3 s12 : Tm
      h    = itemAct n D (suc d) c c⁻ c⁺
      πx   = bnd (inj (brep kLeg Θ′)) xi L⁻ ⟨⟩
      πy   = bnd (inj (brep kLeg Θ′)) yi L⁻ ⟨⟩
      pxid = comp πx (arr ⋆ W c⁻) c⁻ (srcId c⁻)
      pxh  = comp πx (arr ⋆ W c⁻) c⁺ h
      s1   = Cy.rwT 0 1 π (arr (arr ⋆ W c⁻) πy pxid) c⁺ h
      s2   = Cy.rwT 0 1 (srcRu W c⁻ πx) (arr (arr ⋆ W c⁻) pxid πx) c⁺ h
      s3   = srcRu′ W c⁺ pxh
      s12  = Cy.rwT 1 0 s1 (arr (arr ⋆ W c⁺) (comp πy (arr ⋆ W c⁻) c⁺ h) (comp pxid (arr ⋆ W c⁻) c⁺ h)) pxh s2
    ... | _ | _ | _ | _ = Cy.junk

    -- The action of an item t at depth d (X = bvar d k): h_k at a sort,
    -- else the source's action.
    itemAct : Nat → Datum → Nat → Tm → Tm → Tm → Tm
    itemAct n D d (bvar e k) t⁻ t⁺ = if e ==ℕ d then shN d (Datum.th D k) else Cy.junk
    itemAct n D d t@(bnd _ _ _ _) t⁻ t⁺ = actN n D d t t⁻ t⁺
    itemAct n D d _ t⁻ t⁺ = Cy.junk

    -- The model of rec(M⁻; M⁺, …): one entry per operation of Δ′
    -- (entries after the sort; op j is the generic bvar 0 j). As the
    -- native `src_action_mu`: m_j = S_j(h, M⁺) ; o_j with
    -- o_j = Λ_{M⁺}(S_j(D, rec) ; g_j) over the source S_j(D, M⁺), where
    -- rec : M⁺ → Y is the leg at M⁺'s generic model (S_j(D, rec) and the
    -- composite are omitted when S_j does not mention Y).
    muModel : Nat → Datum → Nat → Tm → Ctx → Ctx → Ctx → Ctx → Sub
    muModel n D d M⁺ T⁺ (Δ ▸[ _ ] arr ⋆ w _) (Δ⁻ ▸[ _ ] arr ⋆ w⁻ _) (Δ⁺ ▸[ _ ] arr ⋆ w⁺ _) =
      muModel n D d M⁺ T⁺ Δ Δ⁻ Δ⁺ ,ₛ mj
      where
      -- o's source, Y := M⁺, inside o's binder
      wi : Tm
      wi = shTm 0 (instY M⁺ w⁺)
      -- the recursion into the generic model, and the action on Y
      ry : Tm
      ry = bnd (inj (brep kLeg pt)) 0 (shTel 1 T⁺) (bvSub (len (dropθ T⁺)))
      bo : Tm
      bo = if mTm 0 w⁺
           then comp (itemAct n (datum ⟨⟩ ⟨⟩ (λ _ → false) (λ _ → ry)) 0 w⁺ wi w⁺) (arr ⋆ wi w⁺) (bvar 0 0) (bvar 0 (len Δ))
           else bvar 0 (len Δ)
      o : Tm
      o = bnd (inj (brep kLam pt)) 0 ((T⁺ ▸ tag ⋆ wi) ▸ tag (arr ⋆ wi (bvar 0 0)) bo) ⟨⟩
      -- the source with Y := M⁺, moved out of the binder to depth d; in
      -- the abstract source (read only for where Δ occurs) Y goes to a
      -- closed term instead, since M⁺ mentions the cone's targets, which
      -- sit at Δ's own level
      v v⁻ v⁺ : Tm
      v  = instY Cy.junk w
      v⁻ = instY M⁺ w⁻
      v⁺ = instY M⁺ w⁺
      mj : Tm
      mj with lstOcc v | lstOcc v⁻ | lstOcc v⁺
      ... | just ts | just ts⁻ | just ts⁺ =
        if mTm d v then slotChain n D d M⁺ (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) [] o else o
      ... | _ | _ | _ = if mTm d v then comp (itemAct n D d v v⁻ v⁺) (arr ⋆ v⁻ v⁺) M⁺ o else o
    muModel n D d M⁺ T⁺ _ _ _ = ⟨⟩ ,ₛ M⁺

    -- mcomp(o; f₁, …): l the items done (source side), fs⁺ all items of
    -- o's source list; at an item mentioning Δ, ⟪l, T(h), r⟫ ; cur.
    slotChain : Nat → Datum → Nat → Tm → List Tm → List Tm → List Tm → List Tm → List Tm → Tm → Tm
    slotChain n D d Z (t ∷ ts) (t⁻ ∷ ts⁻) (t⁺ ∷ ts⁺) fs⁺ l cur =
      if mTm d t
      then slotChain n D d Z ts ts⁻ ts⁺ fs⁺ (l ++ (t⁻ ∷ [])) (comp act (arr ⋆ (lstK (l ++ (t⁻ ∷ []) ++ r)) (lstK (l ++ (t⁺ ∷ []) ++ r))) Z cur)
      else slotChain n D d Z ts ts⁻ ts⁺ fs⁺ (l ++ (t⁺ ∷ [])) cur
      where
      r : List Tm
      r = drop (suc (lengthL l)) fs⁺
      f : Tm
      f = itemAct n D d t t⁻ t⁺
      act : Tm
      act = if isNilL l ∧ isNilL r then f
            else bnd (slotB (lengthL l) 1 (lengthL r)) 0 ε ⟪ l ++ (t⁻ ∷ []) ++ (t⁺ ∷ []) ++ r ++ (f ∷ []) ⟫
    slotChain n D d Z _ _ _ fs⁺ l cur = cur

  -- With fuel the size of S (each call is on a proper part of S).
  actTm : Datum → Nat → Tm → Tm → Tm → Tm
  actTm D d S S⁻ S⁺ = actN (sizeTm S) D d S S⁻ S⁺

  -- An operation into a sort whose source is a limit mentioning Δ with
  -- an action.
  actEntry : Nat → Ty → Bool
  actEntry ns (arr ⋆ S T) = (isSortAt 0 ns T ∧ mTm 0 S) ∧ (actOK 0 ns S ∨ lstOK 0 ns S)
  actEntry ns _           = false

  -- INIT's cylinder type, with S(h) at such an operation.
  cylTyK : Nat → Datum → Tm → Ty → Ty
  cylTyK ns D t A =
    if actEntry ns A then arr (Cy.TP D 1 A) (Cy.aT D t A) (bK A) else cylTy D t A
    where
    -- at a multimap operation (S₁, …, S_k ▸ X), i.e. a list source
    -- (S77(p)), the native mcomp(τ; S₁(h), …, S_k(h)): the slot actions
    -- item by item, as in a colimit source's list (`slotChain`)
    bK : Ty → Tm
    bK (arr ⋆ S T) with lstOcc S | lstOcc (opTm 0 (Datum.mm D) S) | lstOcc (opTm 0 (Datum.mp D) S)
    ... | just ts | just ts⁻ | just ts⁺ =
      slotChain (sizeTm S) D 0 (opTm 0 (Datum.mp D) T) (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) []
                (opTm 0 (Datum.mp D) t)
    ... | _ | _ | _ =
      Cy.lwI 0 1 (actTm D 0 S (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) S))
             (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) t) (opTy 0 (Datum.mp D) A) true
    bK _ = Cy.junk

  -- `okBelow`, or an operation with a limit source and its action.
  okBelowK : Nat → Nat → Ctx → Bool
  okBelowK ns m ε            = true
  okBelowK ns m (Δ ▸[ _ ] A) = okBelowK ns m Δ ∧ (not (len Δ <ℕ m) ∨ (goodTy allSel A ∨ actEntry ns A))

  -- θ's tags have the types of Θ's entries, and objects go to sorts or
  -- to objects free of Δ.
  θobjOK : Nat → P.Ty → Tm → Bool
  θobjOK ns P.⋆           t = tgtOK ns t
  θobjOK ns (P.arr _ _ _) t = true

  θOKgo : P.Ctx → Nat → List Tm → Nat → List Ty → Bool
  θOKgo Θ ns θs i []       = true
  θOKgo Θ ns θs i (A ∷ As) with P.lookup Θ i | nth i θs
  ... | just B₀ | just t =
    (A ≈Ty (peTy B₀ [ ⟪ take i θs ⟫ ]ty)) ∧ θobjOK ns B₀ t ∧ θOKgo Θ ns θs (suc i) As
  ... | _ | _ = false

  θOK : P.Ctx → Nat → List Tm → List Ty → Bool
  θOK Θ ns θs θA = θOKgo Θ ns θs 0 θA

  -- The body tags of Λ / β at a general Θ: cell g has type
  -- cellTy Θ g [θ, W, c_0, …, c_{g-1}].
  bodyOKgo : P.Ctx → List Tm → Tm → Nat → List Tm → List (Ty × Tm) → Bool
  bodyOKgo Θ θs W g cs []             = true
  bodyOKgo Θ θs W g cs ((A , c) ∷ bs) =
    (A ≈Ty cellTy Θ g (θs ++ (W ∷ cs))) ∧ bodyOKgo Θ θs W (suc g) (cs ++ (c ∷ [])) bs

  bodyOK : P.Ctx → List Tm → Tm → List (Ty × Tm) → Bool
  bodyOK Θ θs W bs = bodyOKgo Θ θs W 0 [] bs

  -- W is an object over Γ alone.
  wOK : Nat → (Ty × Tm) → Bool
  wOK m (A , W) = (A ≈Ty ⋆) ∧ not (mTm 0 W)

  brHeadOr : List Tm → Tm
  brHeadOr []      = var 0
  brHeadOr (t ∷ _) = t

  kLamOK : P.Ctx → Nat → Parts → List (Ty × Tm) → Bool
  kLamOK Θ y p (w ∷ (A , c) ∷ []) =
    (y ==ℕ 0) ∧ wOK (Parts.m p) w ∧
    (if isPt Θ then (base1 A ≈Ty arr ⋆ (snd w) (brHeadOr (Parts.θs p))) ∧ not (A ≈Ty ⋆)
     else bodyOK Θ (Parts.θs p) (snd w) ((A , c) ∷ []))
  kLamOK Θ y p (w ∷ bs) = (y ==ℕ 0) ∧ not (isPt Θ) ∧ wOK (Parts.m p) w ∧ bodyOK Θ (Parts.θs p) (snd w) bs
  kLamOK Θ y p []       = false

  kBetaOK : Nat → Nat → List (Ty × Tm) → List Tm → Bool
  kBetaOK y m (w ∷ (A , c) ∷ []) (T′ ∷ []) =
    (y ==ℕ 0) ∧ wOK m w ∧ (base1 A ≈Ty arr ⋆ (snd w) T′) ∧ not (A ≈Ty ⋆)
  kBetaOK y m _ _ = false

  -- a map W → ∀Δ.Φ, or a 2-cell between two such (η on cells)
  kMapOrCell : Tm → Tm → Ty → Bool
  kMapOrCell W all′ (arr (arr ⋆ a b) _ _) = (arr ⋆ a b) ≈Ty arr ⋆ W all′
  kMapOrCell W all′ B = B ≈Ty arr ⋆ W all′

  kEtaOK : P.Ctx → Nat → Parts → List (Ty × Tm) → Bool
  kEtaOK Θ y p (w ∷ (A , f) ∷ []) =
    (y ==ℕ 0) ∧ wOK (Parts.m p) w ∧ kMapOrCell (snd w) (allTm Θ (Parts.Tθ p)) A ∧ not (mTm 0 f)
  kEtaOK Θ y p _ = false

  -- A diagram of dimension ≤ 1 (objects and arrows between objects).
  low1 : P.Ctx → Bool
  low1 P.ε                                    = true
  low1 (Θ P.▸ P.⋆)                            = low1 Θ
  low1 (Θ P.▸ P.arr P.⋆ (P.var _) (P.var _))  = low1 Θ
  low1 (Θ P.▸ _)                              = false

  -- η at a limit (Θ ≠ pt, Δ empty, dimension ≤ 1, a map only).
  kEtaLimOK : P.Ctx → Nat → Parts → List (Ty × Tm) → Bool
  kEtaLimOK Θ y p (w ∷ (A , f) ∷ []) =
    (y ==ℕ 0) ∧ (Parts.m p ==ℕ 0) ∧ low1 Θ ∧ wOK (Parts.m p) w ∧
    (A ≈Ty arr ⋆ (snd w) (allTm Θ (Parts.Tθ p))) ∧ not (mTm 0 f)
  kEtaLimOK Θ y p _ = false

  -- β at a limit (Θ ≠ pt, Δ empty, dimension ≤ 1): y is the component,
  -- and the telescope is Λ's (all bodies).
  kBetaLimOK : P.Ctx → Nat → Parts → Bool
  kBetaLimOK Θ y p =
    (Parts.m p ==ℕ 0) ∧ low1 Θ ∧ (y <ℕ ncells Θ) ∧ kLamOK Θ 0 p (Parts.rest p)

  tagsAll : Ctx → List (Ty × Tm) → Ctx
  tagsAll T []             = T
  tagsAll T ((A , c) ∷ cs) = tagsAll (T ▸ tag A c) cs

  nthOr : Nat → List Tm → Tm
  nthOr i       []       = Cy.junk
  nthOr zero    (t ∷ _)  = t
  nthOr (suc i) (_ ∷ ts) = nthOr i ts

  vix : P.Tm → Maybe Nat
  vix (P.var x) = just x
  vix _         = nothing

  -- Λ on cells over a limit (Θ ≠ pt, Δ empty, dimension ≤ 1; S77(e)):
  -- bodies c (a cone), c′ (a cone) and one component m_j per cell,
  --
  --   object j          m_j : c_j ⇒ c′_j
  --   arrow j : x → z   m_j : c_j ∗ (m_x ▹ θ_j) ⇒ m_z ∗ c′_j,
  --
  -- as the native checker types them (comp₁ = rwT 1 0, whiskR = rwT 0 1).
  module CellLam (Θ : P.Ctx) (θs : List Tm) (W : Tm) (c1 c2 ms : List Tm) where
    θ a b m : Nat → Tm
    θ i = nthOr i θs
    a i = nthOr i c1
    b i = nthOr i c2
    m i = nthOr i ms

    modArr : Nat → Maybe Nat → Maybe Nat → Ty
    modArr j (just x) (just z) = arr tl l r
      where
      cxθ c′xθ wr l r : Tm
      cxθ  = comp (a x) (arr ⋆ W (θ x)) (θ z) (θ j)
      c′xθ = comp (b x) (arr ⋆ W (θ x)) (θ z) (θ j)
      wr   = Cy.rwT 0 1 (m x) (arr (arr ⋆ W (θ x)) (a x) (b x)) (θ z) (θ j)
      l    = Cy.rwT 1 0 (a j) (arr (arr ⋆ W (θ z)) (a z) cxθ) c′xθ wr
      r    = Cy.rwT 1 0 (m z) (arr (arr ⋆ W (θ z)) (a z) (b z)) c′xθ (b j)
      tl : Ty
      tl   = arr (arr ⋆ W (θ z)) (a z) c′xθ
    modArr j _ _ = ⋆

    modTy : Nat → Maybe P.Ty → Ty
    modTy j (just P.⋆)                = arr (arr ⋆ W (θ j)) (a j) (b j)
    modTy j (just (P.arr P.⋆ s t))    = modArr j (vix s) (vix t)
    modTy j (just (P.arr (P.arr _ _ _) _ _)) = ⋆
    modTy j nothing                   = ⋆

    modOKgo : Nat → List (Ty × Tm) → Bool
    modOKgo j []             = true
    modOKgo j ((A , _) ∷ rs) = (A ≈Ty modTy j (P.lookup Θ j)) ∧ modOKgo (suc j) rs

  -- the three blocks of a Λ-on-cells telescope's bodies
  blk1 blk2 blk3 : Nat → List (Ty × Tm) → List (Ty × Tm)
  blk1 n bs = take n bs
  blk2 n bs = take n (drop n bs)
  blk3 n bs = drop n (drop n bs)

  kLamCOK : P.Ctx → Nat → Parts → List (Ty × Tm) → Bool
  kLamCOK Θ y p (w ∷ bs) =
    (y ==ℕ 0) ∧ not (isPt Θ) ∧ (Parts.m p ==ℕ 0) ∧ low1 Θ ∧ wOK (Parts.m p) w ∧
    bodyOK Θ (Parts.θs p) (snd w) (blk1 n bs) ∧ bodyOK Θ (Parts.θs p) (snd w) (blk2 n bs) ∧
    CellLam.modOKgo Θ (Parts.θs p) (snd w) (mapL snd (blk1 n bs)) (mapL snd (blk2 n bs)) (mapL snd (blk3 n bs)) 0 (blk3 n bs)
    where n = ncells Θ
  kLamCOK Θ y p [] = false

  -- β on cells over a limit at an object entry y (S77(e)): Λ on cells'
  -- telescope, the component as the index.
  isObjAt : Maybe P.Ty → Bool
  isObjAt (just P.⋆) = true
  isObjAt _          = false

  kBetaCOK : P.Ctx → Nat → Parts → Bool
  kBetaCOK Θ y p = (y <ℕ ncells Θ) ∧ isObjAt (P.lookup Θ y) ∧ kLamCOK Θ 0 p (Parts.rest p)

  -- Λ on cells at pt for arbitrary parallel maps (the derived-η repair,
  -- notes/comparison-triangles.md): tags W, u, u′ (maps W → ∀Δ.Φ over Γ
  -- alone) and a body α : u ; π ⇒ u′ ; π over Γ, Δ (π at the generic
  -- model). Λα : u ⇒ u′ (kLamU); its comparison Λα ▹ π ⇛ α (kBetaU) at
  -- the generic model, inv (Kernel marks it); its reverse is (DES)'s
  -- inverse, not a primitive. η_f is Λ of β_{f;π}, and the β–η triangle
  -- is that comparison (`etaD`, `triD` below). Only at pt (any Δ) and
  -- for map ends; limits (Θ ≠ pt) and cell ends are not covered here.
  lamUBody : Tm → Tm → Tm → Tm → Tm → Tm → Ty
  lamUBody W all′ T′ πσ u u′ = arr (arr ⋆ W T′) (comp u (arr ⋆ W all′) T′ πσ) (comp u′ (arr ⋆ W all′) T′ πσ)

  -- The derived η at f : W → ∀Δ.Φ (Tθ = Δ ⧺ θ-tag, m = len Δ, T′ = θ):
  -- Λ on cells of β_{f;π} : Λ(f;π) ; π ⇒ f ; π, from u := Λ(f;π) to
  -- f; its type is η's (kEta's result at a map). The β–η triangle is
  -- its comparison at the generic model, `triD` (its reverse is (DES)'s).
  etaDTel : Ctx → Nat → Tm → Tm → Tm → Ctx
  etaDTel Tθ m T′ W f =
    Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W all′) u ▸ tag (arr ⋆ W all′) f ▸ tag (lamUBody W all′ T′ πσ u f) βb
    where
    all′ = allTm pt Tθ
    πσ   = legTm pt Tθ 0 (bvPre m)
    body = comp f (arr ⋆ W all′) T′ πσ
    u    = lamOf Tθ W (arr ⋆ W T′) body
    βb   = bnd (inj (brep kBeta pt)) 0 (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) body) (bvPre m)

  etaD : Ctx → Nat → Tm → Tm → Tm → Tm
  etaD Tθ m T′ W f = bnd (inj (brep kLamU pt)) 0 (etaDTel Tθ m T′ W f) ⟨⟩

  triD : Ctx → Nat → Tm → Tm → Tm → Sub → Tm
  triD Tθ m T′ W f σ = bnd (inj (brep kBetaU pt)) 0 (etaDTel Tθ m T′ W f) σ

  kLamUOK : P.Ctx → Nat → Nat → Ctx → List (Ty × Tm) → List Tm → Bool
  kLamUOK Θ y m Tθ (w ∷ (Au , u) ∷ (Au′ , u′) ∷ (Aα , α) ∷ []) (T′ ∷ []) =
    (y ==ℕ 0) ∧ wOK m w ∧ (Au ≈Ty arr ⋆ (snd w) (allTm Θ Tθ)) ∧ (Au′ ≈Ty arr ⋆ (snd w) (allTm Θ Tθ)) ∧
    not (mTm 0 u) ∧ not (mTm 0 u′) ∧
    (Aα ≈Ty lamUBody (snd w) (allTm Θ Tθ) T′ (legTm Θ Tθ 0 (bvPre m)) u u′)
  kLamUOK Θ y m Tθ _ _ = false

  kindOK : Kind → P.Ctx → Nat → Parts → Bool
  kindOK kAll   Θ y p = y ==ℕ 0
  kindOK kLeg   Θ y p = y <ℕ ncells Θ
  kindOK kLam   Θ y p = kLamOK Θ y p (Parts.rest p)
  kindOK kBeta  Θ y p = if isPt Θ then kBetaOK y (Parts.m p) (Parts.rest p) (Parts.θs p) else kBetaLimOK Θ y p
  kindOK kBetaI Θ y p = kindOK kBeta Θ y p
  kindOK kEta   Θ y p =
    (isPt Θ ∧ kEtaOK Θ y p (Parts.rest p)) ∨ (not (isPt Θ) ∧ kEtaLimOK Θ y p (Parts.rest p))
  kindOK kEtaI  Θ y p = kindOK kEta Θ y p
  kindOK kCone  Θ y p = isPt Θ ∧ (y ==ℕ 0) ∧ okBelowK (sorts (Parts.Δ p)) (Parts.m p) (Parts.Δ p)
  kindOK kConeI Θ y p = kindOK kCone Θ y p
  kindOK kLamC  Θ y p = kLamCOK Θ y p (Parts.rest p)
  kindOK kBetaC  Θ y p = kBetaCOK Θ y p
  kindOK kBetaCI Θ y p = kBetaCOK Θ y p
  kindOK kLamU   Θ y p = isPt Θ ∧ kLamUOK Θ y (Parts.m p) (Parts.Tθ p) (Parts.rest p) (Parts.θs p)
  kindOK kBetaU  Θ y p = kindOK kLamU Θ y p

  side : BF → Nat → Ctx → Bool
  side (brep k Θ) y Tel with parts k Θ Tel
  ... | nothing = false
  ... | just p  =
    shapeOK Θ ∧ boundOK (Parts.Δ p) ∧
    allL (bbTag (Parts.m p)) (Parts.tags p) ∧
    θOK Θ (sorts (Parts.Δ p)) (Parts.θs p) (Parts.θA p) ∧
    kindOK k Θ y p

  ----------------------------------------------------------------------
  -- Model morphisms between two argument models σ (arguments 0 … m-1)
  -- and τ (m … 2m-1), components from 2m: INIT's cylinders with the
  -- two copies σ and τ.

  -- Δ with its own entries renamed to arguments m, m+1, ….
  shiftTel : Nat → Ctx → Ctx
  shiftTel m Δ = opTel 0 (bvFrom m m) Δ

  morD2 : Nat → Datum
  morD2 m = datum (bvPre m) (bvFrom m m) allSel (λ i → bvar 0 (m + m + i))

  morPre2 : Ctx → Nat → Ctx
  morPre2 Δ zero    = ε
  morPre2 Δ (suc k) = morPre2 Δ k ▸ cylTyK (sorts Δ) (morD2 (len Δ)) (bvar 0 k) (entryTy Δ k)

  ----------------------------------------------------------------------
  -- Arguments and result types.

  argsGo : Parts → Kind → Ctx
  argsGo p kLeg   = Parts.Δ p
  argsGo p kBeta  = Parts.Δ p
  argsGo p kBetaI = Parts.Δ p
  argsGo p kBetaU  = Parts.Δ p
  argsGo p kCone  = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)
  argsGo p kConeI = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)
  argsGo p _      = ε

  args : BF → Nat → Ctx → Ctx
  args (brep k Θ) y Tel with parts k Θ Tel
  ... | nothing = ε
  ... | just p  = argsGo p k

  -- The cone rule along *strong* model morphisms (spec §9.3, BREP-cone;
  -- seam K-I22): the same telescope with the inv mark premise on every
  -- structure cell, i.e. on the cylinder at each entry of Δ of positive
  -- dimension (the components at the sorts carry none). `args` above is
  -- the lax-general reading (any h), which the coherence and
  -- type-preservation developments use; the integrated kernel
  -- (CaTTExp.Kernel) uses `argsS`, as the spec and the native checker do.
  morMk : Ty → List Mark
  morMk ⋆           = []
  morMk (arr _ _ _) = minv ∷ []

  morPre2S : Ctx → Nat → Ctx
  morPre2S Δ zero    = ε
  morPre2S Δ (suc k) = morPre2S Δ k ▸[ morMk (entryTy Δ k) ] cylTyK (sorts Δ) (morD2 (len Δ)) (bvar 0 k) (entryTy Δ k)

  argsGoS : Parts → Kind → Ctx
  argsGoS p kCone  = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2S (Parts.Δ p) (Parts.m p)
  argsGoS p kConeI = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2S (Parts.Δ p) (Parts.m p)
  argsGoS p k      = argsGo p k

  argsS : BF → Nat → Ctx → Ctx
  argsS (brep k Θ) y Tel with parts k Θ Tel
  ... | nothing = ε
  ... | just p  = argsGoS p k

  -- The cone rule's type at the target T′.
  resCone : P.Ctx → Parts → Tm → Ty
  resCone Θ p T′ with srt (sorts (Parts.Δ p)) T′
  ... | just j  = arr (arr ⋆ (allTm Θ (Parts.Tθ p)) (opTm 0 (bvFrom m m) T′))
                      (comp (legTm Θ (Parts.Tθ p) 0 (bvPre m)) (arr ⋆ (allTm Θ (Parts.Tθ p)) T′)
                            (opTm 0 (bvFrom m m) T′) (bvar 0 (m + m + j)))
                      (legTm Θ (Parts.Tθ p) 0 (bvFrom m m))
    where m = Parts.m p
  ... | nothing = arr (arr ⋆ (allTm Θ (Parts.Tθ p)) T′) (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))
                      (legTm Θ (Parts.Tθ p) 0 (bvFrom (Parts.m p) (Parts.m p)))

  -- η on a 2-cell γ : f₀ ⇒ f₁ (f_i : W → ∀Δ.Φ over Γ): the cylinder
  -- of γ along η, Λ(γ ▹ π_X) ∗₁ η_{f₁} ⇛ η_{f₀} ∗₁ γ (fwd), or the
  -- reverse (η⁻ on cells is the same cell reversed).
  resEtaCell : P.Ctx → Ctx → Tm → Tm → Ty → Tm → Tm → Bool → Ty
  resEtaCell Θ Tθ πσ W (arr (arr ⋆ _ _) f₀ f₁) γ T′ d =
    if d then arr A₂ lhs rhs else arr A₂ rhs lhs
    where
    all′ = allTm Θ Tθ
    fπ : Tm → Tm
    fπ f = comp f (arr ⋆ W all′) T′ πσ
    Λfπ : Tm → Tm
    Λfπ f = lamOf Tθ W (arr ⋆ W T′) (fπ f)
    ηAt : Tm → Tm
    ηAt f = bnd (inj (brep kEta Θ)) 0 (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W all′) f) ⟨⟩
    γπ Λγπ : Tm
    γπ  = Cy.rwT 0 1 γ (arr (arr ⋆ W all′) f₀ f₁) T′ πσ
    Λγπ = lamOf Tθ W (arr (arr ⋆ W T′) (fπ f₀) (fπ f₁)) γπ
    A₂ : Ty
    A₂ = arr (arr ⋆ W all′) (Λfπ f₀) f₁
    lhs rhs : Tm
    lhs = Cy.rwT 1 0 Λγπ (arr (arr ⋆ W all′) (Λfπ f₀) (Λfπ f₁)) f₁ (ηAt f₁)
    rhs = Cy.rwT 1 0 (ηAt f₀) (arr (arr ⋆ W all′) (Λfπ f₀) f₀) f₁ γ
  resEtaCell _ _ _ _ _ _ _ _ = ⋆

  -- η at a limit over a diagram Θ of dimension ≤ 1 (Δ empty): Λ of the
  -- cone of f : W → ∀Θ, as the native checker builds it,
  --
  --   object g          c_g = f ; π_g
  --   arrow g : x → y   c_g = (f ◃ π_g) ∗₁ assoc′(f, π_x, θ_g)
  --                         : f ; π_y ⇒ (f ; π_x) ; θ_g,
  --
  -- with the native canonical heads whiskL and assoc′ (their contexts
  -- copied exactly, since heads are compared syntactically).
  etaWLΘ etaAsΘ : Ctx
  etaWLΘ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ arr ⋆ (var 1) (var 3)
             ▸ arr (arr ⋆ (var 1) (var 3)) (var 4) (var 5)
  etaAsΘ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)

  etaWLA etaAsA : Ty
  etaWLA = arr (arr ⋆ (var 0) (var 3)) (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4))
                                       (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 5))
  etaAsA = arr (arr ⋆ (var 0) (var 5))
               (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 5) (comp (var 4) (arr ⋆ (var 1) (var 3)) (var 5) (var 6)))
               (comp (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4)) (arr ⋆ (var 0) (var 3)) (var 5) (var 6))

  etaWL etaAs : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  etaWL x y f z g h α = coh etaWLΘ etaWLA (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g ,ₛ h ,ₛ α)
  etaAs x y f z g w h = coh etaAsΘ etaAsA (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g ,ₛ w ,ₛ h)


  module EtaLim (Θ : P.Ctx) (Tθ : Ctx) (θs : List Tm) (W f : Tm) where
    all′ : Tm
    all′ = allTm Θ Tθ

    π : Nat → Tm
    π g = legTm Θ Tθ g ⟨⟩

    θ : Nat → Tm
    θ g = nthOr g θs

    fπ : Nat → Tm
    fπ g = comp f (arr ⋆ W all′) (θ g) (π g)

    -- arrow g : x → y
    compVar : Nat → Maybe Nat → Maybe Nat → Tm
    compVar g (just x) (just y) =
      Cy.rwT 1 0 s1 (arr (arr ⋆ W (θ y)) (fπ y) (comp f (arr ⋆ W all′) (θ y) πxθ))
                 (comp (fπ x) (arr ⋆ W (θ x)) (θ y) (θ g)) s2
      where
      πxθ s1 s2 : Tm
      πxθ = comp (π x) (arr ⋆ all′ (θ x)) (θ y) (θ g)
      s1  = etaWL W all′ f (θ y) (π y) πxθ (π g)
      s2  = etaAs W all′ f (θ x) (π x) (θ y) (θ g)
    compVar g (just x) nothing  = Cy.junk
    compVar g nothing  _        = Cy.junk

    compArr : Nat → P.Ty → P.Tm → P.Tm → Tm
    compArr g P.⋆           s t = compVar g (vix s) (vix t)
    compArr g (P.arr _ _ _) s t = Cy.junk

    compAt : Nat → Maybe P.Ty → Tm
    compAt g (just P.⋆)           = fπ g
    compAt g (just (P.arr B s t)) = compArr g B s t
    compAt g nothing              = Cy.junk

    -- the bodies 0 … n-1, each tagged with cellTy Θ g [θ, W, c_0, …]
    bodies : Nat → List (Ty × Tm)
    bodies zero    = []
    bodies (suc g) = bs ++ ((cellTy Θ g (θs ++ (W ∷ mapL snd bs)) , compAt g (P.lookup Θ g)) ∷ [])
      where
      bs : List (Ty × Tm)
      bs = bodies g

    tagAll : Ctx → List (Ty × Tm) → Ctx
    tagAll T []             = T
    tagAll T ((A , c) ∷ cs) = tagAll (T ▸ tag A c) cs

    lam : Tm
    lam = bnd (inj (brep kLam Θ)) 0 (tagAll (Tθ ▸ tag ⋆ W) (bodies (P.len Θ))) ⟨⟩

  -- The native canonical head comp3₁ (ternary vertical composite of
  -- 2-cells), its context copied exactly.
  comp31Θ : Ctx
  comp31Θ = ε ▸ ⋆ ▸ ⋆ ▸ tk ▸ tk ▸ arr tk (var 2) (var 3) ▸ tk ▸ arr tk (var 3) (var 5) ▸ tk ▸ arr tk (var 5) (var 7)
    where tk = arr ⋆ (var 0) (var 1)
  comp31A : Ty
  comp31A = arr (arr ⋆ (var 0) (var 1)) (var 2) (var 7)
  comp31 : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  comp31 a b x y t z s w r = coh comp31Θ comp31A (⟨⟩ ,ₛ a ,ₛ b ,ₛ x ,ₛ y ,ₛ t ,ₛ z ,ₛ s ,ₛ w ,ₛ r)

  flipTy : Bool → Ty → Tm → Tm → Ty
  flipTy false A a b = arr A a b
  flipTy true  A a b = arr A b a

  -- β at a limit over a diagram Θ of dimension ≤ 1 (Δ empty), component
  -- g, bodies bs (Λ's telescope Tel), as the native checker builds it:
  --
  --   object g          β_g : Λc ; π_g ⇒ c_g
  --   arrow g : x → z   β_g : (Λc ◃ π_g) ∗ assoc′(Λc, π_x, θ_g) ∗ (β_x ▹ θ_g)
  --                         ⇒ β_z ∗ c_g
  --
  -- (ternary composite comp3₁, binary comp₁ = rwT 1 0, whiskR = rwT 0 1);
  -- β⁻ the reverse.
  module BetaLim (Θ : P.Ctx) (g : Nat) (Tel Tθ : Ctx) (θs : List Tm) (W : Tm) (bs : List (Ty × Tm)) where
    all′ : Tm
    all′ = allTm Θ Tθ

    π θ c : Nat → Tm
    π i = legTm Θ Tθ i ⟨⟩
    θ i = nthOr i θs
    c i = nthOr i (mapL snd bs)

    lam : Tm
    lam = bnd (inj (brep kLam Θ)) 0 Tel ⟨⟩

    βat Λπ : Nat → Tm
    βat i = bnd (inj (brep kBeta Θ)) i Tel ⟨⟩
    Λπ i  = comp lam (arr ⋆ W all′) (θ i) (π i)

    tyArr : Bool → Maybe Nat → Maybe Nat → Ty
    tyArr inv (just x) (just z) = flipTy inv bse l r
      where
      πxθ Λπxθ ΛπxTθ cxθ s1 s2 s3 l r : Tm
      πxθ   = comp (π x) (arr ⋆ all′ (θ x)) (θ z) (θ g)
      Λπxθ  = comp lam (arr ⋆ W all′) (θ z) πxθ
      ΛπxTθ = comp (Λπ x) (arr ⋆ W (θ x)) (θ z) (θ g)
      cxθ   = comp (c x) (arr ⋆ W (θ x)) (θ z) (θ g)
      s1    = etaWL W all′ lam (θ z) (π z) πxθ (π g)
      s2    = etaAs W all′ lam (θ x) (π x) (θ z) (θ g)
      s3    = Cy.rwT 0 1 (βat x) (arr (arr ⋆ W (θ x)) (Λπ x) (c x)) (θ z) (θ g)
      l     = comp31 W (θ z) (Λπ z) Λπxθ s1 ΛπxTθ s2 cxθ s3
      r     = Cy.rwT 1 0 (βat z) (arr (arr ⋆ W (θ z)) (Λπ z) (c z)) cxθ (c g)
      bse : Ty
      bse   = arr (arr ⋆ W (θ z)) (Λπ z) cxθ
    tyArr inv _ _ = ⋆

    tyAt : Bool → Maybe P.Ty → Ty
    tyAt inv (just P.⋆)                = flipTy inv (arr ⋆ W (θ g)) (Λπ g) (c g)
    tyAt inv (just (P.arr P.⋆ s t))    = tyArr inv (vix s) (vix t)
    tyAt inv (just (P.arr (P.arr _ _ _) _ _)) = ⋆
    tyAt inv nothing                   = ⋆

    ty : Bool → Ty
    ty inv = tyAt inv (P.lookup Θ g)

  -- β on cells over a limit at an object g, as the native checker builds
  -- it (spec §6.2's J2 comparison read through β):
  --
  --   (Λm ▹ π_g) ∗ β_{c′}(g)  ⇛  β_c(g) ∗ m_g,
  --
  -- β⁻ the reverse; Λm is Λ on cells (kLamC) over the same telescope,
  -- Λc, Λc′ and their β are over each cone's own telescope.
  module BetaCellLim (Θ : P.Ctx) (g : Nat) (Tel Tθ : Ctx) (θs : List Tm) (W : Tm) (bs : List (Ty × Tm)) where
    n : Nat
    n = ncells Θ
    all′ π θg c1g c2g mg : Tm
    all′ = allTm Θ Tθ
    π    = legTm Θ Tθ g ⟨⟩
    θg   = nthOr g θs
    c1g  = nthOr g (mapL snd (blk1 n bs))
    c2g  = nthOr g (mapL snd (blk2 n bs))
    mg   = nthOr g (mapL snd (blk3 n bs))
    T1 T2 : Ctx
    T1 = tagsAll (Tθ ▸ tag ⋆ W) (blk1 n bs)
    T2 = tagsAll (Tθ ▸ tag ⋆ W) (blk2 n bs)
    Λ1 Λ2 LC β1 β2 Λ1π Λ2π wr l r : Tm
    Λ1  = bnd (inj (brep kLam Θ)) 0 T1 ⟨⟩
    Λ2  = bnd (inj (brep kLam Θ)) 0 T2 ⟨⟩
    LC  = bnd (inj (brep kLamC Θ)) 0 Tel ⟨⟩
    β1  = bnd (inj (brep kBeta Θ)) g T1 ⟨⟩
    β2  = bnd (inj (brep kBeta Θ)) g T2 ⟨⟩
    Λ1π = comp Λ1 (arr ⋆ W all′) θg π
    Λ2π = comp Λ2 (arr ⋆ W all′) θg π
    wr  = Cy.rwT 0 1 LC (arr (arr ⋆ W all′) Λ1 Λ2) θg π
    l   = Cy.rwT 1 0 wr (arr (arr ⋆ W θg) Λ1π Λ2π) c2g β2
    r   = Cy.rwT 1 0 β1 (arr (arr ⋆ W θg) Λ1π c1g) c2g mg
    ty : Bool → Ty
    ty inv = flipTy inv (arr (arr ⋆ W θg) Λ1π c2g) l r

  resGo : P.Ctx → Nat → Ctx → Parts → Kind → List (Ty × Tm) → List Tm → Ty
  resGo Θ y Tel p kAll   _ _ = ⋆
  resGo Θ y Tel p kLeg   _ θs =
    cellTy Θ y (θs ++ (allTm Θ (Parts.Tθ p) ∷ legsBelow Θ (Parts.Tθ p) y (bvPre (Parts.m p))))
  resGo Θ y Tel p kLam   ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) =
    if isPt Θ then liftTy (Parts.Tθ p) W (allTm Θ (Parts.Tθ p)) A else arr ⋆ W (allTm Θ (Parts.Tθ p))
  resGo Θ y Tel p kLam   ((_ , W) ∷ _) _ = arr ⋆ W (allTm Θ (Parts.Tθ p))
  resGo Θ y Tel p kBeta  ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) =
    if 1 <ℕ dim A
    then BetaCyl.betaTy (Parts.Tθ p) W (allTm Θ (Parts.Tθ p)) (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))
                        (bvPre (Parts.m p)) c A
    else arr (arr ⋆ W T′) (comp (bnd (inj (brep kLam Θ)) 0 Tel ⟨⟩) (arr ⋆ W (allTm Θ (Parts.Tθ p))) T′
                                (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))) c
  resGo Θ y Tel p kBetaI ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) =
    if 1 <ℕ dim A
    then BetaCyl.betaITy (Parts.Tθ p) W (allTm Θ (Parts.Tθ p)) (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))
                         (bvPre (Parts.m p)) c A
    else arr (arr ⋆ W T′) c (comp (bnd (inj (brep kLam Θ)) 0 Tel ⟨⟩) (arr ⋆ W (allTm Θ (Parts.Tθ p))) T′
                                  (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p))))
  resGo Θ y Tel p kBeta  ((_ , W) ∷ bs@(_ ∷ _ ∷ _)) θs = BetaLim.ty Θ y Tel (Parts.Tθ p) θs W bs false
  resGo Θ y Tel p kBetaI ((_ , W) ∷ bs@(_ ∷ _ ∷ _)) θs = BetaLim.ty Θ y Tel (Parts.Tθ p) θs W bs true
  resGo Θ y Tel p kEta   ((_ , W) ∷ (A@(arr (arr ⋆ _ _) _ _) , γ) ∷ []) (T′ ∷ []) =
    resEtaCell Θ (Parts.Tθ p) (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p))) W A γ T′ true
  resGo Θ y Tel p kEtaI  ((_ , W) ∷ (A@(arr (arr ⋆ _ _) _ _) , γ) ∷ []) (T′ ∷ []) =
    resEtaCell Θ (Parts.Tθ p) (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p))) W A γ T′ false
  resGo Θ y Tel p kEta   ((_ , W) ∷ (A , f) ∷ []) (T′ ∷ []) =
    arr (arr ⋆ W (allTm Θ (Parts.Tθ p)))
        (lamOf (Parts.Tθ p) W (arr ⋆ W T′)
               (comp f (arr ⋆ W (allTm Θ (Parts.Tθ p))) T′ (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p))))) f
  resGo Θ y Tel p kEtaI  ((_ , W) ∷ (A , f) ∷ []) (T′ ∷ []) =
    arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) f
        (lamOf (Parts.Tθ p) W (arr ⋆ W T′)
               (comp f (arr ⋆ W (allTm Θ (Parts.Tθ p))) T′ (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))))
  resGo Θ y Tel p kEta   ((_ , W) ∷ (A , f) ∷ []) θs =
    arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) (EtaLim.lam Θ (Parts.Tθ p) θs W f) f
  resGo Θ y Tel p kEtaI  ((_ , W) ∷ (A , f) ∷ []) θs =
    arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) f (EtaLim.lam Θ (Parts.Tθ p) θs W f)
  resGo Θ y Tel p kLamC ((_ , W) ∷ bs) θs =
    arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) (lamOfTags (blk1 n bs)) (lamOfTags (blk2 n bs))
    where
    n = ncells Θ
    lamOfTags : List (Ty × Tm) → Tm
    lamOfTags cs = bnd (inj (brep kLam Θ)) 0 (tagsAll (Parts.Tθ p ▸ tag ⋆ W) cs) ⟨⟩
  resGo Θ y Tel p kBetaC  ((_ , W) ∷ bs) θs = BetaCellLim.ty Θ y Tel (Parts.Tθ p) θs W bs false
  resGo Θ y Tel p kBetaCI ((_ , W) ∷ bs) θs = BetaCellLim.ty Θ y Tel (Parts.Tθ p) θs W bs true
  resGo Θ y Tel p kLamU ((_ , W) ∷ (_ , u) ∷ (_ , u′) ∷ _ ∷ []) (T′ ∷ []) = arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) u u′
  resGo Θ y Tel p kBetaU ((_ , W) ∷ (_ , u) ∷ (_ , u′) ∷ (_ , α) ∷ []) (T′ ∷ []) =
    arr (lamUBody W (allTm Θ (Parts.Tθ p)) T′ (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p))) u u′)
        (Cy.rwT 0 1 (bnd (inj (brep kLamU Θ)) 0 Tel ⟨⟩) (arr (arr ⋆ W (allTm Θ (Parts.Tθ p))) u u′) T′
                (legTm Θ (Parts.Tθ p) 0 (bvPre (Parts.m p)))) α
  resGo Θ y Tel p kCone  _ (T′ ∷ []) = resCone Θ p T′
  resGo Θ y Tel p kConeI _ (T′ ∷ []) with resCone Θ p T′
  ... | arr A s t = arr A t s
  ... | ⋆         = ⋆
  resGo Θ y Tel p _ _ _ = ⋆

  res : BF → Nat → Ctx → Ty
  res (brep k Θ) y Tel with parts k Θ Tel
  ... | nothing = ⋆
  ... | just p  = resGo Θ y Tel p k (Parts.rest p) (Parts.θs p)

------------------------------------------------------------------------
-- The signature: constants from a base, binding formers BREP's.

record Base : Set₁ where
  field
    K         : Set
    _==K_     : K → K → Bool
    ==K-sound : ∀ k l → T (k ==K l) → k ≡ l
    ty        : K → Syntax.Ty K BF
    Valid     : K → Set
    valid?    : (k : K) → Maybe (Valid k)
    top?      : K → Bool

brepSig : Base → (P.Ctx → Maybe P.Ctx) → Signature
brepSig b shape = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; B         = BF
  ; _==B_     = _==BF_
  ; ==B-sound = ==BF-sound
  ; ty        = ty
  ; Valid     = Valid
  ; valid?    = valid?
  ; bside     = BrepConstruction.side K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape (limSrcO (λ x → x) limBF)
  ; bargs     = BrepConstruction.args K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape (limSrcO (λ x → x) limBF)
  ; bres      = BrepConstruction.res K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape (limSrcO (λ x → x) limBF)
  }
  where open Base b
