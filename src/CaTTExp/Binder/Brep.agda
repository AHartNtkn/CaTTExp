------------------------------------------------------------------------
-- BREP, representability with a binder (ledger S52 (b),
-- notes/binder-representability.md §1), as an instance of the binder
-- interface (CaTTExp.Binder.Signature).
--
-- The schema. Over Γ, a bound part Δ (a positive telescope in the sense
-- of CaTTExp.Binder.Init, or empty) and a cone target Φ: a pure diagram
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
--     corrections at higher cone cells); they are not encoded here.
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
--     *strong* morphisms (invertible structure cells). The cylinder
--     cells here carry no inv mark, so lax h is accepted as well: that
--     h is strong is the mark judgment's business, as for INIT's uni,
--     and is not checked here.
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
  kAll kLeg kLam kBeta kBetaI kEta kEtaI kCone kConeI : Kind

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
  kdecode _ = kConeI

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

-- An ill-formed diagram (its arrow mentions a variable out of scope).
badΘ : P.Ctx
badΘ = P.ε P.▸ P.arr P.⋆ (P.var 0) (P.var 0)

------------------------------------------------------------------------
-- The construction, over constants K (with a test for ⊤) and any set B
-- of formers into which BREP's inject.

module BrepConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K B
  open PureEmb K B

  -- INIT's positivity check, sorts and model-morphism cylinders. Only
  -- the functions listed are used; none of them mentions INIT's
  -- formers, so the injection given to ConstructionT is never used. It
  -- sends every INIT former to ∀ at an ill-formed diagram (`badΘ`), so
  -- that a leak would be rejected by `shapeOK`, not accepted.
  open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
    using (𝕊c; positive; sorts; srt; mTm; mTy; tgtOK; okBelow; entryTy;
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

  -- Δ is empty or positive.
  boundOK : Ctx → Bool
  boundOK ε = true
  boundOK Δ = positive Δ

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

  kindOK : Kind → P.Ctx → Nat → Parts → Bool
  kindOK kAll   Θ y p = y ==ℕ 0
  kindOK kLeg   Θ y p = y <ℕ ncells Θ
  kindOK kLam   Θ y p = kLamOK Θ y p (Parts.rest p)
  kindOK kBeta  Θ y p = isPt Θ ∧ kBetaOK y (Parts.m p) (Parts.rest p) (Parts.θs p)
  kindOK kBetaI Θ y p = kindOK kBeta Θ y p
  kindOK kEta   Θ y p = isPt Θ ∧ kEtaOK Θ y p (Parts.rest p)
  kindOK kEtaI  Θ y p = kindOK kEta Θ y p
  kindOK kCone  Θ y p = isPt Θ ∧ (y ==ℕ 0) ∧ okBelow (Parts.m p) (Parts.Δ p)
  kindOK kConeI Θ y p = kindOK kCone Θ y p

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
  morPre2 Δ (suc k) = morPre2 Δ k ▸ cylTy (morD2 (len Δ)) (bvar 0 k) (entryTy Δ k)

  ----------------------------------------------------------------------
  -- Arguments and result types.

  argsGo : Parts → Kind → Ctx
  argsGo p kLeg   = Parts.Δ p
  argsGo p kBeta  = Parts.Δ p
  argsGo p kBetaI = Parts.Δ p
  argsGo p kCone  = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)
  argsGo p kConeI = Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)
  argsGo p _      = ε

  args : BF → Nat → Ctx → Ctx
  args (brep k Θ) y Tel with parts k Θ Tel
  ... | nothing = ε
  ... | just p  = argsGo p k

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
  ; bside     = BrepConstruction.side K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape
  ; bargs     = BrepConstruction.args K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape
  ; bres      = BrepConstruction.res K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape
  }
  where open Base b
