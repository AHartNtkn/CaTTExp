------------------------------------------------------------------------
-- Proposition B.1 at the binder level (ledger S52 (b), F10f;
-- notes/binder-representability.md §2): INIT's formers as BREP terms
-- at Φ = X_k, i.e. INIT re-expressed as BREP's Φ = X instance.
--
-- A translation `tr` from the syntax with INIT's formers
-- (CaTTExp.Binder.Init) to the syntax with BREP's
-- (CaTTExp.Binder.Brep). It is the identity on variables, constants
-- and coherences, and sends INIT's formers over a telescope Δ to:
--
--   μ_k         ↦  ∀Δ.X_k                                    (INIT-form)
--   η_y         ↦  o_L := Λ_Δ(S(π_{X,Δ}) ; o)  for an operation
--                  y = o : S → X_k, with W := S(L)           (step 1)
--   η_y (cell)  ↦  Λ_Δ(S(π_{X,Δ}) ◃ c) for a cell y = c over S → X_k
--                  (Λ on a cell body), and for a 2-cell with composite
--                  boundaries cor⁺ ∗₁ Λ(…) ∗₁ cor⁻, the boundary
--                  correction (see `genWith`)                  (step 1)
--   rec_k[σ]    ↦  π_σ at X_k                                (J1, step 2)
--   rec_y[σ]    ↦  β_σ of y's body (β on cells for a cell)    (J1, step 2)
--   uni_k[σ,h,h′] ↦ the composite 2-cell
--                  h_k ⇒ id;h_k ⇒ π_gen;h_k ⇒ π_σ ⇒ π_gen;h′_k ⇒ id;h′_k ⇒ h′_k
--                  (unitor, whisker of e, cone along h, cone⁻ along
--                  h′, whisker of e⁻, unitor)                (J2, step 4)
--
-- where π_gen := π at the generic model ηL = (∀Δ.X_0, …, o_L, …) and
-- e⁻ : π_gen ⇒ id_L, e : id_L ⇒ π_gen are step 3 of the note:
--
--   e⁻ :  π_gen ⇒ Λ(π_gen ; π_X)          η⁻ at f := π_gen
--             ⇒ Λ(π_X)                    Λ on the cell cone(ηL → X; J1 at X)
--             ⇒ Λ(id ; π_X)               Λ on a unitor
--             ⇒ id                        η at f := id
--
-- and e the same with every step reversed (η⁻ at id, Λ(unitor⁻),
-- Λ(cone⁻), η at π_gen). The model morphism along which the cone rule is
-- used inside the body is π_{X,Δ} : ηL → (the variable model), whose
-- components are the legs and the β cells at the variable model:
-- step 2 in context Γ, Δ.
--
-- Nothing else is used: no INIT former occurs in the image, and the
-- BREP formers used are ∀, π, Λ (on maps and 2-cells), β, η, η⁻, cone,
-- cone⁻. The span translation does not appear.
--
-- What is checked, and where. `tr` is a function on raw syntax; that
-- the images are well typed, with the translated INIT types, is checked
-- by the certified checker on examples (CaTTExp.Binder.BrepInitExamples:
-- ℕ, the even/odd naturals with two sorts, a sort with a parameter
-- source, the circle, 2-cells and 3-cells with variable boundaries,
-- and 2-cells with composite boundaries). It is not proved here for
-- every telescope.
--
-- Scope (the fragment the binder kernel's B.1 covers):
--   * operations o : S → X_k into a sort, with S a sort or free of
--     the telescope: every former but uni_y;
--   * cells of every dimension whose boundaries are entries of the
--     telescope: μ, η, rec, rec_y (β on cells) and uni, all with
--     INIT's type (checked on examples up to dimension 3);
--   * 2-cells with composite boundaries (built from earlier entries by
--     1-dimensional coherences): η, with INIT's type, by the boundary
--     correction of B.1 step 1 (`genWith`). rec_y at such a cell, and
--     uni over such a telescope (whose cone rule along π_{X,Δ} uses
--     J1 at the variable model), are not yet: they need the β–η
--     triangle (a coherence former of (b5), CaTTExp.Binder.BrepCoh) and
--     the inverse law of the two cylinders b↑, b↓ (expected to follow
--     from β's inverse laws; not yet derived) (ledger S52 (b3)).
--     rec_y's image types at the uncorrected cylinder, not at INIT's
--     type; uni's image is rejected. A cell of dimension ≥ 3 over corrected 2-cells is
--     not corrected;
--   * operations into an X-free target (e.g. the structure map
--     p : X_k → B_k of a sort over a base) are not translated: their
--     images are rejected by BREP's side condition;
--   * uni_y (the compatibility cells of J2) is B.1 step 5, [sketch] in
--     the note: not translated (`junk`).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY; module ConstructionT)
open import CaTTExp.Binder.Brep
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInit
  (K : Set) (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  where

module I = Syntax K Former
open Syntax K BF
open BrepConstruction K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape
open ConstructionT K BF (λ _ → brep kAll badΘ) top? (λ _ → false)
  using (𝕊c; sorts; srt; entryTy; bvPre; bvFrom; base; allSel; datum)
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylRev 𝕊c as CR

------------------------------------------------------------------------
-- Coherences used.

junk : Tm
junk = coh ε ⋆ ⟨⟩

-- The identity on x.
idT : Tm → Tm
idT x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

PC1 : Ctx
PC1 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

-- id_x ; f for f : x → y.
idComp : Tm → Tm → Tm → Tm
idComp x y f = comp (idT x) (arr ⋆ x x) y f

-- The unitors  f ⇒ id_x ; f  and  id_x ; f ⇒ f.
lu ru : Tm → Tm → Tm → Tm
lu x y f = coh PC1 (arr (arr ⋆ (var 0) (var 1)) (var 2) (idComp (var 0) (var 1) (var 2))) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)
ru x y f = coh PC1 (arr (arr ⋆ (var 0) (var 1)) (idComp (var 0) (var 1) (var 2)) (var 2)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)

-- Vertical composite of α : f ⇒ g and β : g ⇒ h, for f, g, h : x → y.
VC : Ctx
VC = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
       ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)
       ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 3) (var 5)

vc2 : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vc2 x y f g h α β =
  coh VC (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 5)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ α ,ₛ h ,ₛ β)

-- The composite of a chain f₀ ⇒ f₁ ⇒ … given as (α₁, f₁), (α₂, f₂), ….
-- (left-nested: ((α₁ ; α₂) ; α₃) ; …).
vcGo : Tm → Tm → Tm → Tm → Tm → List (Tm × Tm) → Tm
vcGo x y f acc g []              = acc
vcGo x y f acc g ((β , h) ∷ rest) = vcGo x y f (vc2 x y f g h acc β) h rest

vcL : Tm → Tm → Tm → List (Tm × Tm) → Tm
vcL x y f []              = junk
vcL x y f ((α , g) ∷ rest) = vcGo x y f α g rest

-- The right whisker of a 2-cell α : a ⇒ b (a, b : x → x′) by h : x′ → z.
whisk : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
whisk α x x′ a b z h = Cy.rwT 0 1 α (arr (arr ⋆ x x′) a b) z h

------------------------------------------------------------------------
-- BREP terms at Φ = X_k over a telescope Δ.

module _ (Δ : Ctx) where

  m n : Nat
  m = len Δ
  n = sorts Δ

  θtel : Nat → Ctx
  θtel k = Δ ▸ tag ⋆ (bvar 0 k)

  allX : Nat → Tm
  allX k = allTm pt (θtel k)

  legX : Nat → Sub → Tm
  legX k σ = legTm pt (θtel k) 0 σ

  -- An operation or cell y over S → X_k: its target sort and source.
  opShape : Nat → Maybe (Nat × Tm)
  opShape y with base (entryTy Δ y)
  ... | just (S , T′) = srt n T′ >>= λ k → just (k , S)
  ... | nothing       = nothing

  -- W := S(L).
  wOf : Tm → Tm
  wOf S with srt n S
  ... | just j  = allX j
  ... | nothing = S

  -- The left whisker h ◃ c of a cell c : C (C over X_j → X_k) by
  -- h : x → X_j, and its type: the whiskers of the faces.
  lw : Tm → Tm → Tm → Ty → Tm
  lw h x c C = Cy.lwT 0 (dim C ∸ 1) h x c C

  lwTy : Tm → Tm → Ty → Ty
  lwTy h x ⋆                     = ⋆
  lwTy h x (arr ⋆ s t)           = arr ⋆ x t
  lwTy h x (arr (arr A a b) s t) = arr (lwTy h x (arr A a b)) (lw h x s (arr A a b)) (lw h x t (arr A a b))

  -- The body S(π_{X,Δ}) ; o over Δ (for a cell, the whisker of the
  -- cell by π_{X,Δ}), and its type.
  bodyOf : Nat → Tm → Tm
  bodyOf y S with srt n S
  ... | just j  = lw (legX j (bvPre m)) (allX j) (bvar 0 y) (entryTy Δ y)
  ... | nothing = bvar 0 y

  bodyTy : Nat → Tm → Ty
  bodyTy y S with srt n S
  ... | just j  = lwTy (legX j (bvPre m)) (allX j) (entryTy Δ y)
  ... | nothing = entryTy Δ y

  lamTel : Nat → Ctx
  lamTel y with opShape y
  ... | just (k , S) = θtel k ▸ tag ⋆ (wOf S) ▸ tag (bodyTy y S) (bodyOf y S)
  ... | nothing      = ε

  -- Λ of an entry's body (step 1, before boundary correction).
  lamOp : Nat → Tm
  lamOp y = bnd (brep kLam pt) 0 (lamTel y) ⟨⟩

  -- J1's cell at an operation y, at the model σ (step 2), and β⁻.
  j1Op j1OpI : Nat → Sub → Tm
  j1Op  y σ = bnd (brep kBeta pt)  0 (lamTel y) σ
  j1OpI y σ = bnd (brep kBetaI pt) 0 (lamTel y) σ

  j1At j1AtR : Sub → Nat → Tm
  j1At  σ i = if i <ℕ n then legX i σ else j1Op  i σ
  j1AtR σ i = if i <ℕ n then legX i σ else j1OpI i σ

  upTo : (Nat → Tm) → Nat → Sub
  upTo f zero    = ⟨⟩
  upTo f (suc i) = upTo f i ,ₛ f i

  j1Comps : Sub → Sub
  j1Comps σ = upTo (j1At σ) m

  ----------------------------------------------------------------------
  -- Boundary corrections (B.1 step 1, composite boundaries).
  --
  -- For a 2-cell y : a ⇒ b over S → X_k whose boundaries are composites
  -- (terms built from earlier entries by 1-dimensional coherences, e.g.
  -- c : z ⇒ z ; s), Λ of the body â ⇒ b̂ has boundary Λâ ⇒ Λb̂, while
  -- INIT's generic cell has a[ηL] ⇒ b[ηL]. With ρ the generic components
  -- before y, W := S(L), π_X := π_{X,Δ} at X_k:
  --
  --   cor⁺ a : a[ηL]  ⇒ Λ(a[ηL] ; π_X)  ⇒ Λâ        η⁻, then Λ on the
  --            cylinder a↑ : a[ηL] ; π_X ⇒ â of a along the model
  --            morphism π_{X,Δ} : ηL → (variable model) (Cyl, K₁;
  --            components the legs and the β cells at the variable model)
  --   cor⁻ b : Λb̂  ⇒ Λ(b[ηL] ; π_X)  ⇒ b[ηL]          Λ on the reverse
  --            cylinder b↓ : b̂ ⇒ b[ηL] ; π_X (CylRev, K₁R; components
  --            the legs and the β⁻ cells), then η
  --
  -- and y_L := cor⁺ a ∗₁ Λ(body) ∗₁ cor⁻ b, a vertical composite, with
  -- a factor omitted when that boundary is a variable (then Λâ is
  -- already a[ηL]). This is the note's e₀⁻¹ ∗₁ k ∗₁ e₁, with the
  -- inverse direction built from β⁻ and η instead of (DES). Only 2-cells
  -- are corrected; a cell of dimension ≥ 3 is Λ of its body, which has
  -- INIT's type when its boundaries are not corrected cells.

  isVar0 : Tm → Bool
  isVar0 (bvar zero _) = true
  isVar0 _             = false

  genWith : Sub → Nat → Tm
  genWith ρ y with opShape y
  ... | nothing      = lamOp y
  ... | just (k , S) = fix (entryTy Δ y) (bodyTy y S)
    where
    W L πx : Tm
    W  = wOf S
    L  = allX k
    πx = legX k (bvPre m)

    Dρ DRρ : Cy.Datum
    Dρ  = datum ρ (bvPre m) allSel (j1At  (bvPre m))
    DRρ = datum ρ (bvPre m) allSel (j1AtR (bvPre m))

    lamW : Tm → Tm
    lamW t = lamOf (θtel k) W (arr ⋆ W (bvar 0 k)) t

    lamCellW : Tm → Tm → Tm → Tm
    lamCellW a b α = bnd (brep kLam pt) 0 (θtel k ▸ tag ⋆ W ▸ tag (arr (arr ⋆ W (bvar 0 k)) a b) α) ⟨⟩

    etaW etaIW : Tm → Tm
    etaW  f = bnd (brep kEta pt)  0 (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) f) ⟨⟩
    etaIW f = bnd (brep kEtaI pt) 0 (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) f) ⟨⟩

    withX : Tm → Tm
    withX f = comp f (arr ⋆ W L) (bvar 0 k) πx

    fix : Ty → Ty → Tm
    fix (arr (arr ⋆ _ _) a b) (arr (arr ⋆ _ _) â b̂) =
      if isVar0 a ∧ isVar0 b then lamOp y
      else vcL W L (if isVar0 a then lamW â else fa) (stepA ++ ((lamOp y , lamW b̂) ∷ stepB))
      where
      fa fb : Tm
      fa = opTm 0 ρ a
      fb = opTm 0 ρ b
      stepA stepB : List (Tm × Tm)
      stepA = if isVar0 a then []
              else ((vc2 W L fa (lamW (withX fa)) (lamW â) (etaIW fa) (lamCellW (withX fa) â (Cy.cyl Dρ a)) , lamW â) ∷ [])
      stepB = if isVar0 b then []
              else ((vc2 W L (lamW b̂) (lamW (withX fb)) fb (lamCellW b̂ (withX fb) (CR.cylR DRρ b)) (etaW fb) , fb) ∷ [])
    fix _ _ = lamOp y

  -- The generic model ηL, built left to right (each corrected cell uses
  -- the components before it).
  genAtP : Sub → Nat → Tm
  genAtP ρ i = if i <ℕ n then allX i else genWith ρ i

  genPre : Nat → Sub
  genPre zero    = ⟨⟩
  genPre (suc i) = genPre i ,ₛ genAtP (genPre i) i

  genModel : Sub
  genModel = genPre m

  -- The generic model's operation o_L (step 1).
  genOp : Nat → Tm
  genOp y = genWith (genPre y) y

  coneAt coneIAt : Nat → Sub → Sub → Sub → Tm
  coneAt  k σ τ hs = bnd (brep kCone pt)  0 (θtel k) (σ ++ₛ τ ++ₛ hs)
  coneIAt k σ τ hs = bnd (brep kConeI pt) 0 (θtel k) (σ ++ₛ τ ++ₛ hs)

  ----------------------------------------------------------------------
  -- Step 3: π_gen ≅ id_L at sort k.

  module _ (k : Nat) where
    L πg πX : Tm
    L  = allX k
    πg = legX k genModel
    πX = legX k (bvPre m)

    -- Λ on a 1-cell body α : a ⇒ b, a, b : L → X_k.
    lamCell : Tm → Tm → Tm → Tm
    lamCell a b α = bnd (brep kLam pt) 0 (θtel k ▸ tag ⋆ L ▸ tag (arr (arr ⋆ L (bvar 0 k)) a b) α) ⟨⟩

    lamMap : Tm → Tm
    lamMap a = lamOf (θtel k) L (arr ⋆ L (bvar 0 k)) a

    etaAt etaIAt : Tm → Tm
    etaAt  f = bnd (brep kEta pt)  0 (θtel k ▸ tag ⋆ L ▸ tag (arr ⋆ L L) f) ⟨⟩
    etaIAt f = bnd (brep kEtaI pt) 0 (θtel k ▸ tag ⋆ L ▸ tag (arr ⋆ L L) f) ⟨⟩

    -- π_gen ; π_X  and  id ; π_X, the bodies (over Δ).
    gX iX : Tm
    gX = comp πg (arr ⋆ L L) (bvar 0 k) πX
    iX = idComp L (bvar 0 k) πX

    -- The cone rule along π_{X,Δ} : ηL → X, inside the body.
    cX cXI : Tm
    cX  = coneAt  k genModel (bvPre m) (j1Comps (bvPre m))
    cXI = coneIAt k genModel (bvPre m) (j1Comps (bvPre m))

    e⁻ e : Tm
    e⁻ = vcL L L πg
           ( (etaIAt πg , lamMap gX)
           ∷ (lamCell gX πX cX , lamMap πX)
           ∷ (lamCell πX iX (lu L (bvar 0 k) πX) , lamMap iX)
           ∷ (etaAt (idT L) , idT L)
           ∷ [])
    e  = vcL L L (idT L)
           ( (etaIAt (idT L) , lamMap iX)
           ∷ (lamCell iX πX (ru L (bvar 0 k) πX) , lamMap πX)
           ∷ (lamCell πX gX cXI , lamMap gX)
           ∷ (etaAt πg , πg)
           ∷ [])

    ------------------------------------------------------------------
    -- Step 4: J2 at sort k, for arguments σ, h, h′ (3m terms).

    j2 : Sub → Tm
    j2 ts =
      vcL L σk hk
        ( (lu L σk hk , idComp L σk hk)
        ∷ (whisk e L L (idT L) πg σk hk , comp πg (arr ⋆ L L) σk hk)
        ∷ (coneAt k genModel σ hs , πσ)
        ∷ (coneIAt k genModel σ hs′ , comp πg (arr ⋆ L L) σk hk′)
        ∷ (whisk e⁻ L L πg (idT L) σk hk′ , idComp L σk hk′)
        ∷ (ru L σk hk′ , hk′)
        ∷ [])
      where
      pick : Nat → Tm
      pick i = pickOr ts i junk
      sliceFrom : Nat → Sub
      sliceFrom o = upTo (λ i → pick (o + i)) m
      σ hs hs′ : Sub
      σ   = sliceFrom 0
      hs  = sliceFrom m
      hs′ = sliceFrom (m + m)
      σk hk hk′ πσ : Tm
      σk  = pick k
      hk  = pick (m + k)
      hk′ = pick (m + m + k)
      πσ  = legX k σ

------------------------------------------------------------------------
-- The translation.

mutual
  trTy : I.Ty → Ty
  trTy I.⋆           = ⋆
  trTy (I.arr A t u) = arr (trTy A) (trTm t) (trTm u)

  trTm : I.Tm → Tm
  trTm (I.var i)       = var i
  trTm (I.bvar d j)    = bvar d j
  trTm (I.coh Γ A σ)   = coh (trCtx Γ) (trTy A) (trSub σ)
  trTm (I.cst c)       = cst c
  trTm (I.bnd b y Δ σ) = trB b y (trCtx Δ) (trSub σ)

  trCtx : I.Ctx → Ctx
  trCtx I.ε             = ε
  trCtx (Γ I.▸[ ms ] A) = trCtx Γ ▸[ ms ] trTy A

  trSub : I.Sub → Sub
  trSub I.⟨⟩       = ⟨⟩
  trSub (σ I.,ₛ t) = trSub σ ,ₛ trTm t

  trB : Former → Nat → Ctx → Sub → Tm
  trB μ    y Δ ts = allX Δ y
  trB η    y Δ ts = genOp Δ y
  trB rec  y Δ ts = legX Δ y ts
  trB recY y Δ ts = j1Op Δ y ts
  trB uni  y Δ ts = j2 Δ y ts
  trB uniY y Δ ts = junk
