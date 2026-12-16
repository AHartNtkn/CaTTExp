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
--     1-dimensional coherences, identities included): η by the
--     boundary correction of B.1 step 1 (`genWith`), and rec_y at such
--     a cell (`j1Comp`) and uni over such a telescope (whose cone rule
--     along π_{X,Δ} uses J1 at the variable model), all with INIT's
--     type, over BREP with BrepCoh's coherence formers (the β–η
--     triangles, η's and β's laws, the parameters triBF, lawEtaLF,
--     triFF, lawBetaLF); a composite target uses the inverse law of its
--     two cylinders (CaTTExp.Binder.CylInv). Checked on examples
--     (CaTTExp.Binder.BrepInitCohExamples, BrepInitCohComposite); over
--     BREP alone these formers are junk and the images are rejected. A
--     cell of dimension ≥ 3 over corrected 2-cells (its boundaries
--     variables): η by whiskering Λ of its body into the boundary's
--     correction (`holeOf`, `lift`), in every dimension, checked on
--     seven telescopes up to dimension 4; J1 and J2 there are not built
--     (rec_y keeps β on the body, which does not type);
--   * operations into an X-free target (e.g. the structure map
--     p : X_k → B_k of a sort over a base) are not translated: their
--     images are rejected by BREP's side condition;
--   * uni_y (the compatibility cells of J2, B.1 step 5) is a parameter
--     of the translation (`Translation`): over BREP with BrepCoh it is
--     CaTTExp.Binder.BrepUniYTr (every operation of a map-only
--     telescope); the instance opened here leaves it `junk`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY; module ConstructionT)
open import CaTTExp.Binder.Brep
open import CaTTExp.Naturality.DimOne using (K₁)

-- The target syntax has any set B of formers into which BREP's inject
-- (`inj`): BREP's own (CaTTExp.Binder.BrepInitExamples, inj the
-- identity), or BREP with its coherence formers (CaTTExp.Binder.BrepCoh).
module CaTTExp.Binder.BrepInit
  (K : Set) (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (B : Set) (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B)
  -- The coherence formers J1 at a composite-boundary cell uses (ledger
  -- S52 (b5), CaTTExp.Binder.BrepCoh): given η's telescope at f, the
  -- reverse β–η triangle β_{f;π_X}[σ] ⇛ η_f ▹ π_σ at the model σ, and
  -- η's inverse law η⁻ ; η ⇒ id_f. Over BREP alone these are junk, and
  -- the terms that use them do not type.
  (triBF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawEtaLF : Syntax.Ctx K B → Syntax.Tm K B)
  -- … and, for a composite target, the forward triangle η_f ▹ π_σ ⇛
  -- β_{f;π_X}[σ] and β's inverse law β⁻ ; β ⇒ id at a telescope and model.
  (triFF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawBetaLF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  where

module I = Syntax K Former
open Syntax K B
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (𝕊c; sorts; srt; entryTy; bvPre; bvFrom; base; allSel; datum)
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylRev 𝕊c as CR
import CaTTExp.Binder.Paste3 𝕊c as P3
import CaTTExp.Binder.CylInv 𝕊c as CI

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
  lamOp y = bnd (inj (brep kLam pt)) 0 (lamTel y) ⟨⟩

  -- J1's cell at an operation y, at the model σ (step 2), and β⁻.
  j1Op j1OpI : Nat → Sub → Tm
  j1Op  y σ = bnd (inj (brep kBeta pt))  0 (lamTel y) σ
  j1OpI y σ = bnd (inj (brep kBetaI pt)) 0 (lamTel y) σ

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
  -- inverse direction built from β⁻ and η instead of (DES). A cell of
  -- dimension ≥ 3 whose boundaries are entries that are corrected cells
  -- is corrected by `holeOf` below (a boundary that is a composite of
  -- 2-cells is not handled and falls back to Λ of the body); otherwise it is Λ of its body, which has INIT's
  -- type when its boundaries are not corrected cells.

  isVar0 : Tm → Bool
  isVar0 (bvar zero _) = true
  isVar0 _             = false

  -- The pieces of a correction, for the generic components ρ before y,
  -- target sort k and source S.
  module Corr (ρ : Sub) (k : Nat) (S : Tm) where
    W L πx : Tm
    W  = wOf S
    L  = allX k
    πx = legX k (bvPre m)

    Dρ DRρ : Cy.Datum
    Dρ  = datum ρ (bvPre m) allSel (j1At  (bvPre m))
    DRρ = datum ρ (bvPre m) allSel (j1AtR (bvPre m))

    -- β's law at every operation entry, and the inverse law of a
    -- composite's two cylinders, b↓ ; b↑ ⇛ id.
    lawAt : Nat → Tm
    lawAt i = if i <ℕ n then junk else lawBetaLF (lamTel i) (bvPre m)

    lawInv : Tm → Tm
    lawInv = CI.lawCyl Dρ DRρ lawAt

    lamW : Tm → Tm
    lamW t = lamOf (θtel k) W (arr ⋆ W (bvar 0 k)) t

    lamCellW : Tm → Tm → Tm → Tm
    lamCellW a b α = bnd (inj (brep kLam pt)) 0 (θtel k ▸ tag ⋆ W ▸ tag (arr (arr ⋆ W (bvar 0 k)) a b) α) ⟨⟩

    etaW etaIW : Tm → Tm
    etaW  f = bnd (inj (brep kEta pt))  0 (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) f) ⟨⟩
    etaIW f = bnd (inj (brep kEtaI pt)) 0 (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) f) ⟨⟩

    withX : Tm → Tm
    withX f = comp f (arr ⋆ W L) (bvar 0 k) πx

    -- cor⁺ a : a[ρ] ⇒ Λâ and cor⁻ b : Λb̂ ⇒ b[ρ].
    corP corM : Tm → Tm → Tm
    corP a â = vc2 W L (opTm 0 ρ a) (lamW (withX (opTm 0 ρ a))) (lamW â)
                   (etaIW (opTm 0 ρ a)) (lamCellW (withX (opTm 0 ρ a)) â (Cy.cyl Dρ a))
    corM b b̂ = vc2 W L (lamW b̂) (lamW (withX (opTm 0 ρ b))) (opTm 0 ρ b)
                   (lamCellW b̂ (withX (opTm 0 ρ b)) (CR.cylR DRρ b)) (etaW (opTm 0 ρ b))

  ----------------------------------------------------------------------
  -- Cells of dimension ≥ 3 over corrected boundaries (B.1 step 1).
  --
  -- A corrected 2-cell is a chain composite s[σ] of 2-cells over the
  -- chain context Ξ (W, L, f₀, f₁, c₁ : f₀ ⇒ f₁, …), with Λŷ at the
  -- top-dimensional variable p. For y : α ⇛ β with α, β such cells
  -- (same chain, Λα̂ resp. Λβ̂ at p), y_L is the coherence over Ξ with
  -- x′ and δ : x ⇛ x′ inserted after p, of type s ⇛ s[x ↦ x′], at σ
  -- with Λβ̂ and Λŷ inserted: the whiskering of Λŷ into the chain. Its
  -- boundaries are meant to be α_L and β_L on the nose (checked by
  -- exact type equality on the examples, not proved). The hole is again
  -- top-dimensional (δ), so the same lift gives cells of every higher
  -- dimension over these. Each lift is a composition coherence: δ is
  -- top-dimensional, ∂⁻Ξ′ = Ξ and ∂⁺Ξ′ = Ξ[x ↦ x′].
  record Hole : Set where
    constructor hole
    field
      hΞ : Ctx
      hT : Ty
      hs : Tm
      hσ : Sub
      hp : Nat

  takeₛ : Nat → Sub → Sub
  takeₛ i ⟨⟩       = ⟨⟩
  takeₛ i (σ ,ₛ t) = if lenₛ σ <ℕ i then σ ,ₛ t else takeₛ i σ

  -- Levels in the chain context of k 2-cells: W = 0, L = 1, f₀ = 2,
  -- f_i = 2i + 1 and c_i = 2i + 2 (i ≥ 1).
  fLv : Nat → Nat
  fLv zero    = 2
  fLv (suc i) = suc (suc i + suc i)

  chainCtx : Nat → Ctx
  chainCtx zero    = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)
  chainCtx (suc k) = chainCtx k ▸ arr ⋆ (var 0) (var 1)
                       ▸ arr (arr ⋆ (var 0) (var 1)) (var (fLv k)) (var (fLv (suc k)))

  chainCells : Nat → List (Tm × Tm)
  chainCells k = go 1 k
    where
    go : Nat → Nat → List (Tm × Tm)
    go i zero    = []
    go i (suc r) = (var (suc (fLv i)) , var (fLv i)) ∷ go (suc i) r

  chainTm : Nat → Tm
  chainTm k = vcL (var 0) (var 1) (var 2) (chainCells k)

  chainTy : Nat → Ty
  chainTy k = arr (arr ⋆ (var 0) (var 1)) (var 2) (var (fLv k))

  chainSub : Tm → Tm → Tm → List (Tm × Tm) → Sub
  chainSub w l s0 cs = go cs (⟨⟩ ,ₛ w ,ₛ l ,ₛ s0)
    where
    go : List (Tm × Tm) → Sub → Sub
    go []             acc = acc
    go ((c , f) ∷ cs) acc = go cs (acc ,ₛ f ,ₛ c)

  lenL : List (Tm × Tm) → Nat
  lenL []       = 0
  lenL (_ ∷ xs) = suc (lenL xs)

  -- Insert x′ and δ after level p.
  shiftS : Nat → Bool → Nat → Sub
  shiftS p hit zero    = ⟨⟩
  shiftS p hit (suc i) = shiftS p hit i ,ₛ
    var (if hit ∧ (i ==ℕ p) then suc p else if i <ℕ suc p then i else suc (suc i))

  splitC : Nat → Ctx → Ctx × List Ty
  splitC n ε = ε , []
  splitC n (Γ ▸[ ms ] A) =
    if len (Γ ▸[ ms ] A) <ℕ suc n then (Γ ▸[ ms ] A) , []
    else (fst (splitC n Γ) , (snd (splitC n Γ) ++ (A ∷ [])))

  splitS : Nat → Sub → Sub × List Tm
  splitS n ⟨⟩ = ⟨⟩ , []
  splitS n (σ ,ₛ t) =
    if lenₛ (σ ,ₛ t) <ℕ suc n then (σ ,ₛ t) , []
    else (fst (splitS n σ) , (snd (splitS n σ) ++ (t ∷ [])))

  lastTy : Ctx → Ty
  lastTy ε            = ⋆
  lastTy (_ ▸[ _ ] A) = A

  lift : Hole → Tm → Tm → Hole
  lift (hole Ξ T s σ p) u δ = hole Ξ′ T′ (coh Ξ′ T′ (idₛ Ξ′)) σ′ (suc (suc p))
    where
    ι ι′ : Sub
    ι  = shiftS p false (len Ξ)
    ι′ = shiftS p true  (len Ξ)
    Ax : Ty
    Ax = lastTy (fst (splitC (suc p) Ξ))
    addC : Ctx → List Ty → Ctx
    addC Γ []       = Γ
    addC Γ (A ∷ As) = addC (Γ ▸ (A [ ι ]ty)) As
    addS : Sub → List Tm → Sub
    addS τ []       = τ
    addS τ (t ∷ ts) = addS (τ ,ₛ t) ts
    Ξ′ : Ctx
    Ξ′ = addC (fst (splitC (suc p) Ξ) ▸ Ax ▸ arr Ax (var p) (var (suc p)))
              (snd (splitC (suc p) Ξ))
    T′ : Ty
    T′ = arr (T [ ι ]ty) (s [ ι ]tm) (s [ ι′ ]tm)
    σ′ : Sub
    σ′ = addS (fst (splitS (suc p) σ) ,ₛ u ,ₛ δ) (snd (splitS (suc p) σ))

  holeOf : Nat → Sub → Nat → Maybe Hole
  holeOf zero     ρ y = nothing
  holeOf (suc fu) ρ y with opShape y
  ... | nothing      = nothing
  ... | just (k , S) = go (entryTy Δ y) (bodyTy y S)
    where
    open Corr (takeₛ y ρ) k S

    go : Ty → Ty → Maybe Hole
    go (arr (arr ⋆ _ _) a b) (arr (arr ⋆ _ _) â b̂) =
      if isVar0 a ∧ isVar0 b then nothing
      else just (hole (chainCtx (lenL cs)) (chainTy (lenL cs)) (chainTm (lenL cs))
                      (chainSub W L s0 cs) (lenL stepA + lenL stepA + 4))
      where
      stepA stepB cs : List (Tm × Tm)
      stepA = if isVar0 a then [] else ((corP a â , lamW â) ∷ [])
      stepB = if isVar0 b then [] else ((corM b b̂ , opTm 0 (takeₛ y ρ) b) ∷ [])
      cs    = stepA ++ ((lamOp y , lamW b̂) ∷ stepB)
      s0 : Tm
      s0 = if isVar0 a then lamW â else opTm 0 (takeₛ y ρ) a
    go (arr (arr (arr _ _ _) _ _) (bvar zero i) (bvar zero j)) _ =
      holeOf fu ρ i >>= λ h → just (lift h (lamOp j) (lamOp y))
    go _ _ = nothing

  genWith : Sub → Nat → Tm
  genWith ρ y with opShape y
  ... | nothing      = lamOp y
  ... | just (k , S) = fix (entryTy Δ y) (bodyTy y S)
    where
    open Corr ρ k S

    fix : Ty → Ty → Tm
    fix (arr (arr ⋆ _ _) a b) (arr (arr ⋆ _ _) â b̂) =
      if isVar0 a ∧ isVar0 b then lamOp y
      else vcL W L (if isVar0 a then lamW â else opTm 0 ρ a)
               (stepA ++ ((lamOp y , lamW b̂) ∷ stepB))
      where
      stepA stepB : List (Tm × Tm)
      stepA = if isVar0 a then [] else ((corP a â , lamW â) ∷ [])
      stepB = if isVar0 b then [] else ((corM b b̂ , opTm 0 ρ b) ∷ [])
    fix _ _ = fromHole (holeOf (suc y) ρ y)
      where
      fromHole : Maybe Hole → Tm
      fromHole nothing  = lamOp y
      fromHole (just h) = Hole.hs h [ Hole.hσ h ]tm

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

  ----------------------------------------------------------------------
  -- J1 at a 2-cell y : a ⇒ b with a composite boundary (B.1 step 2 with the boundary correction of step 1). INIT's
  -- type is the cylinder of y along π_σ:
  --
  --   (y_L ▹ π_σ) ∗₁ β_b  ⇛  a↑[σ] ∗₁ y[σ],   y_L = (η⁻ ∗₁ Λa↑) ∗₁ Λŷ.
  --
  -- The 3-cell is a vertical composite of twelve steps: coherences
  -- (rebracketing, whiskers distributing over composites, units) and,
  -- whiskered into place, β on the cell body ŷ (BetaCyl), β on the cell
  -- body a↑ (the correction's cylinder), the reverse β–η triangle
  -- β_{a[ηL];π_X} ⇛ η ▹ π_σ, and η's law η⁻ ; η ⇒ id. In order:
  --
  --   (y_L ▹ π) ∗ β_b
  --   ⇛ ((η⁻▹π) ∗ ((Λa↑▹π) ∗ (Λŷ▹π))) ∗ β_b          whisker distributes
  --   ⇛ (η⁻▹π) ∗ ((Λa↑▹π) ∗ ((Λŷ▹π) ∗ β_b))          (bracketing)
  --   ⇛ (η⁻▹π) ∗ ((Λa↑▹π) ∗ (β_â ∗ ŷ))              β on ŷ
  --   ⇛ (η⁻▹π) ∗ (((Λa↑▹π) ∗ β_â) ∗ ŷ)
  --   ⇛ (η⁻▹π) ∗ ((β_{a;π} ∗ a↑) ∗ ŷ)               β on a↑
  --   ⇛ ((η⁻▹π) ∗ β_{a;π}) ∗ (a↑ ∗ ŷ)
  --   ⇛ ((η⁻▹π) ∗ (η▹π)) ∗ (a↑ ∗ ŷ)                 triangle⁻
  --   ⇛ ((η⁻ ∗ η) ▹ π) ∗ (a↑ ∗ ŷ)                   whisker distributes
  --   ⇛ (id ▹ π) ∗ (a↑ ∗ ŷ)                         η's law
  --   ⇛ id ∗ (a↑ ∗ ŷ)  ⇛  a↑ ∗ ŷ                    units
  --
  -- That is a composite source with a variable target (`build`). For a
  -- composite target b, y_L = Λŷ ∗ (Λb↓ ∗ η) and INIT's type is
  -- (y_L ▹ π) ∗ b↑[σ] ⇛ β_â ∗ ŷ; the steps (`buildT`) are: the whisker
  -- distributes; the forward triangle η ▹ π ⇛ β_{b;π}; β on the cell body
  -- b↓; the inverse law b↓ ; b↑ ⇛ id (CaTTExp.Binder.CylInv, from β's
  -- law); a unit; β on ŷ; with rebracketings between. For composites on
  -- both sides, `build` first removes the target's correction the same
  -- way (t1–t8, the source's leaves on the left) and then runs the
  -- source steps. (CaTTExp.Binder.Paste3 builds them.) Cells of other
  -- shapes keep β on the body (j1Op), which types at the uncorrected
  -- cylinder only.

  -- The steps (and the hom W → X_k[σ] they live in); j1Comp composes them.
  j1Steps : Nat → Sub → Maybe (Tm × Tm × List P3.C3)
  j1Steps y σ with opShape y
  ... | nothing      = nothing
  ... | just (k , S) = go (entryTy Δ y) (bodyTy y S)
    where
    open Corr (genPre y) k S
    open P3

    v′ : Nat → Tm
    v′ = var
    H : Ty
    H = arr ⋆ (v′ 0) (v′ 1)

    at : Tm → Tm
    at t = opTm 0 σ t

    π A Xk : Tm
    π  = at πx
    A  = at (bvar 0 k)
    Xk = bvar 0 k

    g : Tm → Tm
    g f = comp f (arr ⋆ W L) A π
    wh : Tm → Tm → Tm → Tm
    wh f f′ α = Cy.rwT 0 1 α (arr (arr ⋆ W L) f f′) A π

    βAt : Ty → Tm → Tm
    βAt B t = bnd (inj (brep kBeta pt)) 0 (θtel k ▸ tag ⋆ W ▸ tag B t) σ

    subL : List Tm → Sub
    subL = sgo ⟨⟩
      where
      sgo : Sub → List Tm → Sub
      sgo ρ′ []       = ρ′
      sgo ρ′ (t ∷ ts) = sgo (ρ′ ,ₛ t) ts

    idOn : Tm → Tm → Tm → Tm
    idOn x x′ f = coh (ε ▸ ⋆ ▸ ⋆ ▸ H) (arr H (v′ 2) (v′ 2)) (⟨⟩ ,ₛ x ,ₛ x′ ,ₛ f)

    build : Tm → Tm → Tm → Tm → List C3
    build a â b b̂ =
      if isVar0 b then (s1 ∷ rest) else (t1 ∷ t2 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ t7 ∷ t8 ∷ rest)
      where
      ĉ F0 F1 F2 F3 ηIt ηt Λa↑ Λĉ cyla cL : Tm
      ĉ    = bodyOf y S
      F0   = opTm 0 (genPre y) a
      F1   = lamW (withX F0)
      F2   = lamW â
      F3   = lamW b̂
      ηIt  = etaIW F0
      ηt   = etaW F0
      cyla = Cy.cyl Dρ a
      Λa↑  = lamCellW (withX F0) â cyla
      Λĉ   = lamOp y
      cL   = vc2 W L F0 F2 F3 (corP a â) Λĉ

      âσ b̂σ ĉσ a↑σ βb βĉ βâ βfaX βa↑ triB lawη : Tm
      âσ   = at â
      b̂σ   = at b̂
      ĉσ   = at ĉ
      a↑σ  = at cyla
      βb   = βAt (arr ⋆ W Xk) b̂
      βĉ   = j1Op y σ
      βâ   = βAt (arr ⋆ W Xk) â
      βfaX = βAt (arr ⋆ W Xk) (withX F0)
      βa↑  = βAt (arr (arr ⋆ W Xk) (withX F0) â) cyla
      triB = triBF (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) F0) σ
      lawη = lawEtaLF (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) F0)

      u1 u2 u3 whη lβb lβâ lĉ lβfaX la↑ : Leaf
      u1    = leaf (wh F0 F1 ηIt) (g F0) (g F1)
      u2    = leaf (wh F1 F2 Λa↑) (g F1) (g F2)
      u3    = leaf (wh F2 F3 Λĉ) (g F2) (g F3)
      whη   = leaf (wh F1 F0 ηt) (g F1) (g F0)
      lβb   = leaf βb (g F3) b̂σ
      lβâ   = leaf βâ (g F2) âσ
      lĉ    = leaf ĉσ âσ b̂σ
      lβfaX = leaf βfaX (g F1) (g F0)
      la↑   = leaf a↑σ (g F0) âσ

      vcηη idW : Tm
      vcηη = vc2 W L F0 F1 F0 ηIt ηt
      idW  = idOn W L F0
      lw0 lw1 lid : Leaf
      lw0 = leaf (wh F0 F0 vcηη) (g F0) (g F0)
      lw1 = leaf (wh F0 F0 idW) (g F0) (g F0)
      lid = leaf (idOn W A (g F0)) (g F0) (g F0)

      ch1 ch3 ch5 ch7 ch9 ch10 ch11 : List Leaf
      ch1  = u1 ∷ u2 ∷ u3 ∷ lβb ∷ []
      ch3  = u1 ∷ u2 ∷ lβâ ∷ lĉ ∷ []
      ch5  = u1 ∷ lβfaX ∷ la↑ ∷ lĉ ∷ []
      ch7  = u1 ∷ whη ∷ la↑ ∷ lĉ ∷ []
      ch9  = lw0 ∷ la↑ ∷ lĉ ∷ []
      ch10 = lw1 ∷ la↑ ∷ lĉ ∷ []
      ch11 = lid ∷ la↑ ∷ lĉ ∷ []

      E1 E2 E3 E4 E5 E6 E8 E9 : E
      E1 = vR (vR (lf 0) (vR (lf 1) (lf 2))) (lf 3)
      E2 = vL (lf 0) (vL (lf 1) (vR (lf 2) (lf 3)))
      E3 = vL (lf 0) (vL (lf 1) (vL (lf 2) (lf 3)))
      E4 = vL (lf 0) (vR (vR (lf 1) (lf 2)) (lf 3))
      E5 = vL (lf 0) (vR (vL (lf 1) (lf 2)) (lf 3))
      E6 = vR (vL (lf 0) (lf 1)) (vR (lf 2) (lf 3))
      E8 = vR (vR (lf 0) (lf 1)) (vR (lf 2) (lf 3))
      E9 = vR (lf 0) (vR (lf 1) (lf 2))

      -- A composite target too: y_L = ((η⁻ ∗ Λa↑) ∗ Λŷ) ∗ (Λb↓ ∗ η). The
      -- target's correction is removed first (t1–t8, as in buildT below,
      -- with u1, u2 on the left), landing at the source steps' start.
      G0 G1 ηb cylRb Λb↓ cM yLb : Tm
      G0    = opTm 0 (genPre y) b
      G1    = lamW (withX G0)
      ηb    = etaW G0
      cylRb = CR.cylR DRρ b
      Λb↓   = lamCellW b̂ (withX G0) cylRb
      cM    = corM b b̂
      yLb   = vc2 W L F0 F3 G0 cL cM

      b↑σ b↓σ lawb βfb βb↓ triF : Tm
      b↑σ  = at (Cy.cyl Dρ b)
      b↓σ  = at cylRb
      lawb = at (lawInv b)
      βfb  = βAt (arr ⋆ W Xk) (withX G0)
      βb↓  = βAt (arr (arr ⋆ W Xk) b̂ (withX G0)) cylRb
      triF = triFF (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) G0) σ

      ub uηb lb↑ lβfb lb↓ lidb : Leaf
      ub   = leaf (wh F3 G1 Λb↓) (g F3) (g G1)
      uηb  = leaf (wh G1 G0 ηb) (g G1) (g G0)
      lb↑  = leaf b↑σ (g G0) b̂σ
      lβfb = leaf βfb (g G1) (g G0)
      lb↓  = leaf b↓σ b̂σ (g G0)
      lidb = leaf (idOn W A b̂σ) b̂σ b̂σ

      tc1 tc2 tc3 tc4 : List Leaf
      tc1 = u1 ∷ u2 ∷ u3 ∷ ub ∷ uηb ∷ lb↑ ∷ []
      tc2 = u1 ∷ u2 ∷ u3 ∷ ub ∷ lβfb ∷ lb↑ ∷ []
      tc3 = u1 ∷ u2 ∷ u3 ∷ lβb ∷ lb↓ ∷ lb↑ ∷ []
      tc4 = u1 ∷ u2 ∷ u3 ∷ lβb ∷ lidb ∷ []

      T5 T1 T2 T3 T4 T6 : E
      T5 = vL (lf 0) (vL (lf 1) (vR (lf 2) (vR (lf 3) (lf 4))))
      T1 = vR T5 (lf 5)
      T2 = vL (lf 0) (vL (lf 1) (vL (lf 2) (vL (lf 3) (vR (lf 4) (lf 5)))))
      T3 = vL (lf 0) (vL (lf 1) (vL (lf 2) (vR (vR (lf 3) (lf 4)) (lf 5))))
      T4 = vL (lf 0) (vL (lf 1) (vL (lf 2) (vR (vL (lf 3) (lf 4)) (lf 5))))
      T6 = vL (lf 0) (vL (lf 1) (vL (lf 2) (vL (lf 3) (lf 4))))

      gT : Tm → Tm
      gT f = comp f H (v′ 13) (v′ 14)
      whT : Tm → Tm → Tm → Tm
      whT f f′ α = Cy.rwT 0 1 α (arr H f f′) (v′ 13) (v′ 14)
      vct : Nat → Nat → Nat → Tm → Tm → Tm
      vct i j l α β = vc2 (v′ 0) (v′ 1) (v′ i) (v′ j) (v′ l) α β
      Pz5 : Ctx
      Pz5 = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ H ▸ arr H (v′ 2) (v′ 3) ▸ H ▸ arr H (v′ 3) (v′ 5) ▸ H ▸ arr H (v′ 5) (v′ 7)
              ▸ H ▸ arr H (v′ 7) (v′ 9) ▸ H ▸ arr H (v′ 9) (v′ 11) ▸ ⋆ ▸ arr ⋆ (v′ 1) (v′ 13)
      dist5 : C3
      dist5 =
        c3 (coh Pz5 (arr (arr (arr ⋆ (v′ 0) (v′ 13)) (gT (v′ 2)) (gT (v′ 11)))
                      (whT (v′ 2) (v′ 11) (vct 2 7 11 (vct 2 5 7 (vct 2 3 5 (v′ 4) (v′ 6)) (v′ 8))
                                                      (vct 7 9 11 (v′ 10) (v′ 12))))
                      (trm (ev (v′ 0) (v′ 13)
                        (leaf (whT (v′ 2) (v′ 3) (v′ 4)) (gT (v′ 2)) (gT (v′ 3)) ∷
                         leaf (whT (v′ 3) (v′ 5) (v′ 6)) (gT (v′ 3)) (gT (v′ 5)) ∷
                         leaf (whT (v′ 5) (v′ 7) (v′ 8)) (gT (v′ 5)) (gT (v′ 7)) ∷
                         leaf (whT (v′ 7) (v′ 9) (v′ 10)) (gT (v′ 7)) (gT (v′ 9)) ∷
                         leaf (whT (v′ 9) (v′ 11) (v′ 12)) (gT (v′ 9)) (gT (v′ 11)) ∷ [])
                        T5)))
                (subL (W ∷ L ∷ F0 ∷ F1 ∷ ηIt ∷ F2 ∷ Λa↑ ∷ F3 ∷ Λĉ ∷ G1 ∷ Λb↓ ∷ G0 ∷ ηb ∷ A ∷ π ∷ [])))
           (wh F0 G0 yLb) (trm (ev W A (u1 ∷ u2 ∷ u3 ∷ ub ∷ uηb ∷ []) T5)) (g F0) (g G0)

      t1 t2 t3 t4 t5 t6 t7 t8 : C3
      t1 = c3 (Cy.rwT 1 1 (ct dist5) (ty3 W A dist5) b̂σ b↑σ)
              (Cy.rwT 1 0 (wh F0 G0 yLb) (arr (arr ⋆ W A) (g F0) (g G0)) b̂σ b↑σ)
              (trm (ev W A tc1 T1)) (g F0) b̂σ
      t2 = cstep W A tc1 T1 T2
      t3 = gstep W A tc1 T2 (R′ ∷ R′ ∷ R′ ∷ R′ ∷ L′ ∷ []) (c3 triF (wh G1 G0 ηb) βfb (g G1) (g G0)) tc2 T2
      t4 = cstep W A tc2 T2 T3
      t5 = gstep W A tc2 T3 (R′ ∷ R′ ∷ R′ ∷ L′ ∷ [])
             (c3 βb↓ (trm (ev W A tc2 (vR (lf 3) (lf 4)))) (trm (ev W A tc3 (vL (lf 3) (lf 4)))) (g F3) (g G0))
             tc3 T4
      t6 = cstep W A tc3 T4 T2
      t7 = gstep W A tc3 T2 (R′ ∷ R′ ∷ R′ ∷ R′ ∷ [])
             (c3 lawb (trm (ev W A tc3 (vR (lf 4) (lf 5)))) (idOn W A b̂σ) b̂σ b̂σ) tc4 T6
      -- drop the identity, landing at the source steps' start (ch1, E1)
      t8 = c3 (coh (Qn 4) (arr (arr H (v′ 2) (v′ 9))
                 (trm (ev (v′ 0) (v′ 1) (vls ++L (leaf (idOn (v′ 0) (v′ 1) (v′ 9)) (v′ 9) (v′ 9) ∷ [])) T6))
                 (trm (ev (v′ 0) (v′ 1) vls E1)))
               (actSub W A ch1))
             (trm (ev W A tc4 T6)) (trm (ev W A ch1 E1)) (g F0) b̂σ
        where
        vls : List Leaf
        vls = varLeaves 4
        _++L_ : List Leaf → List Leaf → List Leaf
        [] ++L ys = ys
        (z ∷ zs) ++L ys = z ∷ (zs ++L ys)

      -- Step 1: the whisker of y_L by π distributes, whiskered by β_b.
      gP : Tm → Tm
      gP f = comp f H (v′ 9) (v′ 10)
      whP : Tm → Tm → Tm → Tm
      whP f f′ α = Cy.rwT 0 1 α (arr H f f′) (v′ 9) (v′ 10)
      vcv : Nat → Nat → Nat → Tm → Tm → Tm
      vcv i j l α β = vc2 (v′ 0) (v′ 1) (v′ i) (v′ j) (v′ l) α β
      Pz3 : Ctx
      Pz3 = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ H ▸ arr H (v′ 2) (v′ 3) ▸ H ▸ arr H (v′ 3) (v′ 5) ▸ H ▸ arr H (v′ 5) (v′ 7)
              ▸ ⋆ ▸ arr ⋆ (v′ 1) (v′ 9)
      dist3 : C3
      dist3 =
        c3 (coh Pz3 (arr (arr (arr ⋆ (v′ 0) (v′ 9)) (gP (v′ 2)) (gP (v′ 7)))
                      (whP (v′ 2) (v′ 7) (vcv 2 5 7 (vcv 2 3 5 (v′ 4) (v′ 6)) (v′ 8)))
                      (trm (ev (v′ 0) (v′ 9)
                        (leaf (whP (v′ 2) (v′ 3) (v′ 4)) (gP (v′ 2)) (gP (v′ 3)) ∷
                         leaf (whP (v′ 3) (v′ 5) (v′ 6)) (gP (v′ 3)) (gP (v′ 5)) ∷
                         leaf (whP (v′ 5) (v′ 7) (v′ 8)) (gP (v′ 5)) (gP (v′ 7)) ∷ [])
                        (vR (lf 0) (vR (lf 1) (lf 2))))))
                (subL (W ∷ L ∷ F0 ∷ F1 ∷ ηIt ∷ F2 ∷ Λa↑ ∷ F3 ∷ Λĉ ∷ A ∷ π ∷ [])))
           (wh F0 F3 cL) (trm (ev W A (u1 ∷ u2 ∷ u3 ∷ []) (vR (lf 0) (vR (lf 1) (lf 2))))) (g F0) (g F3)
      s1 : C3
      s1 = c3 (Cy.rwT 1 1 (ct dist3) (ty3 W A dist3) b̂σ βb)
              (Cy.rwT 1 0 (wh F0 F3 cL) (arr (arr ⋆ W A) (g F0) (g F3)) b̂σ βb)
              (trm (ev W A ch1 E1)) (g F0) b̂σ

      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 : C3
      s2 = cstep W A ch1 E1 E2
      s3 = gstep W A ch1 E2 (R′ ∷ R′ ∷ [])
             (c3 βĉ (trm (ev W A ch1 (vR (lf 2) (lf 3)))) (trm (ev W A ch3 (vL (lf 2) (lf 3)))) (g F2) b̂σ) ch3 E3
      s4 = cstep W A ch3 E3 E4
      s5 = gstep W A ch3 E4 (R′ ∷ L′ ∷ [])
             (c3 βa↑ (trm (ev W A ch3 (vR (lf 1) (lf 2)))) (trm (ev W A ch5 (vL (lf 1) (lf 2)))) (g F1) âσ) ch5 E5
      s6 = cstep W A ch5 E5 E6
      s7 = gstep W A ch5 E6 (L′ ∷ R′ ∷ []) (c3 triB βfaX (wh F1 F0 ηt) (g F1) (g F0)) ch7 E6
      s8 = cstep W A ch7 E6 E8
      -- The whisker distributes back: (η⁻ ▹ π) ∗ (η ▹ π) ⇛ (η⁻ ∗ η) ▹ π.
      s9 = gstep W A ch7 E8 (L′ ∷ [])
             (c3 (coh P2z (arr (arr (arr ⋆ (v′ 0) (v′ 7)) (gQ (v′ 2)) (gQ (v′ 5)))
                    (trm (ev (v′ 0) (v′ 7) (leaf (whQ (v′ 2) (v′ 3) (v′ 4)) (gQ (v′ 2)) (gQ (v′ 3)) ∷
                                            leaf (whQ (v′ 3) (v′ 5) (v′ 6)) (gQ (v′ 3)) (gQ (v′ 5)) ∷ [])
                             (vR (lf 0) (lf 1))))
                    (whQ (v′ 2) (v′ 5) (vcv 2 3 5 (v′ 4) (v′ 6))))
                  (subL (W ∷ L ∷ F0 ∷ F1 ∷ ηIt ∷ F0 ∷ ηt ∷ A ∷ π ∷ [])))
                 (trm (ev W A ch7 (vR (lf 0) (lf 1)))) (wh F0 F0 vcηη) (g F0) (g F0))
             ch9 E9
        where
        P2z : Ctx
        P2z = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ H ▸ arr H (v′ 2) (v′ 3) ▸ H ▸ arr H (v′ 3) (v′ 5) ▸ ⋆ ▸ arr ⋆ (v′ 1) (v′ 7)
        gQ : Tm → Tm
        gQ f = comp f H (v′ 7) (v′ 8)
        whQ : Tm → Tm → Tm → Tm
        whQ f f′ α = Cy.rwT 0 1 α (arr H f f′) (v′ 7) (v′ 8)
      -- η's law, whiskered by π.
      s10 = gstep W A ch9 E9 (L′ ∷ [])
              (c3 (Cy.rwT 0 2 lawη (arr (arr (arr ⋆ W L) F0 F0) vcηη idW) A π) (wh F0 F0 vcηη) (wh F0 F0 idW) (g F0) (g F0))
              ch10 E9
      -- id ▹ π ⇛ id.
      s11 = gstep W A ch10 E9 (L′ ∷ [])
              (c3 (coh P0z (arr (arr (arr ⋆ (v′ 0) (v′ 3)) (comp (v′ 2) H (v′ 3) (v′ 4)) (comp (v′ 2) H (v′ 3) (v′ 4)))
                     (Cy.rwT 0 1 (idOn (v′ 0) (v′ 1) (v′ 2)) (arr H (v′ 2) (v′ 2)) (v′ 3) (v′ 4))
                     (idOn (v′ 0) (v′ 3) (comp (v′ 2) H (v′ 3) (v′ 4))))
                   (subL (W ∷ L ∷ F0 ∷ A ∷ π ∷ [])))
                  (wh F0 F0 idW) (idOn W A (g F0)) (g F0) (g F0))
              ch11 E9
        where
        P0z : Ctx
        P0z = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ ⋆ ▸ arr ⋆ (v′ 1) (v′ 3)
      -- id ∗ (a↑ ∗ ŷ) ⇛ a↑ ∗ ŷ, in the form of INIT's type.
      s12 = c3 (coh Qid (arr (arr H (v′ 2) (v′ 5))
                   (Cy.rwT 1 0 (idOn (v′ 0) (v′ 1) (v′ 2)) (arr H (v′ 2) (v′ 2)) (v′ 5)
                      (Cy.rwT 1 0 (v′ 4) (arr H (v′ 2) (v′ 3)) (v′ 5) (v′ 6)))
                   (Cy.lwT 1 0 (v′ 4) (v′ 2) (v′ 6) (arr H (v′ 3) (v′ 5))))
                 (subL (W ∷ A ∷ g F0 ∷ âσ ∷ a↑σ ∷ b̂σ ∷ ĉσ ∷ [])))
               (trm (ev W A ch11 E9)) (Cy.lwT 1 0 a↑σ (g F0) ĉσ (arr (arr ⋆ W A) âσ b̂σ)) (g F0) b̂σ
        where
        Qid : Ctx
        Qid = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ H ▸ arr H (v′ 2) (v′ 3) ▸ H ▸ arr H (v′ 3) (v′ 5)

      rest : List C3
      rest = s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ s10 ∷ s11 ∷ s12 ∷ []

    -- A variable source and a composite target b: y_L = Λŷ ∗ (Λb↓ ∗ η).
    buildT : Tm → Tm → Tm → Tm → List C3
    buildT a â b b̂ = s1 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ []
      where
      ĉ F0 F1 F2 F3 ηt cylR Λb↓ Λĉ cM yL : Tm
      ĉ    = bodyOf y S
      F0   = opTm 0 (genPre y) b
      F1   = lamW (withX F0)
      F2   = lamW â
      F3   = lamW b̂
      ηt   = etaW F0
      cylR = CR.cylR DRρ b
      Λb↓  = lamCellW b̂ (withX F0) cylR
      Λĉ   = lamOp y
      cM   = corM b b̂
      yL   = vc2 W L F2 F3 F0 Λĉ cM

      âσ b̂σ ĉσ b↑σ b↓σ lawb βâ βb̂ βĉ βfb βb↓ triF : Tm
      âσ   = at â
      b̂σ   = at b̂
      ĉσ   = at ĉ
      b↑σ  = at (Cy.cyl Dρ b)
      b↓σ  = at cylR
      lawb = at (lawInv b)
      βâ   = βAt (arr ⋆ W Xk) â
      βb̂   = βAt (arr ⋆ W Xk) b̂
      βĉ   = j1Op y σ
      βfb  = βAt (arr ⋆ W Xk) (withX F0)
      βb↓  = βAt (arr (arr ⋆ W Xk) b̂ (withX F0)) cylR
      triF = triFF (θtel k ▸ tag ⋆ W ▸ tag (arr ⋆ W L) F0) σ

      u3 ub uη lb↑ lβfb lβb̂ lb↓ lid lβâ lĉ : Leaf
      u3   = leaf (wh F2 F3 Λĉ) (g F2) (g F3)
      ub   = leaf (wh F3 F1 Λb↓) (g F3) (g F1)
      uη   = leaf (wh F1 F0 ηt) (g F1) (g F0)
      lb↑  = leaf b↑σ (g F0) b̂σ
      lβfb = leaf βfb (g F1) (g F0)
      lβb̂  = leaf βb̂ (g F3) b̂σ
      lb↓  = leaf b↓σ b̂σ (g F0)
      lid  = leaf (idOn W A b̂σ) b̂σ b̂σ
      lβâ  = leaf βâ (g F2) âσ
      lĉ   = leaf ĉσ âσ b̂σ

      ch1 ch2 ch3 ch4 ch5 ch6 : List Leaf
      ch1 = u3 ∷ ub ∷ uη ∷ lb↑ ∷ []
      ch2 = u3 ∷ ub ∷ lβfb ∷ lb↑ ∷ []
      ch3 = u3 ∷ lβb̂ ∷ lb↓ ∷ lb↑ ∷ []
      ch4 = u3 ∷ lβb̂ ∷ lid ∷ []
      ch5 = u3 ∷ lβb̂ ∷ []
      ch6 = lβâ ∷ lĉ ∷ []

      E1 E2 E3 E4 E5 E6 : E
      E1 = vR (vR (lf 0) (vR (lf 1) (lf 2))) (lf 3)
      E2 = vL (lf 0) (vL (lf 1) (vR (lf 2) (lf 3)))
      E3 = vL (lf 0) (vR (vR (lf 1) (lf 2)) (lf 3))
      E4 = vL (lf 0) (vR (vL (lf 1) (lf 2)) (lf 3))
      E5 = vL (lf 0) (vL (lf 1) (vR (lf 2) (lf 3)))
      E6 = vL (lf 0) (vL (lf 1) (lf 2))

      -- Step 1: the whisker of y_L by π distributes, whiskered by b↑.
      gP : Tm → Tm
      gP f = comp f H (v′ 9) (v′ 10)
      whP : Tm → Tm → Tm → Tm
      whP f f′ α = Cy.rwT 0 1 α (arr H f f′) (v′ 9) (v′ 10)
      vcv : Nat → Nat → Nat → Tm → Tm → Tm
      vcv i j l α β = vc2 (v′ 0) (v′ 1) (v′ i) (v′ j) (v′ l) α β
      Pz3 : Ctx
      Pz3 = ε ▸ ⋆ ▸ ⋆ ▸ H ▸ H ▸ arr H (v′ 2) (v′ 3) ▸ H ▸ arr H (v′ 3) (v′ 5) ▸ H ▸ arr H (v′ 5) (v′ 7)
              ▸ ⋆ ▸ arr ⋆ (v′ 1) (v′ 9)
      dist3 : C3
      dist3 =
        c3 (coh Pz3 (arr (arr (arr ⋆ (v′ 0) (v′ 9)) (gP (v′ 2)) (gP (v′ 7)))
                      (whP (v′ 2) (v′ 7) (vcv 2 3 7 (v′ 4) (vcv 3 5 7 (v′ 6) (v′ 8))))
                      (trm (ev (v′ 0) (v′ 9)
                        (leaf (whP (v′ 2) (v′ 3) (v′ 4)) (gP (v′ 2)) (gP (v′ 3)) ∷
                         leaf (whP (v′ 3) (v′ 5) (v′ 6)) (gP (v′ 3)) (gP (v′ 5)) ∷
                         leaf (whP (v′ 5) (v′ 7) (v′ 8)) (gP (v′ 5)) (gP (v′ 7)) ∷ [])
                        (vR (lf 0) (vR (lf 1) (lf 2))))))
                (subL (W ∷ L ∷ F2 ∷ F3 ∷ Λĉ ∷ F1 ∷ Λb↓ ∷ F0 ∷ ηt ∷ A ∷ π ∷ [])))
           (wh F2 F0 yL) (trm (ev W A (u3 ∷ ub ∷ uη ∷ []) (vR (lf 0) (vR (lf 1) (lf 2))))) (g F2) (g F0)
      s1 : C3
      s1 = c3 (Cy.rwT 1 1 (ct dist3) (ty3 W A dist3) b̂σ b↑σ)
              (Cy.rwT 1 0 (wh F2 F0 yL) (arr (arr ⋆ W A) (g F2) (g F0)) b̂σ b↑σ)
              (trm (ev W A ch1 E1)) (g F2) b̂σ

      s2 s3 s4 s5 s6 s7 s8 s9 : C3
      s2 = cstep W A ch1 E1 E2
      -- the triangle η ▹ π_σ ⇛ β_{b;π_X}
      s3 = gstep W A ch1 E2 (R′ ∷ R′ ∷ L′ ∷ []) (c3 triF (wh F1 F0 ηt) βfb (g F1) (g F0)) ch2 E2
      s4 = cstep W A ch2 E2 E3
      -- β on the cell body b↓
      s5 = gstep W A ch2 E3 (R′ ∷ L′ ∷ [])
             (c3 βb↓ (trm (ev W A ch2 (vR (lf 1) (lf 2)))) (trm (ev W A ch3 (vL (lf 1) (lf 2)))) (g F3) (g F0))
             ch3 E4
      s6 = cstep W A ch3 E4 E5
      -- the inverse law b↓ ; b↑ ⇛ id
      s7 = gstep W A ch3 E5 (R′ ∷ R′ ∷ [])
             (c3 lawb (trm (ev W A ch3 (vR (lf 2) (lf 3)))) (idOn W A b̂σ) b̂σ b̂σ) ch4 E6
      -- Λŷ▹π ∗ (β_b̂ ∗ id) ⇛ Λŷ▹π ∗ β_b̂
      s8 = c3 (coh (Qn 2) (arr (arr H (v′ 2) (v′ 5))
                 (trm (ev (v′ 0) (v′ 1) (leaf (v′ 4) (v′ 2) (v′ 3) ∷ leaf (v′ 6) (v′ 3) (v′ 5) ∷
                                         leaf (idOn (v′ 0) (v′ 1) (v′ 5)) (v′ 5) (v′ 5) ∷ []) E6))
                 (trm (ev (v′ 0) (v′ 1) (leaf (v′ 4) (v′ 2) (v′ 3) ∷ leaf (v′ 6) (v′ 3) (v′ 5) ∷ [])
                          (vR (lf 0) (lf 1)))))
               (actSub W A ch5))
             (trm (ev W A ch4 E6)) (trm (ev W A ch5 (vR (lf 0) (lf 1)))) (g F2) b̂σ
      -- β on ŷ
      s9 = c3 βĉ (trm (ev W A ch5 (vR (lf 0) (lf 1)))) (trm (ev W A ch6 (vL (lf 0) (lf 1)))) (g F2) b̂σ

    go : Ty → Ty → Maybe (Tm × Tm × List C3)
    go (arr (arr ⋆ _ _) a b) (arr (arr ⋆ _ _) â b̂) =
      if not (isVar0 a) then just (W , A , build a â b b̂)
      else if not (isVar0 b) then just (W , A , buildT a â b b̂) else nothing
    go _ _ = nothing

  j1Comp : Nat → Sub → Maybe Tm
  j1Comp y σ with j1Steps y σ
  ... | just (W , A , (h ∷ t)) = just (P3.ct (P3.vcs W A h t))
  ... | _                      = nothing

  -- The steps as (3-cell, source, target), for diagnostics.
  j1StepTms : Nat → Sub → List (Tm × Tm × Tm)
  j1StepTms y σ with j1Steps y σ
  ... | just (_ , _ , st) = go st
    where
    go : List P3.C3 → List (Tm × Tm × Tm)
    go []       = []
    go (c ∷ cs) = (P3.ct c , P3.cs c , P3.cu c) ∷ go cs
  ... | nothing = []

  -- J1 at an entry: the corrected 3-cell where it applies, β otherwise.
  j1Cell : Nat → Sub → Tm
  j1Cell y σ with j1Comp y σ
  ... | just t  = t
  ... | nothing = j1Op y σ

  j1AtC : Sub → Nat → Tm
  j1AtC σ i = if i <ℕ n then legX i σ else j1Cell i σ

  j1CompsC : Sub → Sub
  j1CompsC σ = upTo (j1AtC σ) m

  coneAt coneIAt : Nat → Sub → Sub → Sub → Tm
  coneAt  k σ τ hs = bnd (inj (brep kCone pt))  0 (θtel k) (σ ++ₛ τ ++ₛ hs)
  coneIAt k σ τ hs = bnd (inj (brep kConeI pt)) 0 (θtel k) (σ ++ₛ τ ++ₛ hs)

  ----------------------------------------------------------------------
  -- Step 3: π_gen ≅ id_L at sort k.

  module _ (k : Nat) where
    L πg πX : Tm
    L  = allX k
    πg = legX k genModel
    πX = legX k (bvPre m)

    -- Λ on a 1-cell body α : a ⇒ b, a, b : L → X_k.
    lamCell : Tm → Tm → Tm → Tm
    lamCell a b α = bnd (inj (brep kLam pt)) 0 (θtel k ▸ tag ⋆ L ▸ tag (arr (arr ⋆ L (bvar 0 k)) a b) α) ⟨⟩

    lamMap : Tm → Tm
    lamMap a = lamOf (θtel k) L (arr ⋆ L (bvar 0 k)) a

    etaAt etaIAt : Tm → Tm
    etaAt  f = bnd (inj (brep kEta pt))  0 (θtel k ▸ tag ⋆ L ▸ tag (arr ⋆ L L) f) ⟨⟩
    etaIAt f = bnd (inj (brep kEtaI pt)) 0 (θtel k ▸ tag ⋆ L ▸ tag (arr ⋆ L L) f) ⟨⟩

    -- π_gen ; π_X  and  id ; π_X, the bodies (over Δ).
    gX iX : Tm
    gX = comp πg (arr ⋆ L L) (bvar 0 k) πX
    iX = idComp L (bvar 0 k) πX

    -- The cone rule along π_{X,Δ} : ηL → X, inside the body.
    cX cXI : Tm
    cX  = coneAt  k genModel (bvPre m) (j1CompsC (bvPre m))
    cXI = coneIAt k genModel (bvPre m) (j1CompsC (bvPre m))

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
-- The translation, given an image for uni_y (B.1 step 5): over BREP
-- with BrepCoh it is CaTTExp.Binder.BrepUniYTr (whose `trTm` is the
-- full translation); the instance opened below leaves uni_y `junk`.

module Translation (uY : Nat → Ctx → Sub → Tm) where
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
    trB recY y Δ ts = j1Cell Δ y ts
    trB uni  y Δ ts = j2 Δ y ts
    trB uniY y Δ ts = uY y Δ ts

open Translation (λ _ _ _ → junk) public
