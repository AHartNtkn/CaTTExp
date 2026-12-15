------------------------------------------------------------------------
-- BREP's comparisons at a general diagram, their inverse laws, and the
-- coherence clauses that can be stated as cells (ledger S52 (b2), (b5);
-- notes/binder-representability.md §1, §2 step 5, §7 (b)).
--
-- CaTTExp.Binder.Brep states β, η and the cone rule at the one-object
-- diagram pt only, and gives each as a pair (x, x⁻) with no laws. This
-- module extends Brep's interface (its formers are `old b`, and their
-- side condition, arguments and type are Brep's) with:
--
-- (b2) Comparisons at a general diagram Θ. A comparison of two cones
--   over Θ is a naturality cylinder over the cone context
--   Cone(Θ; c) = (Θ, c : ⋆, p_0, …, p_{N-1}), computed by
--   CaTTExp.Binder.Cyl with the cone context's variables as bound
--   variables. The cylinder supplies the boundary corrections at the
--   higher cone cells (the lax naturality cells p_t of the specified
--   cone of CaTTExp.Cones), through the filler family K₁. One former
--   per cone cell g (the selector), the component of the cylinder at
--   p_g, whose type mentions the components at earlier cells:
--
--     former      telescope         args       component at p_g
--     βG⁻ g       Λ's (Δ, θ, W, c)  a model σ  cylinder from c[σ] to
--                                              π_σ with apex↑ := Λc
--                                              (c_x[σ] ⇒ Λc ; π_σx at
--                                              an object x)
--     βG g        Λ's               σ          its reverse
--     coneG g     ∀'s (Δ, θ)        σ, τ, h    cylinder from π_σ to
--                                              π_τ, apex fixed, the
--                                              diagram moved by h
--                                              (π_σx ; h_x ⇒ π_τx)
--     coneG⁻ g    ∀'s               σ, τ, h    its reverse
--     uni, uni⁻   Λ's ▸ f ▸ γ       none       Λc ⇒ f and back, for f :
--                                              W → ∀Δ.Φ and a cylinder
--                                              γ from c to π_{X,Δ} with
--                                              apex↑ := f (over Γ, Δ)
--
--   "Reverse" means the cell of the reversed type b ⇒ a at the same
--   cell g; the reverse components are not themselves a cylinder (a
--   cylinder's lower faces are its own components), so the reverse of
--   the cylinder is the family of componentwise inverses, which is the
--   inverse of a conical transfor whose components are invertible.
--
--   η at a general Θ is stated in the horn (uniqueness) form uni. The
--   note's BREP-η, Λ(π_{X,Δ} ∘ f) ≅ f, needs the cone π_{X,Δ} ∘ f as a
--   Λ-body, and at a general Θ the precomposite of a cone with a map
--   has no term in the kernel (its higher cells are boundary-corrected
--   whiskers). uni needs none: it takes the comparison γ as data. At
--   pt, Brep's η is the instance c := f ; π_X of uni, with γ the
--   endo-coherence on f ; π_X (the cylinder's two sides coincide at
--   pt); BrepCohExamples checks this at f := suc. The converse (uni
--   from η, through Λ on the cell γ) is not checked here.
--
-- (b5) Inverse laws. For each pair (t, t⁻), t : u → v, of Brep (β, η,
--   cone at pt) or of this module, the two laws of (DES)'s shape,
--
--     lawL :  t⁻ ; t ⇒ id_v        lawR :  t ; t⁻ ⇒ id_u
--
--   with the standard vertical composite and identity of
--   CaTTExp.Binder.Des. Each law former takes the pair's telescope,
--   selector and arguments. `cohInv?` holds of every comparison and
--   every law: when the mark judgment is CaTTExp.Binder.HeadMark at
--   cohInv?, each of them is inv, so (DES) applies to it at every
--   higher level. (The examples' checker uses varMark; no (DES)
--   derivation is run on these cells here.)
--
-- (C1) at pt, as cells:
--
--     natW, natW⁻   Λ(g ; c) ⇒ g ; Λc  and back    (Λ natural in W)
--     tri, tri⁻     η_f ▹ π_σ ⇛ β_{f;π_X} at σ    (compatibility of
--                   and back                        the η and β cells)
--
--   tri is a 3-cell between two parallel 2-cells Λ(f;π_X) ; π_σ ⇒
--   f ; π_σ. natW is for map bodies c : W → T and maps g : W' → W
--   over Γ alone.
--
-- Scope and honesty notes.
--   * Filler coverage. The cylinder of a cone cell is computed with
--     K₁, which fills the cylinders of 1-dimensional coherences. The
--     side condition requires the cone context's types up to cell g to
--     be `goodTy` for the selection (CaTTExp.Binder.CylOK), so a
--     diagram whose cone needs a higher filler (a 2-cell of Θ, whose
--     specified cone cell has a ∗₁-composite in its type) is rejected,
--     not given an ill-formed type. Every diagram of dimension ≤ 1
--     (objects and arrows, any graph, with loops and parallel arrows)
--     passes the coverage check. That an accepted occurrence has a
--     well-formed result type is not proved in general (the kernel's
--     bnd rule does not check it, and BinderLaws are open); it is
--     checked on examples (the arrow, a loop, two parallel arrows, pt,
--     the low cells of the 2-disk). Higher Θ needs a higher filler family (Kω of
--     CaTTExp.Naturality.General is conditional on relative coherence).
--   * Targets are Brep's: θ sends objects to sorts or to Δ-free
--     objects. For coneG the diagram entries that mention Δ are moved
--     by h's cylinder (Cy.cyl of INIT's two-model datum), so every
--     entry of Δ must be good (`okBelow`), as for Brep's cone rule.
--   * Strong morphisms, BREP-mark: as in Brep, not checked here.
--   * (C1)'s "coherent with composition in g" and "compatible with
--     the β cells" for natW, (C2) (cone cells are model-morphism
--     cells), (C3) (cone cells along composites and identities) and
--     (C4) (every dimension, W ⊗ Dᵏ) are not encoded here. (C2) needs
--     the generic model's structure cells as terms
--     (CaTTExp.Binder.BrepInit builds them per telescope); (C3) needs
--     composition of model-morphism cylinders; natW and every clause
--     at a general Θ need the precomposite of a cone with a map; (C4)
--     needs Λ on cells at a general Θ. See ledger S52 (b5).
--   * BinderLaws (substitution stability) are not proved for this
--     interface (ledger S52 (b1) covers Brep's); the certified checker
--     is sound for any interface, which is what the examples use.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Binder.LimHeads using (module PureEmb)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepCoh where

------------------------------------------------------------------------
-- Formers.

-- The comparison pairs.
data Pair : Set where
  pBeta pEta pCone : Pair        -- Brep's, at pt
  pBetaG pConeG pUni : Pair      -- general Θ
  pNatW pTri : Pair              -- (C1) at pt

data Dir : Set where
  fwd bwd : Dir

data LawSide : Set where
  lawL lawR : LawSide

data CF : Set where
  old  : BF → CF
  cell : Pair → Dir → P.Ctx → CF       -- only for the pairs not Brep's
  law  : LawSide → Pair → P.Ctx → CF

private
  pcode : Pair → Nat
  pcode pBeta  = 0
  pcode pEta   = 1
  pcode pCone  = 2
  pcode pBetaG = 3
  pcode pConeG = 4
  pcode pUni   = 5
  pcode pNatW  = 6
  pcode pTri   = 7

  pdecode : Nat → Pair
  pdecode 0 = pBeta
  pdecode 1 = pEta
  pdecode 2 = pCone
  pdecode 3 = pBetaG
  pdecode 4 = pConeG
  pdecode 5 = pUni
  pdecode 6 = pNatW
  pdecode _ = pTri

  pdecode-code : ∀ p → pdecode (pcode p) ≡ p
  pdecode-code pBeta  = refl
  pdecode-code pEta   = refl
  pdecode-code pCone  = refl
  pdecode-code pBetaG = refl
  pdecode-code pConeG = refl
  pdecode-code pUni   = refl
  pdecode-code pNatW  = refl
  pdecode-code pTri   = refl

  pcode-inj : ∀ p q → T (pcode p ==ℕ pcode q) → p ≡ q
  pcode-inj p q e = trans (sym (pdecode-code p))
                      (trans (cong pdecode (==ℕ-sound _ _ e)) (pdecode-code q))

  _==Dir_ : Dir → Dir → Bool
  fwd ==Dir fwd = true
  bwd ==Dir bwd = true
  _   ==Dir _   = false

  ==Dir-sound : ∀ a b → T (a ==Dir b) → a ≡ b
  ==Dir-sound fwd fwd _ = refl
  ==Dir-sound bwd bwd _ = refl

  _==LS_ : LawSide → LawSide → Bool
  lawL ==LS lawL = true
  lawR ==LS lawR = true
  _    ==LS _    = false

  ==LS-sound : ∀ a b → T (a ==LS b) → a ≡ b
  ==LS-sound lawL lawL _ = refl
  ==LS-sound lawR lawR _ = refl

  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

_==CF_ : CF → CF → Bool
old a        ==CF old b        = a ==BF b
cell p d Θ   ==CF cell q e Ξ   = (pcode p ==ℕ pcode q) ∧ ((d ==Dir e) ∧ (Θ P.==Ctx Ξ))
law s p Θ    ==CF law r q Ξ    = (s ==LS r) ∧ ((pcode p ==ℕ pcode q) ∧ (Θ P.==Ctx Ξ))
_            ==CF _            = false

==CF-sound : ∀ a b → T (a ==CF b) → a ≡ b
==CF-sound (old a) (old b) e = cong old (==BF-sound a b e)
==CF-sound (cell p d Θ) (cell q e Ξ) h =
  let (h₁ , h₂) = T∧ {pcode p ==ℕ pcode q} h
      (h₃ , h₄) = T∧ {d ==Dir e} h₂ in
  trans (cong (λ z → cell z d Θ) (pcode-inj p q h₁))
        (cong₂ (cell q) (==Dir-sound d e h₃) (P.==Ctx-sound Θ Ξ h₄))
==CF-sound (law s p Θ) (law r q Ξ) h =
  let (h₁ , h₂) = T∧ {s ==LS r} h
      (h₃ , h₄) = T∧ {pcode p ==ℕ pcode q} h₂ in
  trans (cong (λ z → law z p Θ) (==LS-sound s r h₁))
        (cong₂ (law r) (pcode-inj p q h₃) (P.==Ctx-sound Θ Ξ h₄))

-- The former of each side of a pair.
fwdF bwdF : Pair → P.Ctx → CF
fwdF pBeta Θ = old (brep kBeta Θ)
fwdF pEta  Θ = old (brep kEta Θ)
fwdF pCone Θ = old (brep kCone Θ)
fwdF p     Θ = cell p fwd Θ
bwdF pBeta Θ = old (brep kBetaI Θ)
bwdF pEta  Θ = old (brep kEtaI Θ)
bwdF pCone Θ = old (brep kConeI Θ)
bwdF p     Θ = cell p bwd Θ

-- Every comparison and law is inv (the predicate for HeadMark).
cohInv? : CF → Nat → Bool
cohInv? (old (brep kBeta _))  _ = true
cohInv? (old (brep kBetaI _)) _ = true
cohInv? (old (brep kEta _))   _ = true
cohInv? (old (brep kEtaI _))  _ = true
cohInv? (old (brep kCone _))  _ = true
cohInv? (old (brep kConeI _)) _ = true
cohInv? (old _)               _ = false
cohInv? (cell _ _ _)          _ = true
cohInv? (law _ _ _)           _ = true

------------------------------------------------------------------------
-- The construction, over constants K (with a test for ⊤).

module CohConstruction (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K CF
  open PureEmb K CF
  open BrepConstruction K CF _==K_ ==K-sound _==CF_ ==CF-sound old top? shape public
  open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
    using (𝕊c; sorts; srt; mTm; okBelow; bvPre; bvFrom; ⟪_⟫; allSel; goodTy)
  import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
  open Des.DesConstruction K CF (λ _ → old (brep kAll badΘ)) using () renaming (comp to vcomp; idc to idcell)
  open Equality _==K_ ==K-sound _==CF_ ==CF-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_)

  ----------------------------------------------------------------------
  -- The cone context with bound variables: entry i of Cone(Θ; c),
  -- var j read as bvar 0 j.

  coneEntry : P.Ctx → Nat → Ty
  coneEntry Θ i with shape Θ
  ... | nothing = ⋆
  ... | just Kc with P.lookup Kc i
  ...   | nothing = ⋆
  ...   | just A  = peTy A [ bvPre i ]ty

  -- Its position of cone cell g.
  legPos : P.Ctx → Nat → Nat
  legPos Θ g = suc (P.len Θ + g)

  -- The type entries up to and including cone cell g are covered by
  -- K₁ for the selection s.
  coveredUpTo : (Nat → Bool) → P.Ctx → Nat → Bool
  coveredUpTo s Θ g = go (suc (legPos Θ g))
    where
    go : Nat → Bool
    go zero    = true
    go (suc i) = go i ∧ goodTy s (coneEntry Θ i)

  -- The component of the cylinder at cone cell g, for a datum D.
  compTy : Cy.Datum → P.Ctx → Nat → Ty
  compTy D Θ g = Cy.cylTy D (bvar 0 (legPos Θ g)) (coneEntry Θ (legPos Θ g))

  is-fwd : Dir → Bool
  is-fwd fwd = true
  is-fwd bwd = false

  revTy : Ty → Ty
  revTy (arr A s t) = arr A t s
  revTy ⋆           = ⋆

  ----------------------------------------------------------------------
  -- Telescope parts with a given number of trailing tags.

  partsN : Nat → Nat → Ctx → Maybe Parts
  partsN nθ n Tel =
    if n <ℕ suc (len Tel)
    then (untagAll (lastN n Tel) >>= λ ts →
          just (record
            { Δ    = dropR n Tel
            ; Tθ   = dropR (n ∸ nθ) Tel
            ; m    = len Tel ∸ n
            ; θs   = mapL snd (take nθ ts)
            ; θA   = mapL fst (take nθ ts)
            ; rest = drop nθ ts
            ; tags = ts
            }))
    else nothing

  -- Brep's side condition without its kind clause.
  common : P.Ctx → Parts → Bool
  common Θ p =
    shapeOK Θ ∧ boundOK (Parts.Δ p) ∧
    allL (λ { (A , t) → bbTy 0 (Parts.m p) A ∧ bbTm 0 (Parts.m p) t }) (Parts.tags p) ∧
    θOK Θ (sorts (Parts.Δ p)) (Parts.θs p) (Parts.θA p)

  N : P.Ctx → Nat
  N = ncells

  -- The legs 0 … N-1 at the arguments σ.
  legs : P.Ctx → Ctx → Sub → List Tm
  legs Θ Tθ σ = legsBelow Θ Tθ (N Θ) σ

  -- Λ's telescope: Δ, θ, W, the N body cells.
  lamTags : P.Ctx → Nat
  lamTags Θ = P.len Θ + suc (N Θ)

  lamTm : P.Ctx → Ctx → Tm
  lamTm Θ TelΛ = bnd (old (brep kLam Θ)) 0 TelΛ ⟨⟩

  ----------------------------------------------------------------------
  -- βG: the datum from the body cone c to the legs at σ, apex↑ := Λc.
  -- Positions: 0 … n-1 the diagram, n the apex, n+1+g the cells.

  βD : P.Ctx → Ctx → Parts → Cy.Datum
  βD Θ Tel p = Cy.datum
    (⟪ θs ++ (W ∷ cs) ⟫)
    (⟪ θs ++ (allTm Θ (Parts.Tθ p) ∷ legs Θ (Parts.Tθ p) (bvPre (Parts.m p))) ⟫)
    (λ i → n <ℕ suc i)
    (λ i → if i ==ℕ n then lamTm Θ Tel
           else bnd (cell pBetaG bwd Θ) (i ∸ suc n) Tel (bvPre (Parts.m p)))
    where
    n  = P.len Θ
    θs = Parts.θs p
    W  = headTm (Parts.rest p)
      where headTm : List (Ty × Tm) → Tm
            headTm []            = var 0
            headTm ((_ , w) ∷ _) = w
    cs = mapL snd (drop 1 (Parts.rest p))

  ----------------------------------------------------------------------
  -- coneG: the datum from the legs at σ to the legs at τ, apex fixed,
  -- diagram entry i moved by h's cylinder of θ_i.

  -- INIT's two-model datum (σ = 0 … m-1, τ = m … 2m-1, h from 2m).
  morD2′ : Nat → Cy.Datum
  morD2′ m = Cy.datum (bvPre m) (bvFrom m m) allSel (λ i → bvar 0 (m + m + i))

  nthTm : Nat → List Tm → Tm
  nthTm i ts with nth i ts
  ... | just t  = t
  ... | nothing = var 0

  coneSel : P.Ctx → Parts → Nat → Bool
  coneSel Θ p i = if i <ℕ P.len Θ then mTm 0 (nthTm i (Parts.θs p)) else (P.len Θ <ℕ i)

  coneD : P.Ctx → Ctx → Parts → Cy.Datum
  coneD Θ Tel p = Cy.datum
    (⟪ θs ++ (all′ ∷ legs Θ Tθ (bvPre m)) ⟫)
    (⟪ mapL (opTm 0 (bvFrom m m)) θs ++ (all′ ∷ legs Θ Tθ (bvFrom m m)) ⟫)
    (coneSel Θ p)
    (λ i → if i <ℕ n then Cy.cyl (morD2′ m) (nthTm i θs)
           else bnd (cell pConeG fwd Θ) (i ∸ suc n) Tel (bvPre (m + m + m)))
    where
    n  = P.len Θ
    m  = Parts.m p
    θs = Parts.θs p
    Tθ = Parts.Tθ p
    all′ = allTm Θ Tθ

  ----------------------------------------------------------------------
  -- uni: the datum of γ, from the body cone c to the legs at the
  -- variable model, apex↑ := f, over Γ, Δ (inside the telescope).

  uniD : P.Ctx → Parts → Tm → List Tm → Tm → List Tm → Cy.Datum
  uniD Θ p W cs f γs = Cy.datum
    (⟪ θs ++ (W ∷ cs) ⟫)
    (⟪ θs ++ (allTm Θ (Parts.Tθ p) ∷ legs Θ (Parts.Tθ p) (bvPre (Parts.m p))) ⟫)
    (λ i → n <ℕ suc i)
    (λ i → if i ==ℕ n then f else nthTm (i ∸ suc n) γs)
    where
    n  = P.len Θ
    θs = Parts.θs p

  ----------------------------------------------------------------------
  -- (C1) at pt.

  -- Λ at pt of a map body t : W → T.
  lamPt : Ctx → Tm → Ty → Tm → Tm
  lamPt Tθ W A t = lamOf Tθ W A t

  ----------------------------------------------------------------------
  -- Layout of each new former: number of tags, and the type.

  -- The number of trailing tags, given Θ.
  ntagsP : Pair → P.Ctx → Nat
  ntagsP pBetaG Θ = lamTags Θ
  ntagsP pConeG Θ = P.len Θ
  ntagsP pUni   Θ = lamTags Θ + suc (N Θ)
  ntagsP pNatW  Θ = P.len Θ + 4
  ntagsP pTri   Θ = P.len Θ + 2
  ntagsP _      Θ = 0

  -- The side condition of a new comparison.
  cellSide : Pair → P.Ctx → Nat → Ctx → Bool
  cellSide pr Θ y Tel with partsN (P.len Θ) (ntagsP pr Θ) Tel
  ... | nothing = false
  ... | just p  = common Θ p ∧ go pr (Parts.rest p)
    where
    n = P.len Θ
    m = Parts.m p
    βsel : Nat → Bool
    βsel i = n <ℕ suc i
    go : Pair → List (Ty × Tm) → Bool
    go pBetaG _ =
      side (brep kLam Θ) 0 Tel ∧ (y <ℕ N Θ) ∧ coveredUpTo βsel Θ y
    go pConeG _ =
      (y <ℕ N Θ) ∧ okBelow m (Parts.Δ p) ∧ coveredUpTo (coneSel Θ p) Θ y ∧
      allL (λ t → goodTy allSel (arr ⋆ t t)) (Parts.θs p)
    go pUni rs with partsN n (lamTags Θ) (dropR (suc (N Θ)) Tel)
    ... | nothing = false
    ... | just q  = (y ==ℕ 0) ∧ side (brep kLam Θ) 0 TelΛ ∧ coveredUpTo βsel Θ (N Θ ∸ 1) ∧ fγOK (drop (suc (N Θ)) rs)
      where
      TelΛ = dropR (suc (N Θ)) Tel
      W  = case-head (Parts.rest q)
        where case-head : List (Ty × Tm) → Tm
              case-head []            = var 0
              case-head ((_ , w) ∷ _) = w
      cs = mapL snd (drop 1 (Parts.rest q))
      fγOK : List (Ty × Tm) → Bool
      fγOK ((Af , f) ∷ γ) =
        (Af ≈Ty arr ⋆ W (allTm Θ (Parts.Tθ q))) ∧ not (mTm 0 f) ∧
        (lengthL γ ==ℕ N Θ) ∧ γgo 0 γ
        where
        D = uniD Θ q W cs f (mapL snd γ)
        γgo : Nat → List (Ty × Tm) → Bool
        γgo g []            = true
        γgo g ((A , _) ∷ γ′) = (A ≈Ty compTy D Θ g) ∧ γgo (suc g) γ′
      fγOK [] = false
    go pNatW ((_ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 2 Tel) ∧
      (A ≈Ty arr ⋆ W (headOr (Parts.θs p))) ∧
      wOK m (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g)
      where
      headOr : List Tm → Tm
      headOr []      = var 0
      headOr (t ∷ _) = t
    go pTri _ = (y ==ℕ 0) ∧ side (brep kEta Θ) 0 Tel
    go _ _ = false

  -- Arguments of a new comparison: a model σ (βG, tri), two models
  -- and a model morphism (coneG, as Brep's cone rule), or none.
  cellArgs : Pair → P.Ctx → Nat → Ctx → Ctx
  cellArgs pr Θ y Tel with partsN (P.len Θ) (ntagsP pr Θ) Tel
  ... | nothing = ε
  ... | just p  = go pr
    where
    Δ = Parts.Δ p
    m = Parts.m p
    go : Pair → Ctx
    go pBetaG = Δ
    go pConeG = Δ ⧺ shiftTel m Δ ⧺ morPre2 Δ m
    go pTri   = Δ
    go _      = ε

  -- The type of a new comparison (the forward one).
  cellRes : Pair → Dir → P.Ctx → Nat → Ctx → Ty
  cellRes pr d Θ y Tel with partsN (P.len Θ) (ntagsP pr Θ) Tel
  ... | nothing = ⋆
  ... | just p  = go pr d (Parts.rest p)
    where
    n  = P.len Θ
    m  = Parts.m p
    Tθ = Parts.Tθ p
    all′ = allTm Θ Tθ
    T′ : Tm
    T′ = nthTm 0 (Parts.θs p)
    go : Pair → Dir → List (Ty × Tm) → Ty
    go pBetaG bwd _ = compTy (βD Θ Tel p) Θ y
    go pBetaG fwd _ = revTy (compTy (βD Θ Tel p) Θ y)
    go pConeG fwd _ = compTy (coneD Θ Tel p) Θ y
    go pConeG bwd _ = revTy (compTy (coneD Θ Tel p) Θ y)
    go pUni   d   rs with drop (lamTags Θ ∸ P.len Θ) rs
    ... | ((_ , f) ∷ _) =
      let W  = case-head rs
          ΛC = lamTm Θ (dropR (suc (N Θ)) Tel)
          t  = arr (arr ⋆ W all′) ΛC f in
      if is-fwd d then t else revTy t
      where
      case-head : List (Ty × Tm) → Tm
      case-head []            = var 0
      case-head ((_ , w) ∷ _) = w
    ... | [] = ⋆
    go pNatW  d ((_ , W) ∷ (A , c) ∷ (_ , W′) ∷ (_ , g) ∷ []) =
      let ΛC  = lamPt Tθ W A c
          Λgc = lamPt Tθ W′ (arr ⋆ W′ T′) (comp g (arr ⋆ W′ W) T′ c)
          t   = arr (arr ⋆ W′ all′) Λgc (comp g (arr ⋆ W′ W) all′ ΛC) in
      if is-fwd d then t else revTy t
    go pTri   d ((_ , W) ∷ (_ , f) ∷ []) =
      let πσ   = legTm Θ Tθ 0 (bvPre m)
          body = comp f (arr ⋆ W all′) T′ πσ
          ηf   = bnd (old (brep kEta Θ)) 0 Tel ⟨⟩
          ηTy  = arr (arr ⋆ W all′) (lamPt Tθ W (arr ⋆ W T′) body) f
          βb   = bnd (old (brep kBeta Θ)) 0 (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) body) (bvPre m)
          A₂   = arr (arr ⋆ W T′) (comp (lamPt Tθ W (arr ⋆ W T′) body) (arr ⋆ W all′) T′ πσ)
                                  (comp f (arr ⋆ W all′) T′ πσ)
          t    = arr A₂ (Cy.rwT 0 1 ηf ηTy T′ πσ) βb in
      if is-fwd d then t else revTy t
    go _ _ _ = ⋆

  ----------------------------------------------------------------------
  -- The interface.

  -- Each side of a pair: Brep's former, or a new comparison.
  pairSide : Pair → P.Ctx → Nat → Ctx → Bool
  pairSide pBeta Θ = side (brep kBeta Θ)
  pairSide pEta  Θ = side (brep kEta Θ)
  pairSide pCone Θ = side (brep kCone Θ)
  pairSide pr    Θ = cellSide pr Θ

  pairArgs : Pair → P.Ctx → Nat → Ctx → Ctx
  pairArgs pBeta Θ = args (brep kBeta Θ)
  pairArgs pEta  Θ = args (brep kEta Θ)
  pairArgs pCone Θ = args (brep kCone Θ)
  pairArgs pr    Θ = cellArgs pr Θ

  pairRes : Pair → Dir → P.Ctx → Nat → Ctx → Ty
  pairRes pBeta fwd Θ = res (brep kBeta Θ)
  pairRes pBeta bwd Θ = res (brep kBetaI Θ)
  pairRes pEta  fwd Θ = res (brep kEta Θ)
  pairRes pEta  bwd Θ = res (brep kEtaI Θ)
  pairRes pCone fwd Θ = res (brep kCone Θ)
  pairRes pCone bwd Θ = res (brep kConeI Θ)
  pairRes pr    d   Θ = cellRes pr d Θ

  -- The laws of a pair, for t : u → v (forward) and t⁻ (backward).
  lawTy : LawSide → Pair → P.Ctx → Nat → Ctx → Ty
  lawTy s pr Θ y Tel with pairRes pr fwd Θ y Tel
  ... | ⋆ = ⋆
  ... | arr A u v = go s
    where
    a  = bvPre (len (pairArgs pr Θ y Tel))
    t  = bnd (fwdF pr Θ) y Tel a
    t⁻ = bnd (bwdF pr Θ) y Tel a
    k  = dim A
    bd = Cy.sphSub A
    go : LawSide → Ty
    go lawL = arr (arr A v v) (vcomp k bd v u t⁻ v t) (idcell k bd v)
    go lawR = arr (arr A u u) (vcomp k bd u v t u t⁻) (idcell k bd u)

  -- A `cell` former is only for the new pairs (Brep's are `old`).
  newPair : Pair → Bool
  newPair pBeta = false
  newPair pEta  = false
  newPair pCone = false
  newPair _     = true

  fullSide : CF → Nat → Ctx → Bool
  fullSide (old b)       y Tel = side b y Tel
  fullSide (cell pr _ Θ) y Tel = newPair pr ∧ cellSide pr Θ y Tel
  fullSide (law _ pr Θ)  y Tel = pairSide pr Θ y Tel

  fullArgs : CF → Nat → Ctx → Ctx
  fullArgs (old b)       y Tel = args b y Tel
  fullArgs (cell pr _ Θ) y Tel = cellArgs pr Θ y Tel
  fullArgs (law _ pr Θ)  y Tel = pairArgs pr Θ y Tel

  fullRes : CF → Nat → Ctx → Ty
  fullRes (old b)       y Tel = res b y Tel
  fullRes (cell pr d Θ) y Tel = cellRes pr d Θ y Tel
  fullRes (law s pr Θ)  y Tel = lawTy s pr Θ y Tel

------------------------------------------------------------------------
-- The signature.

record CBase : Set₁ where
  field
    K         : Set
    _==K_     : K → K → Bool
    ==K-sound : ∀ k l → T (k ==K l) → k ≡ l
    ty        : K → Syntax.Ty K CF
    Valid     : K → Set
    valid?    : (k : K) → Maybe (Valid k)
    top?      : K → Bool

cohSig : CBase → (P.Ctx → Maybe P.Ctx) → Signature
cohSig b shape = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; B         = CF
  ; _==B_     = _==CF_
  ; ==B-sound = ==CF-sound
  ; ty        = ty
  ; Valid     = Valid
  ; valid?    = valid?
  ; bside     = CohConstruction.fullSide K _==K_ ==K-sound top? shape
  ; bargs     = CohConstruction.fullArgs K _==K_ ==K-sound top? shape
  ; bres      = CohConstruction.fullRes K _==K_ ==K-sound top? shape
  }
  where open CBase b
