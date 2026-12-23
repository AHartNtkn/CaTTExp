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

--   natW's own compatibilities, 3-cells at pt (map bodies; g : W′ → W
--   over Γ alone):
--     N1 natWC   natW_c ; (g ◃ Λα) ⇛ Λ(g ◃ α) ; natW_c′   (α : c ⇒ c′ a
--                2-cell body; natural in 2-cell bodies)
--     N2 natWE   natW_{f;π_X} ; (g ◃ η_f) ⇛ Λ(assoc) ; η_{g;f}
--     N3 natWB   (natW_c ▹ π_σ) ; assoc ; (g ◃ β_c[σ]) ⇛ β_{g;c}[σ]
--   (at pt, (g ; c)[σ] and g ; c[σ] are the same term, so N3's right
--   side needs no associator).
--     N4 natWG   natW_c^{h;g} ⇛ Λ(a) ; natW_{g;c}^h ; (h ◃ natW_c^g) ; a
--                (h : W″ → W′; coherent with composition in g)
--     N5 natWI   natW_c^{id} ⇛ Λ(λ) ; λ⁻¹   (coherent with identities)
--   Each with its reverse and laws.
--
-- (C2) at pt: coneY_o, at each operation o : S → X_k of Δ, the 3-cell
--   making the cone cells a modification from π_σ ; h to π_τ (both
--   model morphisms out of the generic model; see `coneYTy`).
--
-- (C3) at pt, for map-only Δ: coneC_k : cone_{g∘h,k} ⇛ the paste of
--   cone_{h,k} ▹ g_k and cone_{g,k}; coneId_k : cone_{id,k} ⇛ the
--   unitor (see `coneCTy`, `coneITy`).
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
--     the low cells of the 2-disk). Higher Θ needs a higher filler
--     family (Kω of CaTTExp.Naturality.General is conditional on
--     relative coherence).
--   * Targets are Brep's: θ sends objects to sorts or to Δ-free
--     objects. For coneG the diagram entries that mention Δ are moved
--     by h's cylinder (Cy.cyl of INIT's two-model datum), so every
--     entry of Δ must be good (`okBelow`), as for Brep's cone rule.
--   * Strong morphisms, BREP-mark: as in Brep, not checked here.
--   * (C2) and (C3) are encoded at pt only: coneY at operations
--     S → X_k (S a sort or Δ-free; Brep's targets), not at cell
--     entries of Δ; coneC/coneId for map-only Δ, where the composite
--     and identity model morphisms are built from their cells by hand
--     (associators and whiskers), not by a general composition of
--     model-morphism cylinders. Both only at the level of 3-cells:
--     their own higher coherence is (C4). Well-formedness of their
--     types is checked on examples (ℕ, even/odd), not in general.
--   * Not encoded: N1 at cell bodies of dimension ≥ 3, and N4/N5
--     at cell bodies (map bodies only); every clause at a
--     general Θ, which needs the precomposite of a cone with a map;
--     (C2) at cell entries and (C3) beyond map-only Δ, which need
--     composition of model-morphism cylinders at cells; (C4), which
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
  pBeta pEta pCone : Pair        -- Brep's (pEta also covers η into limits, K-I21)
  pBetaG pConeG pUni : Pair      -- general Θ
  pNatW pTri : Pair              -- (C1) at pt
  pConeY : Pair                  -- (C2) at pt
  pConeC pConeI : Pair           -- (C3) at pt
  pNatWC pNatWE pNatWB : Pair    -- (C1) at pt: natW's compatibilities
  pNatWG pNatWI : Pair           -- (C1) at pt: natW coherent with composition and identities in g

data Dir : Set where
  fwd bwd : Dir

data LawSide : Set where
  lawL lawR : LawSide

data CF : Set where
  old  : BF → CF
  cell : Pair → Dir → P.Ctx → CF       -- only for the pairs not Brep's
  law  : LawSide → Pair → P.Ctx → CF
  -- (DES)'s destructors, so that inverses of inv cells (the laws
  -- included) are terms beside these formers (CaTTExp.Binder.Des).
  dz   : Des.DesF → CF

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
  pcode pConeY = 8
  pcode pConeC = 9
  pcode pConeI = 10
  pcode pNatWC = 11
  pcode pNatWE = 12
  pcode pNatWB = 13
  pcode pNatWG = 14
  pcode pNatWI = 15

  pdecode : Nat → Pair
  pdecode 0 = pBeta
  pdecode 1 = pEta
  pdecode 2 = pCone
  pdecode 3 = pBetaG
  pdecode 4 = pConeG
  pdecode 5 = pUni
  pdecode 6 = pNatW
  pdecode 7 = pTri
  pdecode 8 = pConeY
  pdecode 9 = pConeC
  pdecode 10 = pConeI
  pdecode 11 = pNatWC
  pdecode 12 = pNatWE
  pdecode 13 = pNatWB
  pdecode 14 = pNatWG
  pdecode _ = pNatWI

  pdecode-code : ∀ p → pdecode (pcode p) ≡ p
  pdecode-code pBeta  = refl
  pdecode-code pEta   = refl
  pdecode-code pCone  = refl
  pdecode-code pBetaG = refl
  pdecode-code pConeG = refl
  pdecode-code pUni   = refl
  pdecode-code pNatW  = refl
  pdecode-code pTri   = refl
  pdecode-code pConeY = refl
  pdecode-code pConeC = refl
  pdecode-code pConeI = refl
  pdecode-code pNatWC = refl
  pdecode-code pNatWE = refl
  pdecode-code pNatWB = refl
  pdecode-code pNatWG = refl
  pdecode-code pNatWI = refl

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
dz a         ==CF dz b         = a Des.==D b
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
==CF-sound (dz a) (dz b) e = cong dz (Des.==D-sound a b e)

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
cohInv? (dz _)                _ = true

------------------------------------------------------------------------
-- The construction, over constants K (with a test for ⊤).

module CohConstruction (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K CF
  open PureEmb K CF
  open BrepConstruction K CF _==K_ ==K-sound _==CF_ ==CF-sound old top? shape (noSrcO old) public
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
  coveredGo : (Nat → Bool) → P.Ctx → Nat → Bool
  coveredGo s Θ zero    = true
  coveredGo s Θ (suc i) = coveredGo s Θ i ∧ goodTy s (coneEntry Θ i)

  coveredUpTo : (Nat → Bool) → P.Ctx → Nat → Bool
  coveredUpTo s Θ g = coveredGo s Θ (suc (legPos Θ g))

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
    allL (bbTag (Parts.m p)) (Parts.tags p) ∧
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
  -- The first remaining tag's term (W).
  headW : List (Ty × Tm) → Tm
  headW []            = var 0
  headW ((_ , w) ∷ _) = w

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
    W  = headW (Parts.rest p)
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

  -- As nthTm, with a closed default. uni's side condition reads γ_g's
  -- component type only through f and γ_j for j < g, so the default is
  -- never read and uni's side condition is unchanged on every input; a
  -- closed default keeps the datum stable under substitution.
  nthOrJ : Nat → List Tm → Tm
  nthOrJ i ts with nth i ts
  ... | just t  = t
  ... | nothing = Cy.junk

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
    (λ i → if i ==ℕ n then f else nthOrJ (i ∸ suc n) γs)
    where
    n  = P.len Θ
    θs = Parts.θs p

  -- uni's side: f's type, and each γ_g's type the component at cone
  -- cell g of D's cylinder.
  uniγgo : Cy.Datum → P.Ctx → Nat → List (Ty × Tm) → Bool
  uniγgo D Θ g []            = true
  uniγgo D Θ g ((A , _) ∷ γ′) = (A ≈Ty compTy D Θ g) ∧ uniγgo D Θ (suc g) γ′

  uniFγOK : P.Ctx → Parts → Tm → List Tm → List (Ty × Tm) → Bool
  uniFγOK Θ q W cs ((Af , f) ∷ γ) =
    (Af ≈Ty arr ⋆ W (allTm Θ (Parts.Tθ q))) ∧ not (mTm 0 f) ∧
    (lengthL γ ==ℕ N Θ) ∧ uniγgo (uniD Θ q W cs f (mapL snd γ)) Θ 0 γ
  uniFγOK Θ q W cs [] = false

  ----------------------------------------------------------------------
  -- (C1) at pt.

  -- Λ at pt of a map body t : W → T.
  lamPt : Ctx → Tm → Ty → Tm → Tm
  lamPt Tθ W A t = lamOf Tθ W A t

  ----------------------------------------------------------------------
  -- (C2) at pt: the cone cells are a modification.
  --
  -- For an operation o : S → X_k of Δ (entry y), with S a sort X_i or
  -- free of Δ, and a model morphism h : σ → τ. Both π_σ ; h and π_τ are
  -- model morphisms from the generic model to τ: π_τ's structure cell
  -- at o is β_τ of o's generic body, π_σ ; h's is the paste of β_σ ▹ h
  -- and S(π_σ) ◃ h_o (with associators). coneY_o is the 3-cell
  --
  --   (o_L ◃ cone_k) ; β_τ   ⇛   a ; (β_σ ▹ h_k) ; a ; (π_σi ◃ h_o) ; a ; (cone_i ▹ o_τ)
  --
  -- between 2-cells o_L ; (π_σk ; h_k) ⇒ π_τi ; o_τ (for S X-free:
  -- (o_L ◃ cone_k) ; β_τ ⇛ a ; (β_σ ▹ h_k) ; h_o, into o_τ), where
  -- o_L = Λ(S(π_{X,Δ}) ; o) is the generic model's operation, a are
  -- associators, ; on 2-cells is vertical composition. Its two sides
  -- are the modification square of the cone cells at o: the
  -- naturality of cone along h with respect to o.

  c1 : Tm → Tm → Tm → Tm → Tm → Tm
  c1 a b z f g = comp f (arr ⋆ a b) z g

  C3 : Ctx
  C3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)

  assocL assocR : Ty
  assocL = arr (arr ⋆ (var 0) (var 5))
               (c1 (var 0) (var 3) (var 5) (c1 (var 0) (var 1) (var 3) (var 2) (var 4)) (var 6))
               (c1 (var 0) (var 1) (var 5) (var 2) (c1 (var 1) (var 3) (var 5) (var 4) (var 6)))
  assocR = arr (arr ⋆ (var 0) (var 5))
               (c1 (var 0) (var 1) (var 5) (var 2) (c1 (var 1) (var 3) (var 5) (var 4) (var 6)))
               (c1 (var 0) (var 3) (var 5) (c1 (var 0) (var 1) (var 3) (var 2) (var 4)) (var 6))

  -- (f ; g) ; k ⇒ f ; (g ; k), and back.
  aLR aRL : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  aLR x0 x1 x2 x3 f g k = coh C3 assocL (⟨⟩ ,ₛ x0 ,ₛ x1 ,ₛ f ,ₛ x2 ,ₛ g ,ₛ x3 ,ₛ k)
  aRL x0 x1 x2 x3 f g k = coh C3 assocR (⟨⟩ ,ₛ x0 ,ₛ x1 ,ₛ f ,ₛ x2 ,ₛ g ,ₛ x3 ,ₛ k)

  -- Vertical composite of α : a ⇒ b and β : b ⇒ c (in s → t).
  vc : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  vc s t a b c α β = Cy.rwT 1 0 α (arr (arr ⋆ s t) a b) c β

  -- α ▹ h for α : a ⇒ b : s → t, h : t → z; and h ◃ α for h : x → s.
  rw : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  rw s t a b z α h = Cy.rwT 0 1 α (arr (arr ⋆ s t) a b) z h

  lw : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  lw x s t a b h α = Cy.lwT 0 1 h x α (arr (arr ⋆ s t) a b)

  -- The shape of entry y of Δ: an operation into sort k from a sort i
  -- (just (inj₁ i)) or from a Δ-free source S.
  data OpSrc : Set where
    fromSort : Nat → OpSrc
    fromFree : Tm → OpSrc

  opShapeY : Ctx → Nat → Maybe (OpSrc × Nat)
  opShapeY Δ y with lookup Δ y
  ... | just (arr ⋆ S T) with srt (sorts Δ) T | srt (sorts Δ) S
  ...   | just k | just i  = just (fromSort i , k)
  ...   | just k | nothing = if mTm 0 S then nothing else just (fromFree S , k)
  ...   | nothing | _      = nothing
  opShapeY Δ y | _ = nothing

  coneYTy : Ctx → Nat → Maybe Ty
  coneYTy Δ y with opShapeY Δ y
  ... | nothing = nothing
  ... | just (src , k) = just (go src)
    where
    m  = len Δ
    σ  = bvPre m
    τ  = bvFrom m m
    hs = bvPre (m + m + m)
    TX : Nat → Ctx
    TX j = Δ ▸ tag ⋆ (bvar 0 j)
    L : Nat → Tm
    L j = allTm pt (TX j)
    Xσ Xτ hA : Nat → Tm
    Xσ j = bvar 0 j
    Xτ j = bvar 0 (m + j)
    hA j = bvar 0 (m + m + j)
    pσ pτ cn : Nat → Tm
    pσ j = legTm pt (TX j) 0 σ
    pτ j = legTm pt (TX j) 0 τ
    cn j = bnd (old (brep kCone pt)) 0 (TX j) hs
    oσ oτ ho : Tm
    oσ = bvar 0 y
    oτ = bvar 0 (m + y)
    ho = hA y
    -- W := S(L), the body S(π_{X,Δ}) ; o, and o's telescope.
    W : OpSrc → Tm
    W (fromSort i) = L i
    W (fromFree S) = S
    body : OpSrc → Tm
    body (fromSort i) = comp (legTm pt (TX i) 0 σ) (arr ⋆ (L i) (bvar 0 i)) (bvar 0 k) (bvar 0 y)
    body (fromFree S) = bvar 0 y
    bTel : OpSrc → Ctx
    bTel sr = TX k ▸ tag ⋆ (W sr) ▸ tag (arr ⋆ (W sr) (bvar 0 k)) (body sr)
    go : OpSrc → Ty
    go sr = arr (arr (arr ⋆ w (Xτ k)) A Cc) P Q
      where
      w  = W sr
      oL = lamOf (TX k) w (arr ⋆ w (bvar 0 k)) (body sr)
      βσ = bnd (old (brep kBeta pt)) 0 (bTel sr) σ
      βτ = bnd (old (brep kBeta pt)) 0 (bTel sr) τ
      ph = c1 (L k) (Xσ k) (Xτ k) (pσ k) (hA k)
      A  = c1 w (L k) (Xτ k) oL ph
      B  = c1 w (L k) (Xτ k) oL (pτ k)
      -- the target of β_τ (S(π_τ) ; o_τ, or o_τ)
      ccOf : OpSrc → Tm
      ccOf (fromSort i) = c1 w (Xτ i) (Xτ k) (pτ i) oτ
      ccOf (fromFree _) = oτ
      Cc = ccOf sr
      P  = vc w (Xτ k) A B Cc (lw w (L k) (Xτ k) ph (pτ k) oL (cn k)) βτ
      oLpσ = c1 w (L k) (Xσ k) oL (pσ k)
      Q1 = aRL w (L k) (Xσ k) (Xτ k) oL (pσ k) (hA k)
      A1 = c1 w (Xσ k) (Xτ k) oLpσ (hA k)
      qOf : OpSrc → Tm
      qOf (fromSort i) =
        let pσo   = c1 w (Xσ i) (Xσ k) (pσ i) oσ
            A2    = c1 w (Xσ k) (Xτ k) pσo (hA k)
            ohk   = c1 (Xσ i) (Xσ k) (Xτ k) oσ (hA k)
            hio   = c1 (Xσ i) (Xτ i) (Xτ k) (hA i) oτ
            A3    = c1 w (Xσ i) (Xτ k) (pσ i) ohk
            A4    = c1 w (Xσ i) (Xτ k) (pσ i) hio
            pσh   = c1 w (Xσ i) (Xτ i) (pσ i) (hA i)
            A5    = c1 w (Xτ i) (Xτ k) pσh oτ
            Q2    = rw w (Xσ k) oLpσ pσo (Xτ k) βσ (hA k)
            Q3    = aLR w (Xσ i) (Xσ k) (Xτ k) (pσ i) oσ (hA k)
            Q4    = lw w (Xσ i) (Xτ k) ohk hio (pσ i) ho
            Q5    = aRL w (Xσ i) (Xτ i) (Xτ k) (pσ i) (hA i) oτ
            Q6    = rw w (Xτ i) pσh (pτ i) (Xτ k) (cn i) oτ
            V56   = vc w (Xτ k) A4 A5 Cc Q5 Q6
            V46   = vc w (Xτ k) A3 A4 Cc Q4 V56
            V36   = vc w (Xτ k) A2 A3 Cc Q3 V46
            V26   = vc w (Xτ k) A1 A2 Cc Q2 V36 in
        vc w (Xτ k) A A1 Cc Q1 V26
      qOf (fromFree _) =
        let Q2  = rw w (Xσ k) oLpσ oσ (Xτ k) βσ (hA k)
            A2  = c1 w (Xσ k) (Xτ k) oσ (hA k) in
        vc w (Xτ k) A A1 Cc Q1 (vc w (Xτ k) A1 A2 Cc Q2 ho)
      Q = qOf sr

  ----------------------------------------------------------------------
  -- (C3) at pt, for map-only Δ (sorts, then operations S → X_k with S
  -- a sort or Δ-free).
  --
  -- Composite and identity model morphisms, built from their cells:
  -- for h : ρ₁ → ρ₂ and g : ρ₂ → ρ₃, (g ∘ h)_k := h_k ; g_k at a sort,
  -- and at an operation o the paste
  --   o₁ ; (h_k ; g_k) ⇒ (o₁ ; h_k) ; g_k ⇒ (h_i ; o₂) ; g_k
  --     ⇒ h_i ; (o₂ ; g_k) ⇒ h_i ; (g_i ; o₃) ⇒ (h_i ; g_i) ; o₃
  -- (h_o ▹ g_k, then h_i ◃ g_o, with associators; for a Δ-free source,
  -- (o₁ ; h_k) ; g_k ⇒ o₂ ; g_k ⇒ o₃). id_k := id_{X_k}, and id_o the
  -- coherence o ; id ⇒ id ; o (o ; id ⇒ o). These are arguments of
  -- Brep's cone rule along g ∘ h and along id, so the two clauses are
  -- the cells
  --
  --   coneC_k :  cone_{g∘h,k}  ⇛  a ; (cone_{h,k} ▹ g_k) ; cone_{g,k}
  --   coneId_k : cone_{id,k}   ⇛  the unitor π_k ; id ⇒ π_k
  --
  -- at each sort k. Arguments: three models and h, g (coneC); one
  -- model (coneId).

  -- A model morphism from the model at argument a to the one at b,
  -- components from c.
  morPreG : Ctx → Nat → Nat → Nat → Nat → Ctx
  morPreG Δ a b c zero    = ε
  morPreG Δ a b c (suc j) =
    morPreG Δ a b c j ▸ Cy.cylTy (Cy.datum (bvFrom a (len Δ)) (bvFrom b (len Δ)) allSel (λ i → bvar 0 (c + i)))
                                  (bvar 0 j) (entryTy′ Δ j)
    where
    entryTy′ : Ctx → Nat → Ty
    entryTy′ Δ j with lookup Δ j
    ... | just A  = A
    ... | nothing = ⋆

  mapOnlyGo : Ctx → Nat → Bool
  mapOnlyGo Δ zero    = true
  mapOnlyGo Δ (suc j) = mapOnlyGo Δ j ∧ ((j <ℕ sorts Δ) ∨ is-just (opShapeY Δ j))

  mapOnly : Ctx → Bool
  mapOnly Δ = mapOnlyGo Δ (len Δ)

  idX : Tm → Tm
  idX x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

  -- The left unitor id ; f ⇒ f for f : a → b, and back.
  luT luI : Tm → Tm → Tm → Tm
  luT a b f = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
                  (arr (arr ⋆ (var 0) (var 1)) (c1 (var 0) (var 0) (var 1) (idX (var 0)) (var 2)) (var 2))
                  (⟨⟩ ,ₛ a ,ₛ b ,ₛ f)
  luI a b f = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
                  (arr (arr ⋆ (var 0) (var 1)) (var 2) (c1 (var 0) (var 0) (var 1) (idX (var 0)) (var 2)))
                  (⟨⟩ ,ₛ a ,ₛ b ,ₛ f)

  -- Components of g ∘ h, for models at a₁, a₂, a₃, h at ch, g at cg.
  compComp : Ctx → Nat → Nat → Nat → Nat → Nat → Nat → Tm
  compComp Δ a₁ a₂ a₃ ch cg j with opShapeY Δ j
  ... | nothing = c1 (X a₁ j) (X a₂ j) (X a₃ j) (bvar 0 (ch + j)) (bvar 0 (cg + j))
    where X : Nat → Nat → Tm
          X a j = bvar 0 (a + j)
  ... | just (fromSort i , k) =
    let hk = bvar 0 (ch + k) ; gk = bvar 0 (cg + k) ; hi = bvar 0 (ch + i) ; gi = bvar 0 (cg + i)
        o₁ = bvar 0 (a₁ + j) ; o₂ = bvar 0 (a₂ + j) ; o₃ = bvar 0 (a₃ + j)
        x₁i = bvar 0 (a₁ + i) ; x₂i = bvar 0 (a₂ + i) ; x₃i = bvar 0 (a₃ + i)
        x₁k = bvar 0 (a₁ + k) ; x₂k = bvar 0 (a₂ + k) ; x₃k = bvar 0 (a₃ + k)
        hgk = c1 x₁k x₂k x₃k hk gk
        hgi = c1 x₁i x₂i x₃i hi gi
        S₀ = c1 x₁i x₁k x₃k o₁ hgk
        S₁ = c1 x₁i x₂k x₃k (c1 x₁i x₁k x₂k o₁ hk) gk
        S₂ = c1 x₁i x₂k x₃k (c1 x₁i x₂i x₂k hi o₂) gk
        S₃ = c1 x₁i x₂i x₃k hi (c1 x₂i x₂k x₃k o₂ gk)
        S₄ = c1 x₁i x₂i x₃k hi (c1 x₂i x₃i x₃k gi o₃)
        S₅ = c1 x₁i x₃i x₃k hgi o₃
        R₁ = aRL x₁i x₁k x₂k x₃k o₁ hk gk
        R₂ = rw x₁i x₂k (c1 x₁i x₁k x₂k o₁ hk) (c1 x₁i x₂i x₂k hi o₂) x₃k (bvar 0 (ch + j)) gk
        R₃ = aLR x₁i x₂i x₂k x₃k hi o₂ gk
        R₄ = lw x₁i x₂i x₃k (c1 x₂i x₂k x₃k o₂ gk) (c1 x₂i x₃i x₃k gi o₃) hi (bvar 0 (cg + j))
        R₅ = aRL x₁i x₂i x₃i x₃k hi gi o₃ in
    vc x₁i x₃k S₀ S₁ S₅ R₁ (vc x₁i x₃k S₁ S₂ S₅ R₂ (vc x₁i x₃k S₂ S₃ S₅ R₃
      (vc x₁i x₃k S₃ S₄ S₅ R₄ R₅)))
  ... | just (fromFree S , k) =
    let hk = bvar 0 (ch + k) ; gk = bvar 0 (cg + k)
        o₁ = bvar 0 (a₁ + j) ; o₂ = bvar 0 (a₂ + j) ; o₃ = bvar 0 (a₃ + j)
        x₁k = bvar 0 (a₁ + k) ; x₂k = bvar 0 (a₂ + k) ; x₃k = bvar 0 (a₃ + k)
        S₀ = c1 S x₁k x₃k o₁ (c1 x₁k x₂k x₃k hk gk)
        S₁ = c1 S x₂k x₃k (c1 S x₁k x₂k o₁ hk) gk
        S₂ = c1 S x₂k x₃k o₂ gk
        R₁ = aRL S x₁k x₂k x₃k o₁ hk gk
        R₂ = rw S x₂k (c1 S x₁k x₂k o₁ hk) o₂ x₃k (bvar 0 (ch + j)) gk in
    vc S x₃k S₀ S₁ o₃ R₁ (vc S x₃k S₁ S₂ o₃ R₂ (bvar 0 (cg + j)))

  -- Components of the identity of the model at argument a.
  idComp : Ctx → Nat → Nat → Tm
  idComp Δ a j with opShapeY Δ j
  ... | nothing = idX (bvar 0 (a + j))
  ... | just (fromSort i , k) =
    coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
        (arr (arr ⋆ (var 0) (var 1)) (c1 (var 0) (var 1) (var 1) (var 2) (idX (var 1)))
                                     (c1 (var 0) (var 0) (var 1) (idX (var 0)) (var 2)))
        (⟨⟩ ,ₛ bvar 0 (a + i) ,ₛ bvar 0 (a + k) ,ₛ bvar 0 (a + j))
  ... | just (fromFree S , k) =
    coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
        (arr (arr ⋆ (var 0) (var 1)) (c1 (var 0) (var 1) (var 1) (var 2) (idX (var 1))) (var 2))
        (⟨⟩ ,ₛ S ,ₛ bvar 0 (a + k) ,ₛ bvar 0 (a + j))

  listSub : Nat → (Nat → Tm) → Sub
  listSub zero    f = ⟨⟩
  listSub (suc n) f = listSub n f ,ₛ f n

  -- The type of coneC_k / coneId_k.
  coneCTy coneITy : Ctx → Nat → Ty
  coneCTy Δ k = arr (arr (arr ⋆ (L k) (x₃ k)) A (π₃ k)) cgh paste
    where
    m = len Δ
    TX : Nat → Ctx
    TX j = Δ ▸ tag ⋆ (bvar 0 j)
    L : Nat → Tm
    L j = allTm pt (TX j)
    x₁ x₂ x₃ : Nat → Tm
    x₁ j = bvar 0 j
    x₂ j = bvar 0 (m + j)
    x₃ j = bvar 0 (m + m + j)
    π₁ π₂ π₃ : Nat → Tm
    π₁ j = legTm pt (TX j) 0 (bvFrom 0 m)
    π₂ j = legTm pt (TX j) 0 (bvFrom m m)
    π₃ j = legTm pt (TX j) 0 (bvFrom (m + m) m)
    ch = m + m + m
    cg = m + m + m + m
    hk = bvar 0 (ch + k)
    gk = bvar 0 (cg + k)
    -- cone along h, along g, along g ∘ h.
    coneH coneG′ coneGH : Tm
    coneH  = bnd (old (brep kCone pt)) 0 (TX k) (bvFrom 0 m ++ₛ bvFrom m m ++ₛ bvFrom ch m)
    coneG′ = bnd (old (brep kCone pt)) 0 (TX k) (bvFrom m m ++ₛ bvFrom (m + m) m ++ₛ bvFrom cg m)
    coneGH = bnd (old (brep kCone pt)) 0 (TX k)
               (bvFrom 0 m ++ₛ bvFrom (m + m) m ++ₛ listSub m (compComp Δ 0 m (m + m) ch cg))
    A  = c1 (L k) (x₁ k) (x₃ k) (π₁ k) (c1 (x₁ k) (x₂ k) (x₃ k) hk gk)
    A₁ = c1 (L k) (x₂ k) (x₃ k) (c1 (L k) (x₁ k) (x₂ k) (π₁ k) hk) gk
    A₂ = c1 (L k) (x₂ k) (x₃ k) (π₂ k) gk
    cgh = coneGH
    paste = vc (L k) (x₃ k) A A₁ (π₃ k) (aRL (L k) (x₁ k) (x₂ k) (x₃ k) (π₁ k) hk gk)
              (vc (L k) (x₃ k) A₁ A₂ (π₃ k)
                  (rw (L k) (x₂ k) (c1 (L k) (x₁ k) (x₂ k) (π₁ k) hk) (π₂ k) (x₃ k) coneH gk)
                  coneG′)

  coneITy Δ k = arr (arr (arr ⋆ (L k) (x k)) A (π k)) cid unitor
    where
    m = len Δ
    TX = Δ ▸ tag ⋆ (bvar 0 k)
    L : Nat → Tm
    L _ = allTm pt TX
    x : Nat → Tm
    x j = bvar 0 j
    π : Nat → Tm
    π _ = legTm pt TX 0 (bvPre m)
    A   = c1 (L k) (x k) (x k) (π k) (idX (x k))
    cid = bnd (old (brep kCone pt)) 0 TX (bvPre m ++ₛ bvPre m ++ₛ listSub m (idComp Δ 0))
    unitor = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
                 (arr (arr ⋆ (var 0) (var 1)) (c1 (var 0) (var 1) (var 1) (var 2) (idX (var 1))) (var 2))
                 (⟨⟩ ,ₛ L k ,ₛ x k ,ₛ π k)

  ----------------------------------------------------------------------
  -- Layout of each new former: number of tags, and the type.

  -- The number of trailing tags, given Θ.
  ntagsP : Pair → P.Ctx → Nat
  ntagsP pBetaG Θ = lamTags Θ
  ntagsP pConeG Θ = P.len Θ
  ntagsP pUni   Θ = lamTags Θ + suc (N Θ)
  ntagsP pNatW  Θ = P.len Θ + 4
  ntagsP pTri   Θ = P.len Θ + 2
  ntagsP pNatWC Θ = P.len Θ + 4
  ntagsP pNatWE Θ = P.len Θ + 4
  ntagsP pNatWB Θ = P.len Θ + 4
  ntagsP pNatWG Θ = P.len Θ + 6
  ntagsP pNatWI Θ = P.len Θ + 2
  ntagsP _      Θ = 0

  -- The first θ-tag (θ has one entry at pt).
  headOrT : List Tm → Tm
  headOrT []      = var 0
  headOrT (t ∷ _) = t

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
    -- natW's side (also N3's, over the same telescope).
    natOK : List (Ty × Tm) → Bool
    natOK ((_ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 2 Tel) ∧
      (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) ∧
      wOK m (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g)
    natOK _ = false
    go : Pair → List (Ty × Tm) → Bool
    go pBetaG _ =
      side (brep kLam Θ) 0 Tel ∧ (y <ℕ N Θ) ∧ coveredUpTo βsel Θ y
    go pConeG _ =
      (y <ℕ N Θ) ∧ okBelow m (Parts.Δ p) ∧ coveredUpTo (coneSel Θ p) Θ y ∧
      allL (λ t → goodTy allSel (arr ⋆ t t)) (Parts.θs p)
    go pUni rs with partsN n (lamTags Θ) (dropR (suc (N Θ)) Tel)
    ... | nothing = false
    ... | just q  = (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR (suc (N Θ)) Tel) ∧ coveredUpTo βsel Θ (N Θ ∸ 1) ∧
                    uniFγOK Θ q (headW (Parts.rest q)) (mapL snd (drop 1 (Parts.rest q))) (drop (suc (N Θ)) rs)
    go pNatW rs = natOK rs
    -- tri and natWE are for map bodies f : W → ∀Δ.Φ at pt only (η
    -- itself also takes 2-cell bodies, and maps into limits over Θ of
    -- dimension ≤ 1, which these types do not cover).
    go pTri ((_ , W) ∷ (Af , _) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kEta Θ) 0 Tel ∧ (Af ≈Ty arr ⋆ W (allTm Θ (Parts.Tθ p)))
    go pTri _ = false
    go pNatWC ((_ , W) ∷ (A , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 2 Tel) ∧ cellBody A ∧
      wOK m (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g)
      where
      cellBody : Ty → Bool
      cellBody (arr (arr ⋆ W₀ T₀) _ _) = (W₀ ≈Tm W) ∧ (T₀ ≈Tm headOrT (Parts.θs p))
      cellBody _ = false
    go pNatWE ((_ , W) ∷ (Af , f) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kEta Θ) 0 (dropR 2 Tel) ∧
      (Af ≈Ty arr ⋆ W (allTm Θ (Parts.Tθ p))) ∧
      wOK m (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g)
    go pNatWB rs = natOK rs
    go pNatWG ((_ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ (AW″ , W″) ∷ (Ah , h) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 4 Tel) ∧
      (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) ∧
      wOK m (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g) ∧
      wOK m (AW″ , W″) ∧ (Ah ≈Ty arr ⋆ W″ W′) ∧ not (mTm 0 h)
    go pNatWI ((AW , W) ∷ (A , c) ∷ []) =
      isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 Tel ∧
      (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) ∧ wOK m (AW , W) ∧ not (mTm 0 W)
    go pConeC _ =
      isPt Θ ∧ (y <ℕ sorts (Parts.Δ p)) ∧ okBelow m (Parts.Δ p) ∧ mapOnly (Parts.Δ p)
    go pConeI _ =
      isPt Θ ∧ (y <ℕ sorts (Parts.Δ p)) ∧ okBelow m (Parts.Δ p) ∧ mapOnly (Parts.Δ p)
    go pConeY _ =
      isPt Θ ∧ okBelow m (Parts.Δ p) ∧ is-just (coneYTy (Parts.Δ p) y)
    go _ _ = false

  -- Arguments of a new comparison: a model σ (βG, tri, natWB,
  -- coneId), two models and a model morphism (coneG, coneY, as Brep's
  -- cone rule), three models and two morphisms (coneC), or none.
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
    go pConeY = Δ ⧺ shiftTel m Δ ⧺ morPre2 Δ m
    go pNatWB = Δ
    go pConeC = Δ ⧺ shiftTel m Δ ⧺ shiftTel (m + m) Δ
                  ⧺ morPreG Δ 0 m (m + m + m) m ⧺ morPreG Δ m (m + m) (m + m + m + m) m
    go pConeI = Δ
    go _      = ε     -- natW and its compatibilities, natWG, natWI: no arguments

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
      let W  = headW rs
          ΛC = lamTm Θ (dropR (suc (N Θ)) Tel)
          t  = arr (arr ⋆ W all′) ΛC f in
      if is-fwd d then t else revTy t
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
    go pNatWC d ((_ , W) ∷ (arr C₀ c c′ , α) ∷ (_ , W′) ∷ (_ , g) ∷ []) =
      let natTel : Tm → Ctx
          natTel b = Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) b ▸ tag ⋆ W′ ▸ tag (arr ⋆ W′ W) g
          nat : Tm → Tm
          nat b = bnd (cell pNatW fwd Θ) 0 (natTel b) ⟨⟩
          Λc  = lamPt Tθ W (arr ⋆ W T′) c
          Λc′ = lamPt Tθ W (arr ⋆ W T′) c′
          Λα  = lamPt Tθ W (arr C₀ c c′) α
          gc  = c1 W′ W T′ g c
          gc′ = c1 W′ W T′ g c′
          Λgc  = lamPt Tθ W′ (arr ⋆ W′ T′) gc
          Λgc′ = lamPt Tθ W′ (arr ⋆ W′ T′) gc′
          Λgα  = lamPt Tθ W′ (arr (arr ⋆ W′ T′) gc gc′) (lw W′ W T′ c c′ g α)
          gΛc  = c1 W′ W all′ g Λc
          gΛc′ = c1 W′ W all′ g Λc′
          lhs = vc W′ all′ Λgc gΛc gΛc′ (nat c) (lw W′ W all′ Λc Λc′ g Λα)
          rhs = vc W′ all′ Λgc Λgc′ gΛc′ Λgα (nat c′)
          t   = arr (arr (arr ⋆ W′ all′) Λgc gΛc′) lhs rhs in
      if is-fwd d then t else revTy t
    go pNatWE d ((_ , W) ∷ (_ , f) ∷ (_ , W′) ∷ (_ , g) ∷ []) =
      let πX   = legTm Θ Tθ 0 (bvPre m)
          fπ   = c1 W all′ T′ f πX
          gf   = c1 W′ W all′ g f
          gfπ  = c1 W′ W T′ g fπ
          gfπ′ = c1 W′ all′ T′ gf πX
          natT = Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) fπ ▸ tag ⋆ W′ ▸ tag (arr ⋆ W′ W) g
          nat  = bnd (cell pNatW fwd Θ) 0 natT ⟨⟩
          Λfπ  = lamPt Tθ W (arr ⋆ W T′) fπ
          ηf   = bnd (old (brep kEta Θ)) 0 (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W all′) f) ⟨⟩
          ηgf  = bnd (old (brep kEta Θ)) 0 (Tθ ▸ tag ⋆ W′ ▸ tag (arr ⋆ W′ all′) gf) ⟨⟩
          Λgfπ  = lamPt Tθ W′ (arr ⋆ W′ T′) gfπ
          Λgfπ′ = lamPt Tθ W′ (arr ⋆ W′ T′) gfπ′
          ΛA   = lamPt Tθ W′ (arr (arr ⋆ W′ T′) gfπ gfπ′) (aRL W′ W all′ T′ g f πX)
          gΛfπ = c1 W′ W all′ g Λfπ
          lhs = vc W′ all′ Λgfπ gΛfπ gf nat (lw W′ W all′ Λfπ f g ηf)
          rhs = vc W′ all′ Λgfπ Λgfπ′ gf ΛA ηgf
          t   = arr (arr (arr ⋆ W′ all′) Λgfπ gf) lhs rhs in
      if is-fwd d then t else revTy t
    go pNatWB d ((_ , W) ∷ (_ , c) ∷ (_ , W′) ∷ (_ , g) ∷ []) =
      let πσ  = legTm Θ Tθ 0 (bvPre m)
          nat = bnd (cell pNatW fwd Θ) 0 Tel ⟨⟩
          Λc  = lamPt Tθ W (arr ⋆ W T′) c
          gc  = c1 W′ W T′ g c
          Λgc = lamPt Tθ W′ (arr ⋆ W′ T′) gc
          gΛc = c1 W′ W all′ g Λc
          βc  = bnd (old (brep kBeta Θ)) 0 (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) c) (bvPre m)
          βgc = bnd (old (brep kBeta Θ)) 0 (Tθ ▸ tag ⋆ W′ ▸ tag (arr ⋆ W′ T′) gc) (bvPre m)
          Λgcπ = c1 W′ all′ T′ Λgc πσ
          gΛcπ = c1 W′ all′ T′ gΛc πσ
          Λcπ  = c1 W all′ T′ Λc πσ
          gΛcπ′ = c1 W′ W T′ g Λcπ
          lhs = vc W′ T′ Λgcπ gΛcπ gc (rw W′ all′ Λgc gΛc T′ nat πσ)
                  (vc W′ T′ gΛcπ gΛcπ′ gc (aLR W′ W all′ T′ g Λc πσ) (lw W′ W T′ Λcπ c g βc))
          t   = arr (arr (arr ⋆ W′ T′) Λgcπ gc) lhs βgc in
      if is-fwd d then t else revTy t
    -- natW coherent with composition in g: for h : W″ → W′, g : W′ → W,
    --   natW_{c}^{h;g}  ⇛  Λ(a) ; natW_{g;c}^{h} ; (h ◃ natW_c^g) ; a
    -- between 2-cells Λ((h;g);c) ⇒ (h;g);Λc (a the associators).
    go pNatWG d ((_ , W) ∷ (_ , c) ∷ (_ , W′) ∷ (_ , g) ∷ (_ , W″) ∷ (_ , h) ∷ []) =
      let natAt : Tm → Tm → Tm → Tm → Tm → Tm
          natAt V b V′ k U = bnd (cell pNatW fwd Θ) 0
                               (Tθ ▸ tag ⋆ V ▸ tag (arr ⋆ V T′) b ▸ tag ⋆ V′ ▸ tag (arr ⋆ V′ U) k) ⟨⟩
          hg    = c1 W″ W′ W h g
          gc    = c1 W′ W T′ g c
          hg-c  = c1 W″ W T′ hg c
          h-gc  = c1 W″ W′ T′ h gc
          Λc    = lamPt Tθ W (arr ⋆ W T′) c
          Λgc   = lamPt Tθ W′ (arr ⋆ W′ T′) gc
          Λhg-c = lamPt Tθ W″ (arr ⋆ W″ T′) hg-c
          Λh-gc = lamPt Tθ W″ (arr ⋆ W″ T′) h-gc
          gΛc   = c1 W′ W all′ g Λc
          hΛgc  = c1 W″ W′ all′ h Λgc
          h-gΛc = c1 W″ W′ all′ h gΛc
          hg-Λc = c1 W″ W all′ hg Λc
          Λa    = lamPt Tθ W″ (arr (arr ⋆ W″ T′) hg-c h-gc) (aLR W″ W′ W T′ h g c)
          lhs   = natAt W c W″ hg W
          rhs   = vc W″ all′ Λhg-c Λh-gc hg-Λc Λa
                    (vc W″ all′ Λh-gc hΛgc hg-Λc (natAt W′ gc W″ h W′)
                      (vc W″ all′ hΛgc h-gΛc hg-Λc (lw W″ W′ all′ Λgc gΛc h (natAt W c W′ g W))
                        (aRL W″ W′ W all′ h g Λc)))
          t     = arr (arr (arr ⋆ W″ all′) Λhg-c hg-Λc) lhs rhs in
      if is-fwd d then t else revTy t
    -- natW at the identity: natW_c^{id} ⇛ Λ(λ) ; λ⁻¹, between 2-cells
    -- Λ(id;c) ⇒ id;Λc (λ the left unitor).
    go pNatWI d ((_ , W) ∷ (_ , c) ∷ []) =
      let iW    = idX W
          ic    = c1 W W T′ iW c
          Λc    = lamPt Tθ W (arr ⋆ W T′) c
          Λic   = lamPt Tθ W (arr ⋆ W T′) ic
          iΛc   = c1 W W all′ iW Λc
          nat   = bnd (cell pNatW fwd Θ) 0
                    (Tθ ▸ tag ⋆ W ▸ tag (arr ⋆ W T′) c ▸ tag ⋆ W ▸ tag (arr ⋆ W W) iW) ⟨⟩
          Λλ    = lamPt Tθ W (arr (arr ⋆ W T′) ic c) (luT W T′ c)
          rhs   = vc W all′ Λic Λc iΛc Λλ (luI W all′ Λc)
          t     = arr (arr (arr ⋆ W all′) Λic iΛc) nat rhs in
      if is-fwd d then t else revTy t
    go pConeC d _ = if is-fwd d then coneCTy (Parts.Δ p) y else revTy (coneCTy (Parts.Δ p) y)
    go pConeI d _ = if is-fwd d then coneITy (Parts.Δ p) y else revTy (coneITy (Parts.Δ p) y)
    go pConeY d _ with coneYTy (Parts.Δ p) y
    ... | just t  = if is-fwd d then t else revTy t
    ... | nothing = ⋆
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
  fullSide (dz b)        y Tel = Des.DesConstruction.side K CF dz b y Tel

  fullArgs : CF → Nat → Ctx → Ctx
  fullArgs (old b)       y Tel = args b y Tel
  fullArgs (cell pr _ Θ) y Tel = cellArgs pr Θ y Tel
  fullArgs (law _ pr Θ)  y Tel = pairArgs pr Θ y Tel
  fullArgs (dz b)        y Tel = Des.DesConstruction.args K CF dz b y Tel

  fullRes : CF → Nat → Ctx → Ty
  fullRes (old b)       y Tel = res b y Tel
  fullRes (cell pr d Θ) y Tel = cellRes pr d Θ y Tel
  fullRes (law s pr Θ)  y Tel = lawTy s pr Θ y Tel
  fullRes (dz b)        y Tel = Des.DesConstruction.res K CF dz b y Tel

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
