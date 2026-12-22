------------------------------------------------------------------------
-- Examples for CaTTExp.Binder.BrepCoh (ledger S52 (b2), (b5)), checked
-- by the certified checker (CaTTExp.Binder.CheckWith, plain CaTT's
-- side condition). Every statement is `refl`.
--
-- Positive, at the arrow diagram Θ = (x, y, f : x → y), θ := (⊤, X, z)
-- over Δ = (X, z : ⊤ → X, s : X → X), with the cone body of
-- BrepExamples (apex ⊤, legs id_⊤ and z, the cone cell over z):
--   * βG⁻ and βG at each of the three cone cells, at a model σ;
--   * coneG and coneG⁻ at each cone cell, along a model morphism;
--   * uni at the arrow diagram, with f := Λc and γ := the βG⁻
--     components at the variable model;
--   * each law former, at a selection of cone cells;
--   * coneG± at a loop and at two parallel arrows.
-- At pt (ℕ):
--   * uni with c := f ; π_X and γ the endo-coherence on f ; π_X has
--     exactly the type of Brep's η at f;
--   * coneG at pt has exactly the type of Brep's cone rule;
--   * natW (Λ(g ; c) ⇒ g ; Λc) and tri (η_f ▹ π_σ ⇛ β_{f;π_X});
--   * every result type is well formed.
-- (C2) coneY at ℕ's z (Δ-free source) and s, and across the two sorts
-- of even/odd; (C3) coneC and coneId at ℕ and at both sorts of
-- even/odd; their laws. Each result type well formed.
-- Negative: a cone cell out of range, a diagram with a 2-cell (not
-- covered by K₁), a γ of the wrong type, g mentioning Δ, a `cell`
-- former for one of Brep's own pairs.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (BF; brep; kAll; kLeg; kLam; kBeta; kBetaI; kEta; kEtaI; kCone; kConeI; kLamU; kBetaU; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepCohExamples where

data NK : Set where
  ⊤c : NK

base : CBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK CF as Syntax

𝕊 = cohSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark
open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (tag; comp; allTm; legTm; lamOf; morPre2; shiftTel; cellTy)

open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT NK CF (λ _ → old (brep kAll pt)) (λ _ → true) (λ _ → false) using (𝕊c)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

wfTy : Ctx → Tm → Bool
wfTy Γ t = ok (tyOf Γ t >>= λ A → ctx? (Γ ▸ A) >>= λ _ → just tt)

X : Tm
X = bvar 0 0

one : Tm
one = cst ⊤c

idT : Tm → Tm
idT x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

------------------------------------------------------------------------
-- Δ = (X, z, s), models.

Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X X

Γm : Ctx
Γm = ε ▸ ⋆ ▸ arr ⋆ one (var 0) ▸ arr ⋆ (var 0) (var 0)

σm : Sub
σm = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2

-- Two models and a model morphism between them, opened.
Γc : Ctx
Γc = openTel 0 (Δℕ ⧺ shiftTel 3 Δℕ ⧺ morPre2 Δℕ 3)

_ : ok (ctx? Γc) ≡ true
_ = refl

------------------------------------------------------------------------
-- The arrow diagram, θ := (⊤, X, z).

Arr : P.Ctx
Arr = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

TθA : Ctx
TθA = Δℕ ▸ tag ⋆ one ▸ tag ⋆ X ▸ tag (arr ⋆ one X) (bvar 0 1)

allA : Tm
allA = allTm Arr TθA

-- The cone body over θ with apex ⊤ (BrepExamples).
cellF : Tm
cellF = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
            (cellTy Arr 2 (var 0 ∷ var 1 ∷ var 2 ∷ var 0 ∷ idT (var 0) ∷ var 2 ∷ []))
            (⟨⟩ ,ₛ one ,ₛ X ,ₛ bvar 0 1)

lamTelA : Ctx
lamTelA = TθA ▸ tag ⋆ one ▸ tag (arr ⋆ one one) (idT one) ▸ tag (arr ⋆ one X) (bvar 0 1)
              ▸ tag (cellTy Arr 2 (one ∷ X ∷ bvar 0 1 ∷ one ∷ idT one ∷ bvar 0 1 ∷ [])) cellF

lamA : Tm
lamA = bnd (old (brep kLam Arr)) 0 lamTelA ⟨⟩

_ : tyOf ε lamA ≡ just (arr ⋆ one allA)
_ = refl

βGI βGf : Nat → Sub → Tm
βGI g σ = bnd (cell pBetaG bwd Arr) g lamTelA σ
βGf g σ = bnd (cell pBetaG fwd Arr) g lamTelA σ

-- βG⁻ at the object x (θ_x = ⊤): c_x[σ] = id_⊤ ⇒ Λc ; π_σx.
_ : tyOf Γm (βGI 0 σm) ≡ just (arr (arr ⋆ one one) (idT one)
      (Cy.lwT 0 0 lamA one (legTm Arr TθA 0 σm) (arr ⋆ allA one)))
_ = refl

-- All three cells, both directions: well typed, result well formed.
_ : wfTy Γm (βGI 0 σm) ∷ wfTy Γm (βGI 1 σm) ∷ wfTy Γm (βGI 2 σm) ∷
    wfTy Γm (βGf 0 σm) ∷ wfTy Γm (βGf 1 σm) ∷ wfTy Γm (βGf 2 σm) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The component at the cone cell over z is a 3-cell (the cell's own
-- type is a 2-cell type).
_ : (tyOf Γm (βGI 2 σm) >>= λ A → just (dim A)) ≡ just 3
_ = refl

-- No cell 3.
_ : ok (tyOf Γm (βGI 3 σm)) ≡ false
_ = refl

-- coneG at each cell, along h.
coneGA : Dir → Nat → Tm
coneGA d g = bnd (cell pConeG d Arr) g TθA (fresh 0 9)

_ : wfTy Γc (coneGA fwd 0) ∷ wfTy Γc (coneGA fwd 1) ∷ wfTy Γc (coneGA fwd 2) ∷
    wfTy Γc (coneGA bwd 0) ∷ wfTy Γc (coneGA bwd 1) ∷ wfTy Γc (coneGA bwd 2) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- At the object y (θ_y = X): π_σy ; h_X ⇒ π_τy.
_ : tyOf Γc (coneGA fwd 1)
    ≡ just (arr (arr ⋆ allA (var 3))
                (comp (legTm Arr TθA 1 (fresh 0 3)) (arr ⋆ allA (var 0)) (var 3) (var 6))
                (legTm Arr TθA 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5)))
_ = refl

-- uni at the arrow diagram: f := Λc, γ := the βG⁻ components at the
-- variable model (inside the telescope).
γA : Nat → Tm
γA g = bnd (cell pBetaG bwd Arr) g lamTelA (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)

-- The types of the γ tags, as the side condition computes them.
open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (compTy; uniD; partsN; Parts)

γTy : Nat → Ty
γTy g with partsN 3 7 lamTelA
... | just p  = compTy (uniD Arr p one (idT one ∷ bvar 0 1 ∷ cellF ∷ []) lamA (γA 0 ∷ γA 1 ∷ γA 2 ∷ [])) Arr g
... | nothing = ⋆

uniTelA : Ctx
uniTelA = lamTelA ▸ tag (arr ⋆ one allA) lamA ▸ tag (γTy 0) (γA 0) ▸ tag (γTy 1) (γA 1) ▸ tag (γTy 2) (γA 2)

uniA : Dir → Tm
uniA d = bnd (cell pUni d Arr) 0 uniTelA ⟨⟩

_ : tyOf ε (uniA fwd) ∷ tyOf ε (uniA bwd) ∷ []
    ≡ just (arr (arr ⋆ one allA) lamA lamA) ∷ just (arr (arr ⋆ one allA) lamA lamA) ∷ []
_ = refl

-- γ's cells swapped: rejected.
_ : ok (tyOf ε (bnd (cell pUni fwd Arr) 0
          (lamTelA ▸ tag (arr ⋆ one allA) lamA ▸ tag (γTy 1) (γA 1) ▸ tag (γTy 0) (γA 0) ▸ tag (γTy 2) (γA 2)) ⟨⟩))
    ≡ false
_ = refl

-- Inverse laws at the arrow diagram.
lawsA : List Bool
lawsA =
  wfTy Γm (bnd (law lawL pBetaG Arr) 2 lamTelA σm) ∷ wfTy Γm (bnd (law lawR pBetaG Arr) 2 lamTelA σm) ∷
  wfTy Γm (bnd (law lawL pBetaG Arr) 0 lamTelA σm) ∷
  wfTy Γc (bnd (law lawL pConeG Arr) 2 TθA (fresh 0 9)) ∷ wfTy Γc (bnd (law lawR pConeG Arr) 1 TθA (fresh 0 9)) ∷
  wfTy ε (bnd (law lawL pUni Arr) 0 uniTelA ⟨⟩) ∷ wfTy ε (bnd (law lawR pUni Arr) 0 uniTelA ⟨⟩) ∷ []

_ : lawsA ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- pt: ℕ := ∀(X, z, s).X.

Tθ : Ctx
Tθ = Δℕ ▸ tag ⋆ X

ℕ : Tm
ℕ = allTm pt Tθ

πat : Sub → Tm
πat σ = legTm pt Tθ 0 σ

πX : Tm
πX = πat (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)

zero′ : Tm
zero′ = bnd (old (brep kLam pt)) 0 (Tθ ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 1)) ⟨⟩

sBody : Tm
sBody = comp πX (arr ⋆ ℕ X) X (bvar 0 2)

sTel : Ctx
sTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody

suc′ : Tm
suc′ = bnd (old (brep kLam pt)) 0 sTel ⟨⟩

eTel : Ctx
eTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′

-- coneG at pt has the type of Brep's cone rule.
_ : tyOf Γc (bnd (cell pConeG fwd pt) 0 Tθ (fresh 0 9)) ≡ tyOf Γc (bnd (old (brep kCone pt)) 0 Tθ (fresh 0 9))
_ = refl

_ : wfTy Γc (bnd (cell pConeG fwd pt) 0 Tθ (fresh 0 9)) ≡ true
_ = refl

-- βG⁻ at pt, beside Brep's β⁻ (both well formed).
_ : wfTy Γm (bnd (cell pBetaG bwd pt) 0 sTel σm) ∷ wfTy Γm (bnd (old (brep kBetaI pt)) 0 sTel σm) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- uni at pt with c := f ; π_X (f := suc), γ := a coherence
-- f ; π_X ⇒ f ; π_X: the cylinder's b-side, the left whisker of f by
-- π_X, is the same term as the composite at pt (checked below). So
-- uni : Λ(f ; π_X) ⇒ f, the type of Brep's η at f.
fπ : Tm
fπ = comp suc′ (arr ⋆ ℕ ℕ) X πX

fπTel : Ctx
fπTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) fπ

γTyPt : Ty
γTyPt with partsN 1 3 fπTel
... | just p  = compTy (uniD pt p ℕ (fπ ∷ []) suc′ []) pt 0
... | nothing = ⋆

lwFπ : Tm
lwFπ = Cy.lwT 0 0 suc′ ℕ πX (arr ⋆ ℕ X)

_ : γTyPt ≡ arr (arr ⋆ ℕ X) fπ lwFπ
_ = refl

_ : lwFπ ≡ fπ
_ = refl

-- The pure coherence over x → y → z from the composite to the left
-- whisker (the same term, so an endo-coherence).
PC3 : Ctx
PC3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)

γpt : Tm
γpt = coh PC3 (arr (arr ⋆ (var 0) (var 3))
                   (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4))
                   (Cy.lwT 0 0 (var 2) (var 0) (var 4) (arr ⋆ (var 1) (var 3))))
          (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ suc′ ,ₛ X ,ₛ πX)

uniTelPt : Ctx
uniTelPt = fπTel ▸ tag (arr ⋆ ℕ ℕ) suc′ ▸ tag γTyPt γpt

_ : tyOf ε (bnd (cell pUni fwd pt) 0 uniTelPt ⟨⟩) ≡ tyOf ε (bnd (old (brep kEta pt)) 0 eTel ⟨⟩)
_ = refl

_ : wfTy ε (bnd (cell pUni fwd pt) 0 uniTelPt ⟨⟩) ≡ true
_ = refl

------------------------------------------------------------------------
-- (C1) at pt.

-- natW: c := π_X ; s over W := ℕ, g := zero : ⊤ → ℕ.
natTel : Ctx
natTel = sTel ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′

natW : Dir → Tm
natW d = bnd (cell pNatW d pt) 0 natTel ⟨⟩

_ : tyOf ε (natW fwd)
    ≡ just (arr (arr ⋆ one ℕ)
                (lamOf Tθ one (arr ⋆ one X) (comp zero′ (arr ⋆ one ℕ) X sBody))
                (comp zero′ (arr ⋆ one ℕ) ℕ suc′))
_ = refl

_ : wfTy ε (natW fwd) ∷ wfTy ε (natW bwd) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- g may not mention Δ. The side condition itself rejects g := z
-- (evaluated directly: this tag is also ill typed, as no well-typed
-- map ⊤ → ℕ over Γ, Δ mentions Δ here, so the kernel's telescope
-- premise would reject it too).
open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (fullSide)

nTelΔ : Ctx
nTelΔ = sTel ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) (bvar 0 1)

_ : fullSide (cell pNatW fwd pt) 0 natTel ∷ fullSide (cell pNatW fwd pt) 0 nTelΔ ∷ [] ≡ true ∷ false ∷ []
_ = refl

-- tri only at selector 0.
_ : ok (tyOf Γm (bnd (cell pTri fwd pt) 7 eTel σm)) ∷ ok (tyOf Γm (bnd (law lawL pTri pt) 7 eTel σm)) ∷ []
    ≡ false ∷ false ∷ []
_ = refl

-- tri at f := suc, at the model σm: a 3-cell between η_f ▹ π_σ and
-- β_{f;π_X}.
triT : Dir → Tm
triT d = bnd (cell pTri d pt) 0 eTel σm

_ : (tyOf Γm (triT fwd) >>= λ A → just (dim A)) ∷ (tyOf Γm (triT bwd) >>= λ A → just (dim A)) ∷ []
    ≡ just 3 ∷ just 3 ∷ []
_ = refl

_ : wfTy Γm (triT fwd) ∷ wfTy Γm (triT bwd) ∷ [] ≡ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Inverse laws at pt: Brep's pairs and the new ones.

lawsPt : List Bool
lawsPt =
  wfTy Γm (bnd (law lawL pBeta pt) 0 sTel σm) ∷ wfTy Γm (bnd (law lawR pBeta pt) 0 sTel σm) ∷
  wfTy ε  (bnd (law lawL pEta pt) 0 eTel ⟨⟩) ∷ wfTy ε (bnd (law lawR pEta pt) 0 eTel ⟨⟩) ∷
  wfTy Γc (bnd (law lawL pCone pt) 0 Tθ (fresh 0 9)) ∷ wfTy Γc (bnd (law lawR pCone pt) 0 Tθ (fresh 0 9)) ∷
  wfTy ε  (bnd (law lawL pNatW pt) 0 natTel ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatW pt) 0 natTel ⟨⟩) ∷
  wfTy Γm (bnd (law lawL pTri pt) 0 eTel σm) ∷ wfTy Γm (bnd (law lawR pTri pt) 0 eTel σm) ∷ []

_ : lawsPt ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The law for β at σm, exactly: β⁻ ; β ⇒ id at c[σ] = π_σ ; f.
βpt βIpt : Tm
βpt  = bnd (old (brep kBeta pt)) 0 sTel σm
βIpt = bnd (old (brep kBetaI pt)) 0 sTel σm

cσ πΛ : Tm
cσ = comp (πat σm) (arr ⋆ ℕ (var 0)) (var 0) (var 2)
πΛ = comp suc′ (arr ⋆ ℕ ℕ) (var 0) (πat σm)

open import CaTTExp.Binder.Des using (module DesConstruction)
open DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to vcomp; idc to idcell)

_ : tyOf Γm (bnd (law lawL pBeta pt) 0 sTel σm)
    ≡ just (arr (arr (arr ⋆ ℕ (var 0)) cσ cσ)
                (vcomp 1 (⟨⟩ ,ₛ ℕ ,ₛ var 0) cσ πΛ βIpt cσ βpt)
                (idcell 1 (⟨⟩ ,ₛ ℕ ,ₛ var 0) cσ))
_ = refl

------------------------------------------------------------------------
-- Negative.

-- A diagram with a 2-cell (the 2-disk): its cone cell over the 2-cell
-- has a ∗₁-composite in its type, which K₁ does not cover.
D2 : P.Ctx
D2 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)
         P.▸ P.arr (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) (P.var 3)

-- Over Δ empty, θ the variables of a context Γ₂ = D².
Γ₂ : Ctx
Γ₂ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)

TθD : Ctx
TθD = ε ▸ tag ⋆ (var 0) ▸ tag ⋆ (var 1) ▸ tag (arr ⋆ (var 0) (var 1)) (var 2)
        ▸ tag (arr ⋆ (var 0) (var 1)) (var 3) ▸ tag (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)) (var 4)

-- The limit and its legs exist; coneG is rejected at the cell over
-- the 2-cell (index 4) and accepted below it.
_ : ok (tyOf Γ₂ (allTm D2 TθD)) ∷ ok (tyOf Γ₂ (legTm D2 TθD 4 ⟨⟩)) ∷
    ok (tyOf Γ₂ (bnd (cell pConeG fwd D2) 4 TθD ⟨⟩)) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

-- `cell` is not a former for Brep's own pairs.
_ : ok (tyOf Γm (bnd (cell pBeta fwd pt) 0 sTel σm)) ≡ false
_ = refl

-- Below the 2-cell, coneG over the 2-disk is accepted (the cell over
-- the arrow f, index 2).
_ : wfTy Γ₂ (bnd (cell pConeG fwd D2) 2 TθD ⟨⟩) ≡ true
_ = refl

-- βG⁻ at pt has exactly the type of Brep's β⁻ (the cylinder's left
-- whisker at an object is Brep's composite).
_ : tyOf Γm (bnd (cell pBetaG bwd pt) 0 sTel σm) ≡ tyOf Γm (bnd (old (brep kBetaI pt)) 0 sTel σm)
_ = refl

-- Every comparison and law is inv for the mark judgment with (HEAD-inv)
-- at cohInv?; Brep's Λ is not.
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)

_ : headMark Γm minv (βGI 2 σm) ∷ headMark Γc minv (coneGA bwd 1) ∷
    headMark Γm minv (bnd (law lawL pBeta pt) 0 sTel σm) ∷ headMark ε minv lamA ∷ []
    ≡ true ∷ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Other diagrams of dimension 1: a loop and two parallel arrows.

-- The loop (x, e : x → x), θ := (X, s).
Loop : P.Ctx
Loop = P.ε P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 0)

TθL : Ctx
TθL = Δℕ ▸ tag ⋆ X ▸ tag (arr ⋆ X X) (bvar 0 2)

_ : wfTy Γc (bnd (cell pConeG fwd Loop) 0 TθL (fresh 0 9)) ∷ wfTy Γc (bnd (cell pConeG fwd Loop) 1 TθL (fresh 0 9)) ∷
    wfTy Γc (bnd (cell pConeG bwd Loop) 1 TθL (fresh 0 9)) ∷ wfTy Γc (bnd (law lawL pConeG Loop) 1 TθL (fresh 0 9)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Two parallel arrows (x, y, e, e′ : x → y), θ := (⊤, X, z, z).
Par : P.Ctx
Par = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

TθP : Ctx
TθP = Δℕ ▸ tag ⋆ one ▸ tag ⋆ X ▸ tag (arr ⋆ one X) (bvar 0 1) ▸ tag (arr ⋆ one X) (bvar 0 1)

_ : wfTy Γc (bnd (cell pConeG fwd Par) 2 TθP (fresh 0 9)) ∷ wfTy Γc (bnd (cell pConeG fwd Par) 3 TθP (fresh 0 9)) ∷
    wfTy Γc (bnd (law lawR pConeG Par) 3 TθP (fresh 0 9)) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- (C2) at pt: coneY, the cone cells as a modification from π_σ ; h to
-- π_τ, at each operation of Δ = (X, z : ⊤ → X, s : X → X), along the
-- model morphism h of Γc. z has a Δ-free source, s a sort source.

coneYT : Dir → Nat → Tm
coneYT d y = bnd (cell pConeY d pt) y Δℕ (fresh 0 9)

_ : (tyOf Γc (coneYT fwd 1) >>= λ A → just (dim A)) ∷ (tyOf Γc (coneYT fwd 2) >>= λ A → just (dim A)) ∷ []
    ≡ just 3 ∷ just 3 ∷ []
_ = refl

_ : wfTy Γc (coneYT fwd 1) ∷ wfTy Γc (coneYT fwd 2) ∷ wfTy Γc (coneYT bwd 1) ∷ wfTy Γc (coneYT bwd 2) ∷
    wfTy Γc (bnd (law lawL pConeY pt) 2 Δℕ (fresh 0 9)) ∷ wfTy Γc (bnd (law lawR pConeY pt) 1 Δℕ (fresh 0 9)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Not at a sort, not out of range, not at a non-pt diagram.
_ : ok (tyOf Γc (coneYT fwd 0)) ∷ ok (tyOf Γc (coneYT fwd 3)) ∷
    ok (tyOf Γc (bnd (cell pConeY fwd Arr) 2 Δℕ (fresh 0 9))) ∷ []
    ≡ false ∷ false ∷ false ∷ []
_ = refl

-- Two sorts (even/odd): Δ = (E, O, z : ⊤ → E, se : E → O, so : O → E);
-- coneY at se and so, whose source and target sorts differ.
Δeo : Ctx
Δeo = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ one (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 1) ▸ arr ⋆ (bvar 0 1) (bvar 0 0)

Γeo : Ctx
Γeo = openTel 0 (Δeo ⧺ shiftTel 5 Δeo ⧺ morPre2 Δeo 5)

_ : ok (ctx? Γeo) ∷
    wfTy Γeo (bnd (cell pConeY fwd pt) 2 Δeo (fresh 0 15)) ∷
    wfTy Γeo (bnd (cell pConeY fwd pt) 3 Δeo (fresh 0 15)) ∷
    wfTy Γeo (bnd (cell pConeY bwd pt) 4 Δeo (fresh 0 15)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- (C3) at pt: the cone rule along a composite g ∘ h and along id.

open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (morPreG)

-- Three models and h : ρ₁ → ρ₂, g : ρ₂ → ρ₃, opened.
Γ3 : Ctx
Γ3 = openTel 0 (Δℕ ⧺ shiftTel 3 Δℕ ⧺ shiftTel 6 Δℕ ⧺ morPreG Δℕ 0 3 9 3 ⧺ morPreG Δℕ 3 6 12 3)

_ : ok (ctx? Γ3) ∷
    wfTy Γ3 (bnd (cell pConeC fwd pt) 0 Δℕ (fresh 0 15)) ∷
    wfTy Γ3 (bnd (cell pConeC bwd pt) 0 Δℕ (fresh 0 15)) ∷
    wfTy Γ3 (bnd (law lawL pConeC pt) 0 Δℕ (fresh 0 15)) ∷
    wfTy Γm (bnd (cell pConeI fwd pt) 0 Δℕ σm) ∷
    wfTy Γm (bnd (cell pConeI bwd pt) 0 Δℕ σm) ∷
    wfTy Γm (bnd (law lawR pConeI pt) 0 Δℕ σm) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Only at a sort.
_ : ok (tyOf Γ3 (bnd (cell pConeC fwd pt) 1 Δℕ (fresh 0 15))) ∷ ok (tyOf Γm (bnd (cell pConeI fwd pt) 2 Δℕ σm)) ∷ []
    ≡ false ∷ false ∷ []
_ = refl

-- Even/odd, at both sorts.
Γ3eo : Ctx
Γ3eo = openTel 0 (Δeo ⧺ shiftTel 5 Δeo ⧺ shiftTel 10 Δeo ⧺ morPreG Δeo 0 5 15 5 ⧺ morPreG Δeo 5 10 20 5)

Γeo1 : Ctx
Γeo1 = openTel 0 Δeo

_ : ok (ctx? Γ3eo) ∷
    wfTy Γ3eo (bnd (cell pConeC fwd pt) 0 Δeo (fresh 0 25)) ∷
    wfTy Γ3eo (bnd (cell pConeC fwd pt) 1 Δeo (fresh 0 25)) ∷
    wfTy Γeo1 (bnd (cell pConeI fwd pt) 1 Δeo (fresh 0 5)) ∷
    wfTy Γeo1 (bnd (cell pConeI fwd pt) 0 Δeo (fresh 0 5)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The remaining laws of the (C2)/(C3) pairs.
_ : wfTy Γc (bnd (law lawR pConeY pt) 2 Δℕ (fresh 0 9)) ∷ wfTy Γc (bnd (law lawL pConeY pt) 1 Δℕ (fresh 0 9)) ∷
    wfTy Γ3 (bnd (law lawR pConeC pt) 0 Δℕ (fresh 0 15)) ∷ wfTy Γm (bnd (law lawL pConeI pt) 0 Δℕ σm) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- An operation into a Δ-free target: Δ = (X, z : ⊤ → X, t : X → ⊤).
-- coneY is stated at z, not at t; Δ is not map-only, so coneC and
-- coneId are rejected.
Δt : Ctx
Δt = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X one

Γt : Ctx
Γt = openTel 0 (Δt ⧺ shiftTel 3 Δt ⧺ morPre2 Δt 3)

Γt3 : Ctx
Γt3 = openTel 0 (Δt ⧺ shiftTel 3 Δt ⧺ shiftTel 6 Δt ⧺ morPreG Δt 0 3 9 3 ⧺ morPreG Δt 3 6 12 3)

_ : wfTy Γt (bnd (cell pConeY fwd pt) 1 Δt (fresh 0 9)) ∷ ok (tyOf Γt (bnd (cell pConeY fwd pt) 2 Δt (fresh 0 9))) ∷
    ok (tyOf Γt3 (bnd (cell pConeC fwd pt) 0 Δt (fresh 0 15))) ∷
    ok (tyOf (openTel 0 Δt) (bnd (cell pConeI fwd pt) 0 Δt (fresh 0 3))) ∷ []
    ≡ true ∷ false ∷ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- (C1) at pt: natW's compatibilities, at ℕ with W := ℕ, W′ := ⊤,
-- g := zero.

-- The identity 2-cell on a map.
idC : Tm → Tm → Tm → Tm
idC a b t = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
                (⟨⟩ ,ₛ a ,ₛ b ,ₛ t)

-- N1: natW natural in a cell body α : c ⇒ c′ (here c = c′ = π_X ; s,
-- α the identity).
n1Tel : Ctx
n1Tel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr ⋆ ℕ X) sBody sBody) (idC ℕ X sBody)
           ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′

-- N2: natW compatible with η, at f := suc.
n2Tel : Ctx
n2Tel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′ ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′

_ : (tyOf ε (bnd (cell pNatWC fwd pt) 0 n1Tel ⟨⟩) >>= λ A → just (dim A)) ∷
    (tyOf ε (bnd (cell pNatWE fwd pt) 0 n2Tel ⟨⟩) >>= λ A → just (dim A)) ∷
    (tyOf Γm (bnd (cell pNatWB fwd pt) 0 natTel σm) >>= λ A → just (dim A)) ∷ []
    ≡ just 3 ∷ just 3 ∷ just 3 ∷ []
_ = refl

_ : wfTy ε (bnd (cell pNatWC fwd pt) 0 n1Tel ⟨⟩) ∷ wfTy ε (bnd (cell pNatWC bwd pt) 0 n1Tel ⟨⟩) ∷
    wfTy ε (bnd (cell pNatWE fwd pt) 0 n2Tel ⟨⟩) ∷ wfTy ε (bnd (cell pNatWE bwd pt) 0 n2Tel ⟨⟩) ∷
    wfTy Γm (bnd (cell pNatWB fwd pt) 0 natTel σm) ∷ wfTy Γm (bnd (cell pNatWB bwd pt) 0 natTel σm) ∷
    wfTy ε (bnd (law lawL pNatWC pt) 0 n1Tel ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatWC pt) 0 n1Tel ⟨⟩) ∷
    wfTy ε (bnd (law lawL pNatWE pt) 0 n2Tel ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatWE pt) 0 n2Tel ⟨⟩) ∷
    wfTy Γm (bnd (law lawL pNatWB pt) 0 natTel σm) ∷ wfTy Γm (bnd (law lawR pNatWB pt) 0 natTel σm) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Negatives: selector ≠ 0; N1 with a map (not a cell) body; g
-- mentioning Δ (side condition evaluated directly).
_ : ok (tyOf ε (bnd (cell pNatWC fwd pt) 1 n1Tel ⟨⟩)) ∷
    ok (tyOf ε (bnd (cell pNatWC fwd pt) 0 natTel ⟨⟩)) ∷
    fullSide (cell pNatWE fwd pt) 0 (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′ ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) (bvar 0 1)) ∷ []
    ≡ false ∷ false ∷ false ∷ []
_ = refl

-- Brep's Λ on a 3-cell body (the identity on the identity of π_X ; s);
-- N1 itself is stated for 2-cell bodies only (rejected below).
id3 : Tm
id3 = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3))
          (arr (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 4))
          (⟨⟩ ,ₛ ℕ ,ₛ X ,ₛ sBody ,ₛ sBody ,ₛ idC ℕ X sBody)

_ : wfTy ε (bnd (old (brep kLam pt)) 0
              (Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr (arr ⋆ ℕ X) sBody sBody) (idC ℕ X sBody) (idC ℕ X sBody)) id3) ⟨⟩) ≡ true
_ = refl

-- N1 with a non-identity cell body: the unitor c ⇒ c ; id_X. This is
-- the example that distinguishes natW_c from natW_c′ in N1's sides.
sBodyId : Tm
sBodyId = comp sBody (arr ⋆ ℕ X) X (idT X)

ruC : Tm
ruC = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
          (arr (arr ⋆ (var 0) (var 1)) (var 2) (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 1) (idT (var 1))))
          (⟨⟩ ,ₛ ℕ ,ₛ X ,ₛ sBody)

n1Tel′ : Ctx
n1Tel′ = Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr ⋆ ℕ X) sBody sBodyId) ruC ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′

_ : wfTy ε (bnd (cell pNatWC fwd pt) 0 n1Tel′ ⟨⟩) ∷ wfTy ε (bnd (cell pNatWC bwd pt) 0 n1Tel′ ⟨⟩) ∷
    wfTy ε (bnd (law lawL pNatWC pt) 0 n1Tel′ ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatWC pt) 0 n1Tel′ ⟨⟩) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- More negatives: N1 with a body over W := ⊤ while W's tag is ℕ;
-- N1 at a 3-cell body; N3 with a cell body.
_ : ok (tyOf ε (bnd (cell pNatWC fwd pt) 0
          (Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 1)) (idC one X (bvar 0 1))
              ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′) ⟨⟩)) ∷
    ok (tyOf ε (bnd (cell pNatWC fwd pt) 0
          (Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr (arr ⋆ ℕ X) sBody sBody) (idC ℕ X sBody) (idC ℕ X sBody)) id3
              ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′) ⟨⟩)) ∷
    ok (tyOf Γm (bnd (cell pNatWB fwd pt) 0 n1Tel σm)) ∷ []
    ≡ false ∷ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- (C1) at pt: natW coherent with composition (N4, natWG) and identities
-- (N5, natWI) in g, at ℕ with c := π_X ; s : ℕ → X, g := suc : ℕ → ℕ,
-- h := zero : ⊤ → ℕ.

n4Tel : Ctx
n4Tel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′
           ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) zero′

n5Tel : Ctx
n5Tel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody

_ : (tyOf ε (bnd (cell pNatWG fwd pt) 0 n4Tel ⟨⟩) >>= λ A → just (dim A)) ∷
    (tyOf ε (bnd (cell pNatWI fwd pt) 0 n5Tel ⟨⟩) >>= λ A → just (dim A)) ∷ []
    ≡ just 3 ∷ just 3 ∷ []
_ = refl

_ : wfTy ε (bnd (cell pNatWG fwd pt) 0 n4Tel ⟨⟩) ∷ wfTy ε (bnd (cell pNatWG bwd pt) 0 n4Tel ⟨⟩) ∷
    wfTy ε (bnd (law lawL pNatWG pt) 0 n4Tel ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatWG pt) 0 n4Tel ⟨⟩) ∷
    wfTy ε (bnd (cell pNatWI fwd pt) 0 n5Tel ⟨⟩) ∷ wfTy ε (bnd (cell pNatWI bwd pt) 0 n5Tel ⟨⟩) ∷
    wfTy ε (bnd (law lawL pNatWI pt) 0 n5Tel ⟨⟩) ∷ wfTy ε (bnd (law lawR pNatWI pt) 0 n5Tel ⟨⟩) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Negatives: selector ≠ 0; h's codomain is not g's domain (h : ⊤ → X);
-- h mentioning Δ; N5 at a body over ⊤ while W's tag is ℕ; N5 with W
-- mentioning Δ (W := X).
_ : ok (tyOf ε (bnd (cell pNatWG fwd pt) 1 n4Tel ⟨⟩)) ∷
    fullSide (cell pNatWG fwd pt) 0
      (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′
          ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 1)) ∷
    fullSide (cell pNatWG fwd pt) 0
      (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′
          ▸ tag ⋆ one ▸ tag (arr ⋆ one ℕ) (bvar 0 1)) ∷
    ok (tyOf ε (bnd (cell pNatWI fwd pt) 0 (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ one X) (bvar 0 1)) ⟨⟩)) ∷
    fullSide (cell pNatWI fwd pt) 0 (Tθ ▸ tag ⋆ X ▸ tag (arr ⋆ X X) (idT X)) ∷ []
    ≡ false ∷ false ∷ false ∷ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- The derived η (notes/comparison-triangles.md; spec §9.3): Λ on cells
-- for arbitrary parallel maps (kLamU) applied to β_{f;π}, at f := suc
-- over ℕ's nonempty Δ = (X, z, s). Its type is exactly the primitive
-- η's, and its comparison (kBetaU) has exactly the type of the
-- β–η triangle pTri with η_f replaced by the derived η.
open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (etaD; etaDTel; triD; lamUBody)

ηD : Tm
ηD = etaD Tθ 3 X ℕ suc′

ηP : Tm
ηP = bnd (old (brep kEta pt)) 0 eTel ⟨⟩

_ : tyOf ε ηD ≡ tyOf ε ηP
_ = refl

_ : ok (tyOf ε ηD) ∷ wfTy ε ηD ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- the comparison at the model σm, against pTri
private
  πm : Tm
  πm = legTm pt Tθ 0 σm
  bodyS : Tm
  bodyS = comp suc′ (arr ⋆ ℕ ℕ) X (legTm pt Tθ 0 (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2))
  uS : Tm
  uS = lamOf Tθ ℕ (arr ⋆ ℕ X) bodyS
  βm : Tm
  βm = bnd (old (brep kBeta pt)) 0 (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) bodyS) σm
  A₂m : Ty
  A₂m = lamUBody ℕ ℕ (var 0) πm uS suc′
  triTy : Tm → Ty
  triTy e = arr A₂m (Cy.rwT 0 1 e (arr (arr ⋆ ℕ ℕ) uS suc′) (var 0) πm) βm

_ : tyOf Γm (triT fwd) ≡ just (triTy ηP)
_ = refl

_ : tyOf Γm (triD Tθ 3 X ℕ suc′ σm) ≡ just (triTy ηD)
_ = refl

_ : wfTy Γm (triD Tθ 3 X ℕ suc′ σm) ≡ true
_ = refl

-- kLamU rejects a body of the wrong type (u′ := Λ(f;π) while α's target
-- is f ; π), and an occurrence whose u′ mentions Δ (ill typed besides; the
-- side condition alone is tested below).
private
  πg : Tm
  πg = legTm pt Tθ 0 (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)
  βg : Tm
  βg = bnd (old (brep kBeta pt)) 0 (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) bodyS) (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)
  badTel badTelΔ : Ctx
  badTel  = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) uS ▸ tag (arr ⋆ ℕ ℕ) uS ▸ tag (lamUBody ℕ ℕ X πg uS suc′) βg
  badTelΔ = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) uS ▸ tag (arr ⋆ ℕ ℕ) (bvar 0 2) ▸ tag (lamUBody ℕ ℕ X πg uS (bvar 0 2)) βg

_ : etaDTel Tθ 3 X ℕ suc′ ≡ Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) uS ▸ tag (arr ⋆ ℕ ℕ) suc′ ▸ tag (lamUBody ℕ ℕ X πg uS suc′) βg
_ = refl

_ : ok (tyOf ε (bnd (old (brep kLamU pt)) 0 badTel ⟨⟩)) ∷ ok (tyOf ε (bnd (old (brep kLamU pt)) 0 badTelΔ ⟨⟩)) ∷ []
    ≡ false ∷ false ∷ []
_ = refl

-- The side condition alone: the well-typed telescope passes, and the
-- same telescope with only u′ changed to a term mentioning Δ (its tag
-- and α's tag types adjusted to match) fails, by the mTm check.
private
  sideTelΔ : Ctx
  sideTelΔ = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) uS ▸ tag (arr ⋆ ℕ ℕ) (bvar 0 0) ▸ tag (lamUBody ℕ ℕ X πg uS (bvar 0 0)) βg

_ : fullSide (old (brep kLamU pt)) 0 (etaDTel Tθ 3 X ℕ suc′) ∷ fullSide (old (brep kLamU pt)) 0 sideTelΔ ∷ [] ≡ true ∷ false ∷ []
_ = refl
