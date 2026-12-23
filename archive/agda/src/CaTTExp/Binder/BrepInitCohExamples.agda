------------------------------------------------------------------------
-- Proposition B.1 at the binder level over BREP with its coherence
-- formers (ledger S52 (b3), on (b5)'s CaTTExp.Binder.BrepCoh).
--
-- The same translation as CaTTExp.Binder.BrepInitExamples, into BREP's
-- syntax with the coherence formers of BrepCoh (BREP's formers as
-- `old b`), with J1 at a composite-boundary cell given by the 3-cell of
-- CaTTExp.Binder.BrepInit.j1Comp: it uses BrepCoh's β–η triangles
-- (cell pTri bwd/fwd) and the laws of η and β (law lawL pEta/pBeta). `agree` is as
-- there: INIT's checker types the INIT term at A, BrepCoh's certified
-- checker types its translation at exactly tr A.
--
-- Checked: the earlier examples still agree over the larger signature
-- (ℕ, the circle, a 3-cell); and over (X, z, s, c : z ; s ⇒ z) —
-- a 2-cell whose source is a composite — η, J1 at every entry
-- including c. The composite-target, both-sided and identity cases,
-- and J2 over these telescopes: CaTTExp.Binder.BrepInitCohComposite.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY; module Construction)
import CaTTExp.Binder.InitExamples as IE
open import CaTTExp.Binder.Brep using (BF; brep; kAll; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepInitCohExamples where

open IE using (NK; ⊤c)
import CaTTExp.Binder.Syntax NK Former as S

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
open import CaTTExp.Binder.BrepInit NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  CF _==CF_ ==CF-sound old
  (λ Tel σ → bnd (cell pTri bwd pt) 0 Tel σ) (λ Tel → bnd (law lawL pEta pt) 0 Tel ⟨⟩)
  (λ Tel σ → bnd (cell pTri fwd pt) 0 Tel σ) (λ Tel σ → bnd (law lawL pBeta pt) 0 Tel σ)
  public using (trTy; trTm; trCtx; trSub; j1StepTms)

tyB : Ctx → Tm → Maybe Ty
tyB Γ t = infer Γ t >>= λ r → just (fst r)

eqM : Maybe Ty → Maybe Ty → Bool
eqM (just A) (just B) = A ==Ty B
eqM _        _        = false

agree : S.Ctx → S.Tm → Bool
agree Γ t = eqM (IE.tyOf Γ t >>= λ A → just (trTy A)) (tyB (trCtx Γ) (trTm t))

typesB : S.Ctx → S.Tm → Bool
typesB Γ t = is-just (tyB (trCtx Γ) (trTm t))

uniArgs : S.Ctx → S.Ctx
uniArgs Δ = S.openTel 0 (Construction.args NK Former (λ b → b) (λ _ → true) uni 0 Δ)

X one : S.Tm
X   = S.bvar 0 0
one = S.cst ⊤c

PC2 : S.Ctx
PC2 = S.ε S.▸ S.⋆ S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.var 1) S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 1) (S.var 3)

cmp : S.Tm → S.Tm → S.Tm → S.Tm → S.Tm → S.Tm
cmp a b c f g = S.coh PC2 (S.arr S.⋆ (S.var 0) (S.var 3)) (S.⟨⟩ S.,ₛ a S.,ₛ b S.,ₛ f S.,ₛ c S.,ₛ g)

------------------------------------------------------------------------
-- The earlier examples, over the larger signature.

module Earlier where
  open IE using (Δℕ; Γm; Γu; Δ○)

  _ : agree Γm (S.bnd recY 2 Δℕ (S.fresh 0 3)) ∷ agree Γu (S.bnd uni 0 Δℕ (S.fresh 0 9)) ∷
      agree (S.openTel 0 Δ○) (S.bnd recY 2 Δ○ (S.fresh 0 3)) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- A composite source: (X, z : ⊤ → X, s : X → X, c : z ; s ⇒ z).

module CompositeSource where
  Δc′ : S.Ctx
  Δc′ = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X S.▸ S.arr S.⋆ X X
          S.▸ S.arr (S.arr S.⋆ one X) (cmp one X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 1)

  _ : agree S.ε (S.bnd η 3 Δc′ S.⟨⟩) ∷
      agree (S.openTel 0 Δc′) (S.bnd recY 1 Δc′ (S.fresh 0 4)) ∷
      agree (S.openTel 0 Δc′) (S.bnd recY 2 Δc′ (S.fresh 0 4)) ∷
      agree (S.openTel 0 Δc′) (S.bnd recY 3 Δc′ (S.fresh 0 4)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl
