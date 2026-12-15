------------------------------------------------------------------------
-- Proposition B.1 at the binder level, checked on examples (ledger
-- S52 (b), F10f).
--
-- For each INIT term t in context Γ below, two certified checkers run:
-- INIT's (CaTTExp.Binder.InitExamples' signature) on t, and BREP's
-- (CaTTExp.Binder.Brep, same constants, the specified cone shape) on
-- the translation tr t of CaTTExp.Binder.BrepInit, in the translated
-- context. `agree Γ t` is true iff INIT's checker types t at some A
-- and BREP's types tr t at exactly tr A (syntactic equality, decided
-- by the sound Boolean equality of the syntax). So each `refl` below
-- says: the BREP term built from ∀, π, Λ, β, η, η⁻, cone, cone⁻ alone
-- inhabits the (translated) type of the INIT former it replaces.
--
-- Checked: ℕ (μ, η at z and s, rec, rec_y at z and s, uni), the
-- even/odd naturals (two sorts: μ, η, rec, rec_y, uni at both sorts),
-- and a telescope with a parameter source (X, g : A → X), where W is
-- the parameter A itself. The contexts for uni are INIT's argument
-- telescopes (a model and two model morphisms from the generic model),
-- translated: so the check also says that INIT's model-morphism data,
-- translated, are model morphisms out of BREP's generic model.
-- Cell variables whose boundaries are entries (the circle's loop, a
-- 2-cell between two endomaps, 3-cells over ⊤ and over a sort): the
-- generic cell (INIT-form), J1 at the cell (β on cells) and J2 check.
-- 2-cells with composite boundaries: the boundary-corrected generic
-- cell checks; J1 at it and J2 over it are recorded as negatives.
-- Negative: uni_y is not translated (B.1 step 5).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY; module Construction)
import CaTTExp.Binder.InitExamples as IE
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepInitExamples where

open IE using (NK; ⊤c)
import CaTTExp.Binder.Syntax NK Former as S

base : Base
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK BF as Syntax

𝕊 = brepSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark
open import CaTTExp.Binder.BrepInit NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape BF _==BF_ ==BF-sound (λ x → x)
  (λ _ _ → coh ε ⋆ ⟨⟩) (λ _ → coh ε ⋆ ⟨⟩) (λ _ _ → coh ε ⋆ ⟨⟩) (λ _ _ → coh ε ⋆ ⟨⟩)

tyB : Ctx → Tm → Maybe Ty
tyB Γ t = infer Γ t >>= λ r → just (fst r)

eqM : Maybe Ty → Maybe Ty → Bool
eqM (just A) (just B) = A ==Ty B
eqM _        _        = false

-- INIT's checker types t at A, and BREP's types tr t at tr A.
agree : S.Ctx → S.Tm → Bool
agree Γ t = eqM (IE.tyOf Γ t >>= λ A → just (trTy A)) (tyB (trCtx Γ) (trTm t))

-- BREP's checker accepts tr t (used for the negative cases).
typesB : S.Ctx → S.Tm → Bool
typesB Γ t = is-just (tyB (trCtx Γ) (trTm t))

uniArgs : S.Ctx → S.Ctx
uniArgs Δ = S.openTel 0 (Construction.args NK Former (λ b → b) (λ _ → true) uni 0 Δ)

------------------------------------------------------------------------
-- ℕ = μ(X, z : ⊤ → X, s : X → X).

module Naturals where
  open IE using (Δℕ; Γm; Γu)

  _ : agree S.ε (S.bnd μ 0 Δℕ S.⟨⟩) ∷ agree S.ε (S.bnd η 1 Δℕ S.⟨⟩) ∷ agree S.ε (S.bnd η 2 Δℕ S.⟨⟩) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

  _ : agree Γm (S.bnd rec 0 Δℕ (S.fresh 0 3)) ∷ agree Γm (S.bnd recY 1 Δℕ (S.fresh 0 3)) ∷
      agree Γm (S.bnd recY 2 Δℕ (S.fresh 0 3)) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

  -- The translated argument telescope of uni is well formed, and J2.
  _ : is-just (ctx? (trCtx Γu)) ∷ agree Γu (S.bnd uni 0 Δℕ (S.fresh 0 9)) ∷ []
      ≡ true ∷ true ∷ []
  _ = refl

  -- uni_y is B.1 step 5: not translated.
  _ : typesB Γu (S.bnd uniY 1 Δℕ (S.fresh 0 9)) ≡ false
  _ = refl

------------------------------------------------------------------------
-- Two sorts: even/odd, μ(E, O, z : ⊤ → E, s₀ : E → O, s₁ : O → E).

module EvenOdd where
  open IE using (Δeo; Γeo; Γueo)

  _ : agree S.ε (S.bnd μ 0 Δeo S.⟨⟩) ∷ agree S.ε (S.bnd μ 1 Δeo S.⟨⟩) ∷ agree S.ε (S.bnd η 2 Δeo S.⟨⟩) ∷
      agree S.ε (S.bnd η 3 Δeo S.⟨⟩) ∷ agree S.ε (S.bnd η 4 Δeo S.⟨⟩) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

  _ : agree Γeo (S.bnd rec 0 Δeo (S.fresh 0 5)) ∷ agree Γeo (S.bnd rec 1 Δeo (S.fresh 0 5)) ∷
      agree Γeo (S.bnd recY 2 Δeo (S.fresh 0 5)) ∷ agree Γeo (S.bnd recY 3 Δeo (S.fresh 0 5)) ∷
      agree Γeo (S.bnd recY 4 Δeo (S.fresh 0 5)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

  _ : is-just (ctx? (trCtx Γueo)) ∷ agree Γueo (S.bnd uni 0 Δeo (S.fresh 0 15)) ∷
      agree Γueo (S.bnd uni 1 Δeo (S.fresh 0 15)) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- A parameter source: over Γ = (A : S.⋆), μ(X, g : A → X).

module Param where

  Δg : S.Ctx
  Δg = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.bvar 0 0)

  ΓA : S.Ctx
  ΓA = S.ε S.▸ S.⋆

  Γgm : S.Ctx
  Γgm = ΓA S.⧺ S.openTel 1 Δg

  Γgu : S.Ctx
  Γgu = ΓA S.⧺ S.openTel 1 (Construction.args NK Former (λ b → b) (λ _ → true) uni 0 Δg)

  _ : agree ΓA (S.bnd μ 0 Δg S.⟨⟩) ∷ agree ΓA (S.bnd η 1 Δg S.⟨⟩) ∷
      agree Γgm (S.bnd rec 0 Δg (S.fresh 1 2)) ∷ agree Γgm (S.bnd recY 1 Δg (S.fresh 1 2)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

  _ : is-just (ctx? (trCtx Γgu)) ∷ agree Γgu (S.bnd uni 0 Δg (S.fresh 1 6)) ∷ []
      ≡ true ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- Cell variables whose boundaries are operation variables. The
-- generic model's cell is Λ on a cell body (no boundary correction is
-- needed: its ends are Λ of the ends' bodies, which are the generic
-- operations). J1 at the cell is β on the cell body (the cylinder of
-- the body along β), and J2 is unchanged: its cone rule along π_{X,Δ}
-- now has the cell's component.

-- The circle (X, b : ⊤ → X, l : b ⇒ b): l_L := Λ l.
module Circle where
  open IE using (Δ○)

  _ : agree S.ε (S.bnd μ 0 Δ○ S.⟨⟩) ∷ agree S.ε (S.bnd η 1 Δ○ S.⟨⟩) ∷ agree S.ε (S.bnd η 2 Δ○ S.⟨⟩) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

  -- J1 at the loop (β on the cell body l) and J2.
  _ : agree (S.openTel 0 Δ○) (S.bnd recY 1 Δ○ (S.fresh 0 3)) ∷
      agree (S.openTel 0 Δ○) (S.bnd recY 2 Δ○ (S.fresh 0 3)) ∷
      is-just (ctx? (trCtx (uniArgs Δ○))) ∷ agree (uniArgs Δ○) (S.bnd uni 0 Δ○ (S.fresh 0 9)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

-- A 2-cell with a sort source: (X, s, t : X → X, a : s ⇒ t), so
-- a_L := Λ(π_{X,Δ} ◃ a) : s_L ⇒ t_L.
module Cell where
  X : S.Tm
  X = S.bvar 0 0

  Δa : S.Ctx
  Δa = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X S.▸ S.arr (S.arr S.⋆ X X) (S.bvar 0 1) (S.bvar 0 2)

  _ : agree S.ε (S.bnd μ 0 Δa S.⟨⟩) ∷ agree S.ε (S.bnd η 1 Δa S.⟨⟩) ∷ agree S.ε (S.bnd η 2 Δa S.⟨⟩) ∷
      agree S.ε (S.bnd η 3 Δa S.⟨⟩) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

  -- J1 at a (β on the whiskered body π_{X,Δ} ◃ a) and J2.
  _ : agree (S.openTel 0 Δa) (S.bnd recY 3 Δa (S.fresh 0 4)) ∷
      is-just (ctx? (trCtx (uniArgs Δa))) ∷ agree (uniArgs Δa) (S.bnd uni 0 Δa (S.fresh 0 12)) ∷ []
      ≡ true ∷ true ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- 3-cells with variable boundaries: β on a 3-cell body is the
-- 3-dimensional cylinder (the nested whiskers of Raw).

-- (X, b : ⊤ → X, l, l′ : b ⇒ b, s : l ⇛ l′), source ⊤.
module ThreeCell where
  X one : S.Tm
  X   = S.bvar 0 0
  one = S.cst ⊤c

  B₁ : S.Ty
  B₁ = S.arr (S.arr S.⋆ one X) (S.bvar 0 1) (S.bvar 0 1)

  Δ3 : S.Ctx
  Δ3 = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X S.▸ B₁ S.▸ B₁ S.▸ S.arr B₁ (S.bvar 0 2) (S.bvar 0 3)

  _ : agree S.ε (S.bnd η 4 Δ3 S.⟨⟩) ∷ agree (S.openTel 0 Δ3) (S.bnd recY 4 Δ3 (S.fresh 0 5)) ∷
      is-just (ctx? (trCtx (uniArgs Δ3))) ∷ agree (uniArgs Δ3) (S.bnd uni 0 Δ3 (S.fresh 0 15)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

-- (X, f, g : X → X, a, a′ : f ⇒ g, m : a ⇛ a′), source the sort X.
module ThreeCellSort where
  X : S.Tm
  X = S.bvar 0 0

  B₁ : S.Ty
  B₁ = S.arr (S.arr S.⋆ X X) (S.bvar 0 1) (S.bvar 0 2)

  Δm : S.Ctx
  Δm = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X S.▸ B₁ S.▸ B₁ S.▸ S.arr B₁ (S.bvar 0 3) (S.bvar 0 4)

  _ : agree S.ε (S.bnd η 5 Δm S.⟨⟩) ∷ agree (S.openTel 0 Δm) (S.bnd recY 5 Δm (S.fresh 0 6)) ∷
      is-just (ctx? (trCtx (uniArgs Δm))) ∷ agree (uniArgs Δm) (S.bnd uni 0 Δm (S.fresh 0 18)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- Composite boundaries (B.1 step 1, boundary corrections). The generic
-- cell of a 2-cell whose boundaries are composites of earlier entries
-- is cor⁺ a ∗₁ Λ(body) ∗₁ cor⁻ b (CaTTExp.Binder.BrepInit), and has
-- exactly INIT's type: a composite target (c : z ⇒ z ; s), a composite
-- source (z ; s ⇒ z), composites on both sides over a sort source
-- (f ; g ⇒ g ; f), and an identity (id_X ⇒ f).
--
-- J1 at such a cell, and J2 over such a telescope (whose cone rule
-- along π_{X,Δ} needs J1 at the variable model), use the β–η triangle
-- and β's inverse law, coherence formers BREP alone does not have (they
-- are BrepCoh's, ledger S52 (b5)); over BREP alone they are junk here,
-- and the images of rec_c and uni are rejected (negatives below). Over
-- BrepCoh they agree with INIT: CaTTExp.Binder.BrepInitCohExamples.

module Composite where
  X one : S.Tm
  X   = S.bvar 0 0
  one = S.cst ⊤c

  PC2 : S.Ctx
  PC2 = S.ε S.▸ S.⋆ S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.var 1) S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 1) (S.var 3)

  -- f ; g for f : a → b, g : b → c.
  cmp : S.Tm → S.Tm → S.Tm → S.Tm → S.Tm → S.Tm
  cmp a b c f g = S.coh PC2 (S.arr S.⋆ (S.var 0) (S.var 3)) (S.⟨⟩ S.,ₛ a S.,ₛ b S.,ₛ f S.,ₛ c S.,ₛ g)

  idc : S.Tm → S.Tm
  idc x = S.coh (S.ε S.▸ S.⋆) (S.arr S.⋆ (S.var 0) (S.var 0)) (S.⟨⟩ S.,ₛ x)

  -- (X, z : ⊤ → X, s : X → X, c : z ⇒ z ; s)
  Δc : S.Ctx
  Δc = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X S.▸ S.arr S.⋆ X X
         S.▸ S.arr (S.arr S.⋆ one X) (S.bvar 0 1) (cmp one X X (S.bvar 0 1) (S.bvar 0 2))

  -- (X, z, s, c′ : z ; s ⇒ z)
  Δc′ : S.Ctx
  Δc′ = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X S.▸ S.arr S.⋆ X X
          S.▸ S.arr (S.arr S.⋆ one X) (cmp one X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 1)

  -- (X, f, g : X → X, a : f ; g ⇒ g ; f)
  Δfg : S.Ctx
  Δfg = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
          S.▸ S.arr (S.arr S.⋆ X X) (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (cmp X X X (S.bvar 0 2) (S.bvar 0 1))

  -- (X, f : X → X, u : id_X ⇒ f)
  Δu : S.Ctx
  Δu = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr (S.arr S.⋆ X X) (idc X) (S.bvar 0 1)

  -- INIT-form: the corrected generic cells.
  _ : agree S.ε (S.bnd η 3 Δc S.⟨⟩) ∷ agree S.ε (S.bnd η 3 Δc′ S.⟨⟩) ∷
      agree S.ε (S.bnd η 3 Δfg S.⟨⟩) ∷ agree S.ε (S.bnd η 2 Δu S.⟨⟩) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
  _ = refl

  -- J1 at the operations still holds; J1 at c and J2 need BrepCoh.
  _ : agree (S.openTel 0 Δc) (S.bnd recY 1 Δc (S.fresh 0 4)) ∷
      agree (S.openTel 0 Δc) (S.bnd recY 2 Δc (S.fresh 0 4)) ∷
      agree (S.openTel 0 Δc) (S.bnd recY 3 Δc (S.fresh 0 4)) ∷
      agree (uniArgs Δc) (S.bnd uni 0 Δc (S.fresh 0 12)) ∷ []
      ≡ true ∷ true ∷ false ∷ false ∷ []
  _ = refl

  -- How they fail: both images are rejected (they contain the junk
  -- standing in for BrepCoh's formers).
  _ : typesB (S.openTel 0 Δc) (S.bnd recY 3 Δc (S.fresh 0 4)) ∷
      typesB (uniArgs Δc) (S.bnd uni 0 Δc (S.fresh 0 12)) ∷ []
      ≡ false ∷ false ∷ []
  _ = refl
