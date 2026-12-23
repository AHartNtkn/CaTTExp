------------------------------------------------------------------------
-- (LIFT-inv) on BREP + FULL (spec §3.3; CaTTExp.Binder.LiftInvMark).
--
-- The instance of the parameters over Binder.Full's signature:
--   * inv?: FULL's ε, ε⁻, η, η⁻ and their laws (Full's head-mark
--     clause), and BREP's comparison cells β, β⁻, η, η⁻, cone, cone⁻;
--   * liftSel?:
--       - BREP's Λ at Θ = pt on a cell body (the last entry a tag of
--         dimension ≥ 3): one body, no skip — this is (LAM-inv), as in
--         CaTTExp.Binder.LamInvMarkExamples;
--       - FULL's ⟨–⟩ (kIntro, level 0) on a cell body: the telescope
--         T, L, x, c, W, h, w, π_a, π_b has 9 entries, and h (a tag of
--         dimension ≥ 3) is the entry before the last three: one body,
--         skip 3 — this is (FULL-inv). On a map body the telescope has
--         8 entries and nothing is selected;
--   * liftSel-sub: substitution keeps lengths and dimensions;
-- so LiftInvMark's MarkVar/MarkRen/MarkSub hold for this instance.
--
-- Examples (typing by the certified checker at the new judgment), in
-- Full([D¹, Y]; x. θ inv) over Γθ = (Y, a, b : ⊤ → Y, θ : a ⇒ b inv),
-- whose FULL-uni premise θ inv is discharged by (MARK):
--   * two maps g, g′ : ⊤ → [D¹, Y] and a 2-cell α : g ⇒ g′ marked inv:
--     ⟨α⟩ is well typed and inv by (FULL-inv), and not by HeadMark;
--   * the same with α unmarked: well typed, not inv (negative control);
--   * ⟨g⟩ on a map: not inv (the clause is about cells);
--   * ε at α is inv by the head-mark clause either way;
--   * the BREP branch: Λa over a : z ⇒ z′ is inv iff a is marked inv.
--
-- "(FULL-inv)" here is the lift rule of spec §3.3/§6.8 (α inv ⟹ ⟨α⟩
-- inv), not FULL's ms = [inv] case. Lifts of maps are deliberately not
-- selected: Proposition 11.1 is about cells of the hom, and a map lift
-- marked inv would be an equivalence claim the clause does not make.
-- This is a conservative incompleteness relative to the spec's wording.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (BF; Base; pt; brep; Kind; kLam; kBeta; kBetaI; kEta; kEtaI; kCone; kConeI)
open import CaTTExp.Binder.Full
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.LiftInvMarkExamples where

data NK : Set where
  ⊤c : NK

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

open Sig base coneShape using (𝕊; epsEta; module FC; module BC)

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)

------------------------------------------------------------------------
-- The instance.

isCmp : Kind → Bool
isCmp kBeta  = true
isCmp kBetaI = true
isCmp kEta   = true
isCmp kEtaI  = true
isCmp kCone  = true
isCmp kConeI = true
isCmp _      = false

isLam : Kind → Bool
isLam kLam = true
isLam _    = false

isIntro : FKind → Bool
isIntro kIntro = true
isIntro _      = false

inv? : FB → Nat → Bool
inv? (bB (brep k _)) _ = isCmp k
inv? (fB k)          y = epsEta (fB k) y

-- the entry before the last s entries is a cell tag (dimension ≥ 3)
cellAt : Nat → Ctx → Bool
cellAt _       ε            = false
cellAt zero    (_ ▸[ _ ] A) = 2 <ℕ dim A
cellAt (suc s) (Δ ▸[ _ ] _) = cellAt s Δ

sel : FB → Nat → Ctx → Nat × Nat
sel (bB (brep k Θ)) _ Tel = if isLam k ∧ (Θ P.==Ctx pt) ∧ cellAt 0 Tel then (0 , 1) else (0 , 0)
sel (fB k) y Tel = if isIntro k ∧ (y ==ℕ 0) ∧ (len Tel ==ℕ 9) ∧ cellAt 3 Tel then (3 , 1) else (0 , 0)

dim-sub : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-sub ⋆           σ = refl
dim-sub (arr A _ _) σ = cong suc (dim-sub A σ)

cellAt-sub : ∀ s Tel σ → cellAt s (Tel [ σ ]tel) ≡ cellAt s Tel
cellAt-sub _       ε            σ = refl
cellAt-sub zero    (_ ▸[ _ ] A) σ = cong (2 <ℕ_) (dim-sub A σ)
cellAt-sub (suc s) (Δ ▸[ _ ] _) σ = cellAt-sub s Δ σ

len-sub : ∀ Tel σ → len (Tel [ σ ]tel) ≡ len Tel
len-sub ε            σ = refl
len-sub (Δ ▸[ _ ] _) σ = cong suc (len-sub Δ σ)

sel-sub : ∀ b y Tel σ → sel b y (Tel [ σ ]tel) ≡ sel b y Tel
sel-sub (bB (brep k Θ)) y Tel σ rewrite cellAt-sub 0 Tel σ = refl
sel-sub (fB k)          y Tel σ rewrite cellAt-sub 3 Tel σ | len-sub Tel σ = refl

open import CaTTExp.Binder.LiftInvMark 𝕊 cattSide inv? sel sel-sub
  using (liftMark; markVar; markRen; markSub)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide inv? using (headMark)
open import CaTTExp.Binder.CheckWith 𝕊 cattSide liftMark
open import CaTTExp.Binder.Rename 𝕊 cattSide liftMark using (MarkRen)
open import CaTTExp.Binder.Subst 𝕊 cattSide liftMark using (MarkSub; MarkVar)

markVarL : MarkVar
markVarL = markVar

markRenL : MarkRen
markRenL = markRen

markSubL : MarkSub
markSubL = markSub

------------------------------------------------------------------------
-- Examples.

open BC using (allTm; legTm)
open FC using (tag; comp; fullOf; introTelOf; base4)

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

one Y : Tm
one = cst ⊤c
Y   = var 0

idT : Tm → Tm
idT x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

Arr : P.Ctx
Arr = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

TθI : Ctx
TθI = ε ▸ tag ⋆ Y ▸ tag ⋆ Y ▸ tag (arr ⋆ Y Y) (idT Y)

LY : Tm
LY = allTm Arr TθI

θTy : Ty
θTy = arr (arr ⋆ one Y) (var 1) (var 2)

-- Γθ = (Y, a, b : ⊤ → Y, θ : a ⇒ b inv), then g, g′ : ⊤ → [D¹, Y] and
-- α : g ⇒ g′ with marks ms
Γα : List Mark → Ctx
Γα ms = ε ▸ ⋆ ▸ arr ⋆ one Y ▸ arr ⋆ one Y ▸[ minv ∷ [] ] θTy
          ▸ arr ⋆ one LY ▸ arr ⋆ one LY ▸[ ms ] arr (arr ⋆ one LY) (var 4) (var 5)

-- Full([D¹, Y]; x. θ inv)
Tθ : Ctx
Tθ = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag θTy (var 3)

bθ : FC.Base4
bθ with base4 Tθ
... | just b  = b
... | nothing = FC.b4 one LY ⋆ one []

αTy : Ty
αTy = arr (arr ⋆ one LY) (var 4) (var 5)

liftα liftg epsα : Tm
liftα = bnd (fB kIntro) 0 (introTelOf Tθ bθ one αTy (var 6)) ⟨⟩
liftg = bnd (fB kIntro) 0 (introTelOf Tθ bθ one (arr ⋆ one LY) (var 4)) ⟨⟩
epsα  = bnd (fB kEps)   0 (introTelOf Tθ bθ one αTy (var 6)) ⟨⟩

-- the selector picks α's lift and not g's
_ : sel (fB kIntro) 0 (introTelOf Tθ bθ one αTy (var 6))
    ∷ sel (fB kIntro) 0 (introTelOf Tθ bθ one (arr ⋆ one LY) (var 4)) ∷ []
    ≡ (3 , 1) ∷ (0 , 0) ∷ []
_ = refl

-- everything is well typed, with α marked inv or not
_ : ok (tyOf (Γα (minv ∷ [])) liftα) ∷ ok (tyOf (Γα []) liftα)
    ∷ ok (tyOf (Γα (minv ∷ [])) liftg) ∷ ok (tyOf (Γα (minv ∷ [])) epsα) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- (FULL-inv): ⟨α⟩ is inv when α is, and not otherwise; HeadMark alone
-- does not mark it
_ : liftMark (Γα (minv ∷ [])) minv liftα ∷ liftMark (Γα []) minv liftα
    ∷ headMark (Γα (minv ∷ [])) minv liftα ∷ []
    ≡ true ∷ false ∷ false ∷ []
_ = refl

-- a map lift is not marked (the clause is about cells); ε is inv by
-- the head-mark clause in both contexts
_ : liftMark (Γα (minv ∷ [])) minv liftg
    ∷ liftMark (Γα (minv ∷ [])) minv epsα ∷ liftMark (Γα []) minv epsα ∷ []
    ≡ false ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- The BREP branch ((LAM-inv), no skip) in this combined instance:
-- Δ = (X, z z′ : ⊤ → X, a : z ⇒ z′ with marks ms), Λa : Λz ⇒ Λz′.

X : Tm
X = bvar 0 0

Δa : List Mark → Ctx
Δa ms = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ one X ▸[ ms ] arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)

lamAt : List Mark → Tm
lamAt ms = bnd (bB (brep kLam pt)) 0
  (Δa ms ▸ BC.tag ⋆ X ▸ BC.tag ⋆ one ▸ BC.tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)) (bvar 0 3)) ⟨⟩

_ : ok (tyOf ε (lamAt (minv ∷ []))) ∷ ok (tyOf ε (lamAt [])) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

_ : liftMark ε minv (lamAt (minv ∷ [])) ∷ liftMark ε minv (lamAt [])
    ∷ headMark ε minv (lamAt (minv ∷ [])) ∷ []
    ≡ true ∷ false ∷ false ∷ []
_ = refl
