------------------------------------------------------------------------
-- (LAM-inv) on BREP (ledger S67(a); CaTTExp.Binder.LamInvMark).
--
-- The BREP instance of the parameters:
--   * inv?: the comparison cells β, β⁻, η, η⁻, cone, cone⁻ are inv
--     (spec §9.3, "BREP's comparison cells … are inv by the head-mark
--     clause");
--   * lamBodies?: Λ at Θ = pt whose body tag is a cell (the tag t →_A t
--     has dimension ≥ 3, i.e. A is a cell type), with one body. That is
--     every Λ on cells CaTTExp.Binder.Brep has (it states Λ on cells at
--     pt only). Λ on a map body is not Λ on cells.
--   * lamBodies-sub: substitution keeps dimensions                (lamBodies-sub)
-- so LamInvMark's MarkVar/MarkRen/MarkSub hold for this instance
-- (markVarB, markRenB, markSubB).
--
-- Examples, each checked by `refl` (typing by the certified checker
-- CaTTExp.Binder.CheckWith at the new mark judgment):
--   * Δ = (X, z z′ : ⊤ → X, a : z ⇒ z′ inv). Λ_Δ a : Λz ⇒ Λz′ (W = ⊤) is
--     well typed and inv by (LAM-inv), not by HeadMark   (lamA-*)
--   * the same with a unmarked: well typed, not inv (negative control,
--     as the checker's vignette)                          (lamU-*)
--   * Λ on a map: Δ = (X, z : ⊤ → X inv), Λz : ⊤ → ∀Δ.X is not inv; the
--     clause is about cells only                          (lamM-*)
--   * a body that is inv only by the Gray mark rules (the identity
--     coherence of BrepExamples) is not marked here: this binder-level
--     judgment, like HeadMark, has only (MARK), (HEAD-inv) and now
--     (LAM-inv)                                           (lamC-*)
--   * nested Λ on cells, raw syntax: a body bvar 1 j reads the outer
--     telescope's marks, bvar 0 j the inner one's           (nested-*)
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.LamInvMarkExamples where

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

𝕊 = brepSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open BrepConstruction NK BF (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (tag; allTm)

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

brepInv? : BF → Nat → Bool
brepInv? (brep k _) _ = isCmp k

lastCell : Ctx → Bool
lastCell ε             = false
lastCell (_ ▸[ _ ] A)  = 2 <ℕ dim A

lamBodiesB : BF → Nat → Ctx → Nat
lamBodiesB (brep k Θ) _ Tel = if isLam k ∧ (Θ P.==Ctx pt) ∧ lastCell Tel then 1 else 0

dim-sub : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-sub ⋆           σ = refl
dim-sub (arr A _ _) σ = cong suc (dim-sub A σ)

lastCell-sub : ∀ Tel σ → lastCell (Tel [ σ ]tel) ≡ lastCell Tel
lastCell-sub ε             σ = refl
lastCell-sub (_ ▸[ _ ] A)  σ = cong (2 <ℕ_) (dim-sub A σ)

lamBodies-sub : ∀ b y Tel σ → lamBodiesB b y (Tel [ σ ]tel) ≡ lamBodiesB b y Tel
lamBodies-sub (brep k Θ) y Tel σ rewrite lastCell-sub Tel σ = refl

open import CaTTExp.Binder.LamInvMark 𝕊 cattSide brepInv? lamBodiesB lamBodies-sub
  using (lamMark; markVar; markRen; markSub)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide brepInv? using (headMark)
open import CaTTExp.Binder.CheckWith 𝕊 cattSide lamMark
open import CaTTExp.Binder.Rename 𝕊 cattSide lamMark using (MarkRen)
open import CaTTExp.Binder.Subst 𝕊 cattSide lamMark using (MarkSub; MarkVar)

markVarB : MarkVar
markVarB = markVar

markRenB : MarkRen
markRenB = markRen

markSubB : MarkSub
markSubB = markSub

------------------------------------------------------------------------
-- Examples.

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

X one : Tm
X   = bvar 0 0
one = cst ⊤c

-- Δ = (X, z z′ : ⊤ → X, a : z ⇒ z′), a marked by ms.
Δa : List Mark → Ctx
Δa ms = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ one X ▸[ ms ] arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)

aTel : List Mark → Ctx
aTel ms = Δa ms ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)) (bvar 0 3)

lamAt : List Mark → Tm
lamAt ms = bnd (brep kLam pt) 0 (aTel ms) ⟨⟩

-- Λz and Λz′ over the same Δ (the boundary of Λa).
lamZ : List Mark → Nat → Tm
lamZ ms j = bnd (brep kLam pt) 0 (Δa ms ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 j)) ⟨⟩

allA : List Mark → Tm
allA ms = allTm pt (Δa ms ▸ tag ⋆ X)

-- a marked inv: Λa is well typed, of type Λz ⇒ Λz′, and inv.
lamA-type : tyOf ε (lamAt (minv ∷ [])) ≡
            just (arr (arr ⋆ one (allA (minv ∷ []))) (lamZ (minv ∷ []) 1) (lamZ (minv ∷ []) 2))
lamA-type = refl

lamA-inv : lamMark ε minv (lamAt (minv ∷ [])) ≡ true
lamA-inv = refl

lamA-not-head : headMark ε minv (lamAt (minv ∷ [])) ≡ false
lamA-not-head = refl

-- a unmarked: well typed, not inv.
lamU-typed : ok (tyOf ε (lamAt [])) ≡ true
lamU-typed = refl

lamU-not-inv : lamMark ε minv (lamAt []) ≡ false
lamU-not-inv = refl

-- Λ on a map: Δ = (X, z : ⊤ → X inv), Λz : ⊤ → ∀Δ.X.
mTel : Ctx
mTel = ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ one X ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 1)

lamM-typed : ok (tyOf ε (bnd (brep kLam pt) 0 mTel ⟨⟩)) ≡ true
lamM-typed = refl

lamM-not-inv : lamMark ε minv (bnd (brep kLam pt) 0 mTel ⟨⟩) ≡ false
lamM-not-inv = refl

-- A body inv only by the Gray rules (identity coherence on z): not
-- marked by this judgment.
idZ : Tm
idZ = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
          (⟨⟩ ,ₛ one ,ₛ X ,ₛ bvar 0 1)

cTel : Ctx
cTel = Δa [] ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 1)) idZ

lamC-typed : ok (tyOf ε (bnd (brep kLam pt) 0 cTel ⟨⟩)) ≡ true
lamC-typed = refl

lamC-not-marked : lamMark ε minv (bnd (brep kLam pt) 0 cTel ⟨⟩) ≡ false
lamC-not-marked = refl

-- Nested binders (raw syntax, not claimed well typed; it tests only
-- how the environment is extended). The inner Λ on cells has body
-- bvar 1 3, the entry a of the *outer* telescope; bvar 0 3 would be
-- the inner telescope's own (unmarked) a.
innerAt : Tm → Tm
innerAt body = bnd (brep kLam pt) 0
  (Δa [] ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)) body) ⟨⟩

outerAt : List Mark → Tm → Tm
outerAt ms inner = bnd (brep kLam pt) 0
  (Δa ms ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 2)) inner) ⟨⟩

nested-outer-marked : lamMark ε minv (outerAt (minv ∷ []) (innerAt (bvar 1 3))) ≡ true
nested-outer-marked = refl

nested-outer-unmarked : lamMark ε minv (outerAt [] (innerAt (bvar 1 3))) ≡ false
nested-outer-unmarked = refl

nested-inner-own : lamMark ε minv (outerAt (minv ∷ []) (innerAt (bvar 0 3))) ≡ false
nested-inner-own = refl
