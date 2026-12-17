------------------------------------------------------------------------
-- BREP examples (ledger S52 (b)), checked by the certified checker
-- (CaTTExp.Binder.CheckWith, plain CaTT's side condition). Every
-- statement is `refl`: the checker accepts (or rejects) the term.
--
-- Positive: ℕ := ∀(X, z, s).X with its legs, zero := Λz, suc :=
-- Λ(π_{X,Δ} ; s), β, β⁻, η, η⁻, the cone rule and its inverse along a
-- model morphism, Λ and β on a 2-cell body, addition (the note's §5 worked
-- example, curried in its second argument: a leg at a non-generic
-- model inside the body), a mixed
-- instance ∀(X, z, s). (cone over the arrow z′ : ⊤ → X) with Δ and Θ
-- both nontrivial, and the Δ-empty instance (the limit of an arrow).
-- Negative: W mentioning X, a tag mentioning a tag variable, a
-- non-positive Δ, a body of the wrong type, β at a non-pt diagram.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepExamples where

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
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark
open BrepConstruction NK BF (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (tag; comp; allTm; legTm; lamOf; morPre2; shiftTel)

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

------------------------------------------------------------------------
-- ℕ := ∀(X, z : ⊤ → X, s : X → X). X

Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X X

Tθ : Ctx
Tθ = Δℕ ▸ tag ⋆ X

ℕ : Tm
ℕ = allTm pt Tθ

-- The leg at a model σ.
πat : Sub → Tm
πat σ = legTm pt Tθ 0 σ

-- The leg at the variable model (inside a body over Δ).
πX : Tm
πX = πat (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)

-- A model in context: (A, a : ⊤ → A, f : A → A).
Γm : Ctx
Γm = ε ▸ ⋆ ▸ arr ⋆ one (var 0) ▸ arr ⋆ (var 0) (var 0)

σm : Sub
σm = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2

_ : tyOf ε ℕ ≡ just ⋆
_ = refl

_ : tyOf Γm (πat σm) ≡ just (arr ⋆ ℕ (var 0))
_ = refl

-- zero := Λ_Δ z, with W := ⊤.
zTel : Ctx
zTel = Tθ ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 1)

zero′ : Tm
zero′ = bnd (brep kLam pt) 0 zTel ⟨⟩

_ : tyOf ε zero′ ≡ just (arr ⋆ one ℕ)
_ = refl

-- suc := Λ_Δ (π_{X,Δ} ; s), with W := ℕ.
sBody : Tm
sBody = comp πX (arr ⋆ ℕ X) X (bvar 0 2)

sTel : Ctx
sTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) sBody

suc′ : Tm
suc′ = bnd (brep kLam pt) 0 sTel ⟨⟩

_ : tyOf ε suc′ ≡ just (arr ⋆ ℕ ℕ)
_ = refl

-- β and β⁻ at the model σm, for suc's body: π_σ ∘ suc ⇒ f ∘ π_σ.
_ : tyOf Γm (bnd (brep kBeta pt) 0 sTel σm)
    ≡ just (arr (arr ⋆ ℕ (var 0)) (comp suc′ (arr ⋆ ℕ ℕ) (var 0) (πat σm))
                                  (comp (πat σm) (arr ⋆ ℕ (var 0)) (var 0) (var 2)))
_ = refl

_ : ok (tyOf Γm (bnd (brep kBetaI pt) 0 sTel σm)) ∷ wfTy Γm (bnd (brep kBeta pt) 0 sTel σm) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- η and η⁻ at f := suc : ℕ → ℕ.
eTel : Ctx
eTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ ℕ) suc′

_ : tyOf ε (bnd (brep kEta pt) 0 eTel ⟨⟩)
    ≡ just (arr (arr ⋆ ℕ ℕ) (lamOf Tθ ℕ (arr ⋆ ℕ X) (comp suc′ (arr ⋆ ℕ ℕ) X πX)) suc′)
_ = refl

_ : ok (tyOf ε (bnd (brep kEtaI pt) 0 eTel ⟨⟩)) ∷ wfTy ε (bnd (brep kEta pt) 0 eTel ⟨⟩) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- The cone rule along a model morphism h : σ → τ: the context is the
-- argument telescope opened (two models and h's three components).
Γc : Ctx
Γc = openTel 0 (Δℕ ⧺ shiftTel 3 Δℕ ⧺ morPre2 Δℕ 3)

_ : ok (ctx? Γc) ≡ true
_ = refl

coneT : Tm
coneT = bnd (brep kCone pt) 0 Tθ (fresh 0 9)

_ : tyOf Γc coneT
    ≡ just (arr (arr ⋆ ℕ (var 3))
                (comp (πat (fresh 0 3)) (arr ⋆ ℕ (var 0)) (var 3) (var 6))
                (πat (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5)))
_ = refl

_ : ok (tyOf Γc (bnd (brep kConeI pt) 0 Tθ (fresh 0 9))) ∷ wfTy Γc coneT ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- Λ on a 2-cell body: over Δ, a cell α : π_X ; s ⇒ π_X ; s (here the
-- identity coherence on that map) gives Λα : suc ⇒ suc.
idCell : Tm → Ty → Tm
idCell t (arr ⋆ a b) =
  coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
      (⟨⟩ ,ₛ a ,ₛ b ,ₛ t)
idCell t _ = t

cTel : Ctx
cTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr (arr ⋆ ℕ X) sBody sBody) (idCell sBody (arr ⋆ ℕ X))

_ : tyOf ε (bnd (brep kLam pt) 0 cTel ⟨⟩) ≡ just (arr (arr ⋆ ℕ ℕ) suc′ suc′)
_ = refl

------------------------------------------------------------------------
-- Addition (note §5): add := Λ((m, n) ↦ π_{(X, π_X n, s)}(m)), here
-- curried in the second argument: over a variable n : ⊤ → ℕ of Γ,
-- addₙ := Λ(π_{(X, n ; π_X, s)}) : ℕ → ℕ. The leg inside the body is
-- at a non-generic model, (X, n ; π_X, s), a model in context Δ.

Γn : Ctx
Γn = ε ▸ arr ⋆ one ℕ

nX : Tm
nX = comp (var 0) (arr ⋆ one ℕ) X πX

addBody : Tm
addBody = πat (⟨⟩ ,ₛ bvar 0 0 ,ₛ nX ,ₛ bvar 0 2)

addTel : Ctx
addTel = Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ ℕ X) addBody

add : Tm
add = bnd (brep kLam pt) 0 addTel ⟨⟩

_ : tyOf Γn add ≡ just (arr ⋆ ℕ ℕ)
_ = refl

-- β for add at σm: π_σ ∘ add ⇒ π_{(A, n ; π_σ, f)}, the σ-iteration.
_ : tyOf (Γn ⧺ openTel 1 (ε ▸ ⋆ ▸ arr ⋆ one (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)))
         (bnd (brep kBeta pt) 0 addTel (fresh 1 3))
    ≡ just (arr (arr ⋆ ℕ (var 1)) (comp add (arr ⋆ ℕ ℕ) (var 1) (πat (fresh 1 3)))
               (πat (⟨⟩ ,ₛ var 1 ,ₛ comp (var 0) (arr ⋆ one ℕ) (var 1) (πat (fresh 1 3)) ,ₛ var 3)))
_ = refl

------------------------------------------------------------------------
-- Both parts nontrivial: Θ the arrow, θ := z : ⊤ → X, so Φ(W) is a
-- cone over ⊤ → X with apex W. Legs at σm, and Λ of a cone body with
-- apex W := ⊤ (legs id_⊤ and z, and the cone cell over z, a
-- coherence).

Arr : P.Ctx
Arr = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

TθA : Ctx
TθA = Δℕ ▸ tag ⋆ one ▸ tag ⋆ X ▸ tag (arr ⋆ one X) (bvar 0 1)

allA : Tm
allA = allTm Arr TθA

_ : tyOf ε allA ≡ just ⋆
_ = refl

_ : ok (tyOf Γm (legTm Arr TθA 0 σm)) ∷ ok (tyOf Γm (legTm Arr TθA 1 σm)) ∷
    ok (tyOf Γm (legTm Arr TθA 2 σm)) ∷ ok (tyOf Γm (legTm Arr TθA 3 σm)) ∷ []
    ≡ true ∷ true ∷ true ∷ false ∷ []
_ = refl

_ : tyOf Γm (legTm Arr TθA 1 σm) ≡ just (arr ⋆ allA (var 0))
_ = refl

------------------------------------------------------------------------
-- Δ empty: ∀().Φ is lim_Θ[θ]. The limit of an arrow F : A → B.

Θ₁ : Ctx
Θ₁ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

TθL : Ctx
TθL = ε ▸ tag ⋆ (var 0) ▸ tag ⋆ (var 1) ▸ tag (arr ⋆ (var 0) (var 1)) (var 2)

limA : Tm
limA = allTm Arr TθL

_ : tyOf Θ₁ limA ∷ tyOf Θ₁ (legTm Arr TθL 0 ⟨⟩) ∷ tyOf Θ₁ (legTm Arr TθL 1 ⟨⟩) ∷ []
    ≡ just ⋆ ∷ just (arr ⋆ limA (var 0)) ∷ just (arr ⋆ limA (var 1)) ∷ []
_ = refl

_ : ok (tyOf Θ₁ (legTm Arr TθL 2 ⟨⟩)) ≡ true
_ = refl

------------------------------------------------------------------------
-- Negative.

-- W must not mention Δ: W := X (body the identity on X).
idX : Tm
idX = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X)

_ : ok (tyOf ε (bnd (brep kLam pt) 0 (Tθ ▸ tag ⋆ X ▸ tag (arr ⋆ X X) idX) ⟨⟩)) ≡ false
_ = refl

-- A tag may not mention a tag's variable (bvar 0 3 is the θ-tag).
_ : ok (tyOf ε (bnd (brep kLam pt) 0 (Tθ ▸ tag ⋆ one ▸ tag (arr ⋆ one X) (bvar 0 3)) ⟨⟩)) ≡ false
_ = refl

-- Δ must be positive. Tested only on an object entry after an
-- operation (not a negative occurrence of X).
_ : ok (tyOf ε (allTm pt (ε ▸ ⋆ ▸ arr ⋆ one X ▸ ⋆ ▸ tag ⋆ X))) ≡ false
_ = refl

-- The body must have the stated type: z : ⊤ → X with W := ℕ.
_ : ok (tyOf ε (bnd (brep kLam pt) 0 (Tθ ▸ tag ⋆ ℕ ▸ tag (arr ⋆ one X) (bvar 0 1)) ⟨⟩)) ≡ false
_ = refl

-- β is stated for pt only.
_ : ok (tyOf Γm (bnd (brep kBeta Arr) 0 TθA σm)) ≡ false
_ = refl

------------------------------------------------------------------------
-- Λ at the arrow diagram (dimension 0, a general Θ): the body is a
-- cone over θ = (⊤, X, z) with apex ⊤: legs id_⊤ and z, and the cone
-- cell over z, the coherence over (x, y, f) of the shape's type.

open BrepConstruction NK BF (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (cellTy)

idT : Tm → Tm
idT x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

cellF : Tm
cellF = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
            (cellTy Arr 2 (var 0 ∷ var 1 ∷ var 2 ∷ var 0 ∷ idT (var 0) ∷ var 2 ∷ []))
            (⟨⟩ ,ₛ one ,ₛ X ,ₛ bvar 0 1)

coneBodyTel : Ty → Ctx
coneBodyTel C = TθA ▸ tag ⋆ one ▸ tag (arr ⋆ one one) (idT one) ▸ tag (arr ⋆ one X) (bvar 0 1) ▸ tag C cellF

lamA : Tm
lamA = bnd (brep kLam Arr) 0 (coneBodyTel (cellTy Arr 2 (one ∷ X ∷ bvar 0 1 ∷ one ∷ idT one ∷ bvar 0 1 ∷ []))) ⟨⟩

_ : tyOf ε lamA ≡ just (arr ⋆ one allA)
_ = refl

-- A body cell of the wrong type is rejected.
_ : ok (tyOf ε (bnd (brep kLam Arr) 0 (coneBodyTel (arr (arr ⋆ one X) (bvar 0 1) (bvar 0 1))) ⟨⟩)) ≡ false
_ = refl

-- The result types of Λ on a cell and of add's β are well formed.
_ : wfTy ε (bnd (brep kLam pt) 0 cTel ⟨⟩) ∷
    wfTy (Γn ⧺ openTel 1 (ε ▸ ⋆ ▸ arr ⋆ one (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)))
         (bnd (brep kBeta pt) 0 addTel (fresh 1 3)) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- β on cells (the note's "(higher)" line): β and β⁻ at σm on the
-- 2-cell body α of cTel are well typed, with well-formed types (the
-- cylinder (Λα ▹ π_σ) ∗₁ β_s ⇛ β_s ∗₁ α; that this is exactly INIT's
-- rec_y type is checked in CaTTExp.Binder.BrepInitExamples). A cell
-- body over the wrong base (W ≠ ℕ) is rejected.
_ : wfTy Γm (bnd (brep kBeta pt) 0 cTel σm) ∷ wfTy Γm (bnd (brep kBetaI pt) 0 cTel σm) ∷
    ok (tyOf Γm (bnd (brep kBeta pt) 0
         (Tθ ▸ tag ⋆ one ▸ tag (arr (arr ⋆ ℕ X) sBody sBody) (idCell sBody (arr ⋆ ℕ X))) σm)) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

-- A tag whose two endpoints differ is not a tag.
_ : ok (tyOf ε (allTm pt (Δℕ ▸ arr ⋆ X one))) ≡ false
_ = refl
