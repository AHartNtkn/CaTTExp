------------------------------------------------------------------------
-- The other inverse law c↑ ; c↓ ⇛ id_{a_c} (CaTTExp.Naturality.DimOneInvR),
-- typed by the certified pure checker over its generic context.
------------------------------------------------------------------------
module CaTTExp.Naturality.DimOneInvRExamples where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx)
open import CaTTExp.Naturality.DimOneInvR
open import CaTTExp.Naturality.DimOneRev using (module Raw1R)
open import CaTTExp.Naturality.DimOne using (module Raw1)

-- infer Γ t returns exactly the expected type.
hasTy : Ctx → Tm → Ty → Bool
hasTy Γ t A with infer Γ t
... | just (B , _) = B ==Ty A
... | nothing      = false

allSel : Nat → Sel
allSel zero    = ◇
allSel (suc n) = allSel n ◂ true

chkY : Nat → Sel → Bool
chkY k Y = hasTy invCtxR invKR invTyR
  where open GenericR (chainC k) (arr ⋆ (var 0) (var (vtx k))) Y

chk : Nat → Bool
chk k = chkY k (allSel (len (chainC k)))

-- Every variable selected, chains of length 0 to 3.
_ : chk 0 ∷ chk 1 ∷ chk 2 ∷ chk 3 ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Partial selections over x₀ → x₁ → x₂ (x₀ x₁ e₁ x₂ e₂): only e₁;
-- x₂ and e₂; x₀ and e₁.
_ : chkY 2 (◇ ◂ false ◂ false ◂ true ◂ false ◂ false) ∷
    chkY 2 (◇ ◂ false ◂ false ◂ false ◂ true ◂ true) ∷
    chkY 2 (◇ ◂ true ◂ false ◂ true ◂ false ◂ false) ∷ []
  ≡ true ∷ true ∷ true ∷ []
_ = refl

-- A wrong type is rejected: the same 3-cell does not have the law's type
-- with its source and target exchanged (a weak check).
wrongTy : Nat → Bool
wrongTy k = hasTy invCtxR invKR (swapTy invTyR)
  where
  open GenericR (chainC k) (arr ⋆ (var 0) (var (vtx k))) (allSel (len (chainC k)))
  swapTy : Ty → Ty
  swapTy (arr A s t) = arr A t s
  swapTy ⋆           = ⋆

_ : wrongTy 2 ≡ false
_ = refl
