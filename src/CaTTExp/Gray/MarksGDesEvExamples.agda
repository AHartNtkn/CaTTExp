------------------------------------------------------------------------
-- Examples for Gray.MarksGDesEvidence over the variable-form kernel
-- (cc = ccV), in Example 1's context Γ₁ of Gray.MarksGSatExamples.
-- Every verdict is computed by `refl`.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksGDesEvExamples where

open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅)
open Signature ∅
open import CaTTExp.Gray.CohCaseVarSound using (ccV)
open import CaTTExp.Gray.MarksG ∅ ccV
open import CaTTExp.Gray.MarksGSaturation ccV
open import CaTTExp.Gray.MarksGDesEvidence ccV
open import CaTTExp.Gray.MarksGSatExamples using (a; b; x; y; l; r; Γ₁; ms₁)
open import CaTTExp.Gray.Examples using (comp; idc)

e₁ : Ev
e₁ = inv₁ y y l r jud jud

-- Destructors at evidence: y is inv, as x's inverse (left and right).
_ : check⁺ ms₁ Γ₁ y (dinvL x e₁) ≡ true
_ = refl
_ : check⁺ ms₁ Γ₁ y (dinvR x e₁) ≡ true
_ = refl
-- … and the witnesses l, r.
_ : check⁺ ms₁ Γ₁ l (dλ x e₁) ≡ true
_ = refl
_ : check⁺ ms₁ Γ₁ r (dρ x e₁) ≡ true
_ = refl
-- Wrong component, or wrong evidence for x: rejected.
_ : check⁺ ms₁ Γ₁ x (dinvL x e₁) ≡ false
_ = refl
_ : check⁺ ms₁ Γ₁ y (dinvL x (inv₁ y y r l jud jud)) ≡ false
_ = refl
-- Bare judgment: y is not derivably inv (Example 1's defect).
_ : (ms₁ , Γ₁) ⊢ y inv ≡ false
_ = refl

-- Conjugation: x ; y is conjugate to 1_a along r : x;y ⇛ 1_a.
xy : Tm
xy = comp a b x a y

_ : check⁺ ms₁ Γ₁ xy (conj r (idc a) (base jud) (base jud)) ≡ true
_ = refl
-- not by the bare judgment
_ : (ms₁ , Γ₁) ⊢ xy inv ≡ false
_ = refl
-- θ must join t and t′: l does not join 1_a and x ; y.
_ : check⁺ ms₁ Γ₁ xy (conj l (idc a) (base jud) (base jud)) ≡ false
_ = refl

-- Forward direction (θ : t ⇛ t′), with nested evidence: 1_a from x ; y.
_ : check⁺ ms₁ Γ₁ (idc a) (conj r xy (base jud) (conj r (idc a) (base jud) (base jud))) ≡ true
_ = refl
-- Missing premise: t = x ; y is not inv by the bare judgment.
_ : check⁺ ms₁ Γ₁ (idc a) (conj r xy (base jud) (base jud)) ≡ false
_ = refl
-- θ's evidence may itself be destructor evidence.
_ : check⁺ ms₁ Γ₁ xy (conj r (idc a) (dρ x e₁) (base jud)) ≡ true
_ = refl
