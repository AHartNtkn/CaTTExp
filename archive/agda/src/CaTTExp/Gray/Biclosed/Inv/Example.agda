------------------------------------------------------------------------
-- The strictly-invertible reading of inv (ledger C5b) in action: a
-- context whose inv-hypothesis is a non-identity invertible cell, in
-- the discrete model with thin globes (DiscModel, Inv/DiscCells).
--
--   Γ = x : op M, y : op M, a : x ⇒inv y, e : y ⇒dir y      (M = (▸ X₀))
--
-- with x ↦ 0, y ↦ 1, a ↦ the 1-cell 0 → 1, e ↦ the identity on 1.
--   * The valuation satisfies Γ in the strict reading (hyp), although
--     a's source and target differ (not-flat), so the flat reading of
--     Soundness.agda does not apply to it.
--   * The checker types glue a e a : x ⇒dir x (typed), and Theorem S
--     (Inv/Soundness) gives its interpretation that type (sound).  That
--     interpretation is the composite a ∘ e ∘ a⁻¹, whose value at the
--     end 1 of the globe is a's source 0 (end-value); the flat
--     interpretation ⟦e⟧ would have value 1 there and so would not even
--     have the right source and target.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Inv.Example where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.Typing
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.Model
open import CaTTExp.Gray.Biclosed.Disc
open import CaTTExp.Gray.Biclosed.DiscModel
open import CaTTExp.Gray.Biclosed.RowSem discModel using (CellAt; cellAt)
open import CaTTExp.Gray.Biclosed.Inv.DiscCells
open import CaTTExp.Gray.Biclosed.Inv.Sem discModel discCells
open import CaTTExp.Gray.Biclosed.Inv.Soundness using (soundness)

M : MTy
M = [] ▸ obj 0

Γ : Ctx
Γ = op M ∷ op M ∷ hom inv 0 (op M) (var 0) (var 1) ∷ hom dir 0 (op M) (var 1) (var 1) ∷ []

-- the two points of ⟦X₀⟧ = {0, 1}
pt₀ pt₁ : Val
pt₀ = mk M (λ _ → nat 0)
pt₁ = mk M (λ _ → nat 1)

-- the 1-cell 0 → 1 (the identity of {0, 1}, read as a cell)
aV : Val
aV = mk ((D 1 ∷ []) ▸ obj 0) hdU

-- the identity 1-cell on 1
eV : Val
eV = mk ((D 1 ∷ []) ▸ obj 0) (λ _ → nat 1)

ε : Nat → SC
ε zero                      = sc pt₀ 0 0 0
ε (suc zero)                = sc pt₁ 0 0 0
ε (suc (suc zero))          = sc aV 0 1 0
ε (suc (suc (suc zero)))    = sc eV 0 1 0
ε (suc (suc (suc (suc _)))) = sc pt₀ 0 0 0

open Interp ε

T-pt₀ : pt₀ ∶ᵥ M
T-pt₀ = mkTy pt₀ M refl (λ { [] → tt })

T-pt₁ : pt₁ ∶ᵥ M
T-pt₁ = mkTy pt₁ M refl (λ { [] → tt })

T-aV : aV ∶ᵥ ((D 1 ∷ []) ▸ obj 0)
T-aV = mkTy aV _ refl (λ { {u ∷ []} (q ∷ []) → subst (IF (obj 0)) (sym (co-id (D 1) u q)) q })

T-eV : eV ∶ᵥ ((D 1 ∷ []) ▸ obj 0)
T-eV = mkTy eV _ refl (λ { (q ∷ []) → tt })

cA′ : CellAt 1 0 M aV
cA′ = cellAt [] [] refl refl T-aV

cE : CellAt 1 0 M eV
cE = cellAt [] [] refl refl T-eV

hyp : ∀ i {A} → lookup Γ i ≡ just A → Mem A (ε i)
hyp zero                      refl = T-pt₀ , refl , refl
hyp (suc zero)                refl = T-pt₁ , refl , refl
hyp (suc (suc zero))          refl = record
  { cell = cA′ ; mAr = refl ; mDm = refl ; mGp = refl ; gapA = tt
  ; memS = T-pt₀ , refl , refl ; memT = T-pt₁ , refl , refl
  ; fS = ≈c refl (λ _ → refl) ; fT = ≈c refl (λ _ → refl)
  ; invt = λ _ → allInv cA′ }
hyp (suc (suc (suc zero)))    refl = record
  { cell = cE ; mAr = refl ; mDm = refl ; mGp = refl ; gapA = tt
  ; memS = T-pt₁ , refl , refl ; memT = T-pt₁ , refl , refl
  ; fS = ≈c refl (λ _ → refl) ; fT = ≈c refl (λ _ → refl)
  ; invt = λ () }
hyp (suc (suc (suc (suc _)))) ()

-- the inv-hypothesis a has distinct source and target
not-flat : val (ε 0) ≈ᵥ val (ε 1) → ⊥
not-flat (≈c _ f) with f []
... | ()

-- glue a e a : x ⇒dir x
t : Tm
t = glue (var 2) (var 3) (var 2)

typed : infer Γ t ≡ just (hom dir 0 (op M) (var 0) (var 0))
typed = refl

sound : Mem (hom dir 0 (op M) (var 0) (var 0)) ⟦ t ⟧
sound = soundness discModel discCells ε Γ hyp t typed

-- ⟦t⟧ = a ∘ e ∘ a⁻¹ has value 0 at the end 1 of the globe, where ⟦e⟧
-- has value 1
end-value : ap (val ⟦ t ⟧) (nat 1 ∷ []) ≡ nat 0
end-value = refl

e-end-value : ap (val ⟦ var 3 ⟧) (nat 1 ∷ []) ≡ nat 1
e-end-value = refl
