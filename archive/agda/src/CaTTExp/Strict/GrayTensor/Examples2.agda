------------------------------------------------------------------------
-- Examples for increment 2 (ledger E16), all checked by computation.
--
--   * `t-bang⊗id`: bang ⊗ id : λD¹ ⊗ λD¹ → λD⁰ ⊗ λD¹ sends x⊗l and
--     y⊗l to pt⊗l and f⊗l to 0 (rows of the square in the snake layout
--     x⊗(x,f,y), f⊗(y,f,x), y⊗(x,f,y));
--   * `t-λ`, `t-ρ`: the unitors on λD¹ and on the square are identity
--     matrices: the layouts of D⁰ ⊗ T, T and S ⊗ D⁰, S agree;
--   * `t-α`, `t-α-glob`: the associator on (λD¹)⊗³ (27 generators)
--     and on globe ⊗ arrow ⊗ globe (75) is the identity matrix. This is
--     a general fact about the snake layout (rows of odd degree
--     reversed): on both sides the innermost index runs backwards
--     exactly when deg k + deg l is odd. It is checked here on examples
--     only; the general proof `assocM` (Assoc) goes through the
--     rearrangement α and the Leibniz signs and does not use it.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Examples2 where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Cylinder using (units)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc)
open import CaTTExp.Strict.GrayTensor.Examples1

t-bang⊗id : ShapeMap.Q (bang ⊗M idM arrowS) ≡
  (1 ∷ 0 ∷ 0 ∷ []) ∷ (0 ∷ 1 ∷ 0 ∷ []) ∷ (0 ∷ 0 ∷ 1 ∷ []) ∷
  0c ∷ 0c ∷ 0c ∷
  (1 ∷ 0 ∷ 0 ∷ []) ∷ (0 ∷ 1 ∷ 0 ∷ []) ∷ (0 ∷ 0 ∷ 1 ∷ []) ∷ []
t-bang⊗id = refl

t-λ : ShapeMap.Q (Left.lunitM arrowS) ≡ units 3
t-λ = refl

t-ρ : ShapeMap.Q (Right.runitM squareS) ≡ units 9
t-ρ = refl

t-α : ShapeMap.Q (Assoc.assocM arrowS arrowS arrowS) ≡ units 27
t-α = refl

t-α-glob : ShapeMap.Q (Assoc.assocM globeS arrowS globeS) ≡ units 75
t-α-glob = refl
