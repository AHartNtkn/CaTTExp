------------------------------------------------------------------------
-- Right-residual (T-exp) from (OBJ-k) / (T-fill) at time slots in every
-- gap (ledger S51(b)(2), S49(f); notes/vestigial-review.md §10;
-- spec §8.1, §9.6).
--
-- Over the abstract model interface of Model.agda we add an abstract
-- typing of slot cells, CellAt Φ g m C x ("x is an m-cell with inputs Φ,
-- its time slot in gap g, output C"; Φ includes the slot ⟦Dᵐ⟧ at input
-- position g by Model's convention, which is not enforced), and a property P of cells (Inv, for
-- (OBJ-k); "has fillers", for (T-fill)) with:
--   * P respects ≈;
--   * the right row on slot cells (gap g kept; g ≤ length Φ is not
--     enforced, the gap index is uninterpreted): uncurrying the last
--     input A sends a cell into C // A to a cell into C with the slot in
--     the same gap, and curR inverts it (from Model's curR laws);
--   * P is read through the rows (the definition of the inv mode at a
--     slot in any gap): P of the uncurrying implies P x (the direction
--     used; the definition gives iff). For fillers this holds because
--     the right row is a bijection on cells and boundaries;
--   * the widened use rule: a cell at a slot in ANY gap whose output is
--     C, with Mark C and m above the threshold, has P.
-- Derived: Mark C gives the use rule at C // A, i.e. C // A has the mark
-- in its use-rule reading, at every gap. It does not give the mark
-- judgment C // A itself (∀-clause marks have no intro; spec §3.9);
-- that stays the (T-exp) closure certificate of spec §9.6.
-- Scope: abstract; the cell typing, the reading of P through the rows
-- and the widened rule are hypotheses (the last is the adopted rule, its
-- soundness semantic: Campion's τ is strong Gray-monoidal; truncation via
-- Map(X, C/Z′) ≃ Map(τ_n(X ⊗ Z′), C)). That the rightmost-gap rule alone
-- does not suffice is not shown here.  No postulates.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model

module CaTTExp.Gray.Biclosed.ExpRight (𝔐 : Model) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open Model 𝔐

record SlotUse : Set₁ where
  field
    -- abstract slot-cell typing and the property read by the use rule
    CellAt : List Fm → Nat → Nat → Fm → V → Set
    P      : V → Set
    P-≈    : ∀ {x y} → x ≈ y → P x → P y
    -- the mark and its threshold (grpd_k: m ≥ k; trunc n: m ≥ n + 1)
    Mark   : Fm → Set
    Above  : Nat → Set
    -- the right row on slot cells, gap g ≤ length Φ kept
    unR    : ∀ {Φ g m A C y} → CellAt Φ g m (C // A) y →
             CellAt (Φ ++ A ∷ []) g m C (pc (evR A C) 0 y)
    -- P is read through the rows (definition of the inv mode at a slot)
    P-curR : ∀ {Φ g m A C x} → CellAt (Φ ++ A ∷ []) g m C x → P x → P (curR A C x)
    -- the adopted rule: the use rule at a slot in any gap
    use-any : ∀ {Φ g m C x} → Mark C → Above m → CellAt Φ g m C x → P x
    -- typing of uncurried cells as multimaps (to use curR-l)
    T-cell : ∀ {Φ g m A C y} → CellAt Φ g m (C // A) y → y ∶ (Φ ▸ (C // A))

module _ (𝕊 : SlotUse) where
  open SlotUse 𝕊

  -- right-residual T-exp, in use-rule form, at every gap
  exp-right : ∀ {Φ g m A C y} → Mark C → Above m →
              CellAt Φ g m (C // A) y → P y
  exp-right {A = A} {C} mC am cy =
    P-≈ (curR-l (T-cell cy))
        (P-curR (unR cy) (use-any mC am (unR cy)))
