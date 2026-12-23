------------------------------------------------------------------------
-- Which way a naturality cell of a whisker is formable in the lax
-- kernel (ledger C1d; consumer S64(c⁗)(ii⁗)(1), SUB's components of β
-- at generic j-cells).
--
-- The whisker c = α ∗₀ h over Q = BK 0 1 = (x, y, f, g, α, z, h), with
-- only h selected (Y = {h}): Q↑Y = (x, y, f, g, α, z, h⁻, h⁺, h↑) is the
-- pasting context D² ∨₀ D², and
--
--   a_c = (α ∗₀ h⁻) ∗₁ (g ∗ h)↑        b_c = (f ∗ h)↑ ∗₁ (α ∗₀ h⁺)
--
-- (CaTTExp.Naturality.Raw's boundary cells, the cylinders of the
-- 1-dimensional composites by DimOne's K₁). Evaluated, by refl:
--
--   * a_c ⇛ b_c, the direction of Raw's cylTy (the pseudo-natural
--     cylinder of Conjecture N): CaTT's side condition holds, the lax
--     kernel's does not (SupportG's sideG at the variable-form
--     coherence case ccV: neither cohG nor opCaseC). So the cylinder
--     C1d builds is not formable in the lax kernel.
--   * b_c ⇛ a_c: both hold, the lax one through the operation case
--     (opCaseC) and not the coherence case (cohG). This is the lax
--     interchange cell; MarksBG marks it inv only through (OP-inv)
--     from its constituents, never through (COH-inv).
--
-- So the lax components that SUB's higher clause asks marks of are
-- not C1d's cylinders. For j = 1 they are the top-reversed coherence
-- above; for j ≥ 2 their ends contain lax lower components, which
-- Raw's nested-whisker ends (forward boundary cylinders) do not
-- compose with, and the construction with the right shape is the Gray
-- cylinder D^m ⊗ D¹ of CaTTExp.GrayCtx.Natural (not checked here).
------------------------------------------------------------------------
module CaTTExp.Naturality.LaxSideExamples where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (BK; wK)
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Gray.Support ∅ using (TSet; endsOK; sameDownClosure)
open import CaTTExp.Gray.VarFull ∅ using (varFull)

-- The kernel's variable-form coherence case (as in
-- CaTTExp.Binder.FullBGExamples), over the pure signature.
ccV : Ctx → Ty → TSet → TSet → Bool
ccV Θ A St Su = endsOK Θ A ∧ (sameDownClosure Θ St Su ∧ (varFull Θ St ∧ varFull Θ Su))

open import CaTTExp.Gray.SupportG ∅ ccV using (sideG; cohG; opCaseC)
open Cyl K₁

Q : Ctx
Q = BK 0 1

B : Ty
B = wK 0 1

-- only h (the last variable) selected
Y : Sel
Y = ◇ ◂ false ◂ false ◂ false ◂ false ◂ false ◂ false ◂ true

Θ : Ctx
Θ = cylCtx Q Y

CT : Ty
CT = cylTy (gen Y) (cohId Q B) B

-- (CaTT side, lax side, its coherence case, its operation case)
record Verdict : Set where
  constructor ⟨_,_,_,_⟩
  field catt lax cohCase opCase : Bool

forward backward : Ty → Verdict
forward (arr A a b)  = ⟨ cattSide Θ A a b , sideG Θ A a b , cohG Θ A a b , opCaseC Θ A a b ⟩
forward ⋆            = ⟨ false , false , false , false ⟩
backward (arr A a b) = ⟨ cattSide Θ A b a , sideG Θ A b a , cohG Θ A b a , opCaseC Θ A b a ⟩
backward ⋆           = ⟨ false , false , false , false ⟩

-- Q↑Y is a pasting context.
Θ-ps : T (is-just (checkPs Θ))
Θ-ps = tt

-- a_c ⇛ b_c: a CaTT coherence, not formable in the lax kernel.
pseudo-rejected : forward CT ≡ ⟨ true , false , false , false ⟩
pseudo-rejected = refl

-- b_c ⇛ a_c: formable in the lax kernel, as an operation.
lax-operation : backward CT ≡ ⟨ true , true , false , true ⟩
lax-operation = refl

------------------------------------------------------------------------
-- The top-reversed family (CaTTExp.Naturality.DimOneTop) at this
-- example is the single coherence over Θ whose side condition was
-- evaluated in `lax-operation` above: clean keeps it whole.

open import CaTTExp.Derived using (idS)
open import CaTTExp.Naturality.DimOneTop using (K₁T; swapP)

top-family : K₁T Q B Y ≡ coh Θ (swapP CT) (idS (len Θ))
top-family = refl
