------------------------------------------------------------------------
-- Examples separating the relaxed rules of CaTTExp.Gray.Marks (ps
-- premises in (PS-fac) and (OP-ps)) from the earlier ones with ps*
-- premises (`judge*` etc. in CaTTExp.Gray.MarksPsRelax), by
-- evaluation. Ledger S47.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksPsRelaxExamples where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksPsRelax ∅
open import CaTTExp.Gray.Examples using (comp; lw; HComp; ich)

v : Nat → Tm
v = var

------------------------------------------------------------------------
-- (OP-ps), full judgment on a derivable term. Whiskering of a 3-cell
-- (a modification) by a 1-cell, over ΣD⁰ ∨ ΣD².
-- Levels: x0 y1 f2 z3 g4 g'5 β6 β'7 m8, with f : x → y, g g' : y → z,
-- β β' : g ⇒ g' and m : β ⇛ β'. The term is f ◁ m : f ◁ β ⇛ f ◁ β'.

LW3 : Ctx
LW3 = ctxOf (node (leaf ∷ node (node (leaf ∷ []) ∷ []) ∷ []))

wm : Tm
wm = coh LW3
       (arr (arr (arr ⋆ (v 0) (v 3)) (comp (v 0) (v 1) (v 2) (v 3) (v 4))
                                     (comp (v 0) (v 1) (v 2) (v 3) (v 5)))
            (lw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
            (lw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)))
       (idₛ LW3)

-- it is derivable (the certified checker accepts it)
wm-wf = snd (from-just (infer LW3 wm))

-- m marked ps, its boundaries β, β' unmarked (lax): m is ps, not ps*
_ : jps (judgeT ((8 , mps) ∷ []) LW3 (v 8)) ≡ true
_ = refl
_ : jpss (judgeT ((8 , mps) ∷ []) LW3 (v 8)) ≡ false
_ = refl

-- the new rule makes f ◁ m ps; the old (ps*) rule does not
_ : (((8 , mps) ∷ []) , LW3) ⊢ wm ps ≡ true
_ = refl
_ : jps (judgeT* ((8 , mps) ∷ []) LW3 wm) ≡ false
_ = refl
-- neither makes it inv
_ : (((8 , mps) ∷ []) , LW3) ⊢ wm inv ≡ false
_ = refl

-- with β, β' marked ps too, m is ps* and both rules agree
_ : jps (judgeT* ((8 , mps) ∷ (6 , mps) ∷ (7 , mps) ∷ []) LW3 wm) ≡ true
_ = refl
_ : (((8 , mps) ∷ (6 , mps) ∷ (7 , mps) ∷ []) , LW3) ⊢ wm ps ≡ true
_ = refl

-- unmarked: neither
_ : (([] , LW3) ⊢ wm ps) ≡ false
_ = refl

------------------------------------------------------------------------
-- (PS-fac), on the factor list of a top generator: an earlier factor of
-- hom-dimension 1 (unmarked) and a later factor of hom-dimension 2 that
-- is ps but not ps*. (Writing out the 4-dimensional Gray cell of
-- ΣD¹ ∨ ΣD² as a term is not needed: `grayInv` reads only this list.)

private
  unm pt : IP
  unm = ip false false false
  pt  = ip false true false

_ : grayInv  ((1 , unm) ∷ (2 , pt) ∷ []) ≡ true
_ = refl
_ : grayInv* ((1 , unm) ∷ (2 , pt) ∷ []) ≡ false
_ = refl
-- one-sidedness is unchanged: the ps factor must come later
_ : grayInv  ((2 , pt) ∷ (1 , unm) ∷ []) ≡ false
_ = refl
-- a later factor of hom-dimension 0 does not trigger (PS-fac)
_ : grayInv  ((1 , unm) ∷ (0 , pt) ∷ []) ≡ false
_ = refl

------------------------------------------------------------------------
-- On 2-cells (hom-dimension 1) ps and ps* coincide, so the §1.6
-- verdicts are the same under both rules, e.g. the interchanger.

_ : jinv (judgeT* ((8 , mps) ∷ []) HComp ich) ≡ true
_ = refl
_ : (((8 , mps) ∷ []) , HComp) ⊢ ich inv ≡ true
_ = refl
_ : jinv (judgeT* ((4 , mps) ∷ []) HComp ich) ≡ false
_ = refl
_ : (((4 , mps) ∷ []) , HComp) ⊢ ich inv ≡ false
_ = refl
