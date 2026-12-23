------------------------------------------------------------------------
-- Coherences of shape sO (General.shape): RCq from one evaluated test
-- (ledger C1d).
--
-- For c = coh Q B id of shape sO, RCq Q B asks rcST to answer the one
-- query (a_c, b_c) on Q↑Y for every admissible Y. `rcq-sO` derives it
-- from a Boolean test F Q B Y on every selection of length len Q
-- (Theorem A's checks on the support of (a_c, b_c), RcThmA.rcST-2), so
-- for a concrete coherence RCq is an evaluation, one clause per
-- selection.
-- Example: the associator (f ∗ g) ∗ h ⇒ f ∗ (g ∗ h) (`rcq-assoc`).
------------------------------------------------------------------------
module CaTTExp.Naturality.CohRC where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.General using (Kω; RCq; Gd; shape; sO)
open import CaTTExp.Naturality.Solve using (RCAt)
open import CaTTExp.Naturality.WhiskerRC using (upB; upB-c; S7)
open import CaTTExp.GraphFillerTotal.Chains using (chainC)
open import CaTTExp.RCProc.RcThmA using (chkA; rcST-2)

------------------------------------------------------------------------
-- The test and its soundness.

-- Cyl.cylTy is an arrow by definition; its parts.
private
  tyOf : Ty → Ty
  tyOf (arr X _ _) = X
  tyOf ⋆           = ⋆
  srcOf tgtOf : Ty → Tm
  srcOf (arr _ a _) = a
  srcOf ⋆           = var 0
  tgtOf (arr _ _ b) = b
  tgtOf ⋆           = var 0

cyl : Ctx → Ty → Sel → Ty
cyl Q B Y = Cyl.cylTy Kω (Cyl.gen Kω Y) (Cyl.cohId Kω Q B) B

test : Ctx → Ty → Sel → Bool
test Q B Y = chkA (Cyl.cylCtx Kω Q Y) (tyOf (cyl Q B Y)) (srcOf (cyl Q B Y)) (tgtOf (cyl Q B Y))

rcAt-test : ∀ Q B Y → T (test Q B Y) → RCAt (Cyl.cylCtx Kω Q Y) (cyl Q B Y)
rcAt-test Q B Y h da db = rcST-2 da db h

F : Ctx → Ty → Sel → Bool
F Q B Y = not (upB Q Y ∧ anySel Y) ∨ test Q B Y

private
  use : ∀ a b → T (not a ∨ b) → T a → T b
  use true b h _ = h

  ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-in {true} _ p = p

rcq-sO : ∀ Q B → shape Q B ≡ sO → (∀ Y → lenSel Y ≡ len Q → T (F Q B Y)) → RCq Q B
rcq-sO Q B e ev Y ln up an rewrite e =
  rcAt-test Q B Y (use (upB Q Y ∧ anySel Y) (test Q B Y) (ev Y ln) (∧-in (upB-c Q Y up) an))

------------------------------------------------------------------------
-- Example: the associator over Q = chainC 3 = (x₀, x₁, f, x₂, g, x₃, h).

comp2 : Tm → Tm → Tm → Tm → Tm → Tm
comp2 x y z f g = coh (chainC 2) (arr ⋆ (var 0) (var 3)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g)

Bas : Ty
Bas = arr (arr ⋆ (var 0) (var 5))
          (comp2 (var 0) (var 3) (var 5) (comp2 (var 0) (var 1) (var 3) (var 2) (var 4)) (var 6))
          (comp2 (var 0) (var 1) (var 5) (var 2) (comp2 (var 1) (var 3) (var 5) (var 4) (var 6)))

allF : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ → T (F (chainC 3) Bas (S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇))
allF false false false false false false false = tt
allF false false false false false false true = tt
allF false false false false false true false = tt
allF false false false false false true true = tt
allF false false false false true false false = tt
allF false false false false true false true = tt
allF false false false false true true false = tt
allF false false false false true true true = tt
allF false false false true false false false = tt
allF false false false true false false true = tt
allF false false false true false true false = tt
allF false false false true false true true = tt
allF false false false true true false false = tt
allF false false false true true false true = tt
allF false false false true true true false = tt
allF false false false true true true true = tt
allF false false true false false false false = tt
allF false false true false false false true = tt
allF false false true false false true false = tt
allF false false true false false true true = tt
allF false false true false true false false = tt
allF false false true false true false true = tt
allF false false true false true true false = tt
allF false false true false true true true = tt
allF false false true true false false false = tt
allF false false true true false false true = tt
allF false false true true false true false = tt
allF false false true true false true true = tt
allF false false true true true false false = tt
allF false false true true true false true = tt
allF false false true true true true false = tt
allF false false true true true true true = tt
allF false true false false false false false = tt
allF false true false false false false true = tt
allF false true false false false true false = tt
allF false true false false false true true = tt
allF false true false false true false false = tt
allF false true false false true false true = tt
allF false true false false true true false = tt
allF false true false false true true true = tt
allF false true false true false false false = tt
allF false true false true false false true = tt
allF false true false true false true false = tt
allF false true false true false true true = tt
allF false true false true true false false = tt
allF false true false true true false true = tt
allF false true false true true true false = tt
allF false true false true true true true = tt
allF false true true false false false false = tt
allF false true true false false false true = tt
allF false true true false false true false = tt
allF false true true false false true true = tt
allF false true true false true false false = tt
allF false true true false true false true = tt
allF false true true false true true false = tt
allF false true true false true true true = tt
allF false true true true false false false = tt
allF false true true true false false true = tt
allF false true true true false true false = tt
allF false true true true false true true = tt
allF false true true true true false false = tt
allF false true true true true false true = tt
allF false true true true true true false = tt
allF false true true true true true true = tt
allF true false false false false false false = tt
allF true false false false false false true = tt
allF true false false false false true false = tt
allF true false false false false true true = tt
allF true false false false true false false = tt
allF true false false false true false true = tt
allF true false false false true true false = tt
allF true false false false true true true = tt
allF true false false true false false false = tt
allF true false false true false false true = tt
allF true false false true false true false = tt
allF true false false true false true true = tt
allF true false false true true false false = tt
allF true false false true true false true = tt
allF true false false true true true false = tt
allF true false false true true true true = tt
allF true false true false false false false = tt
allF true false true false false false true = tt
allF true false true false false true false = tt
allF true false true false false true true = tt
allF true false true false true false false = tt
allF true false true false true false true = tt
allF true false true false true true false = tt
allF true false true false true true true = tt
allF true false true true false false false = tt
allF true false true true false false true = tt
allF true false true true false true false = tt
allF true false true true false true true = tt
allF true false true true true false false = tt
allF true false true true true false true = tt
allF true false true true true true false = tt
allF true false true true true true true = tt
allF true true false false false false false = tt
allF true true false false false false true = tt
allF true true false false false true false = tt
allF true true false false false true true = tt
allF true true false false true false false = tt
allF true true false false true false true = tt
allF true true false false true true false = tt
allF true true false false true true true = tt
allF true true false true false false false = tt
allF true true false true false false true = tt
allF true true false true false true false = tt
allF true true false true false true true = tt
allF true true false true true false false = tt
allF true true false true true false true = tt
allF true true false true true true false = tt
allF true true false true true true true = tt
allF true true true false false false false = tt
allF true true true false false false true = tt
allF true true true false false true false = tt
allF true true true false false true true = tt
allF true true true false true false false = tt
allF true true true false true false true = tt
allF true true true false true true false = tt
allF true true true false true true true = tt
allF true true true true false false false = tt
allF true true true true false false true = tt
allF true true true true false true false = tt
allF true true true true false true true = tt
allF true true true true true false false = tt
allF true true true true true false true = tt
allF true true true true true true false = tt
allF true true true true true true true = tt

ev7 : ∀ Y → lenSel Y ≡ 7 → T (F (chainC 3) Bas Y)
ev7 (◇ ◂ b₁ ◂ b₂ ◂ b₃ ◂ b₄ ◂ b₅ ◂ b₆ ◂ b₇) refl = allF b₁ b₂ b₃ b₄ b₅ b₆ b₇
ev7 (◇) ()
ev7 (◇ ◂ _) ()
ev7 (◇ ◂ _ ◂ _) ()
ev7 (◇ ◂ _ ◂ _ ◂ _) ()
ev7 (◇ ◂ _ ◂ _ ◂ _ ◂ _) ()
ev7 (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) ()
ev7 (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) ()
ev7 (_ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) ()

rcq-assoc : RCq (chainC 3) Bas
rcq-assoc = rcq-sO (chainC 3) Bas refl ev7

gd-assoc : Gd (chainC 3) Bas
gd-assoc = rcq-assoc
