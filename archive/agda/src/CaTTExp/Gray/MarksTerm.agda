------------------------------------------------------------------------
-- Certified term marks (ledger S21 (c); notes/marking-alternatives.md
-- §12): the repair proposed for the failure of the evidence layer to be
-- closed under substitution into marked variables.
--
-- The judgment of CaTTExp.Gray.Marks reads marks on variables only.
-- Here a second list TM of marks on *terms* is consulted at every term,
-- by syntactic equality, before the rules of Marks apply. A term mark is
-- admitted only with checked evidence (`Admitted`, using the evidence
-- checker of Gray.MarksSaturation). Results:
--   judgeM-conservative  with no term marks this is the judgment of
--                        Gray.Marks, at every fuel;
--   the counterexample of §12 (Gray.MarksSaturation, Example 5) is
--   repaired: admitting the image of x as a term mark, certified by its
--   inverse data, makes z′ ps* again.
-- Admissibility of substitution with evidence for this judgment is
-- proved in Gray.MarksTermSubst.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksTerm where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksTermJudge public
open import CaTTExp.Gray.MarksSaturation using (Ev; checkEv; invN; jud; module Ex5)

-- A term mark is admitted with checked evidence (inv marks only: there
-- is no evidence form for ps, which is declared, never certified).
Admitted : Marks → Ctx → List (Tm × Ev) → TMarks
Admitted ms Γ []             = []
Admitted ms Γ ((u , e) ∷ us) =
  if checkEv ms Γ u e then (u , minv) ∷ Admitted ms Γ us else Admitted ms Γ us

judgeTM : Marks → TMarks → Ctx → Tm → IP
judgeTM ms tm Γ t = judgeM (fuelOf Γ t) ms tm Γ t

-- The §12 counterexample, repaired: x is admitted by its inverse data,
-- and z′ is ps* again.
module Repair5 where
  open Ex5
  tm₅ : TMarks
  tm₅ = Admitted msΓ Γ₅ ((x₅ , invN y₅ y₅ (var 6) (var 7) jud jud) ∷ [])

  _ : tm₅ ≡ (x₅ , minv) ∷ []
  _ = refl
  _ : jpss (judgeTM msΓ tm₅ Γ₅ (var 8)) ≡ true
  _ = refl
  -- without the term mark it is not
  _ : jpss (judgeTM msΓ [] Γ₅ (var 8)) ≡ false
  _ = refl
  -- wrong evidence is not admitted
  _ : Admitted msΓ Γ₅ ((x₅ , invN y₅ y₅ (var 7) (var 6) jud jud) ∷ []) ≡ []
  _ = refl
