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
-- Not proved here: admissibility of substitution with evidence for the
-- term-mark judgment (the extension of Gray.MarksSubst to term marks);
-- that is the remaining part of S21 (c).
------------------------------------------------------------------------
module CaTTExp.Gray.MarksTerm where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksSaturation using (Ev; checkEv; invN; jud; module Ex5)

TMarks : Set
TMarks = List (Tm × Mark)

hasTM : (Mark → Bool) → TMarks → Tm → Bool
hasTM p []             t = false
hasTM p ((u , m) ∷ us) t = ((u ==Tm t) ∧ p m) ∨ hasTM p us t

mutual
  judgeM : Nat → Marks → TMarks → Ctx → Tm → IP
  judgeM n ms tm Γ (var x) =
    let i = hasTM isInvM tm (var x) ∨ (hasMark isInvM ms x ∨ objRule ms (lookup Γ x))
        p = hasTM isPsM tm (var x) ∨ (hasMark isPsM ms x ∨ (i ∧ hdAtLeast 1 (lookup Γ x)))
    in ip i p (starM n ms tm Γ (lookup Γ x) p)
  judgeM n ms tm Γ (cst k) =
    let i = hasTM isInvM tm (cst k) ∨ objRule ms (just (ty k))
        p = hasTM isPsM tm (cst k) ∨ (i ∧ hdAtLeast 1 (just (ty k)))
    in ip i p (starM n ms tm Γ (just (ty k)) p)
  judgeM n ms tm Γ (coh Θ ⋆ γ) = ip false false false
  judgeM n ms tm Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSubM n ms tm Γ γ
        ty'   = just (arr A t u [ γ ]ty)
        i     = hasTM isInvM tm (coh Θ (arr A t u) γ) ∨ (invC Θ A t u comps ∨ objRule ms ty')
        p     = hasTM isPsM tm (coh Θ (arr A t u) γ) ∨ (psC Θ A t u comps ∨ (i ∧ hdAtLeast 1 ty'))
    in ip i p (starM n ms tm Γ ty' p)

  judgeSubM : Nat → Marks → TMarks → Ctx → Sub → List IP
  judgeSubM n ms tm Γ ⟨⟩       = []
  judgeSubM n ms tm Γ (γ ,ₛ t) = judgeSubM n ms tm Γ γ ++ (judgeM n ms tm Γ t ∷ [])

  starM : Nat → Marks → TMarks → Ctx → Maybe Ty → Bool → Bool
  starM n ms tm Γ nothing  p = false
  starM n ms tm Γ (just A) p = (dim A ==ℕ 1) ∨ (p ∧ ((dim A ==ℕ 2) ∨ bdStarM n ms tm Γ A))

  bdStarM : Nat → Marks → TMarks → Ctx → Ty → Bool
  bdStarM zero    ms tm Γ A           = false
  bdStarM (suc n) ms tm Γ ⋆           = false
  bdStarM (suc n) ms tm Γ (arr A s u) = jpss (judgeM n ms tm Γ s) ∧ jpss (judgeM n ms tm Γ u)

-- With no term marks, this is the judgment of Gray.Marks.
mutual
  judgeM-conservative : ∀ n ms Γ t → judgeM n ms [] Γ t ≡ judge n ms Γ t
  judgeM-conservative n ms Γ (var x)
    rewrite starM-conservative n ms Γ (lookup Γ x)
              (hasMark isPsM ms x ∨ ((hasMark isInvM ms x ∨ objRule ms (lookup Γ x)) ∧ hdAtLeast 1 (lookup Γ x)))
    = refl
  judgeM-conservative n ms Γ (cst k)
    rewrite starM-conservative n ms Γ (just (ty k))
              (objRule ms (just (ty k)) ∧ hdAtLeast 1 (just (ty k)))
    = refl
  judgeM-conservative n ms Γ (coh Θ ⋆ γ) = refl
  judgeM-conservative n ms Γ (coh Θ (arr A t u) γ)
    rewrite judgeSubM-conservative n ms Γ γ
          | starM-conservative n ms Γ (just (arr A t u [ γ ]ty))
              (psC Θ A t u (judgeSub n ms Γ γ)
                ∨ ((invC Θ A t u (judgeSub n ms Γ γ) ∨ objRule ms (just (arr A t u [ γ ]ty)))
                   ∧ hdAtLeast 1 (just (arr A t u [ γ ]ty))))
    = refl

  judgeSubM-conservative : ∀ n ms Γ γ → judgeSubM n ms [] Γ γ ≡ judgeSub n ms Γ γ
  judgeSubM-conservative n ms Γ ⟨⟩ = refl
  judgeSubM-conservative n ms Γ (γ ,ₛ t)
    rewrite judgeSubM-conservative n ms Γ γ | judgeM-conservative n ms Γ t = refl

  starM-conservative : ∀ n ms Γ A p → starM n ms [] Γ A p ≡ star n ms Γ A p
  starM-conservative n ms Γ nothing  p = refl
  starM-conservative n ms Γ (just A) p rewrite bdStarM-conservative n ms Γ A = refl

  bdStarM-conservative : ∀ n ms Γ A → bdStarM n ms [] Γ A ≡ bdStar n ms Γ A
  bdStarM-conservative zero    ms Γ A = refl
  bdStarM-conservative (suc n) ms Γ ⋆ = refl
  bdStarM-conservative (suc n) ms Γ (arr A s u)
    rewrite judgeM-conservative n ms Γ s | judgeM-conservative n ms Γ u = refl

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
