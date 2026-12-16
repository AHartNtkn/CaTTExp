------------------------------------------------------------------------
-- The kernel's mark judgment with term marks (ledger S21 (c), S72;
-- notes/marking-alternatives.md §12), over the variable-form kernel
-- CaTTExp.Gray.MarksG.
--
-- A list TM of marks on terms is consulted at every term, by syntactic
-- equality, before the rules of Gray.MarksG apply. This is
-- CaTTExp.Gray.MarksTermJudge (which extends the full-support
-- Gray.Marks) ported to MarksG: no fuel and no ps* component, the
-- (COH-inv)/(OP-inv)/(OP-ps) premises are SupportG's (invC, psC read
-- the terms of γ for (OBJ-seg)), and ps of a coh is concluded only at
-- hd ≥ 1, as in MarksG's `cohJ`.
--
-- `judgeM-conservative`: with no term marks this is MarksG's `judge`,
-- literally (not only up to Boolean equivalence).
--
-- Parameters as for Gray.MarksG: the signature and the coherence-case
-- predicate cc of SupportG (the kernel uses ccV, the variable-form
-- coherence case of Gray.CohCaseVarSound).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksGTermJudge
  (𝕊 : Signature)
  (cc : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → List (List Nat) → List (List Nat) → Bool)
  where

open Signature 𝕊
open import CaTTExp.Gray.SupportG 𝕊 cc
open import CaTTExp.Gray.MarksG 𝕊 cc

TMarks : Set
TMarks = List (Tm × Mark)

hasTM : (Mark → Bool) → TMarks → Tm → Bool
hasTM p []             t = false
hasTM p ((u , m) ∷ us) t = ((u ==Tm t) ∧ p m) ∨ hasTM p us t

mutual
  judgeM : Marks → TMarks → Ctx → Tm → IP
  judgeM ms tm Γ (var x) =
    let i = hasTM isInvM tm (var x) ∨ (hasMark isInvM ms x ∨ objRule ms (lookup Γ x))
        p = hasTM isPsM tm (var x) ∨ (hasMark isPsM ms x ∨ (i ∧ hdAtLeast 1 (lookup Γ x)))
    in ip i p
  judgeM ms tm Γ (cst k) =
    let i = hasTM isInvM tm (cst k) ∨ objRule ms (just (ty k))
        p = hasTM isPsM tm (cst k) ∨ (i ∧ hdAtLeast 1 (just (ty k)))
    in ip i p
  judgeM ms tm Γ (coh Θ ⋆ γ) = ip false false
  judgeM ms tm Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSubM ms tm Γ γ
        ty'   = just (arr A t u [ γ ]ty)
        i     = hasTM isInvM tm (coh Θ (arr A t u) γ)
                ∨ (invC ms Θ A t u comps (subTms γ) ∨ objRule ms ty')
        p     = hasTM isPsM tm (coh Θ (arr A t u) γ)
                ∨ (hdAtLeast 1 ty' ∧ (psC ms Θ A t u comps (subTms γ) ∨ i))
    in ip i p

  judgeSubM : Marks → TMarks → Ctx → Sub → List IP
  judgeSubM ms tm Γ ⟨⟩       = []
  judgeSubM ms tm Γ (γ ,ₛ t) = judgeSubM ms tm Γ γ ++ (judgeM ms tm Γ t ∷ [])

-- With no term marks, this is the judgment of Gray.MarksG.
mutual
  judgeM-conservative : ∀ ms Γ t → judgeM ms [] Γ t ≡ judge ms Γ t
  judgeM-conservative ms Γ (var x)               = refl
  judgeM-conservative ms Γ (cst k)               = refl
  judgeM-conservative ms Γ (coh Θ ⋆ γ)           = refl
  judgeM-conservative ms Γ (coh Θ (arr A t u) γ)
    rewrite judgeSubM-conservative ms Γ γ = refl

  judgeSubM-conservative : ∀ ms Γ γ → judgeSubM ms [] Γ γ ≡ judgeSub ms Γ γ
  judgeSubM-conservative ms Γ ⟨⟩ = refl
  judgeSubM-conservative ms Γ (γ ,ₛ t)
    rewrite judgeSubM-conservative ms Γ γ | judgeM-conservative ms Γ t = refl
