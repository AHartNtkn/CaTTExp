{-# OPTIONS --erasure #-}
-- LiftPRFullExamples: `LiftFullExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftFullExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftFullExamples`'s.
------------------------------------------------------------------------
-- Closed FULL (ledger S79 (d), notes/catt-aesthetic-audit.md §3.6):
-- the BREP + FULL signature of CaTTExp.Binder.FullExamples, made
-- closed by `liftSigD` (CaTTExp.Binder.LiftPD), checked by the certified
-- checker of the closed signature with the mark judgment (MARK) +
-- (FULL-mark) + head marks read through `unclose` (`markᶜ`,
-- CaTTExp.Binder.LiftClose). Every statement is `refl`.
--
-- Each open example term t over Γ of FullExamples is closed over the
-- prefix of Γ it needs (`closeIn`, the context by `closeCtx`), and for each:
--   * unclose returns t;
--   * the closed term's type, unclosed, is t's open type (and the
--     open term is typed: the closed one is accepted), or both are
--     rejected.
-- Covered: Inv(Y) and ι; ⟨ι⟩ (premise by FULL-mark at the generic
-- point); ε; ⟨p ; ι⟩ over a context whose types contain binder
-- occurrences; the derived η and its triangle; the lift of a 2-cell
-- β and its comparison; ⟨α⟩ for a 2-cell α (ι full on cells); premises
-- that read Γ's marks (accepted with θ inv, rejected without), an
-- object mark (grpd_1); the negatives of FullExamples (h := id, a cell
-- between maps not through ι). FULL's mk premise entries are nested
-- closed occurrences of mk inside intro's index; FULL-uni's premise
-- is judged on them by the closed checker's argument rule.
--
-- What the mark judgment is: the open kernel's `fullMark`, applied to
-- the unclosed context and term. So this checks that FULL's closed
-- *interface* (side condition, argument telescope, result type
-- through `reopen` and `lift`) accepts exactly the intended
-- occurrences; a mark judgment stated natively on closed syntax is not
-- given.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Full
import CaTTExp.Binder.FullExamples as FE

module CaTTExp.Binder.LiftPRFullExamples where

open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LiftP FE.𝕊 using (liftSigP; uTm; uTy; uTel)
open import CaTTExp.Binder.LiftClose FE.𝕊 using (closeIn; closeCtx; markᶜ)
import CaTTExp.Binder.LiftPD as LiftPD
open LiftPD.Tower FE.𝕊 (markᶜ FE.fullMark) using (liftSigD)

module O = Signature FE.𝕊

module C where
  open Signature liftSigD public
  open import CaTTExp.Binder.Typing liftSigD public using (cattSide)
  open import CaTTExp.Binder.CheckWith liftSigD cattSide (markᶜ FE.fullMark) public using (infer)

  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

-- The closed term's type, unclosed.
closedTy : O.Ctx → O.Tm → Maybe O.Ty
closedTy Γ t = C.tyOf (closeCtx Γ) (closeIn Γ t) >>= λ A → just (uTy A)

-- Unclose returns the open term, and the closed type unclosed is the
-- open type.
agrees : O.Ctx → O.Tm → Bool
agrees Γ t = (uTm (closeIn Γ t) O.==Tm t) ∧ eqM (closedTy Γ t) (FE.tyOf Γ t)
  where
  eqM : Maybe O.Ty → Maybe O.Ty → Bool
  eqM (just A) (just B) = A O.==Ty B
  eqM nothing  nothing  = true
  eqM _        _        = false

-- The closed contexts unclose to the open ones.
_ : uTel (closeCtx FE.Γp) ∷ uTel (closeCtx FE.Γc) ∷ uTel (closeCtx FE.Γθ) ∷ []
    ≡ FE.Γp ∷ FE.Γc ∷ FE.Γθ ∷ []
_ = refl

------------------------------------------------------------------------
-- Accepted, with the open type.

_ : closedTy FE.ΓY FE.InvY ∷ closedTy FE.ΓY FE.ιI ∷ closedTy FE.ΓY (FE.intro FE.InvY (O.arr O.⋆ FE.InvY FE.LY) FE.ιI) ∷ []
    ≡ just O.⋆ ∷ just (O.arr O.⋆ FE.InvY FE.LY) ∷ just (O.arr O.⋆ FE.InvY FE.InvY) ∷ []
_ = refl

_ : agrees FE.ΓY FE.InvY ∷ agrees FE.ΓY FE.ιI
  ∷ agrees FE.ΓY (FE.intro FE.InvY (O.arr O.⋆ FE.InvY FE.LY) FE.ιI)
  ∷ agrees FE.ΓY (FE.eps FE.InvY (O.arr O.⋆ FE.InvY FE.LY) FE.ιI)
  ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- ... and accepted (not both rejected).
_ : is-just (closedTy FE.ΓY (FE.eps FE.InvY (O.arr O.⋆ FE.InvY FE.LY) FE.ιI))
  ∷ is-just (closedTy FE.Γp (FE.intro FE.one (O.arr O.⋆ FE.one FE.LY) FE.hp))
  ∷ is-just (closedTy FE.Γp FE.Eηp) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

-- Over Γp = (Y, p : ⊤ → Inv(Y)): its type contains binder occurrences.
_ : agrees FE.Γp (FE.intro FE.one (O.arr O.⋆ FE.one FE.LY) FE.hp)
  ∷ agrees FE.Γp FE.ηp
  ∷ agrees FE.Γp FE.Eηp
  ∷ is-just (closedTy FE.Γp FE.ηp) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- (FULL-lift) of a 2-cell β between maps into Inv(Y), and E_β.
_ : agrees FE.Γc (FE.lift 0 (O.var 3)) ∷ agrees FE.Γc (FE.E 0 (O.var 3))
  ∷ is-just (closedTy FE.Γc (FE.lift 0 (O.var 3))) ∷ is-just (closedTy FE.Γc (FE.E 0 (O.var 3)))
  ∷ agrees FE.Γc (FE.lift 1 (O.var 3)) ∷ is-just (closedTy FE.Γc (FE.lift 1 (O.var 3))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

-- ι full on cells, and ε on a cell.
_ : agrees FE.Γc (FE.intro FE.one FE.αTy (O.var 3)) ∷ agrees FE.Γc (FE.eps FE.one FE.αTy (O.var 3))
  ∷ is-just (closedTy FE.Γc (FE.intro FE.one FE.αTy (O.var 3))) ∷ is-just (closedTy FE.Γc (FE.eps FE.one FE.αTy (O.var 3))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Premises that read Γ's marks: accepted with θ inv, rejected without;
-- an object mark.
_ : closedTy FE.Γθ FE.introθ ∷ closedTy FE.Γθ₀ FE.introθ ∷ []
    ≡ just (O.arr O.⋆ FE.LY (FE.FC.fullOf FE.Tθ)) ∷ nothing ∷ []
_ = refl

_ : agrees FE.Γθ FE.introθ ∷ agrees FE.Γθ₀ FE.introθ ∷ agrees FE.ΓC FE.introC ∷ agrees FE.ΓC₀ FE.introC
  ∷ is-just (closedTy FE.ΓC FE.introC) ∷ is-just (closedTy FE.ΓC₀ FE.introC) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Rejected, in both forms.

_ : closedTy FE.ΓY (FE.intro FE.LY (O.arr O.⋆ FE.LY FE.LY) (FE.idT FE.LY))
  ∷ closedTy FE.Γd (FE.intro FE.one (O.arr (O.arr O.⋆ FE.one FE.LY) (O.var 1) (O.var 2)) (O.var 3)) ∷ []
    ≡ nothing ∷ nothing ∷ []
_ = refl

_ : agrees FE.ΓY (FE.intro FE.LY (O.arr O.⋆ FE.LY FE.LY) (FE.idT FE.LY))
  ∷ agrees FE.Γd (FE.intro FE.one (O.arr (O.arr O.⋆ FE.one FE.LY) (O.var 1) (O.var 2)) (O.var 3)) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- The closed former occurrences really are closed: the index of
-- ⟨p ; ι⟩ has no free variable, and its parameter context is Γp.

indexOf : C.Tm → C.Ctx
indexOf (C.bnd _ _ Δ _) = Δ
indexOf _               = C.ε

formerOf : C.Tm → Maybe (Nat × Nat)
formerOf (C.bnd (_ , p , m) _ _ _) = just (p , m)
formerOf _                         = nothing

_ : C.scTel? 0 (indexOf (closeIn FE.Γp (FE.intro FE.one (O.arr O.⋆ FE.one FE.LY) FE.hp)))
  ∷ C.scTel? 0 (indexOf (closeIn FE.Γc (FE.intro FE.one FE.αTy (O.var 3)))) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

_ : formerOf (closeIn FE.Γp (FE.intro FE.one (O.arr O.⋆ FE.one FE.LY) FE.hp)) ≡ just (2 , 0)
_ = refl
