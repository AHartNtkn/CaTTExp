------------------------------------------------------------------------
-- The kernel with the destructors of DES (CaTTExp.Binder.Des), over
-- any base signature 𝕊₀ and any coh-case clause cc: the kernel's mark
-- judgment on binder syntax (CaTTExp.Gray.MarksBG) with (DES)/(DES-inv)
-- (all four formers carry minv) satisfies the binder kernel's MarkRen,
-- MarkSub and MarkVar, so the substitution theorem holds for
-- `Kernel` = Binder.TypingWith (extend 𝕊₀ desBinders) sideD mark.
--
-- The counterpart of CaTTExp.Gray.MarksBDes (full-support side
-- condition, fuelled judgment) for the variable-form kernel. With no
-- fuel there is no CellDim, DimOK or presupposition (tm-ty) hypothesis:
-- the only remaining parameter is that constants are closed. The
-- former clause `formerInv` is constantly false (DES has no reader
-- that derives inv from the arguments' marks; minv comes from
-- formerMarks), so FormerInvStable is trivial.
--
-- The spec's kernel is cc = ccV at 𝕊₀ = ∅ (CaTTExp.Gray.CohCaseVarSound);
-- this module keeps cc general.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (Binders; extend)
open import CaTTExp.Binder.Des
import CaTTExp.Binder.DesLaws
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Subst
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGDes
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

private
  bi = desBinders (Old.Signature.K 𝕊₀)

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

open Signature 𝕊
open CaTTExp.Binder.Laws 𝕊 using (Closed)
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP)

desMarks : DesF → Nat → Ctx → List Mark
desMarks _ _ _ = minv ∷ []

desInv : Ctx → DesF → Nat → Ctx → Sub → List IP → Bool
desInv _ _ _ _ _ _ = false

-- No clause on arbitrary terms (MarksBG's term hook is empty).
noTermMarks : Ctx → Tm → List Mark
noTermMarks _ _ = []

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArgD desMarks desInv noTermMarks public using (mark; judge)
module Kernel = CaTTExp.Gray.MarksBG.Kernel 𝕊₀ cc bi cellArgD desMarks desInv noTermMarks
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArgD using (sideD)
private
  module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArgD desMarks desInv noTermMarks
  module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArgD desMarks desInv noTermMarks
  module RR = CaTTExp.Binder.Rename 𝕊 sideD mark
  module RS = CaTTExp.Binder.Subst 𝕊 sideD mark

markVar : RS.MarkVar
markVar = MK.markVar

------------------------------------------------------------------------
-- The interface facts.

fstab : MS.FormerStable
fstab = MS.eq⇒stable (λ _ _ _ _ _ → refl)

fistab : MS.FormerInvStable
fistab _ ()

tstab : MS.TermStable
tstab _ _ _ _ ()

------------------------------------------------------------------------
-- The kernel hypotheses, and substitution for the kernel + DES.

module _ (closed : Closed) where

  private
    laws = CaTTExp.Binder.DesLaws.desLaws 𝕊₀

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} = MK.markSub closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} = MK.markRen closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}

  -- Substitution in the kernel with destructors and its marks.
  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = RS.tm[] closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRen {Γ} {Γ′} {ρ} {t} {A} {m})
                             (λ {Γ} {Δ} {σ} {t} {A} {m} → markSub {Γ} {Δ} {σ} {t} {A} {m}) markVar
