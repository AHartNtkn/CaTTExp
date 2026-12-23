------------------------------------------------------------------------
-- CaTT + SUB alone over a binder-free signature 𝕊₀, under the kernel's
-- mark judgment on binder syntax (CaTTExp.Gray.MarksBG), with
-- (SUB-grpd) and the head marks of ε, ε⁻, η, η⁻ and their inverse laws
-- as former marks and (SUB-mark) with the tail's use rule as the term
-- hook (ledger S64(c⁗)(ii′), (ii″); CaTTExp.Binder.Sub).
--
-- As CaTTExp.Binder.FullOnly for FULL: the BinderLaws of SUB's
-- interface (CaTTExp.Binder.SubLaws, SubScope), FormerStable,
-- FormerInvStable and TermStable for its marks
-- (CaTTExp.Binder.SubMarkStable), hence renaming and substitution
-- (MarkRen, MarkSub) for this kernel, given closed constants.
-- `top?` must hold only of terminal objects.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
open import CaTTExp.Binder.Sub
open import CaTTExp.Binder.SubLaws
open import CaTTExp.Binder.SubScope
open import CaTTExp.Binder.SubMarkStable
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Subst
import CaTTExp.Binder.Rename
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG

module CaTTExp.Binder.SubOnly
  (𝕊₀ : Old.Signature)
  (==K-refl : ∀ k → T (Old.Signature._==K_ 𝕊₀ k k))
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

private
  K = Old.Signature.K 𝕊₀
  _==K_ = Old.Signature._==K_ 𝕊₀
  ==K-sound = Old.Signature.==K-sound 𝕊₀

module SC = SubConstruction K SKind _==K_ ==K-sound _==S_ ==S-sound (λ k → k) top? (λ _ → false)

bi : Binders K
bi = record
  { B         = SKind
  ; _==B_     = _==S_
  ; ==B-sound = ==S-sound
  ; bside     = SC.side
  ; bargs     = SC.args
  ; bres      = SC.res
  }

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

private
  module N = NSyn K SKind

formerInv : N.Ctx → SKind → Nat → N.Ctx → N.Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ _ _ _ _ _ = false

termMarks : N.Ctx → N.Tm → List N.Mark
termMarks _ t = SC.subMarksOf t

cellArg : SKind → Maybe Nat
cellArg _ = nothing

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg SC.subFormerMarks formerInv termMarks public using (mark; judge; module Kernel)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

------------------------------------------------------------------------
-- The laws.

open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)

module SL = SubLawsGen K SKind _==K_ ==K-sound ==K-refl _==S_ ==S-sound ==S-refl (λ k → k) top? (λ _ → false)
module SS = SubScopeGen K SKind _==K_ ==K-sound ==K-refl _==S_ ==S-sound ==S-refl (λ k → k) top? (λ _ → false)
module SM = SubMarkStableGen K SKind _==K_ ==K-sound ==K-refl _==S_ ==S-sound ==S-refl (λ k → k) top? (λ _ → false)

subLaws : BinderLaws
subLaws = record
  { side-stable = λ b y Δ σ lσ p → SL.Stab.side-stable σ lσ b y Δ p
  ; args-stable = λ b y Δ σ lσ _ → SL.Stab.args-stable σ lσ b y Δ
  ; res-stable  = λ b y Δ σ lσ p → SL.Stab.res-stable σ lσ b y Δ p
  ; res-sc      = λ b y Δ n _ p → SS.Scp.res-sc n b y Δ p
  }

module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg SC.subFormerMarks formerInv termMarks
module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArg SC.subFormerMarks formerInv termMarks

fstab : MS.FormerStable
fstab = MS.eq⇒stable (λ b y Δ σ _ → SM.formerMarks-[] b y Δ σ)

fistab : MS.FormerInvStable
fistab _ ()

tstab : MS.TermStable
tstab sd r t m p = SM.subMarks-[] _ (MS.SubD.lc sd) t m p

module RS = CaTTExp.Binder.Subst 𝕊 sideD mark
module RR = CaTTExp.Binder.Rename 𝕊 sideD mark

markVar : RS.MarkVar
markVar = MK.markVar

-- Renaming and substitution hold for the SUB kernel with the MarksBG
-- mark judgment, given closed constants.
module _ (closed : Closed) where
  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} = MK.markSub closed subLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} = MK.markRen closed subLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}
