------------------------------------------------------------------------
-- CaTT + FULL alone (no BREP formers) over a binder-free signature
-- 𝕊₀, under the kernel's mark judgment on binder syntax
-- (CaTTExp.Gray.MarksBG) with FULL-mark as its term hook:
--
--  * fullLaws : BinderLaws for FULL's whole interface (Full, ι, intro,
--    ε, ε⁻, η, η⁻ on maps and cells, the inverse laws, mk): side,
--    args and res commute with locally closed substitutions
--    (CaTTExp.Binder.FullLaws) and res is scoped where the telescope
--    is (CaTTExp.Binder.FullScope);
--  * the mark judgment's hypotheses FormerStable, FormerInvStable and
--    TermStable (FULL-mark is stable, CaTTExp.Binder.FullMarkStable);
--  * hence MarkSub and MarkRen for MarksBG's kernel with these binders
--    (CaTTExp.Gray.MarksBGKernel), given that the constants of 𝕊₀ have
--    closed types.
--
-- Parameters: 𝕊₀ with a reflexive equality test on constants (the
-- telescope is read with syntactic equality tests, which must stay
-- true under σ), the ⊤ test on constants, and the coherence side
-- condition cc of the mark judgment.
--
-- The BREP + FULL signature of CaTTExp.Binder.Full.Sig and
-- CaTTExp.Binder.FullBG has these laws at its FULL formers (the
-- lemmas are generic in the injection of FULL's formers); its laws at
-- the BREP formers are BREP's own (ledger S52 (b1)).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
open import CaTTExp.Binder.Full
open import CaTTExp.Binder.FullLaws
open import CaTTExp.Binder.FullScope
open import CaTTExp.Binder.FullMarkStable
import CaTTExp.Binder.Laws
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG
import CaTTExp.Binder.Subst
import CaTTExp.Binder.Rename

module CaTTExp.Binder.FullOnly
  (𝕊₀ : Old.Signature)
  (==K-refl : ∀ k → T (Old.Signature._==K_ 𝕊₀ k k))
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

private
  K = Old.Signature.K 𝕊₀
  _==K_ = Old.Signature._==K_ 𝕊₀
  ==K-sound = Old.Signature.==K-sound 𝕊₀

==F-refl : ∀ k → T (k ==F k)
==F-refl k = ==ℕ-refl (fcode k)

-- ε, ε⁻, η, η⁻ and the inverse laws are inv (head-mark clause).
invF : FKind → Nat → Bool
invF kEps  _ = true
invF kEpsI _ = true
invF kEta  _ = true
invF kEtaI _ = true
invF kEpsL _ = true
invF kEpsR _ = true
invF kEtaL _ = true
invF kEtaR _ = true
invF _     _ = false

module FC = FullConstruction K FKind _==K_ ==K-sound _==F_ ==F-sound (λ k → k) top? (λ _ → false) invF

bi : Binders K
bi = record
  { B         = FKind
  ; _==B_     = _==F_
  ; ==B-sound = ==F-sound
  ; bside     = FC.side
  ; bargs     = FC.args
  ; bres      = FC.res
  }

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)

module FL = FullLawsGen K FKind _==K_ ==K-sound ==K-refl _==F_ ==F-sound ==F-refl (λ k → k) top? (λ _ → false) invF
module FS = FullScopeGen K FKind _==K_ ==K-sound _==F_ ==F-sound (λ k → k) top? (λ _ → false) invF ==K-refl ==F-refl
module FM = FullMarkStableGen K FKind _==K_ ==K-sound ==K-refl _==F_ ==F-sound ==F-refl (λ k → k) top? (λ _ → false) invF

fullLaws : BinderLaws
fullLaws = record
  { side-stable = λ b y Δ σ lσ p → FL.Stab.side-stable σ lσ b y Δ p
  ; args-stable = λ b y Δ σ lσ _ → FL.Stab.args-stable σ lσ b y Δ
  ; res-stable  = λ b y Δ σ lσ p → FL.Stab.res-stable σ lσ b y Δ p
  ; res-sc      = λ b y Δ n _ p → FS.Scp.res-sc n b y Δ p
  }

------------------------------------------------------------------------
-- The mark judgment.

private
  module N = NSyn K FKind

formerMarks : FKind → Nat → N.Ctx → List N.Mark
formerMarks b y Δ = if invF b y then N.minv ∷ [] else []

formerInv : N.Ctx → FKind → Nat → N.Ctx → N.Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ _ _ _ _ _ = false

-- (FULL-mark), as a clause on arbitrary terms.
termMarks : N.Ctx → N.Tm → List N.Mark
termMarks _ t = FC.fullMarksOf t

cellArg : FKind → Maybe Nat
cellArg _ = nothing

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks public using (mark; judge; module Kernel)

module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks

fstab : MS.FormerStable
fstab = MS.eq⇒stable (λ _ _ _ _ _ → refl)

fistab : MS.FormerInvStable
fistab _ ()

tstab : MS.TermStable
tstab sd r t m p = FM.fullMarks-[] _ (MS.SubD.lc sd) t m p

-- Renaming and substitution hold for the FULL kernel with the MarksBG
-- mark judgment, given closed constants.
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

module RS = CaTTExp.Binder.Subst 𝕊 sideD mark
module RR = CaTTExp.Binder.Rename 𝕊 sideD mark

markVar : RS.MarkVar
markVar = MK.markVar

module _ (closed : Closed) where
  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} = MK.markSub closed fullLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} = MK.markRen closed fullLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}
