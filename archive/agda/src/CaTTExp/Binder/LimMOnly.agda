------------------------------------------------------------------------
-- CaTT + limits over marked diagrams alone over a binder-free signature
-- 𝕊₀, under the kernel's mark judgment on binder syntax
-- (CaTTExp.Gray.MarksBG), with the cone leg over a marked diagram
-- entry marked inv as a former mark (CaTTExp.Binder.LimHeadsM; ledger
-- S64(c⁗)(vii) step 1).
--
-- As CaTTExp.Binder.SubOnly for SUB: the BinderLaws of the heads'
-- interface (HeadSpec.Laws, for any head family given as data),
-- FormerStable (the leg marks do not read the telescope, which is ε),
-- FormerInvStable and TermStable (no clauses), hence renaming and
-- substitution (MarkRen, MarkSub) for this kernel, given closed
-- constants.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
open import CaTTExp.Binder.LimHeadsM
import CaTTExp.Binder.HeadSpec as HS
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Subst
import CaTTExp.Binder.Rename
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG

module CaTTExp.Binder.LimMOnly
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (shape : P.Ctx → Maybe P.Ctx)
  where

private
  K = Old.Signature.K 𝕊₀

sp : HS.HeadSpec K
sp = limMSpec K shape

bi : Binders K
bi = HS.specBinders sp

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

private
  module N = NSyn K LimMF
  module LC = LimMConstruction K shape

formerMarks : LimMF → Nat → N.Ctx → List N.Mark
formerMarks = LC.legMarks

formerInv : N.Ctx → LimMF → Nat → N.Ctx → N.Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ _ _ _ _ _ = false

termMarks : N.Ctx → N.Tm → List N.Mark
termMarks _ _ = []

cellArg : LimMF → Maybe Nat
cellArg _ = nothing

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks public using (mark; judge; module Kernel)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

------------------------------------------------------------------------
-- The laws.

open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)

limLaws : BinderLaws
limLaws = HS.Laws.spec-laws 𝕊₀ sp

module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks

-- The leg marks do not read the telescope.
legMarks-tel : ∀ b y Δ Δ′ → formerMarks b y Δ ≡ formerMarks b y Δ′
legMarks-tel (limMF _ _)  _ _ _ = refl
legMarks-tel (legMF _ ms) _ _ _ = refl

fstab : MS.FormerStable
fstab = MS.eq⇒stable (λ b y Δ σ _ → legMarks-tel b y (Δ N.[ σ ]tel) Δ)

fistab : MS.FormerInvStable
fistab _ ()

tstab : MS.TermStable
tstab _ _ _ _ ()

module RS = CaTTExp.Binder.Subst 𝕊 sideD mark
module RR = CaTTExp.Binder.Rename 𝕊 sideD mark

markVar : RS.MarkVar
markVar = MK.markVar

-- Renaming and substitution hold for this kernel, given closed
-- constants.
module _ (closed : Closed) where
  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} = MK.markSub closed limLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} = MK.markRen closed limLaws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}
