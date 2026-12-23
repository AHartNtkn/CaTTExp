------------------------------------------------------------------------
-- INIT and DES in one signature (CaTTExp.Binder.InitDes) on the spec's
-- kernel: binder syntax at the variable-form side condition with the
-- kernel's mark judgment (CaTTExp.Gray.MarksBG), any base signature
-- 𝕊₀ and any coh-case clause cc (the spec's is ccV at 𝕊₀ = ∅).
--
-- The formers, their interfaces, their marks (`initDesMarks`) and the
-- stability laws are InitDes's own. The former clause `formerInv` is
-- constantly false: every invertibility of INIT and DES is an axiom on
-- the head former, read off `initDesMarks`. Then
-- CaTTExp.Gray.MarksBGKernel gives MarkRen and MarkSub, and
-- substitution holds for the kernel + INIT + DES with these marks, with
-- constants closed as the only parameter (no fuel, so no CellDim and no
-- presupposition hypothesis, unlike InitDes.Over).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (Binders; extend)
open import CaTTExp.Binder.Init
open import CaTTExp.Binder.InitDes using (IDF; ini; dz; module Interface; module Over)
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Subst
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.SupportG

module CaTTExp.Binder.InitDesG
  (𝕊₀ : Old.Signature) (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

open Interface (Old.Signature.K 𝕊₀) top? public
private
  module O = Over 𝕊₀ top?

bi : Binders (Old.Signature.K 𝕊₀)
bi = initDesBinders

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

open Signature 𝕊
open CaTTExp.Binder.Laws 𝕊 using (BinderLaws; Closed)
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP)

-- No former derives inv from its arguments' marks.
initDesInv : Ctx → IDF → Nat → Ctx → Sub → List IP → Bool
initDesInv _ _ _ _ _ _ = false

-- No clause on arbitrary terms (MarksBG's term hook is empty).
noTermMarks : Ctx → Tm → List Mark
noTermMarks _ _ = []

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArgI initDesMarks initDesInv noTermMarks public using (mark; judge)
module Kernel = CaTTExp.Gray.MarksBG.Kernel 𝕊₀ cc bi cellArgI initDesMarks initDesInv noTermMarks
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArgI using (sideD) public
private
  module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArgI initDesMarks initDesInv noTermMarks
  module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArgI initDesMarks initDesInv noTermMarks
  module RR = CaTTExp.Binder.Rename 𝕊 sideD mark
  module RS = CaTTExp.Binder.Subst 𝕊 sideD mark

laws : BinderLaws
laws = O.laws

fstabEq : MS.FormerStableEq
fstabEq (ini μ)    y Δ σ _ = O.marksAt-[] Δ σ y
fstabEq (ini η)    y Δ σ _ = O.marksAt-[] Δ σ y
fstabEq (ini rec)  y Δ σ _ = refl
fstabEq (ini recY) y Δ σ _ = refl
fstabEq (ini uni)  y Δ σ _ = refl
fstabEq (ini uniY) y Δ σ _ = refl
fstabEq (dz _)     y Δ σ _ = refl

fstab : MS.FormerStable
fstab = MS.eq⇒stable fstabEq

fistab : MS.FormerInvStable
fistab _ ()

tstab : MS.TermStable
tstab _ _ _ _ ()

markVar : RS.MarkVar
markVar = MK.markVar

module _ (closed : Closed) where

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} = MK.markSub closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} = MK.markRen closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}

  -- Substitution in the kernel with INIT, destructors and their marks.
  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = RS.tm[] closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRen {Γ} {Γ′} {ρ} {t} {A} {m})
                             (λ {Γ} {Δ} {σ} {t} {A} {m} → markSub {Γ} {Δ} {σ} {t} {A} {m}) markVar
