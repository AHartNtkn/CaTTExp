------------------------------------------------------------------------
-- The INIT inv-source defect, machine-checked in the integrated kernel,
-- and its repair (kernel-soundness.md §34.5; spec §9.3, "Positive
-- contexts"; notes/reviews/homotopy-canonicity-init-check-2026-12-22.md
-- §1; ledger S77(u)).
--
-- Δ(A) := (X : ⋆, d : A → X inv, p : ⊤ → X). Its source A is free of
-- X, so the old positivity check (marks judged without their entry's
-- source) accepted it. Then, with I := μΔ(A), r_a := rec at the model
-- (A, id_A, a), β_d : η_d ; r_a ⇒ id_A and β_p : η_p ; r_a ⇒ a, the
-- mark of η_d gives r_a ≅ η_d⁻¹ for every a, so any two points a, b of
-- any object A are joined by a cell a ⇒ b.
--
-- The terms below are the native checker's derivation of that cell
-- (checker vignette text in the review's §1), exported by
-- `kcheck --agda-kernel` from the native checker as it was before
-- PR 1483 (commit 055d9b6), which accepted every line. At that commit
-- the integrated kernel accepted it too: the generated module
-- (`all-agree`, the check `f0c0-ok` with its 49 inv claims) type-checks
-- against CaTTExp.Kernel of origin/main at 075d951, before this repair
-- (run recorded in notes/integrated-kernel.md, "INIT inv sources").
-- The same old-rule derivation, at INIT's own formers and the old
-- positivity check, is CaTTExp.Binder.InitInvSource, which stays
-- checked.
--
-- After the repair (Brep's `invOKK`, in posFromK: an inv-marked
-- operation's ends are each ⊤, a sort over no base, or a finite limit
-- of these) the kernel rejects μΔ(A) itself, and with it the cell:
--
--   mu-rejected : the kernel does not type μΔ(A) over (A : ⋆);
--   cell-rejected : the check of a ⇒ b fails.
------------------------------------------------------------------------
module CaTTExp.KernelInvSourceDefect where

open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Kernel
import CaTTExp.Binder.Full as Fu
import CaTTExp.Binder.Sub as Su
open import CaTTExp.Binder.Syntax K KF
open import CaTTExp.Binder.Brep using (brep; pt; kAll; kLeg; kLam; kBeta; kBetaI; kEta; kEtaI; kCone; kConeI; kLamC; kBetaC; kBetaCI)
open import CaTTExp.Binder.Des using (des; linvK; rinvK; unitLK; unitRK)
open import CaTTExp.Binder.Desc0 using (gGlue; gGp; gAsc; gGin; gGsq)
open import CaTTExp.Binder.BrepMM using (module RKind)
open RKind

_==B_ : Bool → Bool → Bool
true  ==B b = b
false ==B b = not b

f0n0 : Tm
f0n0 = (bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩)
-- head vcomp3
f0h5-Θ : Ctx
f0h5-Θ = (((((((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 3) (var 5))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 5) (var 7)))
f0h5-A : Ty
f0h5-A = (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 7))

-- head comp
f0h1-Θ : Ctx
f0h1-Θ = (((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 1) (var 3)))
f0h1-A : Ty
f0h1-A = (arr ⋆ (var 0) (var 3))

f0n1 : Tm
f0n1 = (bnd (kb (brep kAll pt)) 0 ((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ⟨⟩)
f0n2 : Tm
f0n2 = (bnd (kb (brep kLam pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ f0n0 f0n0)) ▸ (arr (arr ⋆ f0n0 (bvar 0 0)) (bvar 0 2) (bvar 0 2))) ⟨⟩)
f0n3 : Tm
f0n3 = (bnd (kb (brep kLam pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ (var 0) (var 0))) ▸ (arr (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1) (bvar 0 1))) ⟨⟩)
f0n4 : Tm
f0n4 = (bnd (kd (des linvK 1)) 0 ε (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n1) ,ₛ f0n3))
f0n5 : Tm
f0n5 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n0) ,ₛ f0n1) ,ₛ f0n2) ,ₛ (var 0)) ,ₛ f0n4))
-- head vcomp
f0h4-Θ : Ctx
f0h4-Θ = (((((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 3) (var 5)))
f0h4-A : Ty
f0h4-A = (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 5))

-- head id
f0h0-Θ : Ctx
f0h0-Θ = (ε ▸[ [] ] ⋆)
f0h0-A : Ty
f0h0-A = (arr ⋆ (var 0) (var 0))

f0n6 : Tm
f0n6 = (coh f0h0-Θ f0h0-A (⟨⟩ ,ₛ (var 0)))
f0n7 : Tm
f0n7 = (bnd (kb (brep kLeg pt)) 0 ((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 1)))
f0n8 : Tm
f0n8 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n0) ,ₛ f0n1) ,ₛ f0n2) ,ₛ (var 0)) ,ₛ f0n7))
f0n9 : Tm
f0n9 = (bnd (kb (brep kBeta pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ f0n0 f0n0)) ▸ (arr (arr ⋆ f0n0 (bvar 0 0)) (bvar 0 2) (bvar 0 2))) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 1)))
f0n10 : Tm
f0n10 = (bnd (kd (des linvK 2)) 0 ε (((((⟨⟩ ,ₛ f0n0) ,ₛ (var 0)) ,ₛ f0n8) ,ₛ (var 1)) ,ₛ f0n9))
f0n11 : Tm
f0n11 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 2)) ,ₛ (var 3)) ,ₛ (var 4)))
f0n12 : Tm
f0n12 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 2)) ,ₛ (var 3)) ,ₛ (var 5)))
-- head whiskL
f0h12-Θ : Ctx
f0h12-Θ = (((((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 1) (var 3))) ▸[ [] ] (arr ⋆ (var 1) (var 3))) ▸[ [] ] (arr (arr ⋆ (var 1) (var 3)) (var 4) (var 5)))
f0h12-A : Ty
f0h12-A = (arr (arr ⋆ (var 0) (var 3)) f0n11 f0n12)

f0n13 : Tm
f0n13 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ f0n1) ,ₛ f0n3))
f0n14 : Tm
f0n14 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n13) ,ₛ (var 0)) ,ₛ f0n7))
f0n15 : Tm
f0n15 = (coh f0h0-Θ f0h0-A (⟨⟩ ,ₛ f0n1))
f0n16 : Tm
f0n16 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n15) ,ₛ (var 0)) ,ₛ f0n7))
f0n17 : Tm
f0n17 = (coh f0h0-Θ f0h0-A (⟨⟩ ,ₛ (var 0)))
f0n18 : Tm
f0n18 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 0)) ,ₛ f0n17) ,ₛ (var 1)) ,ₛ (var 2)))
-- head lu'
f0h19-Θ : Ctx
f0h19-Θ = (((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1)))
f0h19-A : Ty
f0h19-A = (arr (arr ⋆ (var 0) (var 1)) (var 2) f0n18)

f0n19 : Tm
f0n19 = (coh f0h19-Θ f0h19-A (((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n7))
f0n20 : Tm
f0n20 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 2)) ,ₛ (var 5)) ,ₛ (var 6)))
f0n21 : Tm
f0n21 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 3)) ,ₛ (var 5)) ,ₛ (var 6)))
-- head whiskR
f0h13-Θ : Ctx
f0h13-Θ = (((((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3))) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 1) (var 5)))
f0h13-A : Ty
f0h13-A = (arr (arr ⋆ (var 0) (var 5)) f0n20 f0n21)

f0n22 : Tm
f0n22 = (bnd (kd (des unitLK 1)) 0 ε (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n1) ,ₛ f0n3))
f0n23 : Tm
f0n23 = (bnd (kd (des linvK 2)) 0 ε (((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n13) ,ₛ f0n15) ,ₛ f0n22))
f0n24 : Tm
f0n24 = (coh f0h13-Θ f0h13-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n15) ,ₛ f0n13) ,ₛ f0n23) ,ₛ (var 0)) ,ₛ f0n7))
f0n25 : Tm
f0n25 = (coh f0h4-Θ f0h4-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n7) ,ₛ f0n16) ,ₛ f0n19) ,ₛ f0n14) ,ₛ f0n24))
f0n26 : Tm
f0n26 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ f0n1) ,ₛ f0n3) ,ₛ (var 0)) ,ₛ f0n7))
f0n27 : Tm
f0n27 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ (var 0)) ,ₛ f0n26))
f0n28 : Tm
f0n28 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 3)) ,ₛ f0n11) ,ₛ (var 5)) ,ₛ (var 6)))
f0n29 : Tm
f0n29 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 1)) ,ₛ (var 3)) ,ₛ (var 4)) ,ₛ (var 5)) ,ₛ (var 6)))
f0n30 : Tm
f0n30 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 2)) ,ₛ (var 5)) ,ₛ f0n29))
-- head assoc
f0h15-Θ : Ctx
f0h15-Θ = (((((((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1))) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 1) (var 3))) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 3) (var 5)))
f0h15-A : Ty
f0h15-A = (arr (arr ⋆ (var 0) (var 5)) f0n28 f0n30)

f0n31 : Tm
f0n31 = (coh f0h15-Θ f0h15-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ f0n1) ,ₛ f0n3) ,ₛ (var 0)) ,ₛ f0n7))
f0n32 : Tm
f0n32 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ (var 0)) ,ₛ f0n6))
f0n33 : Tm
f0n33 = (bnd (kb (brep kBeta pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ (var 0) (var 0))) ▸ (arr (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1) (bvar 0 1))) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 1)))
f0n34 : Tm
f0n34 = (coh f0h12-Θ f0h12-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ (var 0)) ,ₛ f0n26) ,ₛ f0n6) ,ₛ f0n33))
f0n35 : Tm
f0n35 = (coh f0h0-Θ f0h0-A (⟨⟩ ,ₛ (var 1)))
f0n36 : Tm
f0n36 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ (var 2)) ,ₛ (var 1)) ,ₛ f0n35))
-- head ru
f0h17-Θ : Ctx
f0h17-Θ = (((ε ▸[ [] ] ⋆) ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ (var 0) (var 1)))
f0h17-A : Ty
f0h17-A = (arr (arr ⋆ (var 0) (var 1)) f0n36 (var 2))

f0n37 : Tm
f0n37 = (coh f0h17-Θ f0h17-A (((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4))
f0n38 : Tm
f0n38 = (coh f0h4-Θ f0h4-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n27) ,ₛ f0n32) ,ₛ f0n34) ,ₛ f0n4) ,ₛ f0n37))
f0n39 : Tm
f0n39 = (coh f0h5-Θ f0h5-A (((((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n7) ,ₛ f0n14) ,ₛ f0n25) ,ₛ f0n27) ,ₛ f0n31) ,ₛ f0n4) ,ₛ f0n38))
f0n40 : Tm
f0n40 = (coh f0h12-Θ f0h12-A (((((((⟨⟩ ,ₛ f0n0) ,ₛ f0n1) ,ₛ f0n2) ,ₛ (var 0)) ,ₛ f0n7) ,ₛ f0n4) ,ₛ f0n39))
f0n41 : Tm
f0n41 = (coh f0h4-Θ f0h4-A (((((((⟨⟩ ,ₛ f0n0) ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ f0n8) ,ₛ f0n10) ,ₛ f0n5) ,ₛ f0n40))
f0n42 : Tm
f0n42 = (bnd (kb (brep kLeg pt)) 0 ((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 2)))
f0n43 : Tm
f0n43 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n0) ,ₛ f0n1) ,ₛ f0n2) ,ₛ (var 0)) ,ₛ f0n42))
f0n44 : Tm
f0n44 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n13) ,ₛ (var 0)) ,ₛ f0n42))
f0n45 : Tm
f0n45 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n15) ,ₛ (var 0)) ,ₛ f0n42))
f0n46 : Tm
f0n46 = (coh f0h19-Θ f0h19-A (((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n42))
f0n47 : Tm
f0n47 = (coh f0h13-Θ f0h13-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ f0n1) ,ₛ f0n15) ,ₛ f0n13) ,ₛ f0n23) ,ₛ (var 0)) ,ₛ f0n42))
f0n48 : Tm
f0n48 = (coh f0h4-Θ f0h4-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n42) ,ₛ f0n45) ,ₛ f0n46) ,ₛ f0n44) ,ₛ f0n47))
f0n49 : Tm
f0n49 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ (var 0)) ,ₛ f0n1) ,ₛ f0n3) ,ₛ (var 0)) ,ₛ f0n42))
f0n50 : Tm
f0n50 = (coh f0h1-Θ f0h1-A (((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ (var 0)) ,ₛ f0n49))
f0n51 : Tm
f0n51 = (coh f0h15-Θ f0h15-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ f0n1) ,ₛ f0n3) ,ₛ (var 0)) ,ₛ f0n42))
f0n52 : Tm
f0n52 = (bnd (kb (brep kBeta pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ (var 0) (var 0))) ▸ (arr (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1) (bvar 0 1))) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 2)))
f0n53 : Tm
f0n53 = (coh f0h12-Θ f0h12-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ (var 0)) ,ₛ f0n49) ,ₛ f0n6) ,ₛ f0n52))
f0n54 : Tm
f0n54 = (coh f0h4-Θ f0h4-A (((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n50) ,ₛ f0n32) ,ₛ f0n53) ,ₛ f0n4) ,ₛ f0n37))
f0n55 : Tm
f0n55 = (coh f0h5-Θ f0h5-A (((((((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n42) ,ₛ f0n44) ,ₛ f0n48) ,ₛ f0n50) ,ₛ f0n51) ,ₛ f0n4) ,ₛ f0n54))
f0n56 : Tm
f0n56 = (bnd (kd (des linvK 2)) 0 ε (((((⟨⟩ ,ₛ f0n1) ,ₛ (var 0)) ,ₛ f0n42) ,ₛ f0n4) ,ₛ f0n55))
f0n57 : Tm
f0n57 = (coh f0h12-Θ f0h12-A (((((((⟨⟩ ,ₛ f0n0) ,ₛ f0n1) ,ₛ f0n2) ,ₛ (var 0)) ,ₛ f0n4) ,ₛ f0n42) ,ₛ f0n56))
f0n58 : Tm
f0n58 = (bnd (kb (brep kBeta pt)) 0 ((((((ε ▸[ [] ] ⋆) ▸[ minv ∷ [] ] (arr ⋆ (var 0) (bvar 0 0))) ▸[ [] ] (arr ⋆ f0n0 (bvar 0 0))) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)) ▸ (arr ⋆ f0n0 f0n0)) ▸ (arr (arr ⋆ f0n0 (bvar 0 0)) (bvar 0 2) (bvar 0 2))) (((⟨⟩ ,ₛ (var 0)) ,ₛ f0n6) ,ₛ (var 2)))
f0n59 : Tm
f0n59 = (coh f0h5-Θ f0h5-A (((((((((⟨⟩ ,ₛ f0n0) ,ₛ (var 0)) ,ₛ (var 1)) ,ₛ f0n5) ,ₛ f0n41) ,ₛ f0n43) ,ₛ f0n57) ,ₛ (var 2)) ,ₛ f0n58))
-- zz-defect.ktt:18
f0c0-Γ : Ctx
f0c0-Γ = (((ε ▸[ [] ] ⋆) ▸[ [] ] (arr ⋆ f0n0 (var 0))) ▸[ [] ] (arr ⋆ f0n0 (var 0)))
f0c0-t : Tm
f0c0-t = f0n59
f0c0-A : Ty
f0c0-A = (arr (arr ⋆ f0n0 (var 0)) (var 1) (var 2))

-- The repaired kernel rejects the derivation, at its first binder.
mu-rejected : checks (ε ▸[ [] ] ⋆) f0n1 ⋆ ≡ false
mu-rejected = refl

cell-rejected : checks f0c0-Γ f0c0-t f0c0-A ≡ false
cell-rejected = refl
