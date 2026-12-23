{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- (c″): the reverse inverse law cmpI ∗ cmp ⇛ id_{id_ℕ} of the ∀-clause
-- comparison, openly at ℕ (ledger S79; notes/catt-aesthetic-audit.md
-- §3.7). Mirror of CaTTExp.Binder.LiftForallLawNat / LiftForallLawNatTop:
-- the body law LbI : α⁻ ∗ α ⇛ id_{id;π} (20 steps, pairs cancelled from
-- the middle out: assoc, conv at φ;π, the whiskered β pair with β's
-- other law, conv at π, β⁻ ∗ β, λ), then 12 top-level steps (η's laws
-- the other way round, Λα⁻ ∗ Λα ⇛ Λ(α⁻ ∗ α), Λ on LbI, Λ(id) ⇛ id).
--
-- The body law and nine top-level steps are checked here by refl.
-- Steps 6–8 and the whole 3-cell are listed in `checks`, for the
-- certified checker with erased derivations (CaTTExp.Binder.CheckErased
-- under the head mark judgment), evaluated by the compiled run
-- tools/agda-run/LiftForallLawRevRun.agda. One instance.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; kLeg; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK; Γm; σm; Tθ; ℕ; X; one; πat; idT)
import CaTTExp.Binder.Des as Des
import CaTTExp.Binder.BrepLamFun as LF
open LF using (tyH; eqM; v; junk; tg; linv; asC3; okC3; ccoh; cmp; H01; d2r; r2d; unitR; unitL; Ps1; clTy; clTm; comp3)
import CaTTExp.Binder.BrepLamFunGen as LG
open LG using (fromM; oTm; πv)
open import CaTTExp.Binder.LiftForallLawNat
open import CaTTExp.Binder.LiftForallLawNatTop using (t1; t2; t3; t4; t5; t6; idT′; gT; csT; okE; isJust; lenC)

module CaTTExp.Binder.LiftForallLawNatRev where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CE
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

------------------------------------------------------------------------
-- The body law LbI : α⁻ ∗ α ⇛ id_{id;π}, at Γm.

ls6 lr6 : Leaf
ls6 = leaf s6 m5 m6
lr6 = leaf r6 m6 m5

-- Cancelling pairs, middle out.
cAsI cCvA cCvB cλI : C3
cAsI = cancelP Q3 (v 0) (v 5) b3 (leaf asIP b3 a3) (leaf asP a3 b3) (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π)
cCvA = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
         (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ fπ φ)
cCvB = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
         (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π)
cλI  = cancelP Ps1 (v 0) (v 1) (pId (v 2)) (leaf lP (pId (v 2)) (v 2)) (leaf lIP (v 2) (pId (v 2))) (⟨⟩ ,ₛ ℕ ,ₛ v 0 ,ₛ π)

-- β's other law: β⁻ ∗ β ⇛ id_π.
lDβI : Leaf
lDβI = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) π (fπ φ) βIo π βo) π π

lawβL : Tm
lawβL = G.lawβ lawL NX′ πv

lawβCL : C3
lawβCL = asC3 Γm lawβL

-- The whiskered pair (φ ◃ β⁻) ∗ (φ ◃ β) ⇛ φ ◃ dcomp(β⁻, β).
wDistrI : C3
wDistrI = ccoh QL (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 7))) e₁ e₂
           (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π ,ₛ fπ φ ,ₛ βIo ,ₛ π ,ₛ βo)
  where
  Hyz : Ty
  Hyz = arr ⋆ (v 1) (v 3)
  wP : Tm → Tm → Tm → Tm
  wP u g h = Cy.lwT 0 1 (v 2) (v 0) u (arr Hyz g h)
  e₁ e₂ : Tm
  e₁ = Cy.rwT 1 0 (wP (v 6) (v 4) (v 5)) (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 5))) (lwP (v 7)) (wP (v 8) (v 5) (v 7))
  e₂ = wP (dcomp 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 4) (v 7)

wLawI : C3         -- φ ◃ (β's other law)
wLawI = asC3 Γm (Cy.lwT 0 2 φ ℕ lawβL (fromM (tyH Γm lawβL)))

wIdπ : C3          -- φ ◃ id_π ⇛ id
wIdπ = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
        (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
        (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
        (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π)

-- Leaves: α⁻ is r6 … r1 (m6 → m0), α is s1 … s6 (m0 → m6).
LL5 LL4 LL3 LL2 LL1 RR5 RR4 RR3 RR2 RR1 : List Leaf
LL5 = lr6 ∷ lr5 ∷ lr4 ∷ lr3 ∷ lr2 ∷ []
LL4 = lr6 ∷ lr5 ∷ lr4 ∷ lr3 ∷ []
LL3 = lr6 ∷ lr5 ∷ lr4 ∷ []
LL2 = lr6 ∷ lr5 ∷ []
LL1 = lr6 ∷ []
RR5 = ls2 ∷ ls3 ∷ ls4 ∷ ls5 ∷ ls6 ∷ []
RR4 = ls3 ∷ ls4 ∷ ls5 ∷ ls6 ∷ []
RR3 = ls4 ∷ ls5 ∷ ls6 ∷ []
RR2 = ls5 ∷ ls6 ∷ []
RR1 = ls6 ∷ []

fullI : List Leaf
fullI = αILeaves ++ αLeaves

lawStepsI : List C3
lawStepsI =
    csB fullI (vR sh6 (shE 6 sh6)) (shapeMid 5 2 (M2 5))
  -- assoc⁻ ∗ assoc
  ∷ gB fullI (shapeMid 5 2 (M2 5)) (pathMid 5) cAsI (LL5 ++ idAt m1 ∷ RR5) (shapeMid 5 1 (M1 5))
  ∷ csB (LL5 ++ idAt m1 ∷ RR5) (shapeMid 5 1 (M1 5)) (shapeMid 4 3 (M3 4))
  ∷ gB (LL5 ++ idAt m1 ∷ RR5) (shapeMid 4 3 (M3 4)) (pathMid 4) (midDelAt x y lr2 ls2) (LL4 ++ lr2 ∷ ls2 ∷ RR4) (shapeMid 4 2 (M2 4))
  -- conv⁻ ∗ conv at φ ; π
  ∷ gB (LL4 ++ lr2 ∷ ls2 ∷ RR4) (shapeMid 4 2 (M2 4)) (pathMid 4) cCvA (LL4 ++ idAt m2 ∷ RR4) (shapeMid 4 1 (M1 4))
  ∷ csB (LL4 ++ idAt m2 ∷ RR4) (shapeMid 4 1 (M1 4)) (shapeMid 3 3 (M3 3))
  ∷ gB (LL4 ++ idAt m2 ∷ RR4) (shapeMid 3 3 (M3 3)) (pathMid 3) (midDelAt x y lr3 ls3) (LL3 ++ lr3 ∷ ls3 ∷ RR3) (shapeMid 3 2 (M2 3))
  -- (φ ◃ β⁻) ∗ (φ ◃ β)
  ∷ gB (LL3 ++ lr3 ∷ ls3 ∷ RR3) (shapeMid 3 2 (M2 3)) (pathMid 3) wDistrI (LL3 ++ leaf (cs wLawI) m3 m3 ∷ RR3) (shapeMid 3 1 (M1 3))
  ∷ gB (LL3 ++ leaf (cs wLawI) m3 m3 ∷ RR3) (shapeMid 3 1 (M1 3)) (pathMid 3) wLawI (LL3 ++ leaf (cu wLawI) m3 m3 ∷ RR3) (shapeMid 3 1 (M1 3))
  ∷ gB (LL3 ++ leaf (cu wLawI) m3 m3 ∷ RR3) (shapeMid 3 1 (M1 3)) (pathMid 3) wIdπ (LL3 ++ idAt m3 ∷ RR3) (shapeMid 3 1 (M1 3))
  ∷ csB (LL3 ++ idAt m3 ∷ RR3) (shapeMid 3 1 (M1 3)) (shapeMid 2 3 (M3 2))
  ∷ gB (LL3 ++ idAt m3 ∷ RR3) (shapeMid 2 3 (M3 2)) (pathMid 2) (midDelAt x y lr4 ls4) (LL2 ++ lr4 ∷ ls4 ∷ RR2) (shapeMid 2 2 (M2 2))
  -- conv ∗ conv⁻ at π
  ∷ gB (LL2 ++ lr4 ∷ ls4 ∷ RR2) (shapeMid 2 2 (M2 2)) (pathMid 2) cCvB (LL2 ++ idAt m4 ∷ RR2) (shapeMid 2 1 (M1 2))
  ∷ csB (LL2 ++ idAt m4 ∷ RR2) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
  ∷ gB (LL2 ++ idAt m4 ∷ RR2) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt x y lr5 ls5) (LL1 ++ lr5 ∷ ls5 ∷ RR1) (shapeMid 1 2 (M2 1))
  -- β⁻ ∗ β
  ∷ gB (LL1 ++ lr5 ∷ ls5 ∷ RR1) (shapeMid 1 2 (M2 1)) (pathMid 1) (r2d lβI lβ x y) (LL1 ++ lDβI ∷ RR1) (shapeMid 1 1 (M1 1))
  ∷ gB (LL1 ++ lDβI ∷ RR1) (shapeMid 1 1 (M1 1)) (pathMid 1) lawβCL (LL1 ++ idAt m5 ∷ RR1) (shapeMid 1 1 (M1 1))
  ∷ csB (LL1 ++ idAt m5 ∷ RR1) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
  ∷ gB (LL1 ++ idAt m5 ∷ RR1) (shapeMid 0 3 (M3 0)) [] (midDelAt x y lr6 ls6) (lr6 ∷ ls6 ∷ []) (M2 0)
  -- λ ∗ λ⁻
  ∷ gB (lr6 ∷ ls6 ∷ []) (M2 0) [] cλI (idAt m6 ∷ []) (lf 0)
  ∷ []

_ : okList Γm x y lawStepsI
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true
    ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

LbI : C3
LbI = comp3 x y lawStepsI

_ : okC3 Γm x y LbI ∷ (cs LbI ==Tm trm (ev x y fullI (vR sh6 (shE 6 sh6)))) ∷ (cu LbI ==Tm didc 1 (⟨⟩ ,ₛ x ,ₛ y) m6) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- The law cmpI ∗ cmp ⇛ id_{id_ℕ}, top level, hom ℕ → ℕ.

module CmR = G.Comp bT aT bT αIT αT
module IR = G.Id bT

_ : (CmR.Λα ==Tm ΛαI) ∷ (CmR.Λα′ ==Tm Λα) ∷ (CmR.Λa ==Tm Λb) ∷ (CmR.Λb ==Tm Λa) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

ΛLI : C3           -- Λ on the reverse body law
ΛLI = asC3 ε (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ ℕ ▸ tg (clTy 0 (ty3 x y LbI)) (clTm 0 (ct LbI))) ⟨⟩)

lD61 lD43 : Leaf
lD61 = leaf (dcomp 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) Λa φφ (G.η1 φφ) Λa (G.η1I φφ)) Λa Λa
lD43 = leaf (dcomp 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) idN Λb (G.η1I idN) idN (G.η1 idN)) idN idN

lawηR′ lawηL′ : C3
lawηR′ = asC3 ε (G.lawη lawR φφ)
lawηL′ = asC3 ε (G.lawη lawL idN)

topStepsI : List C3
topStepsI =
    csT (t4 ∷ t5 ∷ t6 ∷ t1 ∷ t2 ∷ t3 ∷ []) (vR sh3 (shE 3 sh3)) (shapeMid 2 2 (M2 2))
  ∷ gT (t4 ∷ t5 ∷ t6 ∷ t1 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 2 (M2 2)) (pathMid 2) (r2d t6 t1 ℕ ℕ) (t4 ∷ t5 ∷ lD61 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2))
  ∷ gT (t4 ∷ t5 ∷ lD61 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2)) (pathMid 2) lawηR′ (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2))
  ∷ csT (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
  ∷ gT (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt ℕ ℕ t5 t2) (t4 ∷ t5 ∷ t2 ∷ t3 ∷ []) (shapeMid 1 2 (M2 1))
  ∷ gT (t4 ∷ t5 ∷ t2 ∷ t3 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) CmR.F (t4 ∷ leaf CmR.Λαα Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ gT (t4 ∷ leaf CmR.Λαα Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) ΛLI (t4 ∷ leaf IR.idA Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ gT (t4 ∷ leaf IR.idA Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) IR.F (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ csT (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
  ∷ gT (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt ℕ ℕ t4 t3) (t4 ∷ t3 ∷ []) (M2 0)
  ∷ gT (t4 ∷ t3 ∷ []) (M2 0) [] (r2d t4 t3 ℕ ℕ) (lD43 ∷ []) (lf 0)
  ∷ gT (lD43 ∷ []) (lf 0) [] lawηL′ (idT′ idN ∷ []) (lf 0)
  ∷ []

LAWI : C3
LAWI = comp3 ℕ ℕ topStepsI

nthI : Nat → C3
nthI k = go k topStepsI
  where
  go : Nat → List C3 → C3
  go _ [] = c3 junk junk junk junk junk
  go zero (c ∷ _) = c
  go (suc k) (_ ∷ cs′) = go k cs′

_ : lenC topStepsI ≡ 12
_ = refl

_ : okC3 ε ℕ ℕ (nthI 0) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 1) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 2) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 3) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 4) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 8) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 9) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 10) ≡ true
_ = refl

_ : okC3 ε ℕ ℕ (nthI 11) ≡ true
_ = refl

-- topStepsI without step 7 (Λ on LbI): the chain breaks there.
droppedI : List C3
droppedI = d 0 topStepsI
  where
  d : Nat → List C3 → List C3
  d _ [] = []
  d 6 (_ ∷ cs′) = cs′
  d k (c ∷ cs′) = c ∷ d (suc k) cs′

-- Steps 6, 7, 8 (Λ respects composition, Λ on LbI, Λ respects
-- identities), then LAWI : cmpI ∗ cmp ⇛ id_{id_ℕ} with its boundaries,
-- then two negatives (expected false): the swapped type, and the chain
-- with step 7 dropped, which the checker itself must reject.
checks : List Bool
checks =
    okE ε ℕ ℕ (nthI 5)
  ∷ okE ε ℕ ℕ (nthI 6)
  ∷ okE ε ℕ ℕ (nthI 7)
  ∷ okE ε ℕ ℕ LAWI
  ∷ (cs LAWI ==Tm trm (ev ℕ ℕ (cmpILeaves ++ cmpLeaves) (vR sh3 (shE 3 sh3))))
  ∷ (cu LAWI ==Tm didc 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) idN) ∷ (h0 LAWI ==Tm idN) ∷ (h1 LAWI ==Tm idN)
  ∷ eqM (CE.tyE ε (ct LAWI)) (ty3 ℕ ℕ (c3 (ct LAWI) (cu LAWI) (cs LAWI) (h0 LAWI) (h1 LAWI)))
  ∷ isJust (CE.tyE ε (ct (comp3 ℕ ℕ droppedI)))
  ∷ []
