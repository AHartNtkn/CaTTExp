------------------------------------------------------------------------
-- (c″): the Λ-clause cell θ and both of its inverse laws, openly, for
-- any one-sort ∀ at Φ = pt over a parameter context (ledger S79;
-- notes/catt-aesthetic-audit.md §3.7).
--
-- Openly the two closures of a Λ unclose to one g := Λ_T(b) : W → T,
-- and the open analogue of the Λ clause's cell
-- (CaTTExp.Binder.LiftForallCmp.LamClause; the conv steps below bridge
-- the whisker's lw-form boundaries; not checked equal to its unclose) is
--
--   θ  := η⁻_{g;φ} ∗ Λ_W(α)  :  g ; φ ⇒ g,
--   α  := assoc ∗ conv ∗ (g ◃ β_φ) ∗ conv⁻ ∗ β_g  :  (g;φ);π ⇒ b,
--
-- with φ := Λ_T(π) the ∀ clause's comparison (LiftForallLawPar). Its
-- reverse is θI := Λ_W(α⁻) ∗ η_{g;φ}. This module builds the body laws
-- α ∗ α⁻ ⇛ id and α⁻ ∗ α ⇛ id (pairs cancelled from the middle out:
-- β_g's law, conv, the whiskered β_φ pair, conv, assoc) and the
-- 3-cells
--
--   LAWθ  : θ ∗ θI ⇛ id_{g;φ}     LAWθI : θI ∗ θ ⇛ id_g
--
-- from η's laws, Λ respecting composition and identities
-- (BrepLamPar.Comp, .Id at weight W), Λ on the body laws, and
-- coherences. Term builders only; CaTTExp.Binder.LiftLamLawParExamples
-- checks them on instances.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; kLeg; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK; one; idT)
import CaTTExp.Binder.Des as Des
import CaTTExp.Binder.BrepLamFun as LF
open LF using (tyH; eqM; v; junk; tg; linv; asC3; okC3; ccoh; cmp; H01; d2r; r2d; unitR; unitL; Ps1; comp3)
open import CaTTExp.Binder.BrepLamFunGen using (fromM)
open import CaTTExp.Binder.BrepLamPar
import CaTTExp.Binder.LiftForallLawPar as LP

module CaTTExp.Binder.LiftLamLawPar where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

-- W : the weight (a term over Γ0); b : g's body, a map W → X written
-- over the index (bvar 0 j).
module LawΘ (I : Inst) (W b : Tm) where
  open Inst I
  open LP.Law I using (φ; π; βo; βIo; NV; fπ; Q2; Q3; QL; asP; asIP; cvP; cvIP; at3; at2;
                       lwP; cmP; a3; b3; cancelP; midDelAt; shapeMid; pathMid; shE; M1; M2; M3;
                       lawβR; lawβL)
  module GW = Gen I W

  AW WT : Ty
  AW = arr ⋆ W Xb
  WT = arr ⋆ W TA

  g hc : Tm
  g  = GW.lam AW b
  hc = cmp g WT TA φ

  -- At Γm, hom W → X.
  x y : Tm
  x = W
  y = Xm

  fπW : Tm → Tm
  fπW f = cmp f WT Xm π

  lwW : Tm → Tm → Tm      -- g ; h in the left-whisker form (g : W → T, h : T → X)
  lwW f h = Cy.lwT 0 0 f W h NV

  βg βIg : Tm
  βg  = GW.bet AW b
  βIg = GW.betI AW b

  m0 m1 m2 m3 m4 m5 : Tm
  m0 = fπW hc                      -- (g;φ);π
  m1 = cmp g WT Xm (fπ φ)          -- g;(φ;π)
  m2 = lwW g (fπ φ)
  m3 = lwW g π
  m4 = fπW g                       -- g;π
  m5 = oTmP n0 0 b                 -- b at the model

  s1 s2 s3 s4 s5 r1 r2 r3 r4 r5 : Tm
  s1 = at3 asP W TA g TA φ Xm π
  s2 = at2 cvP W TA g Xm (fπ φ)
  s3 = Cy.lwT 0 1 g W βo (arr NV (fπ φ) π)
  s4 = at2 cvIP W TA g Xm π
  s5 = βg
  r1 = at3 asIP W TA g TA φ Xm π
  r2 = at2 cvIP W TA g Xm (fπ φ)
  r3 = Cy.lwT 0 1 g W βIo (arr NV π (fπ φ))
  r4 = at2 cvP W TA g Xm π
  r5 = βIg

  ls1 ls2 ls3 ls4 ls5 lr1 lr2 lr3 lr4 lr5 : Leaf
  ls1 = leaf s1 m0 m1
  ls2 = leaf s2 m1 m2
  ls3 = leaf s3 m2 m3
  ls4 = leaf s4 m3 m4
  ls5 = leaf s5 m4 m5
  lr5 = leaf r5 m5 m4
  lr4 = leaf r4 m4 m3
  lr3 = leaf r3 m3 m2
  lr2 = leaf r2 m2 m1
  lr1 = leaf r1 m1 m0

  αLeaves αILeaves : List Leaf
  αLeaves  = ls1 ∷ ls2 ∷ ls3 ∷ ls4 ∷ ls5 ∷ []
  αILeaves = lr5 ∷ lr4 ∷ lr3 ∷ lr2 ∷ lr1 ∷ []

  sh5 : E
  sh5 = vR (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3)) (lf 4)

  αo αIo : Tm
  αo  = trm (ev x y αLeaves sh5)
  αIo = trm (ev x y αILeaves sh5)

  idAt : Tm → Leaf
  idAt f = leaf (didc 1 (⟨⟩ ,ₛ x ,ₛ y) f) f f

  gB : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  gB = gstep x y

  csB : List Leaf → E → E → C3
  csB = cstep x y

  ----------------------------------------------------------------------
  -- Cancelling pairs.

  cAs cCv4 cCv2 cAsI cCvA cCvB : C3
  cAs  = cancelP Q3 (v 0) (v 5) a3 (leaf asP a3 b3) (leaf asIP b3 a3) (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)
  cCv4 = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
           (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ π)
  cCv2 = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
           (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ fπ φ)
  cAsI = cancelP Q3 (v 0) (v 5) b3 (leaf asIP b3 a3) (leaf asP a3 b3) (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)
  cCvA = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
           (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ fπ φ)
  cCvB = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
           (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ π)

  -- β_g's laws.
  lβg lβIg lDβg lDβIg : Leaf
  lβg   = leaf βg m4 m5
  lβIg  = leaf βIg m5 m4
  lDβg  = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) m4 m5 βg m4 βIg) m4 m4
  lDβIg = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) m5 m4 βIg m5 βg) m5 m5

  lawgR lawgL : C3
  lawgR = asC3 Γm (GW.lawβ lawR AW b)
  lawgL = asC3 Γm (GW.lawβ lawL AW b)

  -- The whiskered β_φ pairs: (g ◃ u) ∗ (g ◃ u′) ⇛ g ◃ dcomp(u, u′).
  wD : Tm → Tm → Tm → Tm → C3
  wD e₀ e₁′ u u′ = ccoh QL (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 7))) d₁ d₂
             (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ e₀ ,ₛ e₁′ ,ₛ u ,ₛ e₀ ,ₛ u′)
    where
    Hyz : Ty
    Hyz = arr ⋆ (v 1) (v 3)
    wP : Tm → Tm → Tm → Tm
    wP w f h = Cy.lwT 0 1 (v 2) (v 0) w (arr Hyz f h)
    d₁ d₂ : Tm
    d₁ = Cy.rwT 1 0 (wP (v 6) (v 4) (v 5)) (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 5))) (lwP (v 7)) (wP (v 8) (v 5) (v 7))
    d₂ = wP (dcomp 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 4) (v 7)

  wDistr wDistrI wLaw wLawI wId wIdπ : C3
  wDistr  = wD (fπ φ) π βo βIo
  wDistrI = wD π (fπ φ) βIo βo
  wLaw    = asC3 Γm (Cy.lwT 0 2 g W lawβR (fromM (tyH Γm lawβR)))
  wLawI   = asC3 Γm (Cy.lwT 0 2 g W lawβL (fromM (tyH Γm lawβL)))
  wId     = wIdAt (fπ φ)
    where
    wIdAt : Tm → C3
    wIdAt e = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
        (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
        (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
        (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ e)
  wIdπ    = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
        (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
        (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
        (⟨⟩ ,ₛ W ,ₛ TA ,ₛ g ,ₛ Xm ,ₛ π)

  lWD lWDI : Leaf
  lWD  = leaf (cs wLaw) m2 m2
  lWDI = leaf (cs wLawI) m3 m3

  ----------------------------------------------------------------------
  -- Body law Lθ : α ∗ α⁻ ⇛ id_{m0} (5 pairs, middle out).

  L4 L3 L2 L1 R4 R3 R2 R1 : List Leaf
  L4 = ls1 ∷ ls2 ∷ ls3 ∷ ls4 ∷ []
  L3 = ls1 ∷ ls2 ∷ ls3 ∷ []
  L2 = ls1 ∷ ls2 ∷ []
  L1 = ls1 ∷ []
  R4 = lr4 ∷ lr3 ∷ lr2 ∷ lr1 ∷ []
  R3 = lr3 ∷ lr2 ∷ lr1 ∷ []
  R2 = lr2 ∷ lr1 ∷ []
  R1 = lr1 ∷ []

  full : List Leaf
  full = αLeaves ++ αILeaves

  lawSteps : List C3
  lawSteps =
      csB full (vR sh5 (shE 5 sh5)) (shapeMid 4 2 (M2 4))
    -- β_g ∗ β_g⁻
    ∷ gB full (shapeMid 4 2 (M2 4)) (pathMid 4) (r2d lβg lβIg x y) (L4 ++ lDβg ∷ R4) (shapeMid 4 1 (M1 4))
    ∷ gB (L4 ++ lDβg ∷ R4) (shapeMid 4 1 (M1 4)) (pathMid 4) lawgR (L4 ++ idAt m4 ∷ R4) (shapeMid 4 1 (M1 4))
    ∷ csB (L4 ++ idAt m4 ∷ R4) (shapeMid 4 1 (M1 4)) (shapeMid 3 3 (M3 3))
    ∷ gB (L4 ++ idAt m4 ∷ R4) (shapeMid 3 3 (M3 3)) (pathMid 3) (midDelAt x y ls4 lr4) (L3 ++ ls4 ∷ lr4 ∷ R3) (shapeMid 3 2 (M2 3))
    -- conv⁻ ∗ conv at π
    ∷ gB (L3 ++ ls4 ∷ lr4 ∷ R3) (shapeMid 3 2 (M2 3)) (pathMid 3) cCv4 (L3 ++ idAt m3 ∷ R3) (shapeMid 3 1 (M1 3))
    ∷ csB (L3 ++ idAt m3 ∷ R3) (shapeMid 3 1 (M1 3)) (shapeMid 2 3 (M3 2))
    ∷ gB (L3 ++ idAt m3 ∷ R3) (shapeMid 2 3 (M3 2)) (pathMid 2) (midDelAt x y ls3 lr3) (L2 ++ ls3 ∷ lr3 ∷ R2) (shapeMid 2 2 (M2 2))
    -- (g ◃ β_φ) ∗ (g ◃ β_φ⁻)
    ∷ gB (L2 ++ ls3 ∷ lr3 ∷ R2) (shapeMid 2 2 (M2 2)) (pathMid 2) wDistr (L2 ++ lWD ∷ R2) (shapeMid 2 1 (M1 2))
    ∷ gB (L2 ++ lWD ∷ R2) (shapeMid 2 1 (M1 2)) (pathMid 2) wLaw (L2 ++ leaf (cu wLaw) m2 m2 ∷ R2) (shapeMid 2 1 (M1 2))
    ∷ gB (L2 ++ leaf (cu wLaw) m2 m2 ∷ R2) (shapeMid 2 1 (M1 2)) (pathMid 2) wId (L2 ++ idAt m2 ∷ R2) (shapeMid 2 1 (M1 2))
    ∷ csB (L2 ++ idAt m2 ∷ R2) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
    ∷ gB (L2 ++ idAt m2 ∷ R2) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt x y ls2 lr2) (L1 ++ ls2 ∷ lr2 ∷ R1) (shapeMid 1 2 (M2 1))
    -- conv ∗ conv⁻ at φ ; π
    ∷ gB (L1 ++ ls2 ∷ lr2 ∷ R1) (shapeMid 1 2 (M2 1)) (pathMid 1) cCv2 (L1 ++ idAt m1 ∷ R1) (shapeMid 1 1 (M1 1))
    ∷ csB (L1 ++ idAt m1 ∷ R1) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gB (L1 ++ idAt m1 ∷ R1) (shapeMid 0 3 (M3 0)) [] (midDelAt x y ls1 lr1) (ls1 ∷ lr1 ∷ []) (M2 0)
    -- assoc ∗ assoc⁻
    ∷ gB (ls1 ∷ lr1 ∷ []) (M2 0) [] cAs (idAt m0 ∷ []) (lf 0)
    ∷ []

  Lθ : C3
  Lθ = comp3 x y lawSteps

  ----------------------------------------------------------------------
  -- Body law LθI : α⁻ ∗ α ⇛ id_{m5}.

  LL4 LL3 LL2 LL1 RR4 RR3 RR2 RR1 : List Leaf
  LL4 = lr5 ∷ lr4 ∷ lr3 ∷ lr2 ∷ []
  LL3 = lr5 ∷ lr4 ∷ lr3 ∷ []
  LL2 = lr5 ∷ lr4 ∷ []
  LL1 = lr5 ∷ []
  RR4 = ls2 ∷ ls3 ∷ ls4 ∷ ls5 ∷ []
  RR3 = ls3 ∷ ls4 ∷ ls5 ∷ []
  RR2 = ls4 ∷ ls5 ∷ []
  RR1 = ls5 ∷ []

  fullI : List Leaf
  fullI = αILeaves ++ αLeaves

  lawStepsI : List C3
  lawStepsI =
      csB fullI (vR sh5 (shE 5 sh5)) (shapeMid 4 2 (M2 4))
    -- assoc⁻ ∗ assoc
    ∷ gB fullI (shapeMid 4 2 (M2 4)) (pathMid 4) cAsI (LL4 ++ idAt m1 ∷ RR4) (shapeMid 4 1 (M1 4))
    ∷ csB (LL4 ++ idAt m1 ∷ RR4) (shapeMid 4 1 (M1 4)) (shapeMid 3 3 (M3 3))
    ∷ gB (LL4 ++ idAt m1 ∷ RR4) (shapeMid 3 3 (M3 3)) (pathMid 3) (midDelAt x y lr2 ls2) (LL3 ++ lr2 ∷ ls2 ∷ RR3) (shapeMid 3 2 (M2 3))
    -- conv⁻ ∗ conv at φ ; π
    ∷ gB (LL3 ++ lr2 ∷ ls2 ∷ RR3) (shapeMid 3 2 (M2 3)) (pathMid 3) cCvA (LL3 ++ idAt m2 ∷ RR3) (shapeMid 3 1 (M1 3))
    ∷ csB (LL3 ++ idAt m2 ∷ RR3) (shapeMid 3 1 (M1 3)) (shapeMid 2 3 (M3 2))
    ∷ gB (LL3 ++ idAt m2 ∷ RR3) (shapeMid 2 3 (M3 2)) (pathMid 2) (midDelAt x y lr3 ls3) (LL2 ++ lr3 ∷ ls3 ∷ RR2) (shapeMid 2 2 (M2 2))
    -- (g ◃ β_φ⁻) ∗ (g ◃ β_φ)
    ∷ gB (LL2 ++ lr3 ∷ ls3 ∷ RR2) (shapeMid 2 2 (M2 2)) (pathMid 2) wDistrI (LL2 ++ lWDI ∷ RR2) (shapeMid 2 1 (M1 2))
    ∷ gB (LL2 ++ lWDI ∷ RR2) (shapeMid 2 1 (M1 2)) (pathMid 2) wLawI (LL2 ++ leaf (cu wLawI) m3 m3 ∷ RR2) (shapeMid 2 1 (M1 2))
    ∷ gB (LL2 ++ leaf (cu wLawI) m3 m3 ∷ RR2) (shapeMid 2 1 (M1 2)) (pathMid 2) wIdπ (LL2 ++ idAt m3 ∷ RR2) (shapeMid 2 1 (M1 2))
    ∷ csB (LL2 ++ idAt m3 ∷ RR2) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
    ∷ gB (LL2 ++ idAt m3 ∷ RR2) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt x y lr4 ls4) (LL1 ++ lr4 ∷ ls4 ∷ RR1) (shapeMid 1 2 (M2 1))
    -- conv ∗ conv⁻ at π
    ∷ gB (LL1 ++ lr4 ∷ ls4 ∷ RR1) (shapeMid 1 2 (M2 1)) (pathMid 1) cCvB (LL1 ++ idAt m4 ∷ RR1) (shapeMid 1 1 (M1 1))
    ∷ csB (LL1 ++ idAt m4 ∷ RR1) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gB (LL1 ++ idAt m4 ∷ RR1) (shapeMid 0 3 (M3 0)) [] (midDelAt x y lr5 ls5) (lr5 ∷ ls5 ∷ []) (M2 0)
    -- β_g⁻ ∗ β_g
    ∷ gB (lr5 ∷ ls5 ∷ []) (M2 0) [] (r2d lβIg lβg x y) (lDβIg ∷ []) (lf 0)
    ∷ gB (lDβIg ∷ []) (lf 0) [] lawgL (idAt m5 ∷ []) (lf 0)
    ∷ []

  LθI : C3
  LθI = comp3 x y lawStepsI

  ----------------------------------------------------------------------
  -- θ and θI (top level, hom W → T, over Γ0).

  aT bT αT αIT : Tm
  aT  = clTmP n0 0 m0
  bT  = clTmP n0 0 m5
  αT  = clTmP n0 0 αo
  αIT = clTmP n0 0 αIo

  Λa Λb Λα ΛαI : Tm
  Λa  = GW.lam AW aT
  Λb  = GW.lam AW bT
  Λα  = GW.lam (arr AW aT bT) αT
  ΛαI = GW.lam (arr AW bT aT) αIT

  t1 t2 t5 t6 : Leaf
  t1 = leaf (GW.η1I hc) hc Λa
  t2 = leaf Λα Λa Λb
  t5 = leaf ΛαI Λb Λa
  t6 = leaf (GW.η1 hc) Λa hc

  θLeaves θILeaves : List Leaf
  θLeaves  = t1 ∷ t2 ∷ []
  θILeaves = t5 ∷ t6 ∷ []

  sh2 : E
  sh2 = vR (lf 0) (lf 1)

  θ θI : Tm
  θ  = trm (ev W TA θLeaves sh2)
  θI = trm (ev W TA θILeaves sh2)

  gT : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  gT = gstep W TA

  csT : List Leaf → E → E → C3
  csT = cstep W TA

  idT′ : Tm → Leaf
  idT′ f = leaf (didc 1 (⟨⟩ ,ₛ W ,ₛ TA) f) f f

  module CmF = GW.Comp aT bT aT αT αIT
  module IF  = GW.Id aT
  module CmR = GW.Comp bT aT bT αIT αT
  module IR  = GW.Id bT

  ΛLθ ΛLθI : C3      -- Λ on the body laws (weight W)
  ΛLθ  = asC3 Γ0 (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg (clTyP n0 0 (ty3 x y Lθ)) (clTmP n0 0 (ct Lθ))) ⟨⟩)
  ΛLθI = asC3 Γ0 (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg (clTyP n0 0 (ty3 x y LθI)) (clTmP n0 0 (ct LθI))) ⟨⟩)

  lD16 lD61 : Leaf
  lD16 = leaf (dcomp 1 (⟨⟩ ,ₛ W ,ₛ TA) hc Λa (GW.η1I hc) hc (GW.η1 hc)) hc hc
  lD61 = leaf (dcomp 1 (⟨⟩ ,ₛ W ,ₛ TA) Λa hc (GW.η1 hc) Λa (GW.η1I hc)) Λa Λa

  lawηL lawηR : C3
  lawηL = asC3 Γ0 (GW.lawη lawL hc)
  lawηR = asC3 Γ0 (GW.lawη lawR hc)

  -- LAWθ : θ ∗ θI ⇛ id_{g;φ}: leaves η⁻ Λα Λα⁻ η.
  topSteps : List C3
  topSteps =
      csT (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (vR sh2 (shE 2 sh2)) (shapeMid 1 2 (M2 1))
    ∷ gT (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) CmF.F (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) ΛLθ (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) IF.F (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ csT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt W TA t1 t6) (t1 ∷ t6 ∷ []) (M2 0)
    ∷ gT (t1 ∷ t6 ∷ []) (M2 0) [] (r2d t1 t6 W TA) (lD16 ∷ []) (lf 0)
    ∷ gT (lD16 ∷ []) (lf 0) [] lawηL (idT′ hc ∷ []) (lf 0)
    ∷ []

  LAWθ : C3
  LAWθ = comp3 W TA topSteps

  -- LAWθI : θI ∗ θ ⇛ id_g: leaves Λα⁻ η η⁻ Λα.
  topStepsI : List C3
  topStepsI =
      csT (t5 ∷ t6 ∷ t1 ∷ t2 ∷ []) (vR sh2 (shE 2 sh2)) (shapeMid 1 2 (M2 1))
    ∷ gT (t5 ∷ t6 ∷ t1 ∷ t2 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) (r2d t6 t1 W TA) (t5 ∷ lD61 ∷ t2 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t5 ∷ lD61 ∷ t2 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) lawηR (t5 ∷ idT′ Λa ∷ t2 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ csT (t5 ∷ idT′ Λa ∷ t2 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gT (t5 ∷ idT′ Λa ∷ t2 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt W TA t5 t2) (t5 ∷ t2 ∷ []) (M2 0)
    ∷ gT (t5 ∷ t2 ∷ []) (M2 0) [] CmR.F (leaf CmR.Λαα Λb Λb ∷ []) (lf 0)
    ∷ gT (leaf CmR.Λαα Λb Λb ∷ []) (lf 0) [] ΛLθI (leaf IR.idA Λb Λb ∷ []) (lf 0)
    ∷ gT (leaf IR.idA Λb Λb ∷ []) (lf 0) [] IR.F (idT′ Λb ∷ []) (lf 0)
    ∷ []

  LAWθI : C3
  LAWθI = comp3 W TA topStepsI

  -- The chains with Λ on the body law dropped (negatives).
  drop2 : List C3 → List C3
  drop2 (c₀ ∷ c₁ ∷ _ ∷ cs′) = c₀ ∷ c₁ ∷ cs′
  drop2 cs′ = cs′

  drop6 : List C3 → List C3
  drop6 (c₀ ∷ c₁ ∷ c₂ ∷ c₃ ∷ c₄ ∷ c₅ ∷ _ ∷ cs′) = c₀ ∷ c₁ ∷ c₂ ∷ c₃ ∷ c₄ ∷ c₅ ∷ cs′
  drop6 cs′ = cs′
