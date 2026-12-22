------------------------------------------------------------------------
-- (c″) step A (ledger S79; notes/catt-aesthetic-audit.md §3.7): the
-- ∀-clause cells and both inverse laws for any one-sort ∀ at Φ = pt
-- over a parameter context, openly.
--
-- `Law I` is CaTTExp.Binder.LiftForallLawNat, LiftForallLawNatTop and
-- LiftForallLawNatRev with ℕ, its telescope, model and sort replaced
-- by an instance I (CaTTExp.Binder.BrepLamPar.Inst), built with
-- BrepLamPar's builders: φ := Λ_T(π) : T → T, cmp, cmpI, the body laws
-- Lb, LbI, and the 3-cells LAW : cmp ∗ cmpI ⇛ id, LAWI : cmpI ∗ cmp ⇛
-- id. Term builders only (generated from those modules by replacing the
-- instance data); CaTTExp.Binder.LiftForallLawParExamples checks that at
-- ℕ they are exactly the merged terms, and types them at other ∀'s.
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

module CaTTExp.Binder.LiftForallLawPar where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

module Law (I : Inst) where
  open Inst I
  module G = Gen I TA

  πv : Tm
  πv = bnd (old (brep kLeg pt)) 0 Tθ σb

  NN NX′ : Ty
  NN  = arr ⋆ TA TA
  NX′ = arr ⋆ TA Xb

  φ φφ idN : Tm
  φ   = G.lam NX′ πv
  φφ  = cmp φ NN TA φ
  idN = idT TA

  π : Tm
  π = bnd (old (brep kLeg pt)) 0 Tθ σm

  -- At Γm, hom ℕ → X.
  x y : Tm
  x = TA
  y = Xm

  NV : Ty
  NV = arr ⋆ TA Xm

  fπ : Tm → Tm
  fπ f = cmp f NN Xm π

  lw : Tm → Tm → Tm      -- f ; g in the left-whisker form (f : TA → TA, g : TA → Xb)
  lw f g = Cy.lwT 0 0 f TA g NV

  βo βIo : Tm
  βo  = G.bet NX′ πv
  βIo = G.betI NX′ πv

  -- Coherences (over pure pasting contexts, instantiated).
  Q3 : Ctx
  Q3 = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ ⋆ ▸ arr ⋆ (v 3) (v 5)

  Q2 : Ctx
  Q2 = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3)

  asP asIP : Tm      -- (f;g);h ⇒ f;(g;h) and back, over Q3
  asP  = coh Q3 (arr (arr ⋆ (v 0) (v 5)) (cmp (cmp (v 2) H01 (v 3) (v 4)) (arr ⋆ (v 0) (v 3)) (v 5) (v 6))
                                         (cmp (v 2) H01 (v 5) (cmp (v 4) (arr ⋆ (v 1) (v 3)) (v 5) (v 6)))) (vars7)
    where vars7 = ⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 5 ,ₛ v 6
  asIP = coh Q3 (arr (arr ⋆ (v 0) (v 5)) (cmp (v 2) H01 (v 5) (cmp (v 4) (arr ⋆ (v 1) (v 3)) (v 5) (v 6)))
                                         (cmp (cmp (v 2) H01 (v 3) (v 4)) (arr ⋆ (v 0) (v 3)) (v 5) (v 6))) (vars7)
    where vars7 = ⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 5 ,ₛ v 6

  cvP cvIP : Tm      -- rwT-composite ⇒ lwT-composite and back, over Q2
  cvP  = coh Q2 (arr (arr ⋆ (v 0) (v 3)) (cmp (v 2) H01 (v 3) (v 4)) (Cy.lwT 0 0 (v 2) (v 0) (v 4) (arr ⋆ (v 1) (v 3))))
                 (⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4)
  cvIP = coh Q2 (arr (arr ⋆ (v 0) (v 3)) (Cy.lwT 0 0 (v 2) (v 0) (v 4) (arr ⋆ (v 1) (v 3))) (cmp (v 2) H01 (v 3) (v 4)))
                 (⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4)

  lP lIP : Tm        -- id;f ⇒ f and back, over Ps1
  lP  = coh Ps1 (arr H01 (cmp (idT (v 0)) (arr ⋆ (v 0) (v 0)) (v 1) (v 2)) (v 2)) (⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2)
  lIP = coh Ps1 (arr H01 (v 2) (cmp (idT (v 0)) (arr ⋆ (v 0) (v 0)) (v 1) (v 2))) (⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2)

  at3 : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm   -- instantiate a Q3 coherence
  at3 (coh Q A _) a b f c g d h = coh Q A (⟨⟩ ,ₛ a ,ₛ b ,ₛ f ,ₛ c ,ₛ g ,ₛ d ,ₛ h)
  at3 t _ _ _ _ _ _ _ = t

  at2 : Tm → Tm → Tm → Tm → Tm → Tm → Tm
  at2 (coh Q A _) a b f c g = coh Q A (⟨⟩ ,ₛ a ,ₛ b ,ₛ f ,ₛ c ,ₛ g)
  at2 t _ _ _ _ _ = t

  at1 : Tm → Tm → Tm → Tm → Tm
  at1 (coh Q A _) a b f = coh Q A (⟨⟩ ,ₛ a ,ₛ b ,ₛ f)
  at1 t _ _ _ = t

  -- The 1-cells along α (maps ℕ → X at Γm).
  m0 m1 m2 m3 m4 m5 m6 : Tm
  m0 = fπ φφ                       -- (φ;φ);π
  m1 = cmp φ NN Xm (fπ φ)       -- φ;(φ;π)
  m2 = lw φ (fπ φ)
  m3 = lw φ π
  m4 = fπ φ
  m5 = π
  m6 = fπ idN                      -- id;π

  -- The 2-cells along α.
  s1 s2 s3 s4 s5 s6 : Tm
  s1 = at3 asP TA TA φ TA φ Xm π
  s2 = at2 cvP TA TA φ Xm (fπ φ)
  s3 = Cy.lwT 0 1 φ TA βo (arr NV (fπ φ) π)
  s4 = at2 cvIP TA TA φ Xm π
  s5 = βo
  s6 = at1 lIP TA Xm π

  -- Reverses.
  r1 r2 r3 r4 r5 r6 : Tm
  r1 = at3 asIP TA TA φ TA φ Xm π
  r2 = at2 cvIP TA TA φ Xm (fπ φ)
  r3 = Cy.lwT 0 1 φ TA βIo (arr NV π (fπ φ))
  r4 = at2 cvP TA TA φ Xm π
  r5 = βIo
  r6 = at1 lP TA Xm π

  αLeaves αILeaves : List Leaf
  αLeaves  = leaf s1 m0 m1 ∷ leaf s2 m1 m2 ∷ leaf s3 m2 m3 ∷ leaf s4 m3 m4 ∷ leaf s5 m4 m5 ∷ leaf s6 m5 m6 ∷ []
  αILeaves = leaf r6 m6 m5 ∷ leaf r5 m5 m4 ∷ leaf r4 m4 m3 ∷ leaf r3 m3 m2 ∷ leaf r2 m2 m1 ∷ leaf r1 m1 m0 ∷ []

  sh6 : E
  sh6 = vR (vR (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3)) (lf 4)) (lf 5)

  αo αIo : Tm
  αo  = trm (ev x y αLeaves sh6)
  αIo = trm (ev x y αILeaves sh6)

  okLeaves : List Leaf → List Bool
  okLeaves []       = []
  okLeaves (l ∷ ls) = eqM (tyH Γm (Leaf.lt l)) (arr (arr ⋆ x y) (Leaf.ls l) (Leaf.lu l)) ∷ okLeaves ls


  ------------------------------------------------------------------------
  -- cmp and cmpI (top level, hom ℕ → ℕ).

  aT bT αT αIT : Tm
  aT  = clTmP n0 0 m0
  bT  = clTmP n0 0 m6
  αT  = clTmP n0 0 αo
  αIT = clTmP n0 0 αIo

  Λa Λb Λα ΛαI : Tm
  Λa  = G.lam NX′ aT
  Λb  = G.lam NX′ bT
  Λα  = G.lam (arr NX′ aT bT) αT
  ΛαI = G.lam (arr NX′ bT aT) αIT

  -- η's sources are exactly Λa, Λb.

  cmpLeaves cmpILeaves : List Leaf
  cmpLeaves  = leaf (G.η1I φφ) φφ Λa ∷ leaf Λα Λa Λb ∷ leaf (G.η1 idN) Λb idN ∷ []
  cmpILeaves = leaf (G.η1I idN) idN Λb ∷ leaf ΛαI Λb Λa ∷ leaf (G.η1 φφ) Λa φφ ∷ []

  sh3 : E
  sh3 = vR (vR (lf 0) (lf 1)) (lf 2)

  cmpC cmpIC : Tm
  cmpC  = trm (ev TA TA cmpLeaves sh3)
  cmpIC = trm (ev TA TA cmpILeaves sh3)

  okLeavesT : List Leaf → List Bool
  okLeavesT []       = []
  okLeavesT (l ∷ ls) = eqM (tyH Γ0 (Leaf.lt l)) (arr NN (Leaf.ls l) (Leaf.lu l)) ∷ okLeavesT ls


  ------------------------------------------------------------------------
  -- Chain tools.

  -- k leaves, then a middle subtree over m leaves, then k leaves; the
  -- middle is reached by k left (vR) then k right (vL) steps.
  shapeMid : Nat → Nat → E → E
  shapeMid k m M = wrap k (chainL 0 k)
    where
    chainL : Nat → Nat → E
    chainL i zero    = M
    chainL i (suc j) = vL (lf i) (chainL (suc i) j)
    wrap : Nat → E → E
    wrap zero    acc = acc
    wrap (suc j) acc = wrap j (vR acc (lf (k + m + (k ∸ suc j))))

  replic : Nat → Dir′ → List Dir′
  replic zero    d = []
  replic (suc n) d = d ∷ replic n d

  pathMid : Nat → List Dir′
  pathMid k = replic k L′ ++ replic k R′

  -- Shift a tree's leaf indices by k.
  shE : Nat → E → E
  shE k (lf i)   = lf (k + i)
  shE k (vR a b) = vR (shE k a) (shE k b)
  shE k (vL a b) = vL (shE k a) (shE k b)

  -- u₁ ∗ id ∗ u₂ ⇛ u₁ ∗ u₂, at leaves l₁, l₂ in the hom x′ → y′.
  midDelAt : Tm → Tm → Leaf → Leaf → C3
  midDelAt x′ y′ l₁ l₂ = ccoh (Qn 2) (arr H01 (v 2) (v 5)) e₁ e₂ (actSub x′ y′ (l₁ ∷ l₂ ∷ []))
    where
    pl : List Leaf
    pl = leaf (v 4) (v 2) (v 3) ∷ leaf (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 3)) (v 3) (v 3) ∷ leaf (v 6) (v 3) (v 5) ∷ []
    e₁ e₂ : Tm
    e₁ = trm (ev (v 0) (v 1) pl (vR (vL (lf 0) (lf 1)) (lf 2)))
    e₂ = trm (ev (v 0) (v 1) (varLeaves 2) (vR (lf 0) (lf 1)))

  -- A pair of pure coherence leaves p₁ ∗ p₂ ⇛ id, over Q with hom X′ → Y′
  -- and first 1-cell g₀, at γ.
  cancelP : Ctx → Tm → Tm → Tm → Leaf → Leaf → Sub → C3
  cancelP Q X′ Y′ g₀ p₁ p₂ γ =
    ccoh Q (arr (arr ⋆ X′ Y′) g₀ g₀) (trm (ev X′ Y′ (p₁ ∷ p₂ ∷ []) (vR (lf 0) (lf 1)))) (didc 1 (⟨⟩ ,ₛ X′ ,ₛ Y′) g₀) γ

  ------------------------------------------------------------------------
  -- The body law L : α ∗ α⁻ ⇛ id_{(φ;φ);π}, at Γm.

  pId : Tm → Tm
  pId f = cmp (idT (v 0)) (arr ⋆ (v 0) (v 0)) (v 1) f
  lwP : Tm → Tm      -- over Q2: v2 ; g in lw form
  lwP g = Cy.lwT 0 0 (v 2) (v 0) g (arr ⋆ (v 1) (v 3))
  cmP : Tm → Tm
  cmP g = cmp (v 2) H01 (v 3) g
  a3 : Tm
  a3 = cmp (cmp (v 2) H01 (v 3) (v 4)) (arr ⋆ (v 0) (v 3)) (v 5) (v 6)
  b3 : Tm
  b3 = cmp (v 2) H01 (v 5) (cmp (v 4) (arr ⋆ (v 1) (v 3)) (v 5) (v 6))

  cλ cCv4 cCv2 cAs : C3
  cλ   = cancelP Ps1 (v 0) (v 1) (v 2) (leaf lIP (v 2) (pId (v 2))) (leaf lP (pId (v 2)) (v 2)) (⟨⟩ ,ₛ TA ,ₛ Xm ,ₛ π)
  cCv4 = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
           (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)
  cCv2 = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
           (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ fπ φ)
  cAs  = cancelP Q3 (v 0) (v 5) a3 (leaf asP a3 b3) (leaf asIP b3 a3) (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)

  -- β's law and its pieces at the model.
  lβ lβI lDβ : Leaf
  lβ  = leaf βo (fπ φ) π
  lβI = leaf βIo π (fπ φ)
  lDβ = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) (fπ φ) π βo (fπ φ) βIo) (fπ φ) (fπ φ)

  lawβR : Tm
  lawβR = G.lawβ lawR NX′ πv

  lawβC : C3
  lawβC = asC3 Γm lawβR

  -- The whiskered pair: (φ ◃ β) ∗ (φ ◃ β⁻) ⇛ φ ◃ dcomp(β, β⁻).
  QL : Ctx
  QL = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
         ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 5) (v 7)

  wDistr : C3
  wDistr = ccoh QL (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 7))) e₁ e₂
             (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ fπ φ ,ₛ π ,ₛ βo ,ₛ fπ φ ,ₛ βIo)
    where
    Hyz : Ty
    Hyz = arr ⋆ (v 1) (v 3)
    wP : Tm → Tm → Tm → Tm
    wP u g h = Cy.lwT 0 1 (v 2) (v 0) u (arr Hyz g h)
    e₁ e₂ : Tm
    e₁ = Cy.rwT 1 0 (wP (v 6) (v 4) (v 5)) (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 5))) (lwP (v 7)) (wP (v 8) (v 5) (v 7))
    e₂ = wP (dcomp 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 4) (v 7)

  wLaw : C3          -- φ ◃ (β's law)
  wLaw = asC3 Γm (Cy.lwT 0 2 φ TA lawβR (fromM (tyH Γm lawβR)))

  wId : C3           -- φ ◃ id ⇛ id
  wId = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
          (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
          (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
          (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ fπ φ)

  -- Leaves of the chain.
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

  idAt : Tm → Leaf
  idAt f = leaf (didc 1 (⟨⟩ ,ₛ x ,ₛ y) f) f f

  lWD : Leaf
  lWD = leaf (cs wLaw) m2 m2

  gB : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  gB = gstep x y

  csB : List Leaf → E → E → C3
  csB = cstep x y

  L5 L4 L3 L2 L1 : List Leaf
  L5 = ls1 ∷ ls2 ∷ ls3 ∷ ls4 ∷ ls5 ∷ []
  L4 = ls1 ∷ ls2 ∷ ls3 ∷ ls4 ∷ []
  L3 = ls1 ∷ ls2 ∷ ls3 ∷ []
  L2 = ls1 ∷ ls2 ∷ []
  L1 = ls1 ∷ []
  R5 R4 R3 R2 R1 : List Leaf
  R5 = lr5 ∷ lr4 ∷ lr3 ∷ lr2 ∷ lr1 ∷ []
  R4 = lr4 ∷ lr3 ∷ lr2 ∷ lr1 ∷ []
  R3 = lr3 ∷ lr2 ∷ lr1 ∷ []
  R2 = lr2 ∷ lr1 ∷ []
  R1 = lr1 ∷ []

  full : List Leaf
  full = αLeaves ++ αILeaves

  -- One cancellation round at depth k: middle pair (M = vR(k, k+1)) ⇛ id.
  M2 M1 M3 : Nat → E
  M2 k = vR (lf k) (lf (suc k))
  M1 k = lf k
  M3 k = vR (vL (lf k) (lf (suc k))) (lf (suc (suc k)))

  lawSteps : List C3
  lawSteps =
      csB full (vR sh6 (shE 6 sh6)) (shapeMid 5 2 (M2 5))
    -- λ⁻ ∗ λ
    ∷ gB full (shapeMid 5 2 (M2 5)) (pathMid 5) cλ (L5 ++ idAt m5 ∷ R5) (shapeMid 5 1 (M1 5))
    ∷ csB (L5 ++ idAt m5 ∷ R5) (shapeMid 5 1 (M1 5)) (shapeMid 4 3 (M3 4))
    ∷ gB (L5 ++ idAt m5 ∷ R5) (shapeMid 4 3 (M3 4)) (pathMid 4) (midDelAt x y ls5 lr5) (L4 ++ ls5 ∷ lr5 ∷ R4) (shapeMid 4 2 (M2 4))
    -- β ∗ β⁻
    ∷ gB (L4 ++ ls5 ∷ lr5 ∷ R4) (shapeMid 4 2 (M2 4)) (pathMid 4) (r2d lβ lβI x y) (L4 ++ lDβ ∷ R4) (shapeMid 4 1 (M1 4))
    ∷ gB (L4 ++ lDβ ∷ R4) (shapeMid 4 1 (M1 4)) (pathMid 4) lawβC (L4 ++ idAt m4 ∷ R4) (shapeMid 4 1 (M1 4))
    ∷ csB (L4 ++ idAt m4 ∷ R4) (shapeMid 4 1 (M1 4)) (shapeMid 3 3 (M3 3))
    ∷ gB (L4 ++ idAt m4 ∷ R4) (shapeMid 3 3 (M3 3)) (pathMid 3) (midDelAt x y ls4 lr4) (L3 ++ ls4 ∷ lr4 ∷ R3) (shapeMid 3 2 (M2 3))
    -- conv ∗ conv⁻ at π
    ∷ gB (L3 ++ ls4 ∷ lr4 ∷ R3) (shapeMid 3 2 (M2 3)) (pathMid 3) cCv4 (L3 ++ idAt m3 ∷ R3) (shapeMid 3 1 (M1 3))
    ∷ csB (L3 ++ idAt m3 ∷ R3) (shapeMid 3 1 (M1 3)) (shapeMid 2 3 (M3 2))
    ∷ gB (L3 ++ idAt m3 ∷ R3) (shapeMid 2 3 (M3 2)) (pathMid 2) (midDelAt x y ls3 lr3) (L2 ++ ls3 ∷ lr3 ∷ R2) (shapeMid 2 2 (M2 2))
    -- (φ ◃ β) ∗ (φ ◃ β⁻)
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

  okList : Ctx → Tm → Tm → List C3 → List Bool
  okList Γ x′ y′ []       = []
  okList Γ x′ y′ (s ∷ ss) = okC3 Γ x′ y′ s ∷ okList Γ x′ y′ ss


  Lb : C3
  Lb = comp3 x y lawSteps


  module CmF = G.Comp aT bT aT αT αIT
  module IF = G.Id aT

  ΛL : C3            -- Λ on the body law
  ΛL = asC3 Γ0 (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ TA ▸ tg (clTyP n0 0 (ty3 x y Lb)) (clTmP n0 0 (ct Lb))) ⟨⟩)

  t1 t2 t3 t4 t5 t6 : Leaf
  t1 = leaf (G.η1I φφ) φφ Λa
  t2 = leaf Λα Λa Λb
  t3 = leaf (G.η1 idN) Λb idN
  t4 = leaf (G.η1I idN) idN Λb
  t5 = leaf ΛαI Λb Λa
  t6 = leaf (G.η1 φφ) Λa φφ

  idT′ : Tm → Leaf
  idT′ f = leaf (didc 1 (⟨⟩ ,ₛ TA ,ₛ TA) f) f f

  lD34 lD16 : Leaf
  lD34 = leaf (dcomp 1 (⟨⟩ ,ₛ TA ,ₛ TA) Λb idN (G.η1 idN) Λb (G.η1I idN)) Λb Λb
  lD16 = leaf (dcomp 1 (⟨⟩ ,ₛ TA ,ₛ TA) φφ Λa (G.η1I φφ) φφ (G.η1 φφ)) φφ φφ

  lawηR lawηL : C3
  lawηR = asC3 Γ0 (G.lawη lawR idN)
  lawηL = asC3 Γ0 (G.lawη lawL φφ)

  gT : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  gT = gstep TA TA

  csT : List Leaf → E → E → C3
  csT = cstep TA TA

  topSteps : List C3
  topSteps =
      csT (t1 ∷ t2 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ []) (vR sh3 (shE 3 sh3)) (shapeMid 2 2 (M2 2))
    ∷ gT (t1 ∷ t2 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 2 (M2 2)) (pathMid 2) (r2d t3 t4 TA TA) (t1 ∷ t2 ∷ lD34 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2))
    ∷ gT (t1 ∷ t2 ∷ lD34 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2)) (pathMid 2) lawηR (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2))
    ∷ csT (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
    ∷ gT (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt TA TA t2 t5) (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (shapeMid 1 2 (M2 1))
    ∷ gT (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) CmF.F (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) ΛL (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) IF.F (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ csT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt TA TA t1 t6) (t1 ∷ t6 ∷ []) (M2 0)
    ∷ gT (t1 ∷ t6 ∷ []) (M2 0) [] (r2d t1 t6 TA TA) (lD16 ∷ []) (lf 0)
    ∷ gT (lD16 ∷ []) (lf 0) [] lawηL (idT′ φφ ∷ []) (lf 0)
    ∷ []

  LAW : C3
  LAW = comp3 TA TA topSteps

  -- Each step separately (step k of topSteps).
  nth : Nat → List C3 → C3
  nth _ [] = c3 junk junk junk junk junk
  nth zero (c ∷ _) = c
  nth (suc k) (_ ∷ cs′) = nth k cs′

  lenC : List C3 → Nat
  lenC [] = zero
  lenC (_ ∷ cs′) = suc (lenC cs′)


  -- topSteps without step 7 (Λ on the body law): the chain breaks there.
  dropped : List C3
  dropped = d 0 topSteps
    where
    d : Nat → List C3 → List C3
    d _ [] = []
    d 6 (_ ∷ cs′) = cs′
    d k (c ∷ cs′) = c ∷ d (suc k) cs′

  okStep : Nat → Bool
  okStep k = okC3 Γ0 TA TA (nth k topSteps)











  ls6 lr6 : Leaf
  ls6 = leaf s6 m5 m6
  lr6 = leaf r6 m6 m5

  -- Cancelling pairs, middle out.
  cAsI cCvA cCvB cλI : C3
  cAsI = cancelP Q3 (v 0) (v 5) b3 (leaf asIP b3 a3) (leaf asP a3 b3) (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)
  cCvA = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
           (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ fπ φ)
  cCvB = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
           (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)
  cλI  = cancelP Ps1 (v 0) (v 1) (pId (v 2)) (leaf lP (pId (v 2)) (v 2)) (leaf lIP (v 2) (pId (v 2))) (⟨⟩ ,ₛ TA ,ₛ Xm ,ₛ π)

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
             (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π ,ₛ fπ φ ,ₛ βIo ,ₛ π ,ₛ βo)
    where
    Hyz : Ty
    Hyz = arr ⋆ (v 1) (v 3)
    wP : Tm → Tm → Tm → Tm
    wP u g h = Cy.lwT 0 1 (v 2) (v 0) u (arr Hyz g h)
    e₁ e₂ : Tm
    e₁ = Cy.rwT 1 0 (wP (v 6) (v 4) (v 5)) (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 5))) (lwP (v 7)) (wP (v 8) (v 5) (v 7))
    e₂ = wP (dcomp 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 4) (v 7)

  wLawI : C3         -- φ ◃ (β's other law)
  wLawI = asC3 Γm (Cy.lwT 0 2 φ TA lawβL (fromM (tyH Γm lawβL)))

  wIdπ : C3          -- φ ◃ id_π ⇛ id
  wIdπ = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
          (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
          (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
          (⟨⟩ ,ₛ TA ,ₛ TA ,ₛ φ ,ₛ Xm ,ₛ π)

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


  LbI : C3
  LbI = comp3 x y lawStepsI


  ------------------------------------------------------------------------
  -- The law cmpI ∗ cmp ⇛ id_{id_ℕ}, top level, hom ℕ → ℕ.

  module CmR = G.Comp bT aT bT αIT αT
  module IR = G.Id bT


  ΛLI : C3           -- Λ on the reverse body law
  ΛLI = asC3 Γ0 (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ TA ▸ tg (clTyP n0 0 (ty3 x y LbI)) (clTmP n0 0 (ct LbI))) ⟨⟩)

  lD61 lD43 : Leaf
  lD61 = leaf (dcomp 1 (⟨⟩ ,ₛ TA ,ₛ TA) Λa φφ (G.η1 φφ) Λa (G.η1I φφ)) Λa Λa
  lD43 = leaf (dcomp 1 (⟨⟩ ,ₛ TA ,ₛ TA) idN Λb (G.η1I idN) idN (G.η1 idN)) idN idN

  lawηR′ lawηL′ : C3
  lawηR′ = asC3 Γ0 (G.lawη lawR φφ)
  lawηL′ = asC3 Γ0 (G.lawη lawL idN)

  topStepsI : List C3
  topStepsI =
      csT (t4 ∷ t5 ∷ t6 ∷ t1 ∷ t2 ∷ t3 ∷ []) (vR sh3 (shE 3 sh3)) (shapeMid 2 2 (M2 2))
    ∷ gT (t4 ∷ t5 ∷ t6 ∷ t1 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 2 (M2 2)) (pathMid 2) (r2d t6 t1 TA TA) (t4 ∷ t5 ∷ lD61 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2))
    ∷ gT (t4 ∷ t5 ∷ lD61 ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2)) (pathMid 2) lawηR′ (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2))
    ∷ csT (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
    ∷ gT (t4 ∷ t5 ∷ idT′ Λa ∷ t2 ∷ t3 ∷ []) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt TA TA t5 t2) (t4 ∷ t5 ∷ t2 ∷ t3 ∷ []) (shapeMid 1 2 (M2 1))
    ∷ gT (t4 ∷ t5 ∷ t2 ∷ t3 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) CmR.F (t4 ∷ leaf CmR.Λαα Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t4 ∷ leaf CmR.Λαα Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) ΛLI (t4 ∷ leaf IR.idA Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ gT (t4 ∷ leaf IR.idA Λb Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) IR.F (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1))
    ∷ csT (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
    ∷ gT (t4 ∷ idT′ Λb ∷ t3 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt TA TA t4 t3) (t4 ∷ t3 ∷ []) (M2 0)
    ∷ gT (t4 ∷ t3 ∷ []) (M2 0) [] (r2d t4 t3 TA TA) (lD43 ∷ []) (lf 0)
    ∷ gT (lD43 ∷ []) (lf 0) [] lawηL′ (idT′ idN ∷ []) (lf 0)
    ∷ []

  LAWI : C3
  LAWI = comp3 TA TA topStepsI

  nthI : Nat → C3
  nthI k = go k topStepsI
    where
    go : Nat → List C3 → C3
    go _ [] = c3 junk junk junk junk junk
    go zero (c ∷ _) = c
    go (suc k) (_ ∷ cs′) = go k cs′











  -- topStepsI without step 7 (Λ on LbI): the chain breaks there.
  droppedI : List C3
  droppedI = d 0 topStepsI
    where
    d : Nat → List C3 → List C3
    d _ [] = []
    d 6 (_ ∷ cs′) = cs′
    d k (c ∷ cs′) = c ∷ d (suc k) cs′


