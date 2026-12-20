------------------------------------------------------------------------
-- The constructions of CaTTExp.Binder.BrepLamFun, generic in the
-- weight W and the bodies (ledger S79 (c″); audit §3.7): for any closed
-- weight W (assumed closed, not checked) and 2-cell bodies α : a ⇒ b, α′ : b ⇒ c (maps W → X over
-- ℕ's telescope, written with its entries as bvar 0 j), the term
-- builders
--
--   comp3F : Λα ∗₁ Λα′ ⇛ Λ(α ∗₁ α′)      (BrepLamFun's F)
--   idF    : Λ(id_a) ⇛ id_{Λa}           (BrepLamFun's FI)
--
-- by the same steps. Term builders only: nothing is proved for all
-- inputs; the certified checker checks each instance. Checked here:
-- at BrepLamFun's bodies (W := ⊤) they give exactly F and FI, and at
-- bodies of the same unitor shape over W := ℕ with z := π_v, the leg
-- at the variable model (maps ℕ → X, as in the ∀ clause) every step and the composites check.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; kLeg; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK; Γm; σm; Tθ; ℕ; X; one; πat; idT)
import CaTTExp.Binder.Des as Des
import CaTTExp.Binder.BrepLamFun as LF
open LF using (tyH; eqM; v; junk; tg; linv; asC3; okC3; ccoh; cmp; H01; d2r; r2d; unitR; unitL;
               QD; QW; Ps1; clTy; clTm; comp3)

module CaTTExp.Binder.BrepLamFunGen where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

fromM : Maybe Ty → Ty
fromM (just T) = T
fromM nothing  = ⋆

-- Open a body: ℕ's entries bvar d j become the variables var j of Γm.
mutual
  oTy : Nat → Ty → Ty
  oTy d ⋆           = ⋆
  oTy d (arr A s t) = arr (oTy d A) (oTm d s) (oTm d t)

  oTm : Nat → Tm → Tm
  oTm d (var j)       = var j
  oTm d (bvar e j)    = if e ==ℕ d then var j else bvar e j
  oTm d (coh Q A σ)   = coh Q A (oSub d σ)
  oTm d (cst k)       = cst k
  oTm d (bnd b y Δ σ) = bnd b y (oTel (suc d) Δ) (oSub d σ)

  oTel : Nat → Ctx → Ctx
  oTel d ε              = ε
  oTel d (Δ ▸[ ms ] A)  = oTel d Δ ▸[ ms ] oTy d A

  oSub : Nat → Sub → Sub
  oSub d ⟨⟩       = ⟨⟩
  oSub d (σ ,ₛ t) = oSub d σ ,ₛ oTm d t

module Gen (W : Tm) where

  A1 ON : Ty
  A1 = arr ⋆ W X
  ON = arr ⋆ W ℕ

  π : Tm
  π = πat σm

  x y : Tm          -- the hom W → X at Γm
  x = W
  y = v 0

  xT yT : Tm        -- the hom W → ℕ at top level
  xT = W
  yT = ℕ

  lam : Ty → Tm → Tm
  lam A t = bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg A t) ⟨⟩

  bet betI : Ty → Tm → Tm
  bet  A t = bnd (old (brep kBeta pt))  0 (Tθ ▸ tg ⋆ W ▸ tg A t) σm
  betI A t = bnd (old (brep kBetaI pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg A t) σm

  lawβ : LawSide → Ty → Tm → Tm
  lawβ s A t = bnd (law s pBeta pt) 0 (Tθ ▸ tg ⋆ W ▸ tg A t) σm

  η1 η1I : Tm → Tm
  η1  f = bnd (old (brep kEta pt))  0 (Tθ ▸ tg ⋆ W ▸ tg ON f) ⟨⟩
  η1I f = bnd (old (brep kEtaI pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg ON f) ⟨⟩

  lawη : LawSide → Tm → Tm
  lawη s f = bnd (law s pEta pt) 0 (Tθ ▸ tg ⋆ W ▸ tg ON f) ⟨⟩

  η2 η2I : Ty → Tm → Tm
  η2  G γ = bnd (old (brep kEta pt))  0 (Tθ ▸ tg ⋆ W ▸ tg G γ) ⟨⟩
  η2I G γ = bnd (old (brep kEtaI pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg G γ) ⟨⟩

  fπ : Tm → Tm
  fπ f = cmp f ON (v 0) π

  wh : Tm → Tm → Tm → Tm
  wh u f g = Cy.rwT 0 1 u (arr ON f g) (v 0) π

  srcη : Tm → Tm
  srcη f = go (tyH ε (η1 f))
    where
    go : Maybe Ty → Tm
    go (just (arr _ s _)) = s
    go _                  = junk

  g : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  g = gstep x y

  cs′ : List Leaf → E → E → C3
  cs′ = cstep x y

  gT : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
  gT = gstep xT yT

  csT : List Leaf → E → E → C3
  csT = cstep xT yT

  -- Leaves at Γm for a map body t.
  βL βIL : Tm → Leaf
  βL  t = leaf (bet A1 t) (fπ (lam A1 t)) (oTm 0 t)
  βIL t = leaf (betI A1 t) (oTm 0 t) (fπ (lam A1 t))

  idL DL : Tm → Leaf
  idL t = leaf (didc 1 (⟨⟩ ,ₛ x ,ₛ y) (fπ (lam A1 t))) (fπ (lam A1 t)) (fπ (lam A1 t))
  DL  t = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) (fπ (lam A1 t)) (oTm 0 t) (bet A1 t) (fπ (lam A1 t)) (betI A1 t))
               (fπ (lam A1 t)) (fπ (lam A1 t))

  lawR′ linvR′ : Tm → C3
  lawR′  t = asC3 Γm (lawβ lawR A1 t)
  linvR′ t = asC3 Γm (linv (fromM (tyH Γm (lawβ lawR A1 t))) (lawβ lawR A1 t))

  -- Transfer through η (as BrepLamFun.transfer, at W).
  transfer : Tm → Tm → Tm → Tm → C3 → List C3
  transfer A B f₀ f₁ Φ′ =
      unitL 1 (lf 0) (vR (lf 0) (lf 1)) (uA ∷ []) xT yT true
    ∷ gT (uid ∷ uA ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) linv0 (uD ∷ uA ∷ []) (vR (lf 0) (lf 1))
    ∷ gT (uD ∷ uA ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) (d2r uηI uη xT yT) (uηI ∷ uη ∷ uA ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2))
    ∷ csT (uηI ∷ uη ∷ uA ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (vL (lf 0) (vL (lf 1) (lf 2)))
    ∷ gT (uηI ∷ uη ∷ uA ∷ []) (vL (lf 0) (vL (lf 1) (lf 2))) (R′ ∷ []) ηA′ (uηI ∷ uΛA ∷ uη₁ ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
    ∷ gT (uηI ∷ uΛA ∷ uη₁ ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ L′ ∷ []) Λ3′ (uηI ∷ uΛB ∷ uη₁ ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
    ∷ gT (uηI ∷ uΛB ∷ uη₁ ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ []) ηB′ (uηI ∷ uη ∷ uB ∷ []) (vL (lf 0) (vL (lf 1) (lf 2)))
    ∷ csT (uηI ∷ uη ∷ uB ∷ []) (vL (lf 0) (vL (lf 1) (lf 2))) (vR (vR (lf 0) (lf 1)) (lf 2))
    ∷ gT (uηI ∷ uη ∷ uB ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) (r2d uηI uη xT yT) (uD ∷ uB ∷ []) (vR (lf 0) (lf 1))
    ∷ gT (uD ∷ uB ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) law0 (uid ∷ uB ∷ []) (vR (lf 0) (lf 1))
    ∷ unitL 1 (lf 0) (vR (lf 0) (lf 1)) (uB ∷ []) xT yT false
    ∷ []
    where
    L₀ L₁ : Tm
    L₀ = srcη f₀
    L₁ = srcη f₁
    Λ3′ ηA′ ηB′ law0 linv0 : C3
    Λ3′   = asC3 ε (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg (clTy 0 (ty3 x y Φ′)) (clTm 0 (ct Φ′))) ⟨⟩)
    ηA′   = asC3 ε (η2I (arr ON f₀ f₁) A)
    ηB′   = asC3 ε (η2 (arr ON f₀ f₁) B)
    law0  = asC3 ε (lawη lawL f₀)
    linv0 = asC3 ε (linv (fromM (tyH ε (lawη lawL f₀))) (lawη lawL f₀))
    uA uB uηI uη uη₁ uΛA uΛB uid uD : Leaf
    uA  = leaf A f₀ f₁
    uB  = leaf B f₀ f₁
    uηI = leaf (η1I f₀) f₀ L₀
    uη  = leaf (η1 f₀) L₀ f₀
    uη₁ = leaf (η1 f₁) L₁ f₁
    uΛA = leaf (cs Λ3′) L₀ L₁
    uΛB = leaf (cu Λ3′) L₀ L₁
    uid = leaf (didc 1 (⟨⟩ ,ₛ xT ,ₛ yT) f₀) f₀ f₀
    uD  = leaf (dcomp 1 (⟨⟩ ,ₛ xT ,ₛ yT) f₀ L₀ (η1I f₀) f₀ (η1 f₀)) f₀ f₀

  ----------------------------------------------------------------------
  -- Composition, for bodies a, b, c and α : a ⇒ b, α′ : b ⇒ c.

  module Comp (a b c α α′ : Tm) where
    Tα Tα′ Tαα : Ty
    Tα  = arr A1 a b
    Tα′ = arr A1 b c
    Tαα = arr A1 a c

    αα : Tm
    αα = Cy.rwT 1 0 α Tα c α′

    Λa Λb Λc Λα Λα′ Λαα A2 : Tm
    Λa  = lam A1 a
    Λb  = lam A1 b
    Λc  = lam A1 c
    Λα  = lam Tα α
    Λα′ = lam Tα′ α′
    Λαα = lam Tαα αα
    A2  = Cy.rwT 1 0 Λα (arr ON Λa Λb) Λc Λα′

    lWα lWα′ lWαα lα lα′ lαα : Leaf
    lWα  = leaf (wh Λα Λa Λb) (fπ Λa) (fπ Λb)
    lWα′ = leaf (wh Λα′ Λb Λc) (fπ Λb) (fπ Λc)
    lWαα = leaf (wh Λαα Λa Λc) (fπ Λa) (fπ Λc)
    lα   = leaf (oTm 0 α) (oTm 0 a) (oTm 0 b)
    lα′  = leaf (oTm 0 α′) (oTm 0 b) (oTm 0 c)
    lαα  = leaf (oTm 0 αα) (oTm 0 a) (oTm 0 c)

    Bα Bα′ BααI : C3
    Bα   = asC3 Γm (bet Tα α)
    Bα′  = asC3 Γm (bet Tα′ α′)
    BααI = asC3 Γm (betI Tαα αα)

    distr : C3
    distr = ccoh QD (arr (arr ⋆ (v 0) (v 7)) (pπ (v 2)) (pπ (v 5))) e₁ e₂
              (⟨⟩ ,ₛ W ,ₛ ℕ ,ₛ Λa ,ₛ Λb ,ₛ Λα ,ₛ Λc ,ₛ Λα′ ,ₛ v 0 ,ₛ π)
      where
      pπ : Tm → Tm
      pπ f = cmp f H01 (v 7) (v 8)
      pw : Tm → Tm → Tm → Tm
      pw u f h = Cy.rwT 0 1 u (arr H01 f h) (v 7) (v 8)
      e₁ e₂ : Tm
      e₁ = pw (Cy.rwT 1 0 (v 4) (arr H01 (v 2) (v 3)) (v 5) (v 6)) (v 2) (v 5)
      e₂ = Cy.rwT 1 0 (pw (v 4) (v 2) (v 3)) (arr (arr ⋆ (v 0) (v 7)) (pπ (v 2)) (pπ (v 3))) (pπ (v 5)) (pw (v 6) (v 3) (v 5))

    lβa lβb lβc lβIc lidc lDc : Leaf
    lβa  = βL a
    lβb  = βL b
    lβc  = βL c
    lβIc = βIL c
    lidc = idL c
    lDc  = DL c

    steps : List C3
    steps =
        distr
      ∷ unitR 2 (vR (lf 0) (lf 1)) (vL (vR (lf 0) (lf 1)) (lf 2)) (lWα ∷ lWα′ ∷ []) x y true
      ∷ g (lWα ∷ lWα′ ∷ lidc ∷ []) (vL (vR (lf 0) (lf 1)) (lf 2)) (R′ ∷ []) (linvR′ c) (lWα ∷ lWα′ ∷ lDc ∷ []) (vL (vR (lf 0) (lf 1)) (lf 2))
      ∷ g (lWα ∷ lWα′ ∷ lDc ∷ []) (vL (vR (lf 0) (lf 1)) (lf 2)) (R′ ∷ []) (d2r lβc lβIc x y)
          (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vL (vR (lf 0) (lf 1)) (vR (lf 2) (lf 3)))
      ∷ cs′ (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vL (vR (lf 0) (lf 1)) (vR (lf 2) (lf 3))) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3))
      ∷ g (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3)) (L′ ∷ R′ ∷ []) Bα′
          (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vL (lf 0) (vL (lf 1) (lf 2))) (lf 3))
      ∷ cs′ (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vL (lf 0) (vL (lf 1) (lf 2))) (lf 3)) (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3))
      ∷ g (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3)) (L′ ∷ L′ ∷ []) Bα
          (lβa ∷ lα ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vL (lf 0) (lf 1)) (lf 2)) (lf 3))
      ∷ cs′ (lβa ∷ lα ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vL (lf 0) (lf 1)) (lf 2)) (lf 3)) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3))
      ∷ g (lβa ∷ lαα ∷ lβIc ∷ []) (vR (vL (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) BααI (lWαα ∷ lβc ∷ lβIc ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2))
      ∷ cs′ (lWαα ∷ lβc ∷ lβIc ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (vL (lf 0) (vR (lf 1) (lf 2)))
      ∷ g (lWαα ∷ lβc ∷ lβIc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ []) (r2d lβc lβIc x y)
          (lWαα ∷ lDc ∷ []) (vL (lf 0) (lf 1))
      ∷ g (lWαα ∷ lDc ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) (lawR′ c) (lWαα ∷ lidc ∷ []) (vL (lf 0) (lf 1))
      ∷ unitR 1 (lf 0) (vL (lf 0) (lf 1)) (lWαα ∷ []) x y false
      ∷ []

    Φ F : C3
    Φ = comp3 x y steps
    F = comp3 xT yT (transfer A2 Λαα Λa Λc Φ)

    okSteps : List Bool
    okSteps = go steps ++ go′ (transfer A2 Λαα Λa Λc Φ)
      where
      go go′ : List C3 → List Bool
      go []        = []
      go (s ∷ ss)  = okC3 Γm x y s ∷ go ss
      go′ []       = []
      go′ (s ∷ ss) = okC3 ε xT yT s ∷ go′ ss

    -- F has type Λα ∗ Λα′ ⇛ Λ(α ∗ α′) between Λa ⇒ Λc.
    okF : Bool
    okF = okC3 ε xT yT F ∧ (cs F ==Tm A2) ∧ (cu F ==Tm Λαα) ∧ (h0 F ==Tm Λa) ∧ (h1 F ==Tm Λc)

  ----------------------------------------------------------------------
  -- Identities, for a body a.

  module Id (a : Tm) where
    TId : Ty
    TId = arr A1 a a

    ida Λa idA idΛ : Tm
    ida = didc 1 (⟨⟩ ,ₛ W ,ₛ X) a
    Λa  = lam A1 a
    idA = lam TId ida
    idΛ = didc 1 (⟨⟩ ,ₛ xT ,ₛ yT) Λa

    lβa lβIa lida lDa lWid lidO : Leaf
    lβa  = βL a
    lβIa = βIL a
    lida = idL a
    lDa  = DL a
    lWid = leaf (wh idA Λa Λa) (fπ Λa) (fπ Λa)
    lidO = leaf (oTm 0 ida) (oTm 0 a) (oTm 0 a)

    Bid : C3
    Bid = asC3 Γm (bet TId ida)

    midDel : C3
    midDel = ccoh (Qn 2) (arr H01 (v 2) (v 5)) e₁ e₂ (actSub x y (lβa ∷ lβIa ∷ []))
      where
      pl : List Leaf
      pl = leaf (v 4) (v 2) (v 3) ∷ leaf (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 3)) (v 3) (v 3) ∷ leaf (v 6) (v 3) (v 5) ∷ []
      e₁ e₂ : Tm
      e₁ = trm (ev (v 0) (v 1) pl (vR (vL (lf 0) (lf 1)) (lf 2)))
      e₂ = trm (ev (v 0) (v 1) (varLeaves 2) (vR (lf 0) (lf 1)))

    whIdR : C3
    whIdR = ccoh QW (arr (arr ⋆ (v 0) (v 3)) (pπ (v 2)) (pπ (v 2)))
              (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (pπ (v 2)))
              (Cy.rwT 0 1 (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 2)) (arr H01 (v 2) (v 2)) (v 3) (v 4))
              (⟨⟩ ,ₛ W ,ₛ ℕ ,ₛ Λa ,ₛ v 0 ,ₛ π)
      where
      pπ : Tm → Tm
      pπ f = cmp f H01 (v 3) (v 4)

    steps : List C3
    steps =
        unitR 1 (lf 0) (vL (lf 0) (lf 1)) (lWid ∷ []) x y true
      ∷ g (lWid ∷ lida ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) (linvR′ a) (lWid ∷ lDa ∷ []) (vL (lf 0) (lf 1))
      ∷ g (lWid ∷ lDa ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) (d2r lβa lβIa x y) (lWid ∷ lβa ∷ lβIa ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
      ∷ cs′ (lWid ∷ lβa ∷ lβIa ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (vR (vR (lf 0) (lf 1)) (lf 2))
      ∷ g (lWid ∷ lβa ∷ lβIa ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) Bid (lβa ∷ lidO ∷ lβIa ∷ []) (vR (vL (lf 0) (lf 1)) (lf 2))
      ∷ midDel
      ∷ g (lβa ∷ lβIa ∷ []) (vR (lf 0) (lf 1)) [] (r2d lβa lβIa x y) (lDa ∷ []) (lf 0)
      ∷ g (lDa ∷ []) (lf 0) [] (lawR′ a) (lida ∷ []) (lf 0)
      ∷ whIdR
      ∷ []

    Φ F : C3
    Φ = comp3 x y steps
    F = comp3 xT yT (transfer idA idΛ Λa Λa Φ)

    okSteps : List Bool
    okSteps = go steps ++ go′ (transfer idA idΛ Λa Λa Φ)
      where
      go go′ : List C3 → List Bool
      go []        = []
      go (s ∷ ss)  = okC3 Γm x y s ∷ go ss
      go′ []       = []
      go′ (s ∷ ss) = okC3 ε xT yT s ∷ go′ ss

    okF : Bool
    okF = okC3 ε xT yT F ∧ (cs F ==Tm idA) ∧ (cu F ==Tm idΛ) ∧ (h0 F ==Tm Λa) ∧ (h1 F ==Tm Λa)

------------------------------------------------------------------------
-- Check 1: at BrepLamFun's bodies, exactly F and FI.

module G1 = Gen one
module C1 = G1.Comp LF.TB.a LF.TB.b LF.TB.c LF.TB.α LF.TB.α′
module I1 = G1.Id LF.TB.a

_ : (ct C1.F ==Tm ct LF.F) ∷ (ct I1.F ==Tm ct LF.FI) ∷ C1.okF ∷ I1.okF ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Check 2: the same unitor shape over W := ℕ, with the leg π_v of ℕ at the
-- variable model (a binder occurrence inside the body): a := π_v ; id_X,
-- b := π_v, c := id_ℕ ; π_v, α, α′ the unitors.

πv : Tm
πv = bnd (old (brep kLeg pt)) 0 Tθ (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2)

NX : Ty
NX = arr ⋆ ℕ X

a₂ b₂ c₂ α₂ α′₂ : Tm
a₂  = cmp πv NX X (idT X)
b₂  = πv
c₂  = cmp (idT ℕ) (arr ⋆ ℕ ℕ) X πv
α₂  = coh Ps1 (arr H01 (cmp (v 2) H01 (v 1) (idT (v 1))) (v 2)) (⟨⟩ ,ₛ ℕ ,ₛ X ,ₛ πv)
α′₂ = coh Ps1 (arr H01 (v 2) (cmp (idT (v 0)) (arr ⋆ (v 0) (v 0)) (v 1) (v 2))) (⟨⟩ ,ₛ ℕ ,ₛ X ,ₛ πv)

module G2 = Gen ℕ
module C2 = G2.Comp a₂ b₂ c₂ α₂ α′₂
module I2 = G2.Id a₂

_ : C2.okSteps ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true
                ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : I2.okSteps ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true
                ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : C2.okF ∷ I2.okF ∷ [] ≡ true ∷ true ∷ []
_ = refl
