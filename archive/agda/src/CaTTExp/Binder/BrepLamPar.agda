------------------------------------------------------------------------
-- (c″) step A (ledger S79; notes/catt-aesthetic-audit.md §3.7):
-- CaTTExp.Binder.BrepLamFunGen's term builders (Λ respecting
-- composition and identities, transfer through η) for any one-sort ∀
-- at Φ = pt over a parameter context, not only ℕ over ε.
--
-- An `Inst` names the parameter context Γ0 (length n0), the ∀'s open
-- telescope Tθ (its entries bvar 0 j, the parameters var i), the ∀ TA,
-- the context Γm := Γ0 then the generic model, the model σm at Γm, the
-- model σb inside an index (bvar 0 j), and the result sort as bvar 0 j
-- (Xb) and at Γm (Xm). Bodies are written over the index (bvar 0 j);
-- `oTmP` opens them at Γm (bvar 0 j ↦ var (n0 + j)) and `clTmP`
-- closes back. Term builders only: the examples
-- (CaTTExp.Binder.LiftForallLawParExamples) check that at ℕ they give
-- exactly BrepLamFunGen's terms, and check the results at other ∀'s.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; kLeg; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK; one; idT)
import CaTTExp.Binder.Des as Des
import CaTTExp.Binder.BrepLamFun as LF
open LF using (tyH; eqM; v; junk; tg; linv; asC3; okC3; ccoh; cmp; H01; d2r; r2d; unitR; unitL;
               QD; QW; Ps1; comp3)
open import CaTTExp.Binder.BrepLamFunGen using (fromM)

module CaTTExp.Binder.BrepLamPar where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

record Inst : Set where
  field
    n0 : Nat
    Γ0 : Ctx
    Tθ : Ctx
    TA  : Tm
    Γm : Ctx
    σm : Sub
    σb : Sub
    Xb : Tm
    Xm : Tm

-- Open a body at depth d: the index entries bvar d j become var (n + j).
mutual
  oTyP : Nat → Nat → Ty → Ty
  oTyP n d ⋆           = ⋆
  oTyP n d (arr A s t) = arr (oTyP n d A) (oTmP n d s) (oTmP n d t)

  oTmP : Nat → Nat → Tm → Tm
  oTmP n d (var j)       = var j
  oTmP n d (bvar e j)    = if e ==ℕ d then var (n + j) else bvar e j
  oTmP n d (coh Q A σ)   = coh Q A (oSubP n d σ)
  oTmP n d (cst k)       = cst k
  oTmP n d (bnd b y Δ σ) = bnd b y (oTelP n (suc d) Δ) (oSubP n d σ)

  oTelP : Nat → Nat → Ctx → Ctx
  oTelP n d ε              = ε
  oTelP n d (Δ ▸[ ms ] A)  = oTelP n d Δ ▸[ ms ] oTyP n d A

  oSubP : Nat → Nat → Sub → Sub
  oSubP n d ⟨⟩       = ⟨⟩
  oSubP n d (σ ,ₛ t) = oSubP n d σ ,ₛ oTmP n d t

-- Close: var j with j ≥ n becomes bvar d (j ∸ n); parameters stay.
mutual
  clTyP : Nat → Nat → Ty → Ty
  clTyP n d ⋆           = ⋆
  clTyP n d (arr A s t) = arr (clTyP n d A) (clTmP n d s) (clTmP n d t)

  clTmP : Nat → Nat → Tm → Tm
  clTmP n d (var j)       = if j <ℕ n then var j else bvar d (j ∸ n)
  clTmP n d (bvar e j)    = bvar e j
  clTmP n d (coh Q A σ)   = coh Q A (clSubP n d σ)
  clTmP n d (cst k)       = cst k
  clTmP n d (bnd b y Δ σ) = bnd b y (clTelP n (suc d) Δ) (clSubP n d σ)

  clTelP : Nat → Nat → Ctx → Ctx
  clTelP n d ε              = ε
  clTelP n d (Δ ▸[ ms ] A)  = clTelP n d Δ ▸[ ms ] clTyP n d A

  clSubP : Nat → Nat → Sub → Sub
  clSubP n d ⟨⟩       = ⟨⟩
  clSubP n d (σ ,ₛ t) = clSubP n d σ ,ₛ clTmP n d t

module Gen (I : Inst) (W : Tm) where
  open Inst I

  A1 ON : Ty
  A1 = arr ⋆ W Xb
  ON = arr ⋆ W TA

  π : Tm
  π = bnd (old (brep kLeg pt)) 0 Tθ σm

  x y : Tm          -- the hom W → X at Γm
  x = W
  y = Xm

  xT yT : Tm        -- the hom W → TA at top level
  xT = W
  yT = TA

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
  fπ f = cmp f ON Xm π

  wh : Tm → Tm → Tm → Tm
  wh u f g = Cy.rwT 0 1 u (arr ON f g) Xm π

  srcη : Tm → Tm
  srcη f = go (tyH Γ0 (η1 f))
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
  βL  t = leaf (bet A1 t) (fπ (lam A1 t)) (oTmP n0 0 t)
  βIL t = leaf (betI A1 t) (oTmP n0 0 t) (fπ (lam A1 t))

  idL DL : Tm → Leaf
  idL t = leaf (didc 1 (⟨⟩ ,ₛ x ,ₛ y) (fπ (lam A1 t))) (fπ (lam A1 t)) (fπ (lam A1 t))
  DL  t = leaf (dcomp 1 (⟨⟩ ,ₛ x ,ₛ y) (fπ (lam A1 t)) (oTmP n0 0 t) (bet A1 t) (fπ (lam A1 t)) (betI A1 t))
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
    Λ3′   = asC3 Γ0 (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ W ▸ tg (clTyP n0 0 (ty3 x y Φ′)) (clTmP n0 0 (ct Φ′))) ⟨⟩)
    ηA′   = asC3 Γ0 (η2I (arr ON f₀ f₁) A)
    ηB′   = asC3 Γ0 (η2 (arr ON f₀ f₁) B)
    law0  = asC3 Γ0 (lawη lawL f₀)
    linv0 = asC3 Γ0 (linv (fromM (tyH Γ0 (lawη lawL f₀))) (lawη lawL f₀))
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
    lα   = leaf (oTmP n0 0 α) (oTmP n0 0 a) (oTmP n0 0 b)
    lα′  = leaf (oTmP n0 0 α′) (oTmP n0 0 b) (oTmP n0 0 c)
    lαα  = leaf (oTmP n0 0 αα) (oTmP n0 0 a) (oTmP n0 0 c)

    Bα Bα′ BααI : C3
    Bα   = asC3 Γm (bet Tα α)
    Bα′  = asC3 Γm (bet Tα′ α′)
    BααI = asC3 Γm (betI Tαα αα)

    distr : C3
    distr = ccoh QD (arr (arr ⋆ (v 0) (v 7)) (pπ (v 2)) (pπ (v 5))) e₁ e₂
              (⟨⟩ ,ₛ W ,ₛ TA ,ₛ Λa ,ₛ Λb ,ₛ Λα ,ₛ Λc ,ₛ Λα′ ,ₛ Xm ,ₛ π)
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
      go′ (s ∷ ss) = okC3 Γ0 xT yT s ∷ go′ ss

    -- F has type Λα ∗ Λα′ ⇛ Λ(α ∗ α′) between Λa ⇒ Λc.
    okF : Bool
    okF = okC3 Γ0 xT yT F ∧ (cs F ==Tm A2) ∧ (cu F ==Tm Λαα) ∧ (h0 F ==Tm Λa) ∧ (h1 F ==Tm Λc)

  ----------------------------------------------------------------------
  -- Identities, for a body a.

  module Id (a : Tm) where
    TId : Ty
    TId = arr A1 a a

    ida Λa idA idΛ : Tm
    ida = didc 1 (⟨⟩ ,ₛ W ,ₛ Xb) a
    Λa  = lam A1 a
    idA = lam TId ida
    idΛ = didc 1 (⟨⟩ ,ₛ xT ,ₛ yT) Λa

    lβa lβIa lida lDa lWid lidO : Leaf
    lβa  = βL a
    lβIa = βIL a
    lida = idL a
    lDa  = DL a
    lWid = leaf (wh idA Λa Λa) (fπ Λa) (fπ Λa)
    lidO = leaf (oTmP n0 0 ida) (oTmP n0 0 a) (oTmP n0 0 a)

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
              (⟨⟩ ,ₛ W ,ₛ TA ,ₛ Λa ,ₛ Xm ,ₛ π)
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
      go′ (s ∷ ss) = okC3 Γ0 xT yT s ∷ go′ ss

    okF : Bool
    okF = okC3 Γ0 xT yT F ∧ (cs F ==Tm idA) ∧ (cu F ==Tm idΛ) ∧ (h0 F ==Tm Λa) ∧ (h1 F ==Tm Λa)

