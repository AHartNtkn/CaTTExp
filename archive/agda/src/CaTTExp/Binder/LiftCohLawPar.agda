{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- (c″): the coh clause's inverse law, openly, through CylInv (ledger
-- S79; notes/catt-aesthetic-audit.md §3.7).
--
-- Over Γ0 := (A : ⋆, X : ⋆, x : A → X), with U := ∀(Y, y : A → Y).Y,
-- g := Λ_U(y) : A → U and π := π^U_{(X, x)} : U → X, the term
-- c := g ; π : A → X is a coherence on the entries (A, U, g, X, π).
-- Its comparison clause is the K₁ naturality cylinder (Binder/Cyl) with
-- the argument clauses U↑ := φ, g↑ := θ (LiftLamLawPar), π↑ := β⁻_φ at
-- (X, x); its reverse (Binder/CylRev) takes g↓ := θI, π↓ := β_φ. With
-- the edge laws
--
--   ι_g := LAWθI : θI ∗ θ ⇛ id (θI ∗ θ is already Des's dcomp(θI, θ))
--   ι_π := β's law β_φ ; β⁻_φ ⇛ id at (X, x)
--
-- CylInv's lawCyl gives c↓ ; c↑ ⇛ id. This connects CylInv to the
-- translation's coh clause on one instance, openly; `checks` are
-- evaluated by tools/agda-run/LiftCohLawRun.agda. The other law,
-- c↑ ; c↓ ⇛ id, is `checksR` below, through Binder/CylInvR with edge
-- laws LAWθ and β's other law. The closed form (two
-- closures) waits on step B like the other clauses.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLeg; kBeta; kBetaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK)
open import CaTTExp.Binder.BrepLamFun using (tyH; eqM; tg; cmp; comp3; d2r; okC3)
open import CaTTExp.Binder.BrepLamPar
import CaTTExp.Binder.LiftLamLawPar as LL
import CaTTExp.Binder.LiftForallLawPar as LFP
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.LiftCohLawPar where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.CylRev 𝕊 as CR
import CaTTExp.Binder.CylInv 𝕊 as CI
import CaTTExp.Binder.CylInvR 𝕊 as CIR
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; ty3; leaf; vc3)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CE
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

TθU : Ctx
TθU = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)

Γ0x : Ctx
Γ0x = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

I : Inst
I = record { n0 = 3 ; Γ0 = Γ0x ; Tθ = TθU ; TA = bnd (old (brep kAll pt)) 0 TθU ⟨⟩
           ; Γm = Γ0x ▸ ⋆ ▸ arr ⋆ (var 0) (var 3) ; σm = ⟨⟩ ,ₛ var 3 ,ₛ var 4
           ; σb = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ; Xb = bvar 0 0 ; Xm = var 3 }

open Inst I
module Θ = LL.LawΘ I (var 0) (bvar 0 1)
open Θ using (g; θ; θI; hc; LAWθI; WT)
open LFP.Law I using (φ)

A X x U : Tm
A = var 0
X = var 1
x = var 2
U = TA

σx : Sub
σx = ⟨⟩ ,ₛ X ,ₛ x

NX′ : Ty
NX′ = arr ⋆ U Xb

πv : Tm
πv = bnd (old (brep kLeg pt)) 0 TθU σb

πx βx βIx lawx : Tm
πx    = bnd (old (brep kLeg pt)) 0 TθU σx
βx    = bnd (old (brep kBeta pt))  0 (TθU ▸ tg ⋆ U ▸ tg NX′ πv) σx
βIx   = bnd (old (brep kBetaI pt)) 0 (TθU ▸ tg ⋆ U ▸ tg NX′ πv) σx
lawx  = bnd (law lawR pBeta pt)    0 (TθU ▸ tg ⋆ U ▸ tg NX′ πv) σx

-- c over the entries (A, U, g, X, π) as bvar 0 i, and its values.
c₀ c : Tm
c₀ = cmp (bvar 0 2) (arr ⋆ (bvar 0 0) (bvar 0 1)) (bvar 0 3) (bvar 0 4)
c  = cmp g (arr ⋆ A U) X πx

vals : Sub
vals = ⟨⟩ ,ₛ A ,ₛ U ,ₛ g ,ₛ X ,ₛ πx

sel : Nat → Bool
sel 1 = true
sel 2 = true
sel 4 = true
sel _ = false

thD thR : Nat → Tm
thD 1 = φ
thD 2 = θ
thD 4 = βIx
thD _ = var 0
thR 1 = φ
thR 2 = θI
thR 4 = βx
thR _ = var 0

D DR : Cy.Datum
D  = Cy.datum vals vals sel thD
DR = Cy.datum vals vals sel thR

-- The edge laws, in Des's form (dcomp(e↓, e↑) ⇛ id).
ιg : C3
ιg = LAWθI

la : Nat → Tm
la 2 = ct ιg
la 4 = lawx
la _ = var 0

c↑ c↓ lawC : Tm
c↑   = Cy.cyl D c₀
c↓   = CR.cylR DR c₀
lawC = CI.lawCyl D DR la c₀

AX : Ty
AX = arr ⋆ A X

-- Small checks by refl: c's value, the clauses' types.
_ : (opTm 0 vals c₀ ==Tm c)
  ∷ eqM (tyH Γ0 βIx) (arr (arr ⋆ U X) πx (cmp φ (arr ⋆ U U) X πx))
  ∷ eqM (tyH Γ0 βx) (arr (arr ⋆ U X) (cmp φ (arr ⋆ U U) X πx) πx)
  ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

okE : Ctx → Tm → Tm → C3 → Bool
okE Γ x′ y′ k = eqM (CE.tyE Γ (ct k)) (ty3 x′ y′ k)

-- c↑ : c ⇒ c and c↓ : c ⇒ c (A, X untouched), ι_g has the Des form, and
-- the law c↓ ; c↑ ⇛ id_c; then the law with ι_g replaced by θ's other
-- law, and with ι_π replaced by β's other law (both expected false).
checks : List Bool
checks =
    eqM (CE.tyE Γ0 c↑) (arr AX c c)
  ∷ eqM (CE.tyE Γ0 c↓) (arr AX c c)
  ∷ okE Γ0 A U ιg
  ∷ ((cs ιg ==Tm dcomp 1 (⟨⟩ ,ₛ A ,ₛ U) g hc θI g θ) ∧ (cu ιg ==Tm didc 1 (⟨⟩ ,ₛ A ,ₛ U) g))
  ∷ eqM (CE.tyE Γ0 lawC) (arr (arr AX c c) (dcomp 1 (⟨⟩ ,ₛ A ,ₛ X) c c c↓ c c↑) (didc 1 (⟨⟩ ,ₛ A ,ₛ X) c))
  ∷ isJustB (CE.tyE Γ0 (CI.lawCyl D DR la′ c₀))
  ∷ isJustB (CE.tyE Γ0 (CI.lawCyl D DR la″ c₀))
  ∷ []
  where
  isJustB : {B : Set} → Maybe B → Bool
  isJustB (just _) = true
  isJustB nothing  = false
  la′ : Nat → Tm
  la′ 2 = ct Θ.LAWθ
  la′ n = la n
  la″ : Nat → Tm
  la″ 4 = bnd (law lawL pBeta pt) 0 (TθU ▸ tg ⋆ U ▸ tg NX′ πv) σx
  la″ n = la n


------------------------------------------------------------------------
-- The other law, c↑ ; c↓ ⇛ id_c, through CylInvR, with edge laws
-- ι′_g := LAWθ : θ ∗ θI ⇛ id and ι′_π := β's other law β⁻_φ ; β_φ ⇛ id.

laR : Nat → Tm
laR 2 = ct Θ.LAWθ
laR 4 = bnd (law lawL pBeta pt) 0 (TθU ▸ tg ⋆ U ▸ tg NX′ πv) σx
laR _ = var 0

lawCR : Tm
lawCR = CIR.lawCylR D DR laR c₀

-- The law has exactly the type dcomp(c↑, c↓) ⇛ id_c; then, expected
-- false: the law at the swapped composite dcomp(c↓, c↑), and the law
-- with each edge law replaced by that edge's other law.
checksR : List Bool
checksR =
    eqM (CE.tyE Γ0 (ct Θ.LAWθ)) (arr (arr (arr ⋆ A U) hc hc) (dcomp 1 (⟨⟩ ,ₛ A ,ₛ U) hc g θ hc θI) (didc 1 (⟨⟩ ,ₛ A ,ₛ U) hc))
  ∷ eqM (CE.tyE Γ0 lawCR) (arr (arr AX c c) (dcomp 1 (⟨⟩ ,ₛ A ,ₛ X) c c c↑ c c↓) (didc 1 (⟨⟩ ,ₛ A ,ₛ X) c))
  ∷ eqM (CE.tyE Γ0 lawCR) (arr (arr AX c c) (dcomp 1 (⟨⟩ ,ₛ A ,ₛ X) c c c↓ c c↑) (didc 1 (⟨⟩ ,ₛ A ,ₛ X) c))
  ∷ isJustB (CE.tyE Γ0 (CIR.lawCylR D DR laR₂ c₀))
  ∷ isJustB (CE.tyE Γ0 (CIR.lawCylR D DR laR₄ c₀))
  ∷ []
  where
  isJustB : {B : Set} → Maybe B → Bool
  isJustB (just _) = true
  isJustB nothing  = false
  laR₂ laR₄ : Nat → Tm
  laR₂ 2 = ct LAWθI
  laR₂ n = laR n
  laR₄ 4 = lawx
  laR₄ n = laR n
