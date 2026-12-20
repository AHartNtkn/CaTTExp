{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- (c″): the inverse law cmp ∗ cmpI ⇛ id_{φ;φ} of the ∀-clause
-- comparison, openly at ℕ (ledger S79; notes/catt-aesthetic-audit.md
-- §3.7). The pieces (cmp, cmpI, the body law Lb) are in
-- CaTTExp.Binder.LiftForallLawNat; this module assembles the 3-cell
-- (split off so each check runs in bounded memory).
--
-- Steps 1–5 and 9–12 are checked here by refl. Steps 6–8 and the
-- whole 3-cell are too large for refl (step 6, Λ respecting composition
-- at these bodies, exceeds 14 GB); `checks` below lists them with the
-- certified checker with erased derivations (CaTTExp.Binder.CheckErased
-- under the head mark judgment), evaluated by the compiled run
-- tools/agda-run/LiftForallLawRun.agda.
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

module CaTTExp.Binder.LiftForallLawNatTop where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CE
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

------------------------------------------------------------------------
-- The law cmp ∗ cmpI ⇛ id_{φ;φ}, top level, hom ℕ → ℕ.

module CmF = G.Comp aT bT aT αT αIT
module IF = G.Id aT

ΛL : C3            -- Λ on the body law
ΛL = asC3 ε (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ ℕ ▸ tg (clTy 0 (ty3 x y Lb)) (clTm 0 (ct Lb))) ⟨⟩)

t1 t2 t3 t4 t5 t6 : Leaf
t1 = leaf (G.η1I φφ) φφ Λa
t2 = leaf Λα Λa Λb
t3 = leaf (G.η1 idN) Λb idN
t4 = leaf (G.η1I idN) idN Λb
t5 = leaf ΛαI Λb Λa
t6 = leaf (G.η1 φφ) Λa φφ

idT′ : Tm → Leaf
idT′ f = leaf (didc 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) f) f f

lD34 lD16 : Leaf
lD34 = leaf (dcomp 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) Λb idN (G.η1 idN) Λb (G.η1I idN)) Λb Λb
lD16 = leaf (dcomp 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) φφ Λa (G.η1I φφ) φφ (G.η1 φφ)) φφ φφ

lawηR lawηL : C3
lawηR = asC3 ε (G.lawη lawR idN)
lawηL = asC3 ε (G.lawη lawL φφ)

gT : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
gT = gstep ℕ ℕ

csT : List Leaf → E → E → C3
csT = cstep ℕ ℕ

topSteps : List C3
topSteps =
    csT (t1 ∷ t2 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ []) (vR sh3 (shE 3 sh3)) (shapeMid 2 2 (M2 2))
  ∷ gT (t1 ∷ t2 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 2 (M2 2)) (pathMid 2) (r2d t3 t4 ℕ ℕ) (t1 ∷ t2 ∷ lD34 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2))
  ∷ gT (t1 ∷ t2 ∷ lD34 ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2)) (pathMid 2) lawηR (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2))
  ∷ csT (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 2 1 (M1 2)) (shapeMid 1 3 (M3 1))
  ∷ gT (t1 ∷ t2 ∷ idT′ Λb ∷ t5 ∷ t6 ∷ []) (shapeMid 1 3 (M3 1)) (pathMid 1) (midDelAt ℕ ℕ t2 t5) (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (shapeMid 1 2 (M2 1))
  ∷ gT (t1 ∷ t2 ∷ t5 ∷ t6 ∷ []) (shapeMid 1 2 (M2 1)) (pathMid 1) CmF.F (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ gT (t1 ∷ leaf CmF.Λαα Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) ΛL (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ gT (t1 ∷ leaf IF.idA Λa Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (pathMid 1) IF.F (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1))
  ∷ csT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 1 1 (M1 1)) (shapeMid 0 3 (M3 0))
  ∷ gT (t1 ∷ idT′ Λa ∷ t6 ∷ []) (shapeMid 0 3 (M3 0)) [] (midDelAt ℕ ℕ t1 t6) (t1 ∷ t6 ∷ []) (M2 0)
  ∷ gT (t1 ∷ t6 ∷ []) (M2 0) [] (r2d t1 t6 ℕ ℕ) (lD16 ∷ []) (lf 0)
  ∷ gT (lD16 ∷ []) (lf 0) [] lawηL (idT′ φφ ∷ []) (lf 0)
  ∷ []

LAW : C3
LAW = comp3 ℕ ℕ topSteps

-- Each step separately (step k of topSteps).
nth : Nat → List C3 → C3
nth _ [] = c3 junk junk junk junk junk
nth zero (c ∷ _) = c
nth (suc k) (_ ∷ cs′) = nth k cs′

lenC : List C3 → Nat
lenC [] = zero
lenC (_ ∷ cs′) = suc (lenC cs′)

_ : lenC topSteps ≡ 12
_ = refl

-- topSteps without step 7 (Λ on the body law): the chain breaks there.
dropped : List C3
dropped = d 0 topSteps
  where
  d : Nat → List C3 → List C3
  d _ [] = []
  d 6 (_ ∷ cs′) = cs′
  d k (c ∷ cs′) = c ∷ d (suc k) cs′

isJust : {A : Set} → Maybe A → Bool
isJust (just _) = true
isJust nothing  = false

okStep : Nat → Bool
okStep k = okC3 ε ℕ ℕ (nth k topSteps)

_ : okStep 0 ≡ true
_ = refl

_ : okStep 1 ≡ true
_ = refl

_ : okStep 2 ≡ true
_ = refl

_ : okStep 3 ≡ true
_ = refl

_ : okStep 4 ≡ true
_ = refl

_ : okStep 8 ≡ true
_ = refl

_ : okStep 9 ≡ true
_ = refl

_ : okStep 10 ≡ true
_ = refl

_ : okStep 11 ≡ true
_ = refl

-- The erased-derivation checker (same rules, derivations erased in
-- compiled code); a `true` from okE carries a derivation (CE.tyE-sound).
okE : Ctx → Tm → Tm → C3 → Bool
okE Γ x′ y′ c = eqM (CE.tyE Γ (ct c)) (ty3 x′ y′ c)

-- Steps 6, 7, 8 (Λ respects composition, Λ on the body law, Λ respects
-- identities), then LAW : cmp ∗ cmpI ⇛ id_{φ;φ} with its boundaries,
-- then two negatives (expected false): the swapped type, and the chain
-- with step 7 dropped, which the checker itself must reject.
checks : List Bool
checks =
    okE ε ℕ ℕ (nth 5 topSteps)
  ∷ okE ε ℕ ℕ (nth 6 topSteps)
  ∷ okE ε ℕ ℕ (nth 7 topSteps)
  ∷ okE ε ℕ ℕ LAW
  ∷ (cs LAW ==Tm trm (ev ℕ ℕ (cmpLeaves ++ cmpILeaves) (vR sh3 (shE 3 sh3))))
  ∷ (cu LAW ==Tm didc 1 (⟨⟩ ,ₛ ℕ ,ₛ ℕ) φφ) ∷ (h0 LAW ==Tm φφ) ∷ (h1 LAW ==Tm φφ)
  ∷ eqM (CE.tyE ε (ct LAW)) (ty3 ℕ ℕ (c3 (ct LAW) (cu LAW) (cs LAW) (h0 LAW) (h1 LAW)))
  ∷ isJust (CE.tyE ε (ct (comp3 ℕ ℕ dropped)))
  ∷ []
