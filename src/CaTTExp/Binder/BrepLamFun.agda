------------------------------------------------------------------------
-- Λ on cells respects vertical composition, derived (ledger S79 (c″);
-- notes/catt-aesthetic-audit.md §3.7), at ℕ in BREP + BrepCoh.
--
-- For 2-cell bodies α : a ⇒ b, α′ : b ⇒ c (maps one → X over the
-- generic model of ℕ), a 3-cell
--
--   F : Λα ∗₁ Λα′ ⇛ Λ(α ∗₁ α′)          (2-cells Λa ⇒ Λc : one → ℕ)
--
-- built from existing formers only, by transfer through η:
--
--   * Φ : (Λα ∗₁ Λα′) ▹ π ⇛ Λ(α ∗₁ α′) ▹ π, at the model (X, z, s) of
--     Γm: distribute the whisker, then β on the cells α, α′ (BREP's
--     cylinders (Λα ▹ π) ∗₁ β_b ⇛ β_a ∗₁ α), β's law (and its (DES)
--     inverse) to cancel β_b, reaching β_a ∗₁ (α ∗₁ α′) ∗₁ β⁻_c; the
--     same normal form from Λ(α ∗₁ α′) ▹ π by β on α ∗₁ α′;
--   * F: insert η⁻ ∗₁ η (η's law, its (DES) inverse), η on the 2-cell
--     Λα ∗₁ Λα′ (reversed), Λ on the 3-cell body Φ (closed over the
--     model), η on the 2-cell Λ(α ∗₁ α′), η's law.
--
-- Every step is a coherence or a given cell whiskered into place
-- (CaTTExp.Binder.Paste3); the certified checker (head mark judgment
-- at cohInv?, needed by the (DES) inverses) checks each step and the
-- composites. Example bodies: a := z ; id_X, b := z, c := id_⊤ ; z,
-- α, α′ the unitor coherences.
--
-- Identities (2026-12-19): FI : Λ(id_a) ⇛ id_{Λa}, by the same
-- transfer (`transfer`, which applied to Φ gives exactly F), from
-- ΦI : Λ(id_a) ▹ π ⇛ id_{Λa} ▹ π (β on the identity cell, β's law and
-- its (DES) inverse, coherences deleting an identity and turning a
-- whiskered identity into an identity).
--
-- One instance each, not a general proof; the reverse 3-cells are not
-- built here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK; Γm; σm; Tθ; ℕ; X; one; πat; idT)
open import CaTTExp.Binder.Des using (DesF; des; linvK)
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepLamFun where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckWith 𝕊 cattSide headMark as H
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; vc3; ev; trm; ty3; Qn; gIx; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

tyH : Ctx → Tm → Maybe Ty
tyH Γ t = H.infer Γ t >>= λ r → just (fst r)

eqM : Maybe Ty → Ty → Bool
eqM (just A) B = A ==Ty B
eqM nothing  _ = false

v : Nat → Tm
v = var

junk : Tm
junk = coh ε ⋆ ⟨⟩

tg : Ty → Tm → Ty
tg A t = arr A t t

sph : Ty → Sub
sph ⋆           = ⟨⟩
sph (arr A s t) = sph A ,ₛ s ,ₛ t

dimT : Ty → Nat
dimT ⋆           = 0
dimT (arr A _ _) = suc (dimT A)

-- (DES)'s left inverse of a cell t : A.
linv : Ty → Tm → Tm
linv A t = bnd (dz (des linvK (dimT A))) 0 ε (sph A ,ₛ t)

-- A 3-cell with its boundary read off its type.
asC3 : Ctx → Tm → C3
asC3 Γ t = go (tyH Γ t)
  where
  go : Maybe Ty → C3
  go (just (arr (arr (arr ⋆ _ _) g₀ g₁) s u)) = c3 t s u g₀ g₁
  go _                                         = c3 t junk junk junk junk

okC3 : Ctx → Tm → Tm → C3 → Bool
okC3 Γ x y c = eqM (tyH Γ (ct c)) (ty3 x y c)

-- A coherence between two pure composites over a pasting context Q
-- (base the hom-type in Q), at γ.
ccoh : Ctx → Ty → Tm → Tm → Sub → C3
ccoh Q (arr (arr ⋆ x y) g₀ g₁) e₁ e₂ γ =
  c3 (coh Q (arr (arr (arr ⋆ x y) g₀ g₁) e₁ e₂) γ) (e₁ [ γ ]tm) (e₂ [ γ ]tm) (g₀ [ γ ]tm) (g₁ [ γ ]tm)
ccoh Q _ e₁ e₂ γ = c3 junk junk junk junk junk

------------------------------------------------------------------------
-- Pure composites used by the conversion coherences.

cmp : Tm → Ty → Tm → Tm → Tm
cmp f C z g = Cy.rwT 0 0 f C z g

H01 : Ty
H01 = arr ⋆ (v 0) (v 1)

-- Over Qn 2 = (x, y, g₀, g₁, u₁, g₂, u₂): (DES)'s composite and the
-- cylinders' vertical composite rwT 1 0.
dForm rForm : Tm
dForm = dcomp 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
rForm = Cy.rwT 1 0 (v 4) (arr H01 (v 2) (v 3)) (v 5) (v 6)

-- d2r: dcomp(u₁, u₂) ⇛ u₁ ∗ u₂ (rwT form), and back, at u₁, u₂.
d2r r2d : Leaf → Leaf → Tm → Tm → C3
d2r l₁ l₂ x y = ccoh (Qn 2) (arr H01 (v 2) (v 5)) dForm rForm (actSub x y (l₁ ∷ l₂ ∷ []))
r2d l₁ l₂ x y = ccoh (Qn 2) (arr H01 (v 2) (v 5)) rForm dForm (actSub x y (l₁ ∷ l₂ ∷ []))

-- Unit insertion / deletion at the right or left end of a chain of n
-- leaves: e (over n leaves) ⇛ e′ (over n + 1 leaves, the extra one the
-- identity on the last / first 1-cell).
idLeafR : Nat → Leaf
idLeafR n = leaf (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v (gIx n))) (v (gIx n)) (v (gIx n))

unitR : Nat → E → E → List Leaf → Tm → Tm → Bool → C3
unitR n e e′ ls x y ins =
  if ins then ccoh (Qn n) (arr H01 (v 2) (v (gIx n))) e₀ e₁ (actSub x y ls)
         else ccoh (Qn n) (arr H01 (v 2) (v (gIx n))) e₁ e₀ (actSub x y ls)
  where
  e₀ e₁ : Tm
  e₀ = trm (ev (v 0) (v 1) (varLeaves n) e)
  e₁ = trm (ev (v 0) (v 1) (varLeaves n ++ (idLeafR n ∷ [])) e′)

-- Left end: the identity on g₀ comes first; shapes over the leaves
-- (id, u₁, …, uₙ) are written with the identity as leaf 0.
idLeafL : Leaf
idLeafL = leaf (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 2)) (v 2) (v 2)

unitL : Nat → E → E → List Leaf → Tm → Tm → Bool → C3
unitL n e e′ ls x y ins =
  if ins then ccoh (Qn n) (arr H01 (v 2) (v (gIx n))) e₀ e₁ (actSub x y ls)
         else ccoh (Qn n) (arr H01 (v 2) (v (gIx n))) e₁ e₀ (actSub x y ls)
  where
  e₀ e₁ : Tm
  e₀ = trm (ev (v 0) (v 1) (varLeaves n) e)
  e₁ = trm (ev (v 0) (v 1) (idLeafL ∷ varLeaves n) e′)

------------------------------------------------------------------------
-- The bodies, over a model (Xt, zt): maps one → Xt and two unitors.

Ps1 : Ctx
Ps1 = ε ▸ ⋆ ▸ ⋆ ▸ H01

module Bod (Xt zt : Tm) where
  A1 : Ty
  A1 = arr ⋆ one Xt

  a b c : Tm
  a = cmp zt A1 Xt (idT Xt)
  b = zt
  c = cmp (idT one) (arr ⋆ one one) Xt zt

  α α′ αα : Tm
  α  = coh Ps1 (arr H01 (cmp (v 2) H01 (v 1) (idT (v 1))) (v 2)) (⟨⟩ ,ₛ one ,ₛ Xt ,ₛ zt)
  α′ = coh Ps1 (arr H01 (v 2) (cmp (idT (v 0)) (arr ⋆ (v 0) (v 0)) (v 1) (v 2))) (⟨⟩ ,ₛ one ,ₛ Xt ,ₛ zt)
  αα = Cy.rwT 1 0 α (arr A1 a b) c α′

  Tα Tα′ Tαα : Ty
  Tα   = arr A1 a b
  Tα′  = arr A1 b c
  Tαα  = arr A1 a c

module TB = Bod X (bvar 0 1)        -- in a telescope over Δℕ
module OB = Bod (v 0) (v 1)          -- at the model (X, z, s) of Γm

lam : Ty → Tm → Tm
lam A t = bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg A t) ⟨⟩

Λa Λb Λc Λα Λα′ Λαα : Tm
Λa   = lam TB.A1 TB.a
Λb   = lam TB.A1 TB.b
Λc   = lam TB.A1 TB.c
Λα   = lam TB.Tα TB.α
Λα′  = lam TB.Tα′ TB.α′
Λαα  = lam TB.Tαα TB.αα

------------------------------------------------------------------------
-- Φ at the model of Γm, hom one → X (= var 0).

xΦ yΦ : Tm
xΦ = one
yΦ = v 0

π : Tm
π = πat σm

ON : Ty
ON = arr ⋆ one ℕ

-- f ; π and the whisker u ▹ π (the cylinders' forms).
fπ : Tm → Tm
fπ f = cmp f ON (v 0) π

wh : Tm → Tm → Tm → Tm
wh u f g = Cy.rwT 0 1 u (arr ON f g) (v 0) π

bet betI : Ty → Tm → Tm
bet  A t = bnd (old (brep kBeta pt))  0 (Tθ ▸ tg ⋆ one ▸ tg A t) σm
betI A t = bnd (old (brep kBetaI pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg A t) σm

lawβ : LawSide → Ty → Tm → Tm
lawβ s A t = bnd (law s pBeta pt) 0 (Tθ ▸ tg ⋆ one ▸ tg A t) σm

-- Leaves.
lWα lWα′ lWαα lβb lβc lβIc lβa lα lα′ lαα lidc : Leaf
lWα   = leaf (wh Λα Λa Λb) (fπ Λa) (fπ Λb)
lWα′  = leaf (wh Λα′ Λb Λc) (fπ Λb) (fπ Λc)
lWαα  = leaf (wh Λαα Λa Λc) (fπ Λa) (fπ Λc)
lβa   = leaf (bet TB.A1 TB.a) (fπ Λa) OB.a
lβb   = leaf (bet TB.A1 TB.b) (fπ Λb) OB.b
lβc   = leaf (bet TB.A1 TB.c) (fπ Λc) OB.c
lβIc  = leaf (betI TB.A1 TB.c) OB.c (fπ Λc)
lα    = leaf OB.α OB.a OB.b
lα′   = leaf OB.α′ OB.b OB.c
lαα   = leaf OB.αα OB.a OB.c
lidc  = leaf (didc 1 (⟨⟩ ,ₛ xΦ ,ₛ yΦ) (fπ Λc)) (fπ Λc) (fπ Λc)

lDc : Leaf          -- dcomp(β_c, β⁻_c) as one leaf
lDc = leaf (dcomp 1 (⟨⟩ ,ₛ xΦ ,ₛ yΦ) (fπ Λc) OB.c (bet TB.A1 TB.c) (fπ Λc) (betI TB.A1 TB.c)) (fπ Λc) (fπ Λc)

-- The given 3-cells at Γm.
Bα Bα′ Bαα BααI linvC lawC : C3
Bα    = asC3 Γm (bet TB.Tα TB.α)
Bα′   = asC3 Γm (bet TB.Tα′ TB.α′)
Bαα   = asC3 Γm (bet TB.Tαα TB.αα)
BααI  = asC3 Γm (betI TB.Tαα TB.αα)
lawC  = asC3 Γm (lawβ lawR TB.A1 TB.c)
linvC = asC3 Γm (linv (fromMaybe ⋆ (tyH Γm (lawβ lawR TB.A1 TB.c))) (lawβ lawR TB.A1 TB.c))
  where
  fromMaybe : Ty → Maybe Ty → Ty
  fromMaybe d (just A) = A
  fromMaybe d nothing  = d

-- The whisker distributes: (u ∗ u′) ▹ π ⇛ (u ▹ π) ∗ (u′ ▹ π).
QD : Ctx
QD = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3) ▸ H01 ▸ arr H01 (v 3) (v 5) ▸ ⋆ ▸ arr ⋆ (v 1) (v 7)

distr : C3
distr = ccoh QD (arr (arr ⋆ (v 0) (v 7)) (pπ (v 2)) (pπ (v 5))) e₁ e₂
          (⟨⟩ ,ₛ one ,ₛ ℕ ,ₛ Λa ,ₛ Λb ,ₛ Λα ,ₛ Λc ,ₛ Λα′ ,ₛ v 0 ,ₛ π)
  where
  pπ : Tm → Tm
  pπ f = cmp f H01 (v 7) (v 8)
  pw : Tm → Tm → Tm → Tm
  pw u f g = Cy.rwT 0 1 u (arr H01 f g) (v 7) (v 8)
  e₁ e₂ : Tm
  e₁ = pw (Cy.rwT 1 0 (v 4) (arr H01 (v 2) (v 3)) (v 5) (v 6)) (v 2) (v 5)
  e₂ = Cy.rwT 1 0 (pw (v 4) (v 2) (v 3)) (arr (arr ⋆ (v 0) (v 7)) (pπ (v 2)) (pπ (v 3))) (pπ (v 5)) (pw (v 6) (v 3) (v 5))

g : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
g = gstep xΦ yΦ

cs′ : List Leaf → E → E → C3
cs′ = cstep xΦ yΦ

-- Path 1: (Λα ∗ Λα′) ▹ π ⇛ β_a ∗ (α ∗ α′) ∗ β⁻_c.
ch0 ch1 : List Leaf
ch0 = lWα ∷ lWα′ ∷ []
ch1 = lWα ∷ lWα′ ∷ lidc ∷ []

path1 : List C3
path1 =
    distr
  ∷ unitR 2 (vR (lf 0) (lf 1)) (vL (vR (lf 0) (lf 1)) (lf 2)) ch0 xΦ yΦ true
  ∷ g ch1 (vL (vR (lf 0) (lf 1)) (lf 2)) (R′ ∷ []) linvC (lWα ∷ lWα′ ∷ lDc ∷ []) (vL (vR (lf 0) (lf 1)) (lf 2))
  ∷ g (lWα ∷ lWα′ ∷ lDc ∷ []) (vL (vR (lf 0) (lf 1)) (lf 2)) (R′ ∷ []) (d2r lβc lβIc xΦ yΦ)
      (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vL (vR (lf 0) (lf 1)) (vR (lf 2) (lf 3)))
  ∷ cs′ (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vL (vR (lf 0) (lf 1)) (vR (lf 2) (lf 3))) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3))
  ∷ g (lWα ∷ lWα′ ∷ lβc ∷ lβIc ∷ []) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3)) (L′ ∷ R′ ∷ []) Bα′
      (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vL (lf 0) (vL (lf 1) (lf 2))) (lf 3))
  ∷ cs′ (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vL (lf 0) (vL (lf 1) (lf 2))) (lf 3)) (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3))
  ∷ g (lWα ∷ lβb ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3)) (L′ ∷ L′ ∷ []) Bα
      (lβa ∷ lα ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vL (lf 0) (lf 1)) (lf 2)) (lf 3))
  ∷ cs′ (lβa ∷ lα ∷ lα′ ∷ lβIc ∷ []) (vR (vR (vL (lf 0) (lf 1)) (lf 2)) (lf 3)) (vR (vL (lf 0) (vR (lf 1) (lf 2))) (lf 3))
  ∷ []

-- Path 2, reversed: β_a ∗ (α ∗ α′) ∗ β⁻_c ⇛ Λ(α ∗ α′) ▹ π.
ch2 : List Leaf
ch2 = lβa ∷ lαα ∷ lβIc ∷ []

path2r : List C3
path2r =
    g ch2 (vR (vL (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) BααI (lWαα ∷ lβc ∷ lβIc ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2))
  ∷ cs′ (lWαα ∷ lβc ∷ lβIc ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (vL (lf 0) (vR (lf 1) (lf 2)))
  ∷ g (lWαα ∷ lβc ∷ lβIc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ []) (r2d lβc lβIc xΦ yΦ)
      (lWαα ∷ lDc ∷ []) (vL (lf 0) (lf 1))
  ∷ g (lWαα ∷ lDc ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) lawC (lWαα ∷ lidc ∷ []) (vL (lf 0) (lf 1))
  ∷ unitR 1 (lf 0) (vL (lf 0) (lf 1)) (lWαα ∷ []) xΦ yΦ false
  ∷ []

steps : List C3
steps = path1 ++ path2r

Φ : C3
Φ = go steps
  where
  go : List C3 → C3
  go []       = c3 junk junk junk junk junk
  go (s ∷ ss) = vcs xΦ yΦ s ss

stepOK : List Bool
stepOK = go steps
  where
  go : List C3 → List Bool
  go []       = []
  go (s ∷ ss) = okC3 Γm xΦ yΦ s ∷ go ss

_ : stepOK ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The composite Φ, and its boundary.
A2 : Tm                -- Λα ∗ Λα′ : Λa ⇒ Λc (maps one → ℕ)
A2 = Cy.rwT 1 0 Λα (arr ON Λa Λb) Λc Λα′

_ : okC3 Γm xΦ yΦ Φ ∷ (cs Φ ==Tm wh A2 Λa Λc) ∷ (cu Φ ==Tm wh Λαα Λa Λc)
  ∷ (h0 Φ ==Tm fπ Λa) ∷ (h1 Φ ==Tm fπ Λc) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Transfer through η: F : Λα ∗ Λα′ ⇛ Λ(α ∗ α′), top level, hom one → ℕ.

-- Close the model's variables (var j ↦ bvar d j at depth d).
mutual
  clTy : Nat → Ty → Ty
  clTy d ⋆           = ⋆
  clTy d (arr A s t) = arr (clTy d A) (clTm d s) (clTm d t)

  clTm : Nat → Tm → Tm
  clTm d (var j)       = bvar d j
  clTm d (bvar e j)    = bvar e j
  clTm d (coh Q A σ)   = coh Q A (clSub d σ)
  clTm d (cst k)       = cst k
  clTm d (bnd b y Δ σ) = bnd b y (clTel (suc d) Δ) (clSub d σ)

  clTel : Nat → Ctx → Ctx
  clTel d ε              = ε
  clTel d (Δ ▸[ ms ] A)  = clTel d Δ ▸[ ms ] clTy d A

  clSub : Nat → Sub → Sub
  clSub d ⟨⟩       = ⟨⟩
  clSub d (σ ,ₛ t) = clSub d σ ,ₛ clTm d t

-- Λ on the 3-cell body Φ.
Λ3Φ : Tm
Λ3Φ = bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg (clTy 0 (ty3 xΦ yΦ Φ)) (clTm 0 (ct Φ))) ⟨⟩

η1 η1I : Tm → Tm
η1  f = bnd (old (brep kEta pt))  0 (Tθ ▸ tg ⋆ one ▸ tg ON f) ⟨⟩
η1I f = bnd (old (brep kEtaI pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg ON f) ⟨⟩

lawη : LawSide → Tm → Tm
lawη s f = bnd (law s pEta pt) 0 (Tθ ▸ tg ⋆ one ▸ tg ON f) ⟨⟩

η2 η2I : Ty → Tm → Tm
η2  G γ = bnd (old (brep kEta pt))  0 (Tθ ▸ tg ⋆ one ▸ tg G γ) ⟨⟩
η2I G γ = bnd (old (brep kEtaI pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg G γ) ⟨⟩

-- The source of η_f : Λ(f ; π) → f, read off its type.
srcη : Tm → Tm
srcη f = go (tyH ε (η1 f))
  where
  go : Maybe Ty → Tm
  go (just (arr _ s _)) = s
  go _                  = junk

xT yT : Tm
xT = one
yT = ℕ

Λ3 ηA ηBc : C3
Λ3  = asC3 ε Λ3Φ
ηA  = asC3 ε (η2I (arr ON Λa Λc) A2)     -- η_a ∗ A ⇛ Λ(A ▹ π) ∗ η_c
ηBc = asC3 ε (η2 (arr ON Λa Λc) Λαα)     -- Λ(B ▹ π) ∗ η_c ⇛ η_a ∗ B

lawLa linvLa : C3
lawLa  = asC3 ε (lawη lawL Λa)
linvLa = asC3 ε (linv (fromM (tyH ε (lawη lawL Λa))) (lawη lawL Λa))
  where
  fromM : Maybe Ty → Ty
  fromM (just A) = A
  fromM nothing  = ⋆

La Lc : Tm
La = srcη Λa
Lc = srcη Λc

tA tB tηIa tηa tηc tΛWA tΛWB tida tDa : Leaf
tA    = leaf A2 Λa Λc
tB    = leaf Λαα Λa Λc
tηIa  = leaf (η1I Λa) Λa La
tηa   = leaf (η1 Λa) La Λa
tηc   = leaf (η1 Λc) Lc Λc
tΛWA  = leaf (cs Λ3) La Lc
tΛWB  = leaf (cu Λ3) La Lc
tida  = leaf (didc 1 (⟨⟩ ,ₛ xT ,ₛ yT) Λa) Λa Λa
tDa   = leaf (dcomp 1 (⟨⟩ ,ₛ xT ,ₛ yT) Λa La (η1I Λa) Λa (η1 Λa)) Λa Λa

gT : List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
gT = gstep xT yT

csT : List Leaf → E → E → C3
csT = cstep xT yT

stepsF : List C3
stepsF =
    unitL 1 (lf 0) (vR (lf 0) (lf 1)) (tA ∷ []) xT yT true
  ∷ gT (tida ∷ tA ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) linvLa (tDa ∷ tA ∷ []) (vR (lf 0) (lf 1))
  ∷ gT (tDa ∷ tA ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) (d2r tηIa tηa xT yT) (tηIa ∷ tηa ∷ tA ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2))
  ∷ csT (tηIa ∷ tηa ∷ tA ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (vL (lf 0) (vL (lf 1) (lf 2)))
  ∷ gT (tηIa ∷ tηa ∷ tA ∷ []) (vL (lf 0) (vL (lf 1) (lf 2))) (R′ ∷ []) ηA (tηIa ∷ tΛWA ∷ tηc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
  ∷ gT (tηIa ∷ tΛWA ∷ tηc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ L′ ∷ []) Λ3 (tηIa ∷ tΛWB ∷ tηc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
  ∷ gT (tηIa ∷ tΛWB ∷ tηc ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (R′ ∷ []) ηBc (tηIa ∷ tηa ∷ tB ∷ []) (vL (lf 0) (vL (lf 1) (lf 2)))
  ∷ csT (tηIa ∷ tηa ∷ tB ∷ []) (vL (lf 0) (vL (lf 1) (lf 2))) (vR (vR (lf 0) (lf 1)) (lf 2))
  ∷ gT (tηIa ∷ tηa ∷ tB ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) (r2d tηIa tηa xT yT) (tDa ∷ tB ∷ []) (vR (lf 0) (lf 1))
  ∷ gT (tDa ∷ tB ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) lawLa (tida ∷ tB ∷ []) (vR (lf 0) (lf 1))
  ∷ unitL 1 (lf 0) (vR (lf 0) (lf 1)) (tB ∷ []) xT yT false
  ∷ []

F : C3
F = go stepsF
  where
  go : List C3 → C3
  go []       = c3 junk junk junk junk junk
  go (s ∷ ss) = vcs xT yT s ss

stepFOK : List Bool
stepFOK = go stepsF
  where
  go : List C3 → List Bool
  go []       = []
  go (s ∷ ss) = okC3 ε xT yT s ∷ go ss

_ : stepFOK ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- F : Λα ∗ Λα′ ⇛ Λ(α ∗ α′), between 2-cells Λa ⇒ Λc; the swapped type
-- is rejected.
_ : okC3 ε xT yT F
  ∷ (cs F ==Tm A2) ∷ (cu F ==Tm Λαα) ∷ (h0 F ==Tm Λa) ∷ (h1 F ==Tm Λc)
  ∷ eqM (tyH ε (ct F)) (ty3 xT yT (c3 (ct F) (cu F) (cs F) (h0 F) (h1 F))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Identities: Λ(id_a) ⇛ id_{Λa} (2026-12-19), the same way.

-- Transfer through η for 2-cells A, B : f₀ ⇒ f₁ (maps one → ℕ), from
-- a body cell Φ meant to be A ▹ π ⇛ B ▹ π at the model of Γm. A term
-- builder: its output is checked on Φ and ΦI only.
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
  Λ3′   = asC3 ε (bnd (old (brep kLam pt)) 0 (Tθ ▸ tg ⋆ one ▸ tg (clTy 0 (ty3 xΦ yΦ Φ′)) (clTm 0 (ct Φ′))) ⟨⟩)
  ηA′   = asC3 ε (η2I (arr ON f₀ f₁) A)
  ηB′   = asC3 ε (η2 (arr ON f₀ f₁) B)
  law0  = asC3 ε (lawη lawL f₀)
  linv0 = asC3 ε (linv (fromM (tyH ε (lawη lawL f₀))) (lawη lawL f₀))
    where
    fromM : Maybe Ty → Ty
    fromM (just T) = T
    fromM nothing  = ⋆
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

comp3 : Tm → Tm → List C3 → C3
comp3 x y []       = c3 junk junk junk junk junk
comp3 x y (s ∷ ss) = vcs x y s ss

-- The generic transfer, applied to Φ, gives exactly F.
_ : (ct (comp3 xT yT (transfer A2 Λαα Λa Λc Φ)) ==Tm ct F)
  ∷ (cs (comp3 xT yT (transfer A2 Λαα Λa Λc Φ)) ==Tm cs F)
  ∷ (cu (comp3 xT yT (transfer A2 Λαα Λa Λc Φ)) ==Tm cu F)
  ∷ (h0 (comp3 xT yT (transfer A2 Λαα Λa Λc Φ)) ==Tm h0 F)
  ∷ (h1 (comp3 xT yT (transfer A2 Λαα Λa Λc Φ)) ==Tm h1 F) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The bodies.
TId : Ty
TId = arr TB.A1 TB.a TB.a

idA : Tm          -- Λ(id_a) : Λa ⇒ Λa
idA = lam TId (didc 1 (⟨⟩ ,ₛ one ,ₛ X) TB.a)

idΛ : Tm          -- id_{Λa}
idΛ = didc 1 (⟨⟩ ,ₛ xT ,ₛ yT) Λa

lβIa lida lWid lDa : Leaf
lβIa = leaf (betI TB.A1 TB.a) OB.a (fπ Λa)
lida = leaf (didc 1 (⟨⟩ ,ₛ xΦ ,ₛ yΦ) (fπ Λa)) (fπ Λa) (fπ Λa)
lWid = leaf (wh idA Λa Λa) (fπ Λa) (fπ Λa)
lDa  = leaf (dcomp 1 (⟨⟩ ,ₛ xΦ ,ₛ yΦ) (fπ Λa) OB.a (bet TB.A1 TB.a) (fπ Λa) (betI TB.A1 TB.a)) (fπ Λa) (fπ Λa)

lidO : Leaf        -- id_a at the model
lidO = leaf (didc 1 (⟨⟩ ,ₛ xΦ ,ₛ yΦ) OB.a) OB.a OB.a

Bid lawRa linvRa : C3
Bid    = asC3 Γm (bet TId (didc 1 (⟨⟩ ,ₛ one ,ₛ X) TB.a))
lawRa  = asC3 Γm (lawβ lawR TB.A1 TB.a)
linvRa = asC3 Γm (linv (fromM (tyH Γm (lawβ lawR TB.A1 TB.a))) (lawβ lawR TB.A1 TB.a))
  where
  fromM : Maybe Ty → Ty
  fromM (just T) = T
  fromM nothing  = ⋆

-- u₁ ∗ id ∗ u₂ ⇛ u₁ ∗ u₂ (an identity between exactly two leaves).
midDel : List Leaf → C3
midDel ls = ccoh (Qn 2) (arr H01 (v 2) (v 5)) e₁ e₂ (actSub xΦ yΦ ls)
  where
  pl : List Leaf
  pl = leaf (v 4) (v 2) (v 3) ∷ leaf (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 3)) (v 3) (v 3) ∷ leaf (v 6) (v 3) (v 5) ∷ []
  e₁ e₂ : Tm
  e₁ = trm (ev (v 0) (v 1) pl (vR (vL (lf 0) (lf 1)) (lf 2)))
  e₂ = trm (ev (v 0) (v 1) (varLeaves 2) (vR (lf 0) (lf 1)))

-- id_f ▹ π ⇛ id_{f ; π}, reversed.
QW : Ctx
QW = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3)

whIdR : C3
whIdR = ccoh QW (arr (arr ⋆ (v 0) (v 3)) (pπ (v 2)) (pπ (v 2)))
          (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (pπ (v 2)))
          (Cy.rwT 0 1 (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 1) (v 2)) (arr H01 (v 2) (v 2)) (v 3) (v 4))
          (⟨⟩ ,ₛ one ,ₛ ℕ ,ₛ Λa ,ₛ v 0 ,ₛ π)
  where
  pπ : Tm → Tm
  pπ f = cmp f H01 (v 3) (v 4)

stepsI : List C3
stepsI =
    unitR 1 (lf 0) (vL (lf 0) (lf 1)) (lWid ∷ []) xΦ yΦ true
  ∷ g (lWid ∷ lida ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) linvRa (lWid ∷ lDa ∷ []) (vL (lf 0) (lf 1))
  ∷ g (lWid ∷ lDa ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) (d2r lβa lβIa xΦ yΦ) (lWid ∷ lβa ∷ lβIa ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
  ∷ cs′ (lWid ∷ lβa ∷ lβIa ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (vR (vR (lf 0) (lf 1)) (lf 2))
  ∷ g (lWid ∷ lβa ∷ lβIa ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) Bid (lβa ∷ lidO ∷ lβIa ∷ []) (vR (vL (lf 0) (lf 1)) (lf 2))
  ∷ midDel (lβa ∷ lβIa ∷ [])
  ∷ g (lβa ∷ lβIa ∷ []) (vR (lf 0) (lf 1)) [] (r2d lβa lβIa xΦ yΦ) (lDa ∷ []) (lf 0)
  ∷ g (lDa ∷ []) (lf 0) [] lawRa (lida ∷ []) (lf 0)
  ∷ whIdR
  ∷ []

ΦI : C3
ΦI = go stepsI
  where
  go : List C3 → C3
  go []       = c3 junk junk junk junk junk
  go (s ∷ ss) = vcs xΦ yΦ s ss

stepIOK : List Bool
stepIOK = go stepsI
  where
  go : List C3 → List Bool
  go []       = []
  go (s ∷ ss) = okC3 Γm xΦ yΦ s ∷ go ss

_ : stepIOK ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- FI : Λ(id_a) ⇛ id_{Λa}, between 2-cells Λa ⇒ Λa; the swapped type is
-- rejected.
FI : C3
FI = comp3 xT yT (transfer idA idΛ Λa Λa ΦI)

stepFIOK : List Bool
stepFIOK = go (transfer idA idΛ Λa Λa ΦI)
  where
  go : List C3 → List Bool
  go []       = []
  go (s ∷ ss) = okC3 ε xT yT s ∷ go ss

_ : okC3 Γm xΦ yΦ ΦI ∷ (cs ΦI ==Tm wh idA Λa Λa) ∷ (cu ΦI ==Tm wh idΛ Λa Λa) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

_ : stepFIOK ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : okC3 ε xT yT FI
  ∷ (cs FI ==Tm idA) ∷ (cu FI ==Tm idΛ) ∷ (h0 FI ==Tm Λa) ∷ (h1 FI ==Tm Λa)
  ∷ eqM (tyH ε (ct FI)) (ty3 xT yT (c3 (ct FI) (cu FI) (cs FI) (h0 FI) (h1 FI))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl
