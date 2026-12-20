------------------------------------------------------------------------
-- (c″): the inverse law of the ∀-clause comparison, openly at ℕ
-- (ledger S79; notes/catt-aesthetic-audit.md §3.7).
--
-- Openly, the two closures of a ∀ unclose to one ∀ (here ℕ), and the
-- ∀ clause's comparison φ := Λ_ℕ(π) : ℕ → ℕ has the cell
--
--   cmp := η⁻_{φ;φ} ∗ Λ(α) ∗ η_{id}  :  φ ; φ ⇒ id_ℕ,
--   α   := assoc ∗ conv ∗ (φ ◃ β) ∗ conv ∗ β ∗ λ⁻ : (φ;φ);π ⇒ id;π
--
-- (CaTTExp.Binder.LiftForallCmp builds the closed version), and its
-- reverse cmpI from α⁻. This module builds cmp, cmpI and the body law
-- Lb : α ∗ α⁻ ⇛ id (β's law whiskered, coherences); the 3-cell
--
--   cmp ∗ cmpI ⇛ id_{φ;φ}
--
-- is assembled in CaTTExp.Binder.LiftForallLawNatTop from η's laws, Λ
-- respecting composition and identities (CaTTExp.Binder.BrepLamFunGen),
-- Λ on Lb, and coherences. One instance.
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

module CaTTExp.Binder.LiftForallLawNat where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl 𝕊 D1.K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; Leaf; leaf; E; lf; vR; vL; L′; R′; Dir′; gstep; vcs; ev; trm; ty3; Qn; varLeaves; actSub; cstep)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

module G = LG.Gen ℕ

NN NX′ : Ty
NN  = arr ⋆ ℕ ℕ
NX′ = arr ⋆ ℕ X

φ φφ idN : Tm
φ   = G.lam NX′ πv
φφ  = cmp φ NN ℕ φ
idN = idT ℕ

π : Tm
π = πat σm

-- At Γm, hom ℕ → X.
x y : Tm
x = ℕ
y = v 0

NV : Ty
NV = arr ⋆ ℕ (v 0)

fπ : Tm → Tm
fπ f = cmp f NN (v 0) π

lw : Tm → Tm → Tm      -- f ; g in the left-whisker form (f : ℕ → ℕ, g : ℕ → X)
lw f g = Cy.lwT 0 0 f ℕ g NV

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
m1 = cmp φ NN (v 0) (fπ φ)       -- φ;(φ;π)
m2 = lw φ (fπ φ)
m3 = lw φ π
m4 = fπ φ
m5 = π
m6 = fπ idN                      -- id;π

-- The 2-cells along α.
s1 s2 s3 s4 s5 s6 : Tm
s1 = at3 asP ℕ ℕ φ ℕ φ (v 0) π
s2 = at2 cvP ℕ ℕ φ (v 0) (fπ φ)
s3 = Cy.lwT 0 1 φ ℕ βo (arr NV (fπ φ) π)
s4 = at2 cvIP ℕ ℕ φ (v 0) π
s5 = βo
s6 = at1 lIP ℕ (v 0) π

-- Reverses.
r1 r2 r3 r4 r5 r6 : Tm
r1 = at3 asIP ℕ ℕ φ ℕ φ (v 0) π
r2 = at2 cvIP ℕ ℕ φ (v 0) (fπ φ)
r3 = Cy.lwT 0 1 φ ℕ βIo (arr NV π (fπ φ))
r4 = at2 cvP ℕ ℕ φ (v 0) π
r5 = βIo
r6 = at1 lP ℕ (v 0) π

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

_ : okLeaves αLeaves ++ okLeaves αILeaves
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- cmp and cmpI (top level, hom ℕ → ℕ).

aT bT αT αIT : Tm
aT  = clTm 0 m0
bT  = clTm 0 m6
αT  = clTm 0 αo
αIT = clTm 0 αIo

Λa Λb Λα ΛαI : Tm
Λa  = G.lam NX′ aT
Λb  = G.lam NX′ bT
Λα  = G.lam (arr NX′ aT bT) αT
ΛαI = G.lam (arr NX′ bT aT) αIT

-- η's sources are exactly Λa, Λb.
_ : (G.srcη φφ ==Tm Λa) ∷ (G.srcη idN ==Tm Λb) ∷ (oTm 0 aT ==Tm m0) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

cmpLeaves cmpILeaves : List Leaf
cmpLeaves  = leaf (G.η1I φφ) φφ Λa ∷ leaf Λα Λa Λb ∷ leaf (G.η1 idN) Λb idN ∷ []
cmpILeaves = leaf (G.η1I idN) idN Λb ∷ leaf ΛαI Λb Λa ∷ leaf (G.η1 φφ) Λa φφ ∷ []

sh3 : E
sh3 = vR (vR (lf 0) (lf 1)) (lf 2)

cmpC cmpIC : Tm
cmpC  = trm (ev ℕ ℕ cmpLeaves sh3)
cmpIC = trm (ev ℕ ℕ cmpILeaves sh3)

okLeavesT : List Leaf → List Bool
okLeavesT []       = []
okLeavesT (l ∷ ls) = eqM (tyH ε (Leaf.lt l)) (arr NN (Leaf.ls l) (Leaf.lu l)) ∷ okLeavesT ls

_ : okLeavesT cmpLeaves ++ okLeavesT cmpILeaves
  ++ eqM (tyH ε cmpC) (arr NN φφ idN) ∷ eqM (tyH ε cmpIC) (arr NN idN φφ) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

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
cλ   = cancelP Ps1 (v 0) (v 1) (v 2) (leaf lIP (v 2) (pId (v 2))) (leaf lP (pId (v 2)) (v 2)) (⟨⟩ ,ₛ ℕ ,ₛ v 0 ,ₛ π)
cCv4 = cancelP Q2 (v 0) (v 3) (lwP (v 4)) (leaf cvIP (lwP (v 4)) (cmP (v 4))) (leaf cvP (cmP (v 4)) (lwP (v 4)))
         (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π)
cCv2 = cancelP Q2 (v 0) (v 3) (cmP (v 4)) (leaf cvP (cmP (v 4)) (lwP (v 4))) (leaf cvIP (lwP (v 4)) (cmP (v 4)))
         (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ fπ φ)
cAs  = cancelP Q3 (v 0) (v 5) a3 (leaf asP a3 b3) (leaf asIP b3 a3) (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ π)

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
           (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ fπ φ ,ₛ π ,ₛ βo ,ₛ fπ φ ,ₛ βIo)
  where
  Hyz : Ty
  Hyz = arr ⋆ (v 1) (v 3)
  wP : Tm → Tm → Tm → Tm
  wP u g h = Cy.lwT 0 1 (v 2) (v 0) u (arr Hyz g h)
  e₁ e₂ : Tm
  e₁ = Cy.rwT 1 0 (wP (v 6) (v 4) (v 5)) (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 5))) (lwP (v 7)) (wP (v 8) (v 5) (v 7))
  e₂ = wP (dcomp 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 4) (v 7)

wLaw : C3          -- φ ◃ (β's law)
wLaw = asC3 Γm (Cy.lwT 0 2 φ ℕ lawβR (fromM (tyH Γm lawβR)))

wId : C3           -- φ ◃ id ⇛ id
wId = ccoh Q2 (arr (arr ⋆ (v 0) (v 3)) (lwP (v 4)) (lwP (v 4)))
        (Cy.lwT 0 1 (v 2) (v 0) (didc 1 (⟨⟩ ,ₛ v 1 ,ₛ v 3) (v 4)) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 4)))
        (didc 1 (⟨⟩ ,ₛ v 0 ,ₛ v 3) (lwP (v 4)))
        (⟨⟩ ,ₛ ℕ ,ₛ ℕ ,ₛ φ ,ₛ v 0 ,ₛ fπ φ)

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

_ : okList Γm x y lawSteps
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true
    ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

Lb : C3
Lb = comp3 x y lawSteps

_ : okC3 Γm x y Lb ∷ (cs Lb ==Tm trm (ev x y full (vR sh6 (shE 6 sh6)))) ∷ (cu Lb ==Tm didc 1 (⟨⟩ ,ₛ x ,ₛ y) m0) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl
