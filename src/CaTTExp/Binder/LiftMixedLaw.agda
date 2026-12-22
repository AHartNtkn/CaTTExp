{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Two closures of one β with identical faces and different parameter
-- lengths are related by a 3-cell in closed BrepCoh (ledger S79;
-- notes/conjectures/closed-binder-comparison-verification.md).
--
-- Over Γ := (A, X, x : A → X, Z), with U := ∀(Y, y : A → Y).Y and
-- g := Λ_U(y) : A → U, the β of g at the model (X, x) has two closed
-- forms: t₁, the minimal closure (parameters (A)), and t₂, closed over
-- the whole of Γ (parameters (A, X, x, Z)). Both have literally the
-- type g ; π_{(X,x)} ⇒ x and the same unclose; they are different
-- closed terms. A count of β heads by parameter length (the external
-- response's §1–2) is invariant in the displayed map-level signature,
-- which rules out a 3-cell t₁ ⇛ t₂ there. In closed BrepCoh it is not
-- invariant. Two features combine: a law former's output occurrences
-- can be declared (Binder/Lift's declared targets) with different
-- heads (mixing alone only lowers the count), and (DES) gives the
-- inverses of the laws (which raise it):
--
--   mixR := lawR with its β occurrence declared t₁ and its β⁻
--           occurrence declared t₂ :  t₁ ∗ t₂⁻ ⇛ id_{g;π}
--   lawL₂ := lawL with both occurrences declared t₂ : t₂⁻ ∗ t₂ ⇛ id_x
--   N₂ := (DES)'s inverse of lawL₂ : id_x ⇛ t₂⁻ ∗ t₂
--
-- and the 3-cell t₁ ⇛ t₁ ∗ id ⇛ t₁ ∗ (t₂⁻ ∗ t₂) ⇛ (t₁ ∗ t₂⁻) ∗ t₂ ⇛
-- id ∗ t₂ ⇛ t₂ (unitor, N₂ whiskered, associator, mixR whiskered,
-- unitor; conversions between Des's composite and the whisker form
-- by coherences). The chain is built openly over a context of
-- placeholders (pure CaTT: the open certified checker types it), then
-- closed and substituted by the closed cells; the certified checker of
-- closed BrepCoh (erased derivations, marks through unclose) types the
-- result at exactly t₁ ⇛ t₂. Checked by refl below. This is one
-- instance; the general statement (any two closures of a head with an
-- invertible partner, identical types) is argued in the verification
-- note, not built.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftMixedLaw where
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLeg; kLam; kBeta; kBetaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; d2r; r2d; unitR; unitL; comp3)
open import CaTTExp.Binder.Des using (des; linvK)
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; ct; cs; cu; h0; h1; ty3; leaf; vc3; lf; vR; vL; L′; R′; gstep; cstep)
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeTyIn; markᶜ; closeCtx; asIdx; vars)
open Signature 𝕊
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CEo
import CaTTExp.Binder.Des as Des
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆

TθU : Ctx
TθU = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)

Telg : Ctx
Telg = TθU ▸ tg ⋆ (var 0) ▸ tg (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1)

σx : Sub
σx = ⟨⟩ ,ₛ var 1 ,ₛ var 2

βg βIg lawRg lawLg : Tm
βg    = bnd (old (brep kBeta pt))  0 Telg σx
βIg   = bnd (old (brep kBetaI pt)) 0 Telg σx
lawRg = bnd (law lawR pBeta pt) 0 Telg σx
lawLg = bnd (law lawL pBeta pt) 0 Telg σx

-- Occurrences of a type in the order `lift` meets them (to place the
-- declared targets): for lawR at g, 17 occurrences, β is the 10th and
-- β⁻ the 14th; for lawL, 5, β⁻ the 4th and β the 5th.
mutual
  occTy : Ty → List Tm
  occTy ⋆ = []
  occTy (arr A t u) = occTy A ++ occTm t ++ occTm u
  occTm : Tm → List Tm
  occTm (coh _ _ σ) = occSub σ
  occTm (bnd b y Δ ts) = bnd b y Δ ts ∷ occSub ts
  occTm _ = []
  occSub : Sub → List Tm
  occSub ⟨⟩ = []
  occSub (σ ,ₛ t) = occSub σ ++ occTm t

-- generic result type of the law former
resLaw : Ty
resLaw = bres (law lawR pBeta pt) 0 Telg

code : Tm → Nat
code (bnd (old (brep kAll _)) _ _ _) = 1
code (bnd (old (brep kLeg _)) _ _ _) = 2
code (bnd (old (brep kLam _)) _ _ _) = 3
code (bnd (old (brep kBeta _)) _ _ _) = 4
code (bnd (old (brep kBetaI _)) _ _ _) = 5
code _ = 9

codes : List Nat
codes = mapL code (occTy resLaw)
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

------------------------------------------------------------------------
-- Closed side.
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)

Γᶜ Pᶜ : Ctxᶜ
Γᶜ = closeCtx Γ
Pᶜ = asIdx 4 Γᶜ

mutual
  upTy : Nat → Tyᶜ → Tyᶜ
  upTy m CS.⋆ = CS.⋆
  upTy m (CS.arr A t u) = CS.arr (upTy m A) (upTm m t) (upTm m u)
  upTm : Nat → Tmᶜ → Tmᶜ
  upTm m (CS.var i) = CS.var i
  upTm m (CS.bvar d i) = if (d ==ℕ 0) ∧ not (i <ℕ 4) then CS.bvar d (i + m) else CS.bvar d i
  upTm m (CS.coh Θ A σ) = CS.coh Θ A (upSub m σ)
  upTm m (CS.cst c) = CS.cst c
  upTm m (CS.bnd b y Δ σ) = CS.bnd b y Δ (upSub m σ)
  upSub : Nat → Subᶜ → Subᶜ
  upSub m CS.⟨⟩ = CS.⟨⟩
  upSub m (σ CS.,ₛ t) = upSub m σ CS.,ₛ upTm m t
  upTel : Nat → Ctxᶜ → Ctxᶜ
  upTel m CS.ε = CS.ε
  upTel m (Δ CS.▸[ ms ] A) = upTel m Δ CS.▸[ ms ] upTy m A

Pn : Subᶜ
Pn = LC.refsP 0 4

TelL : Ctxᶜ
TelL = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ Telg)

argsx : Subᶜ
argsx = vars 4 CS.++ₛ (CS.⟨⟩ CS.,ₛ CS.var 1 CS.,ₛ CS.var 2)

t₁ t₂ t₂⁻ : Tmᶜ
t₁  = closeIn Γ βg
t₂  = CS.bnd (old (brep kBeta pt) , 4 , 0) 0 (Pᶜ CS.⧺ TelL) argsx
t₂⁻ = CS.bnd (old (brep kBetaI pt) , 4 , 0) 0 (Pᶜ CS.⧺ TelL) argsx

tyOr : Maybe Tyᶜ → Tyᶜ
tyOr (just A) = A
tyOr nothing  = CS.⋆

entry : Tmᶜ → Tyᶜ
entry t = CS.arr (tyOr (CE.tyE Γᶜ t) CS.[ Pn ]ty) (t CS.[ Pn ]tm) (t CS.[ Pn ]tm)

stars : Nat → Ctxᶜ → Ctxᶜ
stars zero Δ = Δ
stars (suc k) Δ = stars k Δ CS.▸ CS.⋆

tgts : Ctxᶜ
tgts = stars 3 ((stars 9 CS.ε CS.▸ entry t₁)) CS.▸ entry t₂

mixR : Tmᶜ
mixR = CS.bnd (law lawR pBeta pt , 4 , 14) 0 (Pᶜ CS.⧺ tgts CS.⧺ upTel 14 TelL) argsx

isJ : {B : Set} → Maybe B → Bool
isJ (just _) = true
isJ nothing = false

eqM : Maybe Tyᶜ → Maybe Tyᶜ → Bool
eqM (just A) (just B) = A CS.==Ty B
eqM _ _ = false

probe : List Bool
probe = isJ (CE.tyE Γᶜ t₁) ∷ isJ (CE.tyE Γᶜ t₂) ∷ eqM (CE.tyE Γᶜ t₁) (CE.tyE Γᶜ t₂)
      ∷ (t₁ CS.==Tm t₂) ∷ (LC.uTm t₁ ==Tm LC.uTm t₂)
      ∷ isJ (CE.tyE Γᶜ t₂⁻) ∷ isJ (CE.tyE Γᶜ mixR) ∷ []

-- lawL at t₂'s head (both occurrences declared t₂): t₂⁻ ; t₂ ⇛ id_x.
lawL₂ : Tmᶜ
lawL₂ = CS.bnd (law lawL pBeta pt , 4 , 5) 0 (Pᶜ CS.⧺ (stars 3 CS.ε CS.▸ entry t₂ CS.▸ entry t₂) CS.⧺ upTel 5 TelL) argsx

sphᶜ : Tyᶜ → Subᶜ
sphᶜ CS.⋆ = CS.⟨⟩
sphᶜ (CS.arr A s t) = sphᶜ A CS.,ₛ s CS.,ₛ t

N₂ : Tmᶜ
N₂ = CS.bnd (dz (des linvK 3) , 0 , 0) 0 CS.ε (sphᶜ (tyOr (CE.tyE Γᶜ lawL₂)) CS.,ₛ lawL₂)

------------------------------------------------------------------------
-- The chain t₁ ⇛ t₂, built openly over placeholders and substituted.
Ξ : Ctx
Ξ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
      ▸ arr hab (var 2) (var 3) ▸ arr hab (var 2) (var 3) ▸ arr hab (var 3) (var 2)
      ▸ arr (arr hab (var 2) (var 2)) (dcomp 1 ab (var 2) (var 3) (var 4) (var 2) (var 6)) (didc 1 ab (var 2))
      ▸ arr (arr hab (var 3) (var 3)) (didc 1 ab (var 3)) (dcomp 1 ab (var 3) (var 2) (var 6) (var 3) (var 5))
  where
  hab : Ty
  hab = arr ⋆ (var 0) (var 1)
  ab : Sub
  ab = ⟨⟩ ,ₛ var 0 ,ₛ var 1

a b u w T₁ T₂ T₂⁻ M N : Tm
a = var 0
b = var 1
u = var 2
w = var 3
T₁ = var 4
T₂ = var 5
T₂⁻ = var 6
M = var 7
N = var 8

abS : Sub
abS = ⟨⟩ ,ₛ a ,ₛ b

L1 L2 L2⁻ Lw Lu : P3.Leaf
L1 = leaf T₁ u w
L2 = leaf T₂ u w
L2⁻ = leaf T₂⁻ w u
Lw = leaf (didc 1 abS w) w w
Lu = leaf (didc 1 abS u) u u

N′ M′ : C3
N′ = vc3 a b (P3.c3 N (didc 1 abS w) (dcomp 1 abS w u T₂⁻ w T₂) w w) (d2r L2⁻ L2 a b)
M′ = vc3 a b (r2d L1 L2⁻ a b) (P3.c3 M (dcomp 1 abS u w T₁ u T₂⁻) (didc 1 abS u) u u)

s1 s2 s3 s4 s5 chain : C3
s1 = unitR 1 (lf 0) (vL (lf 0) (lf 1)) (L1 ∷ []) a b true
s2 = gstep a b (L1 ∷ Lw ∷ []) (vL (lf 0) (lf 1)) (R′ ∷ []) N′ (L1 ∷ L2⁻ ∷ L2 ∷ []) (vL (lf 0) (vR (lf 1) (lf 2)))
s3 = cstep a b (L1 ∷ L2⁻ ∷ L2 ∷ []) (vL (lf 0) (vR (lf 1) (lf 2))) (vR (vR (lf 0) (lf 1)) (lf 2))
s4 = gstep a b (L1 ∷ L2⁻ ∷ L2 ∷ []) (vR (vR (lf 0) (lf 1)) (lf 2)) (L′ ∷ []) M′ (Lu ∷ L2 ∷ []) (vR (lf 0) (lf 1))
s5 = unitL 1 (lf 0) (vR (lf 0) (lf 1)) (L2 ∷ []) a b false
chain = comp3 a b (s1 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ [])

chainTy : Ty
chainTy = arr (arr (arr ⋆ a b) u w) T₁ T₂

eqO : Maybe Ty → Ty → Bool
eqO (just A) B = A ==Ty B
eqO nothing _ = false

-- the closed instance
uᶜ : Tmᶜ
uᶜ = src (tyOr (CE.tyE Γᶜ t₁))
  where
  src : Tyᶜ → Tmᶜ
  src (CS.arr _ s _) = s
  src _ = CS.var 0

σᶜ : Subᶜ
σᶜ = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uᶜ CS.,ₛ CS.var 2 CS.,ₛ t₁ CS.,ₛ t₂ CS.,ₛ t₂⁻ CS.,ₛ mixR CS.,ₛ N₂

chainᶜ : Tmᶜ
chainᶜ = closeIn Ξ (ct chain) CS.[ σᶜ ]tm

probe2 : List Bool
probe2 = eqO (CEo.tyE Ξ (ct chain)) chainTy
  ∷ isJ (CE.tyE Γᶜ lawL₂) ∷ isJ (CE.tyE Γᶜ N₂)
  ∷ eqM (CE.tyE Γᶜ chainᶜ) (just (CS.arr (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) uᶜ (CS.var 2)) t₁ t₂))
  ∷ []

------------------------------------------------------------------------
-- Checks (all by refl).

-- The minimal (undeclared) lawR at g, whose type is t₁ ∗ t₁⁻ ⇛ id.
lawR₁ : Tmᶜ
lawR₁ = closeIn Γ lawRg

-- The chain with mixR replaced by lawR₁ (expected rejected).
chainBad : Tmᶜ
chainBad = closeIn Ξ (ct chain) CS.[ σbad ]tm
  where
  σbad : Subᶜ
  σbad = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uᶜ CS.,ₛ CS.var 2 CS.,ₛ t₁ CS.,ₛ t₂ CS.,ₛ t₂⁻ CS.,ₛ lawR₁ CS.,ₛ N₂

_ : codes ≡ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 3 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ 2 ∷ 5 ∷ 1 ∷ 3 ∷ 2 ∷ []
_ = refl

-- t₁, t₂ typed, same type, different terms, same unclose; t₂⁻ and the
-- mixed law typed.
_ : probe ≡ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The open chain over the placeholders has type T₁ ⇛ T₂; lawL₂ and N₂
-- are typed; the closed chain has exactly the type t₁ ⇛ t₂.
_ : probe2 ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- mixR's type is not lawR₁'s (the declaration matters), and the chain
-- built with lawR₁ in mixR's place is rejected.
_ : eqM (CE.tyE Γᶜ mixR) (CE.tyE Γᶜ lawR₁) ∷ isJ (CE.tyE Γᶜ chainBad) ∷ [] ≡ false ∷ false ∷ []
_ = refl

-- The exact types of mixR and lawL₂: t₁ ∗ t₂⁻ ⇛ id_u and t₂⁻ ∗ t₂ ⇛ id_x
-- (Ξ's entries M and, through linv, N, substituted).
_ : eqM (CE.tyE Γᶜ mixR)
        (just (CS.arr (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) uᶜ uᶜ)
                      (closeIn Ξ (dcomp 1 abS u w T₁ u T₂⁻) CS.[ σᶜ ]tm) (closeIn Ξ (didc 1 abS u) CS.[ σᶜ ]tm)))
  ∷ eqM (CE.tyE Γᶜ lawL₂)
        (just (CS.arr (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) (CS.var 2) (CS.var 2))
                      (closeIn Ξ (dcomp 1 abS w u T₂⁻ w T₂) CS.[ σᶜ ]tm) (closeIn Ξ (didc 1 abS w) CS.[ σᶜ ]tm)))
  ∷ [] ≡ true ∷ true ∷ []
_ = refl
