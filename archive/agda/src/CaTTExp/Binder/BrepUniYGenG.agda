------------------------------------------------------------------------
-- uni_y over BREP with BrepCoh, over any base (CBase) and shape (ledger S52 (b3), B.1 step 5;
-- notes/archive/brep-uni-y.md), at an operation y : X_j → X_i of a map-only
-- telescope Δ (BREP syntax), in the generic context Γ of uni_y's
-- arguments: a model σ and model morphisms h, h′ out of the generic
-- model (`CaTTExp.Binder.BrepUniYTr` builds Γ and substitutes the
-- actual arguments).
--
-- INIT's uni_y at y has, translated, the type  h_y ∗ K_b ⇛ K_a ∗ h′_y,
-- K_b, K_a the K₁ cylinders of the two composites along J2's cells
-- u_j : h_j ⇒ h′_j and u_i : h_i ⇒ h′_i (BrepInit `j2`). `uniYC` is a
-- 3-cell of that type. It is
--
--   * the end conversions K_b ⇛ u_j ▹ y and K_a ⇛ o_L ◃ u_i
--     (coherences over the lifted pasting contexts, K₁'s filler read
--     off generically);
--   * the paste of six squares S1–S6 along J2's six steps
--     (lu, e ▹ h, cone_h, cone⁻_h′, e⁻ ▹ h′, ru), at sort j whiskered
--     by y and at sort i whiskered by o_L: S1, S6 unit coherences; S3
--     coneY (BrepCoh (C2)) backwards; S4 its mate for cone⁻, with the
--     cone laws and the (DES) unit of one;
--   * S2, S5 from E_o : U ∙ (e_j ▹ o_L) ⇛ (o_L ◃ e_i) ∙ β_G and
--     E⁻_o : β_G ∙ (e⁻_j ▹ o_L) ⇛ (o_L ◃ e⁻_i) ∙ U, each by transfer
--     through η at maps L_j → L_i (`transfer`): η's law and its (DES)
--     unit, η on 2-cells, and Λ on a body 3-cell Φ : A ▹ π_i ⇛ B ▹ π_i.
--     Φ is built in the body (the variable model) from
--     F1_k : e_k ▹ π_k ⇛ ru ∙ cone⁻ (tri, its mate, β on 2-cell
--     bodies, β's laws and units), the mate of coneY along π_X, and the
--     β laws at J1, by two paths to a common normal form.
--
-- Every 3-cell is a vertical composite of chain rewrites in one hom
-- (CaTTExp.Binder.Paste3): a reshaping coherence, a given 3-cell
-- whiskered into place, a reshaping coherence. The given 3-cells are
-- BREP/BrepCoh cells (β, η and their cell forms, Λ, tri, coneY, the
-- laws), (DES) destructors of laws, and coherences over small pasting
-- contexts whose variables have variable boundaries, instantiated at
-- the actual cells (`lc`). Each invertible step carries its reverse
-- (`Bi`), built the same way.
--
-- At an operation y : C → X_i from an X-free source the same plan runs
-- at sort i only (`uniYCB`, see there). This module is the
-- construction only: the translation is CaTTExp.Binder.BrepUniYTr and
-- what is checked is in CaTTExp.Binder.BrepUniYExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import Agda.Builtin.String
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh using (CBase; cohSig)
import CaTTExp.Binder.BrepUniYMemoG as MG

module CaTTExp.Binder.BrepUniYGenG (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (Δ : Signature.Ctx (cohSig b shape)) (yE : Nat) (Γ : Signature.Ctx (cohSig b shape)) (M : MG.Memo b shape) where

𝕊 = cohSig b shape
open MG b shape using (Memo)

open Memo M

open import CaTTExp.Binder.Init using (Former)
open import CaTTExp.Binder.Brep using (BF; brep; pt; kCone; kConeI; kBeta; kBetaI; kEta; kEtaI; kLam)
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Des as Des
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckWith 𝕊 cattSide headMark as H
open import CaTTExp.Binder.TyRead 𝕊 cattSide headMark using (tyRead)
open import CaTTExp.Binder.BrepInit (CBase.K b) (CBase._==K_ b) (CBase.==K-sound b) (CBase.top? b) shape
  CF _==CF_ ==CF-sound old
  (λ Tel σ → bnd (cell pTri bwd pt) 0 Tel σ) (λ Tel → bnd (law lawL pEta pt) 0 Tel ⟨⟩)
  (λ Tel σ → bnd (cell pTri fwd pt) 0 Tel σ) (λ Tel σ → bnd (law lawL pBeta pt) 0 Tel σ)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open Cy using (fillK)
open import CaTTExp.Naturality.Raw using (◇; _◂_)
open CohConstruction (CBase.K b) (CBase._==K_ b) (CBase.==K-sound b) (CBase.top? b) shape
  using (comp; c1; aLR; aRL; tag; lamOf) renaming (vc to vcC; rw to rwC; lw to lwC)

-- The checker's type of a term (diagnostics only: `ok3′`).
tyC : Ctx → Tm → Maybe Ty
tyC Γ′ t = H.infer Γ′ t >>= λ r → just (fst r)

-- The type a term has *if* it types, read off its head by the typing
-- rule (CaTTExp.Binder.TyRead; `tyRead-sound`), without checking. The
-- construction reads boundaries through this, so it does not run the
-- checker (ledger S52 (b4), uni_y item (iii)).
tyH : Ctx → Tm → Maybe Ty
tyH = tyRead

v : Nat → Tm
v = var

maybe′ : {A B : Set} → (A → B) → B → Maybe A → B
maybe′ f d (just a) = f a
maybe′ f d nothing = d

-- The shape of y: y : X_j → X_i (j = the source sort).
mΔ nΔ : Nat
mΔ = len Δ
nΔ = n Δ

-- Γ is the ambient (parameter) context Γp of Δ followed by uni_y's
-- 3m argument entries; pΓ = len Γp (0 for a closed Δ). Δ's free
-- variables are Γp's.
-- Callers must pass Γ of the shape BrepUniYTr.ΓBp Γp Δ: pΓ is read off
-- len Γ and nothing else checks the shape.
pΓ : Nat
pΓ = len Γ ∸ (mΔ + mΔ + mΔ)
dropCtx : Nat → Ctx → Ctx
dropCtx zero    Q = Q
dropCtx (suc k) ε = ε
dropCtx (suc k) (Q ▸[ _ ] _) = dropCtx k Q
Γp : Ctx
Γp = dropCtx (mΔ + mΔ + mΔ) Γ
srtL : Nat → Tm → Maybe Nat
srtL nn (bvar zero j) = if j <ℕ nn then just j else nothing
srtL nn _ = nothing
bvPreL : Nat → Sub
bvPreL zero    = ⟨⟩
bvPreL (suc k) = bvPreL k ,ₛ bvar 0 k
shp : Nat × Nat
shp = maybe′ (λ p → fst p , maybe′ (λ j′ → j′) 0 (srtL nΔ (snd p))) (0 , 0) (opShape Δ yE)
iS jS : Nat
iS = fst shp
jS = snd shp

-- Γ's variables: the model σ, then h, then h′ (m each).
σ hs hs′ args : Sub
σ   = fresh pΓ mΔ
hs  = fresh (pΓ + mΔ) mΔ
hs′ = fresh (pΓ + mΔ + mΔ) mΔ
args = fresh pΓ (mΔ + mΔ + mΔ)
G : Sub
G = genModel Δ
Lk : Nat → Tm
Lk k = allX Δ k
Lj Li oL : Tm
Lj = Lk jS
Li = Lk iS
oL = genOp Δ yE
-- o_L's source W: L_j, or the X-free source itself.
W0 : Tm
W0 = maybe′ (λ p → maybe′ (λ j′ → Lk j′) (snd p) (srtL nΔ (snd p))) junk (opShape Δ yE)

S3 : Tm
S3 = bnd (cell pConeY bwd pt) yE Δ (G ++ₛ σ ++ₛ hs)

uX : Nat → Tm   -- INIT's uni at sort k, translated: J2
uX k = j2 Δ k args

------------------------------------------------------------------------
-- DSL: cells with their boundaries.
record O1 : Set where
  constructor o1
  field tm x y : Tm
record O2 : Set where
  constructor o2
  field tm x y s t : Tm
open O1; open O2

ty1 : O1 → Ty
ty1 f = arr ⋆ (x f) (y f)
ty2 : O2 → Ty
ty2 α = arr (arr ⋆ (x α) (y α)) (s α) (t α)
_⨾_ : O1 → O1 → O1
f ⨾ g = o1 (c1 (x f) (y f) (y g) (tm f) (tm g)) (x f) (y g)
_∙_ : O2 → O2 → O2
α ∙ β = o2 (vcC (x α) (y α) (s α) (t α) (t β) (tm α) (tm β)) (x α) (y α) (s α) (t β)
_▹_ : O2 → O1 → O2
α ▹ h = o2 (rwC (x α) (y α) (s α) (t α) (y h) (tm α) (tm h)) (x α) (y h)
           (c1 (x α) (y α) (y h) (s α) (tm h)) (c1 (x α) (y α) (y h) (t α) (tm h))
_◃_ : O1 → O2 → O2
h ◃ α = o2 (lwC (x h) (x α) (y α) (s α) (t α) (tm h) (tm α)) (x h) (y α)
           (c1 (x h) (x α) (y α) (tm h) (s α)) (c1 (x h) (x α) (y α) (tm h) (t α))
asL asR : O1 → O1 → O1 → O2       -- (f;g);k ⇒ f;(g;k) and back
asL f g k = o2 (aLR (x f) (y f) (y g) (y k) (tm f) (tm g) (tm k)) (x f) (y k) (tm ((f ⨾ g) ⨾ k)) (tm (f ⨾ (g ⨾ k)))
asR f g k = o2 (aRL (x f) (y f) (y g) (y k) (tm f) (tm g) (tm k)) (x f) (y k) (tm (f ⨾ (g ⨾ k))) (tm ((f ⨾ g) ⨾ k))

------------------------------------------------------------------------
-- Chain rewriting in a hom x → y (CaTTExp.Binder.Paste3).
open P3 using (E; lf; vR; vL; Leaf; leaf; C3; c3; L′; R′)
lfO : O2 → Leaf
lfO α = leaf (tm α) (s α) (t α)

lnest : Nat → Nat → E          -- leaves i .. i+k-1, left-nested (k ≥ 1)
lnest i zero          = lf i
lnest i (suc zero)    = lf i
lnest i (suc (suc k)) = vR (lnest i (suc k)) (lf (i + suc k))

-- pre (i leaves), block (k leaves), post (r leaves): vL pre (vR blk post)
shapeB : Nat → Nat → Nat → E
shapeB zero k zero        = lnest 0 k
shapeB zero k (suc r)     = vR (lnest 0 k) (lnest k (suc r))
shapeB (suc i) k zero     = vL (lnest 0 (suc i)) (lnest (suc i) k)
shapeB (suc i) k (suc r)  = vL (lnest 0 (suc i)) (vR (lnest (suc i) k) (lnest (suc i + k) (suc r)))

pathB : Nat → Nat → List P3.Dir′
pathB zero zero        = []
pathB zero (suc r)     = L′ ∷ []
pathB (suc i) zero     = R′ ∷ []
pathB (suc i) (suc r)  = R′ ∷ L′ ∷ []

takeL dropL : {A : Set} → Nat → List A → List A
takeL zero _ = []
takeL (suc n) [] = []
takeL (suc n) (x ∷ xs) = x ∷ takeL n xs
dropL zero xs = xs
dropL (suc n) [] = []
dropL (suc n) (x ∷ xs) = dropL n xs
lenA : {A : Set} → List A → Nat
lenA [] = 0
lenA (_ ∷ xs) = suc (lenA xs)

-- Rewrite leaves i .. i+k-1 by Φ (cs Φ = their left-nested composite)
-- into new leaves ns (cu Φ = their left-nested composite).
rwr : Tm → Tm → List Leaf → Nat → Nat → C3 → List Leaf → C3 × List Leaf
rwr x y ls i k Φ ns =
  P3.vcs x y (P3.cstep x y ls (lnest 0 nA) (shapeB i k rA))
    (P3.gstep x y ls (shapeB i k rA) (pathB i rA) Φ lsB (shapeB i kB rA) ∷
     P3.cstep x y lsB (shapeB i kB rA) (lnest 0 nB) ∷ []) , lsB
  where
  nA = lenA ls
  rA = nA ∸ (i + k)
  lsB = takeL i ls ++ ns ++ dropL (i + k) ls
  kB = lenA ns
  nB = lenA lsB

-- A local coherence: sides over Q's variables, instantiated at τ.
lc : Ctx → Sub → O2 → O2 → C3
lc Q τ l r = c3 (coh Q (arr (ty2 l) (tm l) (tm r)) τ) (tm l [ τ ]tm) (tm r [ τ ]tm) (s l [ τ ]tm) (t l [ τ ]tm)

ok3′ : Ctx → Tm → Tm → C3 → Bool     -- Φ types, at exactly its recorded type
ok3′ Γ′ xx yy Φ = maybe′ (λ A → A ==Ty P3.ty3 xx yy Φ) false (tyC Γ′ (P3.ct Φ))

------------------------------------------------------------------------
-- Atoms at y.
oL1 s1 : O1
oL1 = o1 oL Lj Li
s1  = o1 (v (pΓ + yE)) (v (pΓ + jS)) (v (pΓ + iS))
hO h′O : Nat → O1
hO  k = o1 (v (pΓ + mΔ + k)) (Lk k) (v (pΓ + k))
h′O k = o1 (v (pΓ + mΔ + mΔ + k)) (Lk k) (v (pΓ + k))
ho2 ho2′ : O2
ho2  = o2 (v (pΓ + mΔ + yE)) Lj (v (pΓ + iS)) (tm (oL1 ⨾ hO iS)) (tm (hO jS ⨾ s1))
ho2′ = o2 (v (pΓ + mΔ + mΔ + yE)) Lj (v (pΓ + iS)) (tm (oL1 ⨾ h′O iS)) (tm (h′O jS ⨾ s1))

idO : Tm → O1
idO a = o1 (idT a) a a
id2 : O1 → O2
id2 f = o2 (coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (v 0) (v 1)) (arr (arr ⋆ (v 0) (v 1)) (v 2) (v 2)) (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f))
           (x f) (y f) (tm f) (tm f)
luO ruO : O1 → O2      -- f ⇒ id;f, id;f ⇒ f
luO f = o2 (lu (x f) (y f) (tm f)) (x f) (y f) (tm f) (tm (idO (x f) ⨾ f))
ruO f = o2 (ru (x f) (y f) (tm f)) (x f) (y f) (tm (idO (x f) ⨾ f)) (tm f)

-- Pasting contexts.
H01 : Ty
H01 = arr ⋆ (v 0) (v 1)
Q2c Q5 : Ctx
Q2c = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3)        -- x y c d α
Q5  = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3)            -- w x f y g
αQ2 : O2
αQ2 = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
fQ5 gQ5 : O1
fQ5 = o1 (v 2) (v 0) (v 1)
gQ5 = o1 (v 4) (v 1) (v 3)
σ2 : O2 → Sub
σ2 α = ⟨⟩ ,ₛ x α ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α
σ5 : O1 → O1 → Sub
σ5 f g = ⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y g ,ₛ tm g

-- α ⇛ id ∙ α
unitIns : O2 → C3
unitIns α = lc Q2c (σ2 α) αQ2 (id2 (o1 (v 2) (v 0) (v 1)) ∙ αQ2)
-- id(f;g) ⇛ (f ◃ lu g) ∙ (f ◃ ru g)
luruL : O1 → O1 → C3
luruL f g = lc Q5 (σ5 f g) (id2 (fQ5 ⨾ gQ5)) ((fQ5 ◃ luO gQ5) ∙ (fQ5 ◃ ruO gQ5))

-- The outer hom: L_j → X_i.
x0 y0 : Tm
x0 = Lj
y0 = v (pΓ + iS)

foldr : {A B : Set} → (A → B → B) → B → List A → B
foldr f z [] = z
foldr f z (x ∷ xs) = f x (foldr f z xs)
-- j2's pieces at sort k.
πgk g3 : Nat → Tm
πgk k = legX Δ k G
g3 k = legX Δ k σ
-- End conversions: K_b ⇛ u_j ▹ y and K_a ⇛ o_L ◃ u_i.
cohQB : Tm → Ctx × Ty
cohQB (coh Q B _) = Q , B
cohQB _ = ε , ⋆
QB : Ctx × Ty
QB = cohQB (comp (v (pΓ + mΔ + jS)) (arr ⋆ Lj (v (pΓ + jS))) (v (pΓ + iS)) (v (pΓ + yE)))
QA : Ctx × Ty
QA = cohQB (comp oL (arr ⋆ W0 Li) (v (pΓ + iS)) (v (pΓ + mΔ + iS)))
H0 : Ty
H0 = arr ⋆ (v 0) (v 1)
-- x y f⁻ f⁺ f↑ z k
QBu : Ctx
QBu = ε ▸ ⋆ ▸ ⋆ ▸ H0 ▸ H0 ▸ arr H0 (v 2) (v 3) ▸ ⋆ ▸ arr ⋆ (v 1) (v 5)
KgB : Tm
KgB = fillK (fst QB) (snd QB) (◇ ◂ false ◂ false ◂ true ◂ false ◂ false)
τb : Sub
τb = ⟨⟩ ,ₛ Lj ,ₛ v (pΓ + jS) ,ₛ v (pΓ + mΔ + jS) ,ₛ v (pΓ + mΔ + mΔ + jS) ,ₛ uX jS ,ₛ v (pΓ + iS) ,ₛ v (pΓ + yE)
cb : Tm
cb = coh QBu (arr (arr (arr ⋆ (v 0) (v 5)) (comp (v 2) H0 (v 5) (v 6)) (comp (v 3) H0 (v 5) (v 6)))
               KgB (Cy.rwT 0 1 (v 4) (arr H0 (v 2) (v 3)) (v 5) (v 6)))
         τb
-- w x f y g⁻ g⁺ g↑
QAu : Ctx
QAu = ε ▸ ⋆ ▸ ⋆ ▸ H0 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
KgA : Tm
KgA = fillK (fst QA) (snd QA) (◇ ◂ false ◂ false ◂ false ◂ false ◂ true)
τa : Sub
τa = ⟨⟩ ,ₛ W0 ,ₛ Li ,ₛ oL ,ₛ v (pΓ + iS) ,ₛ v (pΓ + mΔ + iS) ,ₛ v (pΓ + mΔ + mΔ + iS) ,ₛ uX iS
ca : Tm
ca = coh QAu (arr (arr (arr ⋆ (v 0) (v 3)) (comp (v 2) H0 (v 3) (v 4)) (comp (v 2) H0 (v 3) (v 5)))
               KgA (Cy.lwT 0 1 (v 2) (v 0) (v 6) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5))))
         τa
-- K_b and K_a: the sources of the end conversions.
Kb Ka : Tm
Kb = KgB [ τb ]tm
Ka = KgA [ τa ]tm
-- Decompose a right-nested vertical composite into n leaves.
unR : Nat → Tm → List Leaf
unR (suc (suc n)) (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ a ,ₛ b ,ₛ α ,ₛ c ,ₛ β)) = leaf α a b ∷ unR (suc n) β
unR _ t = leaf t (var 500) (var 500) ∷ []   -- last leaf: boundaries patched below

-- The 2-cell boundaries of a 3-cell, from its inferred type.
bnd3 : Ctx → Tm → Maybe (Tm × Tm × Tm × Tm)
bnd3 Γ′ t with tyH Γ′ t
... | just (arr (arr _ f g) a b) = just (a , b , f , g)
... | _ = nothing

-- Fix the last leaf's boundaries: its source is the previous target.
fixLast : Tm → List Leaf → List Leaf
fixLast g [] = []
fixLast g (leaf α a b ∷ []) = leaf α a g ∷ []
fixLast g (l ∷ (leaf α _ _ ∷ [])) = l ∷ leaf α (P3.lu l) g ∷ []
fixLast g (l ∷ ls) = l ∷ fixLast g ls

-- S3: lnest [Q1..Q6] ⇛ (o_L ◃ cone) ∙ β_σ.
S3c : Maybe (C3 × List Leaf)
S3c with mS3
... | just (a , b , f , g) =
  let ls = fixLast g (unR 6 a) in
  just (P3.vc3 x0 y0 (P3.cstep x0 y0 ls (lnest 0 6) rn6) (c3 S3 a b f g) , ls)
  where rn6 = vR (lf 0) (vR (lf 1) (vR (lf 2) (vR (lf 3) (vR (lf 4) (lf 5)))))
... | nothing = nothing

p3O : Nat → O2
p3O k = o2 (coneAt Δ k G σ hs) (Lk k) (v (pΓ + k)) (tm (o1 (πgk k) (Lk k) (Lk k) ⨾ hO k)) (g3 k)

lastOf : List Leaf → Leaf
lastOf [] = leaf junk junk junk
lastOf (l ∷ []) = l
lastOf (_ ∷ ls) = lastOf ls

lastLeaf : List Leaf → Tm
lastLeaf [] = var 600
lastLeaf (l ∷ []) = P3.lt l
lastLeaf (_ ∷ ls) = lastLeaf ls

------------------------------------------------------------------------
-- More local coherences.
-- (lu f ▹ g) ∙ (ru f ▹ g) ⇛ id(f;g)
luruR : O1 → O1 → C3
luruR f g = lc Q5 (σ5 f g) ((luO fQ5 ▹ gQ5) ∙ (ruO fQ5 ▹ gQ5)) (id2 (fQ5 ⨾ gQ5))
-- α ∙ id ⇛ α
unitDel : O2 → C3
unitDel α = lc Q2c (σ2 α) (αQ2 ∙ id2 (o1 (v 3) (v 0) (v 1))) αQ2

-- f ◃ Θ for Θ : α ⇛ β (α, β : a ⇒ b in x → yy), f : w → x.
Q3w : Ctx   -- w x f y a b α β Θ
Q3w = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3)
        ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
        ▸ arr (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)) (v 6) (v 7)
lw3 : O1 → Tm → C3 → C3
lw3 f yy Θ = lc Q3w (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ yy ,ₛ P3.h0 Θ ,ₛ P3.h1 Θ ,ₛ P3.cs Θ ,ₛ P3.cu Θ ,ₛ P3.ct Θ)
             (o1 (v 2) (v 0) (v 1) ◃ o2 (v 6) (v 1) (v 3) (v 4) (v 5))
             (o1 (v 2) (v 0) (v 1) ◃ o2 (v 7) (v 1) (v 3) (v 4) (v 5))
-- Θ ▹ g, g : y → z.
Q3r : Ctx   -- x y a b α β Θ z g
Q3r = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3) ▸ arr H01 (v 2) (v 3)
        ▸ arr (arr H01 (v 2) (v 3)) (v 4) (v 5) ▸ ⋆ ▸ arr ⋆ (v 1) (v 7)
rw3 : Tm → C3 → O1 → C3
rw3 xx Θ g = lc Q3r (⟨⟩ ,ₛ xx ,ₛ x g ,ₛ P3.h0 Θ ,ₛ P3.h1 Θ ,ₛ P3.cs Θ ,ₛ P3.cu Θ ,ₛ P3.ct Θ ,ₛ y g ,ₛ tm g)
               (o2 (v 4) (v 0) (v 1) (v 2) (v 3) ▹ o1 (v 8) (v 1) (v 7))
               (o2 (v 5) (v 0) (v 1) (v 2) (v 3) ▹ o1 (v 8) (v 1) (v 7))
-- f ◃ id(g) ⇛ ... : id(f;g) ⇛ f ◃ id(g), and f ◃ (α ∙ β) ⇛ (f ◃ α) ∙ (f ◃ β)
idLw : O1 → O1 → C3
idLw f g = lc Q5 (σ5 f g) (id2 (fQ5 ⨾ gQ5)) (fQ5 ◃ id2 gQ5)
idRw : O1 → O1 → C3     -- id(f) ▹ g ⇛ id(f;g)
idRw f g = lc Q5 (σ5 f g) (id2 fQ5 ▹ gQ5) (id2 (fQ5 ⨾ gQ5))
Qlv : Ctx   -- w x f y a b α c β
Qlv = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
        ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 5) (v 7)
lwDist : O1 → O2 → O2 → C3
lwDist f α β = lc Qlv (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α ,ₛ t β ,ₛ tm β)
  (fQ ◃ (aQ ∙ bQ)) ((fQ ◃ aQ) ∙ (fQ ◃ bQ))
  where fQ = o1 (v 2) (v 0) (v 1)
        aQ = o2 (v 6) (v 1) (v 3) (v 4) (v 5)
        bQ = o2 (v 8) (v 1) (v 3) (v 5) (v 7)
Qrv : Ctx   -- x y a b α c β z g
Qrv = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3) ▸ H01 ▸ arr H01 (v 3) (v 5) ▸ ⋆ ▸ arr ⋆ (v 1) (v 7)
rwDistI : O2 → O2 → O1 → C3   -- (α ▹ g) ∙ (β ▹ g) ⇛ (α ∙ β) ▹ g
rwDistI α β g = lc Qrv (⟨⟩ ,ₛ x α ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α ,ₛ t β ,ₛ tm β ,ₛ y g ,ₛ tm g)
  ((aQ ▹ gQ) ∙ (bQ ▹ gQ)) ((aQ ∙ bQ) ▹ gQ)
  where aQ = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
        bQ = o2 (v 6) (v 0) (v 1) (v 3) (v 5)
        gQ = o1 (v 8) (v 1) (v 7)

-- S6: str5 ∙ (ru′ ▹ y) ⇛ (o_L ◃ ru′) ∙ h′_y, str5 = ((o_L ◃ ru′) ∙ h′_y) ∙ (lu′ ▹ y).
S6 : C3
S6 = P3.vcs x0 y0 (fst r1) (fst r2 ∷ [])
  where
  l0 = lfO (oL1 ◃ ruO (h′O iS)) ∷ lfO ho2′ ∷ lfO (luO (h′O jS) ▹ s1) ∷ lfO (ruO (h′O jS) ▹ s1) ∷ []
  r1 = rwr x0 y0 l0 2 2 (luruR (h′O jS) s1) (lfO (id2 (h′O jS ⨾ s1)) ∷ [])
  r2 = rwr x0 y0 (snd r1) 1 2 (unitDel ho2′) (lfO ho2′ ∷ [])

-- The cone laws at h′ (sort k).
coneLawL coneLawR : Nat → Tm
coneLawL k = bnd (law lawL pCone pt) 0 (θtel Δ k) (G ++ₛ σ ++ₛ hs′)
coneLawR k = bnd (law lawR pCone pt) 0 (θtel Δ k) (G ++ₛ σ ++ₛ hs′)

-- DES destructor at t (given t's type).
sphS : Ty → Sub
sphS ⋆ = ⟨⟩
sphS (arr A a b) = sphS A ,ₛ a ,ₛ b
dimT : Ty → Nat
dimT ⋆ = 0
dimT (arr A _ _) = suc (dimT A)
dstT : Des.DesKind → Tm → Maybe Ty → Tm
dstT k t (just A) = bnd (dz (Des.des k (dimT A))) 0 ε (sphS A ,ₛ t)
dstT k t nothing  = junk
-- A 3-cell term as a C3, boundaries from its inferred type.
mkC3 : Tm → Maybe (Tm × Tm × Tm × Tm) → C3
mkC3 t (just (a , b , f , g)) = c3 t a b f g
mkC3 t nothing = c3 junk junk junk junk junk
asC3 : Tm → C3
asC3 t = mkC3 t (bnd3 Γ t)

coneYh′ : Tm
coneYh′ = bnd (cell pConeY fwd pt) yE Δ (G ++ₛ σ ++ₛ hs′)
rn6 : E
rn6 = vR (lf 0) (vR (lf 1) (vR (lf 2) (vR (lf 3) (vR (lf 4) (lf 5)))))

πσO πgh′O : Nat → O1
πσO k = o1 (g3 k) (Lk k) (v (pΓ + k))
πgh′O k = o1 (πgk k) (Lk k) (Lk k) ⨾ h′O k
p4O c′O : Nat → O2
p4O k = o2 (coneIAt Δ k G σ hs′) (Lk k) (v (pΓ + k)) (g3 k) (tm (πgh′O k))
c′O k = o2 (coneAt Δ k G σ hs′) (Lk k) (v (pΓ + k)) (tm (πgh′O k)) (g3 k)

S4go : Tm → Tm → Tm → Tm → C3
S4go a b f g =
  let PL = fixLast g (unR 2 a)      -- [o_L ◃ c′, β_σ]
      QL = fixLast g (unR 6 b)      -- [Q1′ .. Q6′]
      βσ = lastLeaf PL
      βl = lastOf PL
      βO = o2 βσ x0 y0 (P3.ls βl) (P3.lu βl)
      cY = P3.vc3 x0 y0 (c3 coneYh′ a b f g) (P3.cstep x0 y0 QL rn6 (lnest 0 6))
      l0 = βl ∷ lfO (p4O jS ▹ s1) ∷ []
      r1 = rwr x0 y0 l0 0 1 (unitIns βO) (lfO (id2 (oL1 ⨾ πσO iS)) ∷ βl ∷ [])
      dL = mdL
      θu = P3.vcs x0 y0 (idLw oL1 (πσO iS)) (lw3 oL1 y0 dL ∷ lwDist oL1 (p4O iS) (c′O iS) ∷ [])
      r2 = rwr x0 y0 (snd r1) 0 1 θu (lfO (oL1 ◃ p4O iS) ∷ lfO (oL1 ◃ c′O iS) ∷ [])
      r3 = rwr x0 y0 (snd r2) 1 2 cY QL
      θl = P3.vcs x0 y0 (rwDistI (c′O jS) (p4O jS) s1) (rw3 Lj mLawR s1 ∷ idRw (πgh′O jS) s1 ∷ [])
      r4 = rwr x0 y0 (snd r3) 6 2 θl (lfO (id2 (πgh′O jS ⨾ s1)) ∷ [])
      Q5L = o2 (P3.lt (lastOf (takeL 6 (snd r3)))) x0 y0 (P3.ls (lastOf (takeL 6 (snd r3)))) (P3.lu (lastOf (takeL 6 (snd r3))))
      r5 = rwr x0 y0 (snd r4) 5 2 (unitDel Q5L) (lastOf (takeL 6 (snd r3)) ∷ [])
  in P3.vcs x0 y0 (fst r1) (fst r2 ∷ fst r3 ∷ fst r4 ∷ fst r5 ∷ [])

S4core : C3
S4core = maybe′ (λ { (a , b , f , g) → S4go a b f g }) (c3 junk junk junk junk junk) mS4

------------------------------------------------------------------------
-- Body level (inside Λ over Δ): the variable model is bvar 0 0..m-1.
Γd : Ctx
Γd = Γp ⧺ openTel pΓ Δ
opB : Tm → Tm
opB = opTm 0 (fresh pΓ mΔ)
opC3 : C3 → C3
opC3 c = c3 (opB (P3.ct c)) (opB (P3.cs c)) (opB (P3.cu c)) (opB (P3.h0 c)) (opB (P3.h1 c))
okB : Tm → Tm → C3 → Bool
okB xx yy c = ok3′ Γd (opB xx) (opB yy) (opC3 c)
tyB : Tm → Maybe Ty
tyB t = tyH Γd (opB t)
mutual
  clTm : Nat → Tm → Tm      -- close: var (pΓ + j) ↦ bvar d j (Γd's last m variables are the model)
  clTm d (var i) = if i <ℕ pΓ then var i else bvar d (i ∸ pΓ)
  clTm d (coh Q A τ) = coh Q A (clSub d τ)
  clTm d (bnd b y′ D τ) = bnd b y′ (clTel (suc d) D) (clSub d τ)
  clTm d t = t
  clTy : Nat → Ty → Ty
  clTy d ⋆ = ⋆
  clTy d (arr A a b) = arr (clTy d A) (clTm d a) (clTm d b)
  clTel : Nat → Ctx → Ctx
  clTel d ε = ε
  clTel d (D ▸[ ms ] A) = clTel d D ▸[ ms ] clTy d A
  clSub : Nat → Sub → Sub
  clSub d ⟨⟩ = ⟨⟩
  clSub d (τ ,ₛ t) = clSub d τ ,ₛ clTm d t
clM : Maybe (Tm × Tm × Tm × Tm) → Maybe (Tm × Tm × Tm × Tm)
clM (just (a , b , f , g)) = just (clTm 0 a , clTm 0 b , clTm 0 f , clTm 0 g)
clM nothing = nothing
asC3B : Tm → C3     -- boundaries read off the opened type, closed again
asC3B t = mkC3 t (clM (bnd3 Γd (opB t)))

Xv πv : Nat → Tm
Xv k = bvar 0 k
πv k = πX Δ k
sv : Tm
sv = bvar 0 yE
πO : Nat → O1
πO k = o1 (πv k) (Lk k) (Xv k)
sO : O1
sO = o1 sv (Xv jS) (Xv iS)
πgO idLO : Nat → O1
πgO k = o1 (πgk k) (Lk k) (Lk k)
idLO k = idO (Lk k)
oLO : O1
oLO = oL1
-- η's and β's telescopes at sort k: a map f : W → L_k (η), a body
-- c : W → X_k (β).
ηTel : Tm → Nat → Tm → Ctx
ηTel W k f = θtel Δ k ▸ tag ⋆ W ▸ tag (arr ⋆ W (Lk k)) f
βTel : Tm → Nat → Tm → Ctx
βTel W k c = θtel Δ k ▸ tag ⋆ W ▸ tag (arr ⋆ W (Xv k)) c
βTel2 : Tm → Nat → O2 → Ctx
βTel2 W k α = θtel Δ k ▸ tag ⋆ W ▸ tag (ty2 α) (tm α)
bvM : Sub
bvM = bvPreL mΔ
triF triB : Nat → Tm → Tm      -- η_f ▹ π ⇛ β_{f;π} and back (W = L_k)
triF k f = bnd (cell pTri fwd pt) 0 (ηTel (Lk k) k f) bvM
triB k f = bnd (cell pTri bwd pt) 0 (ηTel (Lk k) k f) bvM
βc βcI : Tm → Nat → Tm → Tm
βc  W k c = bnd (old (brep kBeta pt)) 0 (βTel W k c) bvM
βcI W k c = bnd (old (brep kBetaI pt)) 0 (βTel W k c) bvM
βLawL βLawR : Tm → Nat → Tm → Tm
βLawL W k c = bnd (law lawL pBeta pt) 0 (βTel W k c) bvM
βLawR W k c = bnd (law lawR pBeta pt) 0 (βTel W k c) bvM
ηLawL : Tm → Nat → Tm → Tm
ηLawL W k f = bnd (law lawL pEta pt) 0 (ηTel W k f) ⟨⟩
βcell βcellI : Nat → O2 → Tm
βcell  k α = bnd (old (brep kBeta pt)) 0 (βTel2 (Lk k) k α) bvM
βcellI k α = bnd (old (brep kBetaI pt)) 0 (βTel2 (Lk k) k α) bvM
-- η and Λ at maps W → L_k.
lamMapW : Tm → Nat → Tm → Tm
lamMapW W k a = lamOf (θtel Δ k) W (arr ⋆ W (bvar 0 k)) a
etaW etaIW : Tm → Nat → Tm → Tm
etaW  W k f = bnd (old (brep kEta pt))  0 (ηTel W k f) ⟨⟩
etaIW W k f = bnd (old (brep kEtaI pt)) 0 (ηTel W k f) ⟨⟩

-- e's pieces at sort k.
eP1 eP2 eP3 : Nat → Tm
eP1 k = etaIAt Δ k (idT (Lk k))
eP2 k = lamCell Δ k (iX Δ k) (πv k) (ru (Lk k) (Xv k) (πv k))
eP3 k = lamCell Δ k (πv k) (gX Δ k) (cXI Δ k)

-- (lnest of n leaves) ▹ k ⇛ lnest of the whiskered leaves.
varO : Nat → O2
varO j = o2 (v (suc (P3.gIx (suc j)))) (v 0) (v 1) (v (P3.gIx j)) (v (P3.gIx (suc j)))
lnO : List O2 → O2
lnO [] = o2 junk junk junk junk junk
lnO (a ∷ as) = go a as
  where go : O2 → List O2 → O2
        go acc [] = acc
        go acc (b ∷ bs) = go (acc ∙ b) bs
upToL : Nat → List Nat
upToL zero = []
upToL (suc n) = upToL n ++ (n ∷ [])
mapL : {A B : Set} → (A → B) → List A → List B
mapL f [] = []
mapL f (x ∷ xs) = f x ∷ mapL f xs
rwDistN : List O2 → O1 → C3
rwDistN ls k = lc Q τ (lnO vs ▹ kQ) (lnO (mapL (λ a → a ▹ kQ) vs))
  where
  nL = lenA ls
  Q = P3.Qn nL ▸ ⋆ ▸ arr ⋆ (v 1) (v (suc (suc (P3.gIx nL))))
  kQ = o1 (v (suc (suc (suc (P3.gIx nL))))) (v 1) (v (suc (suc (P3.gIx nL))))
  vs = mapL varO (upToL nL)
  τs : List O2 → Sub → Sub
  τs [] acc = acc
  τs (a ∷ as) acc = τs as (acc ,ₛ t a ,ₛ tm a)
  hdS : List O2 → Sub
  hdS [] = ⟨⟩
  hdS (a ∷ as) = τs (a ∷ as) (⟨⟩ ,ₛ x a ,ₛ y a ,ₛ s a)
  τ = hdS ls ,ₛ y k ,ₛ tm k

-- Body-level 2-cells at sort k.
LmO : Nat → Tm → O1
LmO k c = o1 (lamMap Δ k c) (Lk k) (Lk k)
βO βIO : Nat → Tm → O2
βO  k c = o2 (βc (Lk k) k c)  (Lk k) (Xv k) (tm (LmO k c ⨾ πO k)) c
βIO k c = o2 (βcI (Lk k) k c) (Lk k) (Xv k) c (tm (LmO k c ⨾ πO k))
iπ gπ : Nat → Tm
iπ k = iX Δ k
gπ k = gX Δ k
-- η and η⁻ at f : W → L_k, as 2-cells.
ηO ηIO : Tm → Nat → Tm → O2
ηO  W k f = o2 (etaW W k f) W (Lk k) (lamMapW W k (tm (o1 f W (Lk k) ⨾ πO k))) f
ηIO W k f = o2 (etaIW W k f) W (Lk k) f (lamMapW W k (tm (o1 f W (Lk k) ⨾ πO k)))
E1 E2 E3 E4 eO : Nat → O2
E1 k = o2 (eP1 k) (Lk k) (Lk k) (idT (Lk k)) (lamMap Δ k (iπ k))
E2 k = o2 (eP2 k) (Lk k) (Lk k) (lamMap Δ k (iπ k)) (lamMap Δ k (πv k))
E3 k = o2 (eP3 k) (Lk k) (Lk k) (lamMap Δ k (πv k)) (lamMap Δ k (gπ k))
E4 k = o2 (etaAt Δ k (πgk k)) (Lk k) (Lk k) (lamMap Δ k (gπ k)) (πgk k)
eO k = ((E1 k ∙ E2 k) ∙ E3 k) ∙ E4 k
ηidO : Nat → O2
ηidO k = o2 (etaAt Δ k (idT (Lk k))) (Lk k) (Lk k) (lamMap Δ k (iπ k)) (idT (Lk k))
ruπ cXIO : Nat → O2
ruπ k = ruO (πO k)
cXIO k = o2 (cXI Δ k) (Lk k) (Xv k) (πv k) (gπ k)

-- Reversal of a 3-cell by (DES): its left inverse.
revC : Ctx → C3 → C3
revC Γ′ c = c3 (dstT Des.linvK (P3.ct c) (tyH Γ′ (P3.ct c))) (P3.cu c) (P3.cs c) (P3.h0 c) (P3.h1 c)

------------------------------------------------------------------------
-- Invertible steps: each 3-cell with its reverse.
Bi : Set
Bi = C3 × C3
lcB : Ctx → Sub → O2 → O2 → Bi
lcB Q τ l r = lc Q τ l r , lc Q τ r l
revB : Bi → Bi
revB (f , r) = r , f
-- (vcsB's reverse: start from the last reversed and go back; fix the head)
vcsB : Tm → Tm → List Bi → Bi
vcsB xx yy bs = P3.vcs xx yy (hd1 (mapL fst bs)) (tl1 (mapL fst bs)) ,
                 P3.vcs xx yy (hd1 (rv (mapL snd bs))) (tl1 (rv (mapL snd bs)))
  where
  hd1 : List C3 → C3
  hd1 [] = c3 junk junk junk junk junk
  hd1 (c ∷ _) = c
  tl1 : List C3 → List C3
  tl1 [] = []
  tl1 (_ ∷ cs) = cs
  rv : List C3 → List C3
  rv [] = []
  rv (c ∷ cs) = rv cs ++ (c ∷ [])

-- A path of rewrites, run forwards; the reverse runs the ops back.
record Op : Set where
  constructor op
  field oi ok′ : Nat
        oΦ : Bi
        ons : List Leaf
runP : Tm → Tm → List Leaf → List Op → Bi × List Leaf
runP xx yy ls ops = go ls ops [] []
  where
  go : List Leaf → List Op → List C3 → List C3 → Bi × List Leaf
  go cur [] fs rs = (P3.vcs xx yy (hd (fs)) (tl fs) , P3.vcs xx yy (hd rs) (tl rs)) , cur
    where hd : List C3 → C3
          hd [] = c3 junk junk junk junk junk
          hd (c ∷ _) = c
          tl : List C3 → List C3
          tl [] = []
          tl (_ ∷ cs) = cs
  go cur (op i k Φ ns ∷ ops′) fs rs =
    let fr = rwr xx yy cur i k (fst Φ) ns
        old = takeL k (dropL i cur)
        rr = rwr xx yy (snd fr) i (lenA ns) (snd Φ) old
    in go (snd fr) ops′ (fs ++ (fst fr ∷ [])) (fst rr ∷ rs)
-- a final reshaping step as an op-free cstep pair
csB : Tm → Tm → List Leaf → E → E → Bi
csB xx yy ls e₁ e₂ = P3.cstep xx yy ls e₁ e₂ , P3.cstep xx yy ls e₂ e₁

-- Bi generators.
lawB : Ctx → Tm → Bi       -- a law and its (DES) inverse
lawB Γ′ t = lawBGo (mkC3 t (bnd3 Γ′ t))
  where lawBGo : C3 → Bi
        lawBGo c = c , revC Γ′ c
lawBb : Tm → Bi           -- body level (types read off the opened term)
lawBb t = go (asC3B t) (tyB t >>= λ A → just (clTy 0 A))
  where go : C3 → Maybe Ty → Bi
        go c A = c , c3 (dstT Des.linvK t A) (P3.cu c) (P3.cs c) (P3.h0 c) (P3.h1 c)
pairB : Tm → Tm → Bi      -- body level fwd / bwd cells
pairB f r = asC3B f , asC3B r
rw3B : Tm → Bi → O1 → Bi
rw3B xx b g = rw3 xx (fst b) g , rw3 xx (snd b) g
unitInsRB unitDelLB unitInsB unitDelB : O2 → Bi
unitInsRB α = lcB Q2c (σ2 α) αQ2 (αQ2 ∙ id2 (o1 (v 3) (v 0) (v 1)))
unitDelLB α = lcB Q2c (σ2 α) (id2 (o1 (v 2) (v 0) (v 1)) ∙ αQ2) αQ2
unitInsB α = lcB Q2c (σ2 α) αQ2 (id2 (o1 (v 2) (v 0) (v 1)) ∙ αQ2)
unitDelB α = lcB Q2c (σ2 α) (αQ2 ∙ id2 (o1 (v 3) (v 0) (v 1))) αQ2
idRwB : O1 → O1 → Bi
idRwB f g = lcB Q5 (σ5 f g) (id2 fQ5 ▹ gQ5) (id2 (fQ5 ⨾ gQ5))
idLwB : O1 → O1 → Bi     -- id(f;g) ⇛ f ◃ id(g)
idLwB f g = lcB Q5 (σ5 f g) (id2 (fQ5 ⨾ gQ5)) (fQ5 ◃ id2 gQ5)
rwDistIB : O2 → O2 → O1 → Bi
rwDistIB α β g = rwDistI α β g , lc Qrv (⟨⟩ ,ₛ x α ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α ,ₛ t β ,ₛ tm β ,ₛ y g ,ₛ tm g)
  ((aQ ∙ bQ) ▹ gQ) ((aQ ▹ gQ) ∙ (bQ ▹ gQ))
  where aQ = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
        bQ = o2 (v 6) (v 0) (v 1) (v 3) (v 5)
        gQ = o1 (v 8) (v 1) (v 7)
lwDistB : O1 → O2 → O2 → Bi
lwDistB f α β = lwDist f α β , lc Qlv (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α ,ₛ t β ,ₛ tm β)
  ((fQ ◃ aQ) ∙ (fQ ◃ bQ)) (fQ ◃ (aQ ∙ bQ))
  where fQ = o1 (v 2) (v 0) (v 1)
        aQ = o2 (v 6) (v 1) (v 3) (v 4) (v 5)
        bQ = o2 (v 8) (v 1) (v 3) (v 5) (v 7)
rwDistNB : List O2 → O1 → Bi
rwDistNB ls k = rwDistN ls k , revLC (rwDistN ls k)
  where
  revLC : C3 → C3
  revLC (c3 (coh Q (arr A l r) τ) a b f g) = c3 (coh Q (arr A r l) τ) b a f g
  revLC c = c

idc : Nat → Tm → O2
idc k c = id2 (o1 c (Lk k) (Xv k))

-- M1 (Bi): η⁻_id ▹ π ⇛ β⁻_{id;π}, at sort k.
M1B : Nat → Bi
M1B k = fst (runP (Lk k) (Xv k) (lfO (E1 k ▹ πO k) ∷ [])
  ( op 0 1 (unitInsRB (E1 k ▹ πO k)) (lfO (E1 k ▹ πO k) ∷ lfO (id2 (LmO k (iπ k) ⨾ πO k)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR (Lk k) k (iπ k)))) (lfO (βO k (iπ k)) ∷ lfO (βIO k (iπ k)) ∷ [])
  ∷ op 1 1 (pairB (triB k (idT (Lk k))) (triF k (idT (Lk k)))) (lfO (ηidO k ▹ πO k) ∷ [])
  ∷ op 0 2 (vcsB (Lk k) (Xv k) (rwDistIB (E1 k) (ηidO k) (πO k) ∷ rw3B (Lk k) (lawBb (ηLawL (Lk k) k (idT (Lk k)))) (πO k)
                                ∷ idRwB (idLO k) (πO k) ∷ []))
           (lfO (id2 (idLO k ⨾ πO k)) ∷ [])
  ∷ op 0 2 (unitDelLB (βIO k (iπ k))) (lfO (βIO k (iπ k)) ∷ [])
  ∷ []))

MβB : Nat → O2 → O2 → Bi
MβB k E α = fst (runP (Lk k) (Xv k) (lfO (E ▹ πO k) ∷ [])
  ( op 0 1 (unitInsRB (E ▹ πO k)) (lfO (E ▹ πO k) ∷ lfO (id2 (LmO k (t α) ⨾ πO k)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR (Lk k) k (t α)))) (lfO (βO k (t α)) ∷ lfO (βIO k (t α)) ∷ [])
  ∷ op 0 2 (pairB (βcell k α) (βcellI k α)) (lfO (βO k (s α)) ∷ lfO α ∷ [])
  ∷ []))

F1B : Nat → Bi
F1B k = vcsB (Lk k) (Xv k) (rwDistNB (E1 k ∷ E2 k ∷ E3 k ∷ E4 k ∷ []) (πO k) ∷ fst (runP (Lk k) (Xv k)
  (mapL (λ E → lfO (E ▹ πO k)) (E1 k ∷ E2 k ∷ E3 k ∷ E4 k ∷ []))
  ( op 3 1 (pairB (triF k (πgk k)) (triB k (πgk k))) (lfO (βO k (gπ k)) ∷ [])
  ∷ op 2 1 (MβB k (E3 k) (cXIO k)) (lfO (βO k (πv k)) ∷ lfO (cXIO k) ∷ lfO (βIO k (gπ k)) ∷ [])
  ∷ op 1 1 (MβB k (E2 k) (ruπ k)) (lfO (βO k (iπ k)) ∷ lfO (ruπ k) ∷ lfO (βIO k (πv k)) ∷ [])
  ∷ op 0 1 (M1B k) (lfO (βIO k (iπ k)) ∷ [])
  ∷ op 0 2 (lawBb (βLawL (Lk k) k (iπ k))) (lfO (idc k (iπ k)) ∷ [])
  ∷ op 0 2 (unitDelLB (ruπ k)) (lfO (ruπ k) ∷ [])
  ∷ op 1 2 (lawBb (βLawL (Lk k) k (πv k))) (lfO (idc k (πv k)) ∷ [])
  ∷ op 0 2 (unitDelB (ruπ k)) (lfO (ruπ k) ∷ [])
  ∷ op 2 2 (lawBb (βLawL (Lk k) k (gπ k))) (lfO (idc k (gπ k)) ∷ [])
  ∷ op 1 2 (unitDelB (cXIO k)) (lfO (cXIO k) ∷ [])
  ∷ [])) ∷ [])

okBB : Tm → Tm → Bi → Bool
okBB xx yy b = okB xx yy (fst b) ∧ okB xx yy (snd b)

------------------------------------------------------------------------
-- Local coherences for Φ (all invertible: lcB).
U2 : O1 → O2          -- f ; id ⇒ id ; f
U2 f = o2 (coh Q1c (arr (arr ⋆ (v 0) (v 1)) (tm (fq ⨾ idO (v 1))) (tm (idO (v 0) ⨾ fq))) (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f))
          (x f) (y f) (tm (f ⨾ idO (y f))) (tm (idO (x f) ⨾ f))
  where Q1c = ε ▸ ⋆ ▸ ⋆ ▸ H01
        fq = o1 (v 2) (v 0) (v 1)
-- (x,y,i,g,e,z,f,w,k): (e ▹ f) ▹ k ⇛ asL(i,f,k) ∙ (e ▹ (f;k)) ∙ asR(g,f,k)
Qe3 : Ctx
Qe3 = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3) ▸ ⋆ ▸ arr ⋆ (v 1) (v 5) ▸ ⋆ ▸ arr ⋆ (v 5) (v 7)
rwAssocB : O2 → O1 → O1 → Bi
rwAssocB e f k = lcB Qe3 (⟨⟩ ,ₛ x e ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y f ,ₛ tm f ,ₛ y k ,ₛ tm k)
  ((eQ ▹ fQ) ▹ kQ) ((asL iQ fQ kQ ∙ (eQ ▹ (fQ ⨾ kQ))) ∙ asR gQ fQ kQ)
  where eQ = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
        iQ = o1 (v 2) (v 0) (v 1)
        gQ = o1 (v 3) (v 0) (v 1)
        fQ = o1 (v 6) (v 1) (v 5)
        kQ = o1 (v 8) (v 5) (v 7)
-- chain (x,y,g,z,f,w,k): asR(g,f,k) ∙ asL(g,f,k) ⇛ id(g;(f;k))
Qch : Ctx
Qch = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ ⋆ ▸ arr ⋆ (v 3) (v 5)
gC fC kC : O1
gC = o1 (v 2) (v 0) (v 1)
fC = o1 (v 4) (v 1) (v 3)
kC = o1 (v 6) (v 3) (v 5)
σch : O1 → O1 → O1 → Sub
σch g f k = ⟨⟩ ,ₛ x g ,ₛ y g ,ₛ tm g ,ₛ y f ,ₛ tm f ,ₛ y k ,ₛ tm k
asRLB : O1 → O1 → O1 → Bi
asRLB g f k = lcB Qch (σch g f k) (asR gC fC kC ∙ asL gC fC kC) (id2 (gC ⨾ (fC ⨾ kC)))
-- id(g;(f;k)) ⇛ asR ∙ id((g;f);k) ∙ asL
idAsB : O1 → O1 → O1 → Bi
idAsB g f k = lcB Qch (σch g f k) (id2 (gC ⨾ (fC ⨾ kC))) ((asR gC fC kC ∙ id2 ((gC ⨾ fC) ⨾ kC)) ∙ asL gC fC kC)
-- (x,y,i,g,e,z,c,d,α): (e ▹ c) ∙ (g ◃ α) ⇛ (i ◃ α) ∙ (e ▹ d)
Qint : Ctx
Qint = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ H01 ▸ arr H01 (v 2) (v 3) ▸ ⋆ ▸ arr ⋆ (v 1) (v 5) ▸ arr ⋆ (v 1) (v 5)
         ▸ arr (arr ⋆ (v 1) (v 5)) (v 6) (v 7)
interB : O2 → O2 → Bi
interB e α = lcB Qint (⟨⟩ ,ₛ x e ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y α ,ₛ s α ,ₛ t α ,ₛ tm α)
  ((eQ ▹ cQ) ∙ (gQ ◃ aQ)) ((iQ ◃ aQ) ∙ (eQ ▹ dQ))
  where eQ = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
        iQ = o1 (v 2) (v 0) (v 1)
        gQ = o1 (v 3) (v 0) (v 1)
        cQ = o1 (v 6) (v 1) (v 5)
        dQ = o1 (v 7) (v 1) (v 5)
        aQ = o2 (v 8) (v 1) (v 5) (v 6) (v 7)
-- id_x ◃ α ⇛ ru(c) ∙ α ∙ lu(d)    (Q2c: x y c d α)
idLαB : O2 → Bi
idLαB α = lcB Q2c (σ2 α) (idO (v 0) ◃ αQ2) ((ruO cQ ∙ αQ2) ∙ luO dQ)
  where cQ = o1 (v 2) (v 0) (v 1)
        dQ = o1 (v 3) (v 0) (v 1)
-- Q5 (x y f z k): (U(f) ▹ k) ∙ asL(id,f,k) ∙ ru(f;k) ⇛ asL(f,id,k) ∙ (f ◃ ru(k))
A8B : O1 → O1 → Bi
A8B f k = lcB Q5 (σ5 f k) ((((U2 fQ5) ▹ gQ5) ∙ asL (idO (v 0)) fQ5 gQ5) ∙ ruO (fQ5 ⨾ gQ5))
                          (asL fQ5 (idO (v 1)) gQ5 ∙ (fQ5 ◃ ruO gQ5))
-- lu(f;k) ∙ asR(id,f,k) ∙ (ru(f) ▹ k) ⇛ id(f;k)
A9B : O1 → O1 → Bi
A9B f k = lcB Q5 (σ5 f k) ((luO (fQ5 ⨾ gQ5) ∙ asR (idO (v 0)) fQ5 gQ5) ∙ (ruO fQ5 ▹ gQ5)) (id2 (fQ5 ⨾ gQ5))
-- (w,x,f,y,i,g,e,z,k): (f ◃ e) ▹ k ⇛ asL(f,i,k) ∙ (f ◃ (e ▹ k)) ∙ asR(f,g,k)
Qlr : Ctx
Qlr = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
        ▸ ⋆ ▸ arr ⋆ (v 3) (v 7)
lrB : O1 → O2 → O1 → Bi
lrB f e k = lcB Qlr (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y k ,ₛ tm k)
  ((fQ ◃ eQ) ▹ kQ) ((asL fQ iQ kQ ∙ (fQ ◃ (eQ ▹ kQ))) ∙ asR fQ gQ kQ)
  where fQ = o1 (v 2) (v 0) (v 1)
        iQ = o1 (v 4) (v 1) (v 3)
        gQ = o1 (v 5) (v 1) (v 3)
        eQ = o2 (v 6) (v 1) (v 3) (v 4) (v 5)
        kQ = o1 (v 8) (v 3) (v 7)

-- Body atoms for Φ (hom L_j → X_i in the body).
J1t : Tm
J1t = pickOr (j1CompsC Δ bvM) yE junk
J1O : O2
J1O = o2 J1t Lj (Xv iS) (tm (oLO ⨾ πO iS)) (tm (πO jS ⨾ sO))
-- e ▹ (f;k) ⇛ asR(i,f,k) ∙ ((e ▹ f) ▹ k) ∙ asL(g,f,k)
rwAssoc2B : O2 → O1 → O1 → Bi
rwAssoc2B e f k = lcB Qe3 (⟨⟩ ,ₛ x e ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y f ,ₛ tm f ,ₛ y k ,ₛ tm k)
  (eQ ▹ (fQ ⨾ kQ)) ((asR iQ fQ kQ ∙ ((eQ ▹ fQ) ▹ kQ)) ∙ asL gQ fQ kQ)
  where eQ = o2 (v 4) (v 0) (v 1) (v 2) (v 3)
        iQ = o1 (v 2) (v 0) (v 1)
        gQ = o1 (v 3) (v 0) (v 1)
        fQ = o1 (v 6) (v 1) (v 5)
        kQ = o1 (v 8) (v 5) (v 7)

-- coneY along π_X : G → (variable model), and the cone laws there.
πXmor : Sub
πXmor = G ++ₛ bvM ++ₛ j1CompsC Δ bvM
cYXf cYXb : Tm
cYXf = bnd (cell pConeY fwd pt) yE Δ πXmor
cYXb = bnd (cell pConeY bwd pt) yE Δ πXmor
cXlawL cXlawR : Nat → Tm
cXlawL k = bnd (law lawL pCone pt) 0 (θtel Δ k) πXmor
cXlawR k = bnd (law lawR pCone pt) 0 (θtel Δ k) πXmor
cYXc : C3
cYXc = mcYX
RL : List Leaf          -- R1 .. R6 (closed)
RL = mRL
nthLf : List Leaf → Nat → Leaf
nthLf [] _ = leaf junk junk junk
nthLf (l ∷ _) zero = l
nthLf (_ ∷ ls) (suc n) = nthLf ls n
-- β_G from R2 = β_G ▹ π (a right whisker: its 5th argument).
whArg : Tm → Tm
whArg (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ α ,ₛ _ ,ₛ _)) = α
whArg _ = junk
βGO : O2
βGO = o2 (whArg (P3.lt (nthLf RL 1))) Lj Li (tm (oLO ⨾ πgO iS)) (tm (πgO jS ⨾ oLO))
cXO : Nat → O2
cXO k = o2 (cX Δ k) (Lk k) (Xv k) (gπ k) (πv k)

LHSO RHSO : O2
LHSO = (U2 oLO ∙ (eO jS ▹ oLO)) ▹ πO iS
RHSO = ((oLO ◃ eO iS) ∙ βGO) ▹ πO iS

lw3y : O1 → Tm → Bi → Bi    -- f ◃ Θ, Θ's 2-cells into yy
lw3y f yy b = lw3 f yy (fst b) , lw3 f yy (snd b)

xb yb : Tm
xb = Lj
yb = Xv iS

-- id(πg_j;(π_j;y)) ⇛ asR ∙ cX▹y ∙ cXI▹y ∙ asL
θbB : Bi
θbB = fst (runP xb yb (lfO (id2 (πgO jS ⨾ (πO jS ⨾ sO))) ∷ [])
  ( op 0 1 (idAsB (πgO jS) (πO jS) sO) (lfO (asR (πgO jS) (πO jS) sO) ∷ lfO (id2 ((πgO jS ⨾ πO jS) ⨾ sO)) ∷ lfO (asL (πgO jS) (πO jS) sO) ∷ [])
  ∷ op 1 1 (revB (idRwB (πgO jS ⨾ πO jS) sO)) (lfO (id2 (πgO jS ⨾ πO jS) ▹ sO) ∷ [])
  ∷ op 1 1 (rw3B Lj (revB (lawBb (cXlawR jS))) sO) (lfO ((cXO jS ∙ cXIO jS) ▹ sO) ∷ [])
  ∷ op 1 1 (rwDistNB (cXO jS ∷ cXIO jS ∷ []) sO) (lfO (cXO jS ▹ sO) ∷ lfO (cXIO jS ▹ sO) ∷ [])
  ∷ []))
rn6B : Bi   -- rnest R ⇛ (o_L ◃ cX) ∙ J1, from lnest R
rn6B = P3.vc3 xb yb (P3.cstep xb yb RL (lnest 0 6) rn6) (asC3B cYXb) ,
       P3.vc3 xb yb cYXc (P3.cstep xb yb RL rn6 (lnest 0 6))
R4O : O2
R4O = o2 (P3.lt (nthLf RL 3)) xb yb (P3.ls (nthLf RL 3)) (P3.lu (nthLf RL 3))
-- The mate of coneY along π_X for cone⁻.
M2pB : Bi
M2pB = fst (runP xb yb (lfO (oLO ◃ cXIO iS) ∷ takeL 4 RL)
  ( op 4 1 (unitInsRB R4O) (nthLf RL 3 ∷ lfO (id2 (πgO jS ⨾ (πO jS ⨾ sO))) ∷ [])
  ∷ op 5 1 θbB (lfO (asR (πgO jS) (πO jS) sO) ∷ lfO (cXO jS ▹ sO) ∷ lfO (cXIO jS ▹ sO) ∷ lfO (asL (πgO jS) (πO jS) sO) ∷ [])
  ∷ op 1 6 rn6B (lfO (oLO ◃ cXO iS) ∷ lfO J1O ∷ [])
  ∷ op 0 2 (vcsB xb yb (revB (lwDistB oLO (cXIO iS) (cXO iS)) ∷ lw3y oLO (Xv iS) (lawBb (cXlawL iS)) ∷ revB (idLwB oLO (πO iS)) ∷ []))
           (lfO (id2 (oLO ⨾ πO iS)) ∷ [])
  ∷ op 0 2 (unitDelLB J1O) (lfO J1O ∷ [])
  ∷ []))

PathB : Bi × List Leaf
PathB = runP xb yb (lfO RHSO ∷ lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (πgO jS ◃ J1O) ∷ [])
  ( op 0 1 (rwDistNB ((oLO ◃ eO iS) ∷ βGO ∷ []) (πO iS)) (lfO ((oLO ◃ eO iS) ▹ πO iS) ∷ lfO (βGO ▹ πO iS) ∷ [])
  ∷ op 0 1 (lrB oLO (eO iS) (πO iS)) (lfO (asL oLO (idLO iS) (πO iS)) ∷ lfO (oLO ◃ (eO iS ▹ πO iS)) ∷ lfO (asR oLO (πgO iS) (πO iS)) ∷ [])
  ∷ op 1 1 (vcsB xb yb (lw3y oLO (Xv iS) (F1B iS) ∷ lwDistB oLO (ruπ iS) (cXIO iS) ∷ [])) (lfO (oLO ◃ ruπ iS) ∷ lfO (oLO ◃ cXIO iS) ∷ [])
  ∷ op 2 5 M2pB (lfO J1O ∷ lfO (cXIO jS ▹ sO) ∷ lfO (asL (πgO jS) (πO jS) sO) ∷ [])
  ∷ [])

PathA : Bi × List Leaf
PathA = runP xb yb (lfO LHSO ∷ lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (πgO jS ◃ J1O) ∷ [])
  ( op 0 1 (rwDistNB (U2 oLO ∷ (eO jS ▹ oLO) ∷ []) (πO iS)) (lfO (U2 oLO ▹ πO iS) ∷ lfO ((eO jS ▹ oLO) ▹ πO iS) ∷ [])
  ∷ op 1 1 (rwAssocB (eO jS) oLO (πO iS)) (lfO (asL (idLO jS) oLO (πO iS)) ∷ lfO (eO jS ▹ (oLO ⨾ πO iS)) ∷ lfO (asR (πgO jS) oLO (πO iS)) ∷ [])
  ∷ op 3 2 (asRLB (πgO jS) oLO (πO iS)) (lfO (id2 (πgO jS ⨾ (oLO ⨾ πO iS))) ∷ [])
  ∷ op 2 2 (unitDelB (eO jS ▹ (oLO ⨾ πO iS))) (lfO (eO jS ▹ (oLO ⨾ πO iS)) ∷ [])
  ∷ op 2 2 (interB (eO jS) J1O) (lfO (idLO jS ◃ J1O) ∷ lfO (eO jS ▹ (πO jS ⨾ sO)) ∷ [])
  ∷ op 3 1 (rwAssoc2B (eO jS) (πO jS) sO) (lfO (asR (idLO jS) (πO jS) sO) ∷ lfO ((eO jS ▹ πO jS) ▹ sO) ∷ lfO (asL (πgO jS) (πO jS) sO) ∷ [])
  ∷ op 4 1 (vcsB xb yb (rw3B Lj (F1B jS) sO ∷ rwDistNB (ruπ jS ∷ cXIO jS ∷ []) sO ∷ [])) (lfO (ruπ jS ▹ sO) ∷ lfO (cXIO jS ▹ sO) ∷ [])
  ∷ op 2 1 (idLαB J1O) (lfO (ruO (oLO ⨾ πO iS)) ∷ lfO J1O ∷ lfO (luO (πO jS ⨾ sO)) ∷ [])
  ∷ op 0 3 (A8B oLO (πO iS)) (lfO (asL oLO (idLO iS) (πO iS)) ∷ lfO (oLO ◃ ruπ iS) ∷ [])
  ∷ op 3 3 (A9B (πO jS) sO) (lfO (id2 (πO jS ⨾ sO)) ∷ [])
  ∷ op 2 2 (unitDelB J1O) (lfO J1O ∷ [])
  ∷ [])

idAs2B : O1 → O1 → O1 → Bi   -- id((g;f);k) ⇛ asL ∙ id(g;(f;k)) ∙ asR
idAs2B g f k = lcB Qch (σch g f k) (id2 ((gC ⨾ fC) ⨾ kC)) ((asL gC fC kC ∙ id2 (gC ⨾ (fC ⨾ kC))) ∙ asR gC fC kC)
J1IO : O2
J1IO = o2 (βcI Lj iS (tm (πO jS ⨾ sO))) Lj (Xv iS) (tm (πO jS ⨾ sO)) (tm (oLO ⨾ πO iS))
θTB : Bi
θTB = fst (runP xb yb (lfO (id2 ((πgO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ( op 0 1 (idAs2B (πgO jS) oLO (πO iS)) (lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (id2 (πgO jS ⨾ (oLO ⨾ πO iS))) ∷ lfO (asR (πgO jS) oLO (πO iS)) ∷ [])
  ∷ op 1 1 (idLwB (πgO jS) (oLO ⨾ πO iS)) (lfO (πgO jS ◃ id2 (oLO ⨾ πO iS)) ∷ [])
  ∷ op 1 1 (lw3y (πgO jS) (Xv iS) (revB (lawBb (βLawR Lj iS (tm (πO jS ⨾ sO)))))) (lfO (πgO jS ◃ (J1O ∙ J1IO)) ∷ [])
  ∷ op 1 1 (lwDistB (πgO jS) J1O J1IO) (lfO (πgO jS ◃ J1O) ∷ lfO (πgO jS ◃ J1IO) ∷ [])
  ∷ []))
ΦB : Bi       -- (U ∙ (e_j ▹ o_L)) ▹ π_i ⇛ ((o_L ◃ e_i) ∙ β_G) ▹ π_i, body level
ΦB = fst (runP xb yb (lfO LHSO ∷ [])
  ( op 0 1 (unitInsRB LHSO) (lfO LHSO ∷ lfO (id2 ((πgO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ∷ op 1 1 θTB (lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (πgO jS ◃ J1O) ∷ lfO (πgO jS ◃ J1IO) ∷ lfO (asR (πgO jS) oLO (πO iS)) ∷ [])
  ∷ op 0 3 (vcsB xb yb (fst PathA ∷ revB (fst PathB) ∷ [])) (lfO RHSO ∷ lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (πgO jS ◃ J1O) ∷ [])
  ∷ op 1 4 (revB θTB) (lfO (id2 ((πgO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ∷ op 0 2 (unitDelB RHSO) (lfO RHSO ∷ [])
  ∷ []))

------------------------------------------------------------------------
-- E_o by transfer through η (hom L_j → L_i, top level).
x1 y1 : Tm
x1 = Lj
y1 = Li
ηTel2 : O2 → Ctx
ηTel2 α = θtel Δ iS ▸ tag ⋆ Lj ▸ tag (ty2 α) (tm α)
ηcellB : O2 → Bi      -- Λ(α ▹ π) ∙ η_{f₁} ⇛ η_{f₀} ∙ α
ηcellB α = asC3 (bnd (old (brep kEta pt)) 0 (ηTel2 α) ⟨⟩) , asC3 (bnd (old (brep kEtaI pt)) 0 (ηTel2 α) ⟨⟩)
ΛO : O2 → O2         -- Λ(α ▹ π_i) as a 2-cell between maps L_j → L_i
ΛO α = o2 (lamOf (θtel Δ iS) Lj (ty2 (α ▹ πO iS)) (tm (α ▹ πO iS))) Lj Li
          (lamMapW Lj iS (s (α ▹ πO iS))) (lamMapW Lj iS (t (α ▹ πO iS)))
Λ3 : C3 → Tm
Λ3 Φ = bnd (old (brep kLam pt)) 0 (θtel Δ iS ▸ tag ⋆ Lj ▸ tag (P3.ty3 Lj (Xv iS) Φ) (P3.ct Φ)) ⟨⟩
transfer : O2 → O2 → Bi → Bi    -- A ⇛ B from a body cell A ▹ π_i ⇛ B ▹ π_i
transfer A B Φ = fst (runP x1 y1 (lfO A ∷ [])
  ( op 0 1 (unitInsB A) (lfO (id2 (o1 (s A) Lj Li)) ∷ lfO A ∷ [])
  ∷ op 0 1 (revB (lawB Γ (ηLawL Lj iS (s A)))) (lfO (ηIO Lj iS (s A)) ∷ lfO (ηO Lj iS (s A)) ∷ [])
  ∷ op 1 2 (revB (ηcellB A)) (lfO (ΛO A) ∷ lfO (ηO Lj iS (t A)) ∷ [])
  ∷ op 1 1 (asC3 (Λ3 (fst Φ)) , asC3 (Λ3 (snd Φ))) (lfO (ΛO B) ∷ [])
  ∷ op 1 2 (ηcellB B) (lfO (ηO Lj iS (s A)) ∷ lfO B ∷ [])
  ∷ op 0 2 (lawB Γ (ηLawL Lj iS (s A))) (lfO (id2 (o1 (s A) Lj Li)) ∷ [])
  ∷ op 0 2 (unitDelLB B) (lfO B ∷ [])
  ∷ []))
AO BO : O2
AO = U2 oLO ∙ (eO jS ▹ oLO)
BO = (oLO ◃ eO iS) ∙ βGO
EoB : Bi      -- U ∙ (e_j ▹ o_L) ⇛ (o_L ◃ e_i) ∙ β_G
EoB = transfer AO BO ΦB
okT : Bi → Bool
okT b = ok3′ Γ x1 y1 (fst b) ∧ ok3′ Γ x1 y1 (snd b)

------------------------------------------------------------------------
-- S2 (top level, hom L_j → X_i): str1 ∙ ((e_j ▹ h_j) ▹ y) ⇛ (o_L ◃ (e_i ▹ h_i)) ∙ str2.
LuAsB : O1 → O1 → Bi
LuAsB f k = lcB Q5 (σ5 f k) ((luO fQ5 ▹ gQ5) ∙ asL (idO (v 0)) fQ5 gQ5) (luO (fQ5 ⨾ gQ5))
natLuB : O2 → Bi
natLuB α = lcB Q2c (σ2 α) (αQ2 ∙ luO dQ) (luO cQ ∙ (idO (v 0) ◃ αQ2))
  where cQ = o1 (v 2) (v 0) (v 1)
        dQ = o1 (v 3) (v 0) (v 1)
E5B : O1 → O1 → Bi
E5B f k = lcB Q5 (σ5 f k) (((fQ5 ◃ ruO gQ5) ∙ luO (fQ5 ⨾ gQ5)) ∙ asR (idO (v 0)) fQ5 gQ5)
                          (asR fQ5 (idO (v 1)) gQ5 ∙ (U2 fQ5 ▹ gQ5))
lr2B : O1 → O2 → O1 → Bi
lr2B f e k = lcB Qlr (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y k ,ₛ tm k)
  (asR fQ iQ kQ ∙ ((fQ ◃ eQ) ▹ kQ)) ((fQ ◃ (eQ ▹ kQ)) ∙ asR fQ gQ kQ)
  where fQ = o1 (v 2) (v 0) (v 1)
        iQ = o1 (v 4) (v 1) (v 3)
        gQ = o1 (v 5) (v 1) (v 3)
        eQ = o2 (v 6) (v 1) (v 3) (v 4) (v 5)
        kQ = o1 (v 8) (v 3) (v 7)

hj hi h′j h′i : O1
hj = hO jS
hi = hO iS
h′j = h′O jS
h′i = h′O iS

S2B : Bi × List Leaf
S2B = runP x0 y0 (lfO (oL1 ◃ ruO hi) ∷ lfO ho2 ∷ lfO (luO hj ▹ s1) ∷ lfO ((eO jS ▹ hj) ▹ s1) ∷ [])
  ( op 3 1 (rwAssocB (eO jS) hj s1) (lfO (asL (idLO jS) hj s1) ∷ lfO (eO jS ▹ (hj ⨾ s1)) ∷ lfO (asR (πgO jS) hj s1) ∷ [])
  ∷ op 2 2 (LuAsB hj s1) (lfO (luO (hj ⨾ s1)) ∷ [])
  ∷ op 1 2 (natLuB ho2) (lfO (luO (oL1 ⨾ hi)) ∷ lfO (idLO jS ◃ ho2) ∷ [])
  ∷ op 2 2 (revB (interB (eO jS) ho2)) (lfO (eO jS ▹ (oL1 ⨾ hi)) ∷ lfO (πgO jS ◃ ho2) ∷ [])
  ∷ op 2 1 (rwAssoc2B (eO jS) oL1 hi) (lfO (asR (idLO jS) oL1 hi) ∷ lfO ((eO jS ▹ oL1) ▹ hi) ∷ lfO (asL (πgO jS) oL1 hi) ∷ [])
  ∷ op 0 3 (E5B oL1 hi) (lfO (asR oL1 (idLO iS) hi) ∷ lfO (U2 oL1 ▹ hi) ∷ [])
  ∷ op 1 2 (vcsB x0 y0 (rwDistIB (U2 oL1) (eO jS ▹ oL1) hi ∷ rw3B Lj EoB hi ∷ rwDistNB ((oL1 ◃ eO iS) ∷ βGO ∷ []) hi ∷ []))
           (lfO ((oL1 ◃ eO iS) ▹ hi) ∷ lfO (βGO ▹ hi) ∷ [])
  ∷ op 0 2 (lr2B oL1 (eO iS) hi) (lfO (oL1 ◃ (eO iS ▹ hi)) ∷ lfO (asR oL1 (πgO iS) hi) ∷ [])
  ∷ [])

------------------------------------------------------------------------
-- e⁻ and F1⁻: e⁻_k ▹ π_k ⇛ cX ∙ lu(π) (body level, sort k).
D1 D2 D3 D4 eIO : Nat → O2
D1 k = ηIO (Lk k) k (πgk k)
D2 k = o2 (lamCell Δ k (gπ k) (πv k) (cX Δ k)) (Lk k) (Lk k) (lamMap Δ k (gπ k)) (lamMap Δ k (πv k))
D3 k = o2 (lamCell Δ k (πv k) (iπ k) (lu (Lk k) (Xv k) (πv k))) (Lk k) (Lk k) (lamMap Δ k (πv k)) (lamMap Δ k (iπ k))
D4 k = ηO (Lk k) k (idT (Lk k))
eIO k = ((D1 k ∙ D2 k) ∙ D3 k) ∙ D4 k
luπ : Nat → O2
luπ k = luO (πO k)
-- the mate of tri: η⁻_f ▹ π ⇛ β⁻_{f;π}
M1g : Nat → Tm → Bi
M1g k f = fst (runP (Lk k) (Xv k) (lfO (ηIO (Lk k) k f ▹ πO k) ∷ [])
  ( op 0 1 (unitInsRB (ηIO (Lk k) k f ▹ πO k)) (lfO (ηIO (Lk k) k f ▹ πO k) ∷ lfO (id2 (LmO k c ⨾ πO k)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR (Lk k) k c))) (lfO (βO k c) ∷ lfO (βIO k c) ∷ [])
  ∷ op 1 1 (pairB (triB k f) (triF k f)) (lfO (ηO (Lk k) k f ▹ πO k) ∷ [])
  ∷ op 0 2 (vcsB (Lk k) (Xv k) (rwDistIB (ηIO (Lk k) k f) (ηO (Lk k) k f) (πO k) ∷ rw3B (Lk k) (lawBb (ηLawL (Lk k) k f)) (πO k)
                                ∷ idRwB (o1 f (Lk k) (Lk k)) (πO k) ∷ []))
           (lfO (id2 (o1 f (Lk k) (Lk k) ⨾ πO k)) ∷ [])
  ∷ op 0 2 (unitDelLB (βIO k c)) (lfO (βIO k c) ∷ [])
  ∷ []))
  where c = tm (o1 f (Lk k) (Lk k) ⨾ πO k)
F1IB : Nat → Bi
F1IB k = vcsB (Lk k) (Xv k) (rwDistNB (D1 k ∷ D2 k ∷ D3 k ∷ D4 k ∷ []) (πO k) ∷ fst (runP (Lk k) (Xv k)
  (mapL (λ E → lfO (E ▹ πO k)) (D1 k ∷ D2 k ∷ D3 k ∷ D4 k ∷ []))
  ( op 3 1 (pairB (triF k (idT (Lk k))) (triB k (idT (Lk k)))) (lfO (βO k (iπ k)) ∷ [])
  ∷ op 2 1 (MβB k (D3 k) (luπ k)) (lfO (βO k (πv k)) ∷ lfO (luπ k) ∷ lfO (βIO k (iπ k)) ∷ [])
  ∷ op 1 1 (MβB k (D2 k) (cXO k)) (lfO (βO k (gπ k)) ∷ lfO (cXO k) ∷ lfO (βIO k (πv k)) ∷ [])
  ∷ op 0 1 (M1g k (πgk k)) (lfO (βIO k (gπ k)) ∷ [])
  ∷ op 0 2 (lawBb (βLawL (Lk k) k (gπ k))) (lfO (idc k (gπ k)) ∷ [])
  ∷ op 0 2 (unitDelLB (cXO k)) (lfO (cXO k) ∷ [])
  ∷ op 1 2 (lawBb (βLawL (Lk k) k (πv k))) (lfO (idc k (πv k)) ∷ [])
  ∷ op 0 2 (unitDelB (cXO k)) (lfO (cXO k) ∷ [])
  ∷ op 2 2 (lawBb (βLawL (Lk k) k (iπ k))) (lfO (idc k (iπ k)) ∷ [])
  ∷ op 1 2 (unitDelB (luπ k)) (lfO (luπ k) ∷ [])
  ∷ [])) ∷ [])

asLRB : O1 → O1 → O1 → Bi
asLRB g f k = lcB Qch (σch g f k) (asL gC fC kC ∙ asR gC fC kC) (id2 ((gC ⨾ fC) ⨾ kC))
CB9 : O1 → O1 → Bi
CB9 f k = lcB Q5 (σ5 f k) (((((fQ5 ◃ luO gQ5) ∙ asR fQ5 (idO (v 1)) gQ5) ∙ (U2 fQ5 ▹ gQ5)) ∙ asL (idO (v 0)) fQ5 gQ5) ∙ ruO (fQ5 ⨾ gQ5))
                     (id2 (fQ5 ⨾ gQ5))
AIO BIO : O2
AIO = βGO ∙ (eIO jS ▹ oLO)
BIO = (oLO ◃ eIO iS) ∙ U2 oLO
startI : O2 → List Leaf
startI X = lfO (asR oLO (πgO iS) (πO iS)) ∷ lfO (X ▹ πO iS) ∷ lfO (asL (idLO jS) oLO (πO iS)) ∷ lfO (idLO jS ◃ J1O) ∷ []
PathAI PathBI : Bi × List Leaf
PathAI = runP xb yb (startI AIO)
  ( op 1 1 (rwDistNB (βGO ∷ (eIO jS ▹ oLO) ∷ []) (πO iS)) (lfO (βGO ▹ πO iS) ∷ lfO ((eIO jS ▹ oLO) ▹ πO iS) ∷ [])
  ∷ op 2 1 (rwAssocB (eIO jS) oLO (πO iS)) (lfO (asL (πgO jS) oLO (πO iS)) ∷ lfO (eIO jS ▹ (oLO ⨾ πO iS)) ∷ lfO (asR (idLO jS) oLO (πO iS)) ∷ [])
  ∷ op 4 2 (asRLB (idLO jS) oLO (πO iS)) (lfO (id2 (idLO jS ⨾ (oLO ⨾ πO iS))) ∷ [])
  ∷ op 3 2 (unitDelB (eIO jS ▹ (oLO ⨾ πO iS))) (lfO (eIO jS ▹ (oLO ⨾ πO iS)) ∷ [])
  ∷ op 3 2 (interB (eIO jS) J1O) (lfO (πgO jS ◃ J1O) ∷ lfO (eIO jS ▹ (πO jS ⨾ sO)) ∷ [])
  ∷ op 4 1 (rwAssoc2B (eIO jS) (πO jS) sO) (lfO (asR (πgO jS) (πO jS) sO) ∷ lfO ((eIO jS ▹ πO jS) ▹ sO) ∷ lfO (asL (idLO jS) (πO jS) sO) ∷ [])
  ∷ op 5 1 (vcsB xb yb (rw3B Lj (F1IB jS) sO ∷ rwDistNB (cXO jS ∷ luπ jS ∷ []) sO ∷ [])) (lfO (cXO jS ▹ sO) ∷ lfO (luπ jS ▹ sO) ∷ [])
  ∷ op 0 6 rn6B (lfO (oLO ◃ cXO iS) ∷ lfO J1O ∷ [])
  ∷ [])
PathBI = runP xb yb (startI BIO)
  ( op 1 1 (rwDistNB ((oLO ◃ eIO iS) ∷ U2 oLO ∷ []) (πO iS)) (lfO ((oLO ◃ eIO iS) ▹ πO iS) ∷ lfO (U2 oLO ▹ πO iS) ∷ [])
  ∷ op 1 1 (lrB oLO (eIO iS) (πO iS)) (lfO (asL oLO (πgO iS) (πO iS)) ∷ lfO (oLO ◃ (eIO iS ▹ πO iS)) ∷ lfO (asR oLO (idLO iS) (πO iS)) ∷ [])
  ∷ op 0 2 (asRLB oLO (πgO iS) (πO iS)) (lfO (id2 (oLO ⨾ (πgO iS ⨾ πO iS))) ∷ [])
  ∷ op 0 2 (unitDelLB (oLO ◃ (eIO iS ▹ πO iS))) (lfO (oLO ◃ (eIO iS ▹ πO iS)) ∷ [])
  ∷ op 0 1 (vcsB xb yb (lw3y oLO (Xv iS) (F1IB iS) ∷ lwDistB oLO (cXO iS) (luπ iS) ∷ [])) (lfO (oLO ◃ cXO iS) ∷ lfO (oLO ◃ luπ iS) ∷ [])
  ∷ op 5 1 (idLαB J1O) (lfO (ruO (oLO ⨾ πO iS)) ∷ lfO J1O ∷ lfO (luO (πO jS ⨾ sO)) ∷ [])
  ∷ op 1 5 (CB9 oLO (πO iS)) (lfO (id2 (oLO ⨾ πO iS)) ∷ [])
  ∷ op 1 2 (unitDelLB J1O) (lfO J1O ∷ [])
  ∷ op 2 1 (revB (LuAsB (πO jS) sO)) (lfO (luπ jS ▹ sO) ∷ lfO (asL (idLO jS) (πO jS) sO) ∷ [])
  ∷ [])

θT2B : Bi
θT2B = fst (runP xb yb (lfO (id2 ((idLO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ( op 0 1 (idAs2B (idLO jS) oLO (πO iS)) (lfO (asL (idLO jS) oLO (πO iS)) ∷ lfO (id2 (idLO jS ⨾ (oLO ⨾ πO iS))) ∷ lfO (asR (idLO jS) oLO (πO iS)) ∷ [])
  ∷ op 1 1 (idLwB (idLO jS) (oLO ⨾ πO iS)) (lfO (idLO jS ◃ id2 (oLO ⨾ πO iS)) ∷ [])
  ∷ op 1 1 (lw3y (idLO jS) (Xv iS) (revB (lawBb (βLawR Lj iS (tm (πO jS ⨾ sO)))))) (lfO (idLO jS ◃ (J1O ∙ J1IO)) ∷ [])
  ∷ op 1 1 (lwDistB (idLO jS) J1O J1IO) (lfO (idLO jS ◃ J1O) ∷ lfO (idLO jS ◃ J1IO) ∷ [])
  ∷ []))
ΦIB : Bi
ΦIB = fst (runP xb yb (lfO (AIO ▹ πO iS) ∷ [])
  ( op 0 1 (unitInsB (AIO ▹ πO iS)) (lfO (id2 ((oLO ⨾ πgO iS) ⨾ πO iS)) ∷ lfO (AIO ▹ πO iS) ∷ [])
  ∷ op 0 1 (revB (asLRB oLO (πgO iS) (πO iS))) (lfO (asL oLO (πgO iS) (πO iS)) ∷ lfO (asR oLO (πgO iS) (πO iS)) ∷ [])
  ∷ op 2 1 (unitInsRB (AIO ▹ πO iS)) (lfO (AIO ▹ πO iS) ∷ lfO (id2 ((idLO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ∷ op 3 1 θT2B (lfO (asL (idLO jS) oLO (πO iS)) ∷ lfO (idLO jS ◃ J1O) ∷ lfO (idLO jS ◃ J1IO) ∷ lfO (asR (idLO jS) oLO (πO iS)) ∷ [])
  ∷ op 1 4 (vcsB xb yb (fst PathAI ∷ revB (fst PathBI) ∷ [])) (startI BIO)
  ∷ op 3 4 (revB θT2B) (lfO (id2 ((idLO jS ⨾ oLO) ⨾ πO iS)) ∷ [])
  ∷ op 2 2 (unitDelB (BIO ▹ πO iS)) (lfO (BIO ▹ πO iS) ∷ [])
  ∷ op 0 2 (asLRB oLO (πgO iS) (πO iS)) (lfO (id2 ((oLO ⨾ πgO iS) ⨾ πO iS)) ∷ [])
  ∷ op 0 2 (unitDelLB (BIO ▹ πO iS)) (lfO (BIO ▹ πO iS) ∷ [])
  ∷ []))
EIoB : Bi      -- β_G ∙ (e⁻_j ▹ o_L) ⇛ (o_L ◃ e⁻_i) ∙ U
EIoB = transfer AIO BIO ΦIB

LuAs2B : O1 → O1 → Bi
LuAs2B f k = lcB Q5 (σ5 f k) (luO (fQ5 ⨾ gQ5) ∙ asR (idO (v 0)) fQ5 gQ5) (luO fQ5 ▹ gQ5)
lr3B : O1 → O2 → O1 → Bi
lr3B f e k = lcB Qlr (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y k ,ₛ tm k)
  ((asR fQ iQ kQ ∙ ((fQ ◃ eQ) ▹ kQ)) ∙ asL fQ gQ kQ) (fQ ◃ (eQ ▹ kQ))
  where fQ = o1 (v 2) (v 0) (v 1)
        iQ = o1 (v 4) (v 1) (v 3)
        gQ = o1 (v 5) (v 1) (v 3)
        eQ = o2 (v 6) (v 1) (v 3) (v 4) (v 5)
        kQ = o1 (v 8) (v 3) (v 7)
cYh′c : C3
cYh′c = mcYh′
QLh′ : List Leaf
QLh′ = mQL
Qn′ : Nat → O2
Qn′ i = o2 (P3.lt (nthLf QLh′ i)) x0 y0 (P3.ls (nthLf QLh′ i)) (P3.lu (nthLf QLh′ i))
S5B : Bi × List Leaf
S5B = runP x0 y0 (takeL 5 QLh′ ++ (lfO ((eIO jS ▹ h′j) ▹ s1) ∷ []))
  ( op 5 1 (rwAssocB (eIO jS) h′j s1) (lfO (asL (πgO jS) h′j s1) ∷ lfO (eIO jS ▹ (h′j ⨾ s1)) ∷ lfO (asR (idLO jS) h′j s1) ∷ [])
  ∷ op 4 2 (asRLB (πgO jS) h′j s1) (lfO (id2 (πgO jS ⨾ (h′j ⨾ s1))) ∷ [])
  ∷ op 3 2 (unitDelB (Qn′ 3)) (nthLf QLh′ 3 ∷ [])
  ∷ op 3 2 (revB (interB (eIO jS) ho2′)) (lfO (eIO jS ▹ (oL1 ⨾ h′i)) ∷ lfO (idLO jS ◃ ho2′) ∷ [])
  ∷ op 4 1 (idLαB ho2′) (lfO (ruO (oL1 ⨾ h′i)) ∷ lfO ho2′ ∷ lfO (luO (h′j ⨾ s1)) ∷ [])
  ∷ op 6 2 (LuAs2B h′j s1) (lfO (luO h′j ▹ s1) ∷ [])
  ∷ op 3 1 (rwAssoc2B (eIO jS) oL1 h′i) (lfO (asR (πgO jS) oL1 h′i) ∷ lfO ((eIO jS ▹ oL1) ▹ h′i) ∷ lfO (asL (idLO jS) oL1 h′i) ∷ [])
  ∷ op 2 2 (asLRB (πgO jS) oL1 h′i) (lfO (id2 ((πgO jS ⨾ oL1) ⨾ h′i)) ∷ [])
  ∷ op 1 2 (unitDelB (Qn′ 1)) (nthLf QLh′ 1 ∷ [])
  ∷ op 1 2 (vcsB x0 y0 (rwDistIB βGO (eIO jS ▹ oL1) h′i ∷ rw3B Lj EIoB h′i ∷ rwDistNB ((oL1 ◃ eIO iS) ∷ U2 oL1 ∷ []) h′i ∷ []))
           (lfO ((oL1 ◃ eIO iS) ▹ h′i) ∷ lfO (U2 oL1 ▹ h′i) ∷ [])
  ∷ op 2 3 (A8B oL1 h′i) (lfO (asL oL1 (idLO iS) h′i) ∷ lfO (oL1 ◃ ruO h′i) ∷ [])
  ∷ op 0 3 (lr3B oL1 (eIO iS) h′i) (lfO (oL1 ◃ (eIO iS ▹ h′i)) ∷ [])
  ∷ [])

------------------------------------------------------------------------
-- The paste: uni_y at y.
dup : C3 → Bi
dup c = c , c
S3core : C3
S3core = maybe′ fst (c3 junk junk junk junk junk) S3c
pO : Nat → List O2   -- J2's six steps at sort k
pO k = luO (hO k) ∷ (eO k ▹ hO k) ∷ p3O k ∷ p4O k ∷ (eIO k ▹ h′O k) ∷ ruO (h′O k) ∷ []
uO : Nat → O2
uO k = lnO (pO k)
swapCoh : C3 → C3
swapCoh (c3 (coh Q (arr A l r) τ) a b f g) = c3 (coh Q (arr A r l) τ) b a f g
swapCoh c = c
cbC caC : C3
cbC = mcb
caC = mca
KbO KaO : O2
KbO = o2 Kb x0 y0 (tm (hj ⨾ s1)) (tm (h′j ⨾ s1))
KaO = o2 Ka x0 y0 (tm (oL1 ⨾ hi)) (tm (oL1 ⨾ h′i))
-- f ◃ (lnest ps) ⇛ lnest (f ◃ p) by binary distributions, right to left.
lwDistL : O1 → List O2 → List Op
lwDistL f ps = go (lenA ps)
  where
  go : Nat → List Op
  go zero = []
  go (suc zero) = []
  go (suc (suc k)) = op 0 1 (lwDistB f (lnO (takeL (suc k) ps)) (nthO ps (suc k)))
                        (lfO (f ◃ lnO (takeL (suc k) ps)) ∷ lfO (f ◃ nthO ps (suc k)) ∷ []) ∷ go (suc k)
    where nthO : List O2 → Nat → O2
          nthO [] _ = o2 junk junk junk junk junk
          nthO (a ∷ _) zero = a
          nthO (_ ∷ as) (suc n) = nthO as n
uniYP : Bi × List Leaf
uniYP = runP x0 y0 (lfO ho2 ∷ lfO KbO ∷ [])
  (( op 1 1 (dup cbC) (lfO (uO jS ▹ s1) ∷ [])
  ∷ op 1 1 (rwDistNB (pO jS) s1) (mapL (λ p → lfO (p ▹ s1)) (pO jS))
  -- S1
  ∷ op 0 1 (dup (unitIns ho2)) (lfO (id2 (oL1 ⨾ hi)) ∷ lfO ho2 ∷ [])
  ∷ op 0 1 (dup (luruL oL1 hi)) (lfO (oL1 ◃ luO hi) ∷ lfO (oL1 ◃ ruO hi) ∷ [])
  -- S2 (positions 1..4)
  ∷ op 1 4 (dup (fst (fst S2B))) (lfO (oL1 ◃ (eO iS ▹ hi)) ∷ dropL 1 (snd S2B))
  -- S3 (positions 2..7)
  ∷ op 2 6 (dup S3core) (lfO (oL1 ◃ p3O iS) ∷ lastOf2 ∷ [])
  -- S4 (positions 3..4)
  ∷ op 3 2 (dup S4core) (lfO (oL1 ◃ p4O iS) ∷ takeL 5 QLh′)
  -- S5 (positions 4..9)
  ∷ op 4 6 (dup (fst (fst S5B))) (snd S5B)
  -- S6 (positions 5..8)
  ∷ op 5 4 (dup S6) (lfO (oL1 ◃ ruO h′i) ∷ lfO ho2′ ∷ [])
  ∷ [])
  ++ (op 0 6 (revB (fst (runP x0 y0 (lfO (oL1 ◃ uO iS) ∷ []) (lwDistL oL1 (pO iS))))) (lfO (oL1 ◃ uO iS) ∷ [])
  ∷ op 0 1 (dup (swapCoh caC)) (lfO KaO ∷ []) ∷ []))
  where
  lastOf2 : Leaf
  lastOf2 = leaf (P3.lt bb) (P3.ls bb) (P3.lu bb)
    where bb = maybe′ (λ r → lastOf (fixLast (P3.h1 S3core) (unR 2 (P3.cu S3core)))) (leaf junk junk junk) S3c

uniYC : C3
uniYC = fst (fst uniYP)


------------------------------------------------------------------------
-- An operation y : C → X_i from an X-free source C (e.g. ℕ's z).
-- INIT's type is h_y ⇛ K_a ∗ h′_y: no cylinder at C. The chain lives
-- in the hom C → X_i; the squares are along J2's steps at sort i only:
-- S1 (units), S2 from E_o : (o_L ◃ e_i) ∙ β_G ⇛ U ∙ ru, S3 coneY
-- backwards, S4 its mate for cone⁻, S5 from
-- E⁻_o : β_G ⇛ ((o_L ◃ e⁻_i) ∙ U) ∙ ru; E_o and E⁻_o by transfer
-- through η at maps C → L_i, from body cells built with F1, F1⁻ and
-- coneY along π_X (three leaves at an X-free source).
srcS : Tm
srcS = maybe′ snd junk (opShape Δ yE)
oLB sB : O1
oLB = o1 oL srcS Li
sB  = o1 (v (pΓ + yE)) srcS (v (pΓ + iS))
ho2B ho2′B : O2
ho2B  = o2 (v (pΓ + mΔ + yE)) srcS (v (pΓ + iS)) (tm (oLB ⨾ hi)) (v (pΓ + yE))
ho2′B = o2 (v (pΓ + mΔ + mΔ + yE)) srcS (v (pΓ + iS)) (tm (oLB ⨾ h′i)) (v (pΓ + yE))

-- (U(f) ▹ k) ∙ (ru(f) ▹ k) ⇛ asL(f,id,k) ∙ (f ◃ ru(k))
cohAB : O1 → O1 → Bi
cohAB f k = lcB Q5 (σ5 f k) ((U2 fQ5 ▹ gQ5) ∙ (ruO fQ5 ▹ gQ5)) (asL fQ5 (idO (v 1)) gQ5 ∙ (fQ5 ◃ ruO gQ5))
-- asR(f,id,k) ∙ (U(f) ▹ k) ∙ (ru(f) ▹ k) ⇛ f ◃ ru(k)
cohBB : O1 → O1 → Bi
cohBB f k = lcB Q5 (σ5 f k) ((asR fQ5 (idO (v 1)) gQ5 ∙ (U2 fQ5 ▹ gQ5)) ∙ (ruO fQ5 ▹ gQ5)) (fQ5 ◃ ruO gQ5)
-- id(f;g) ⇛ (f ◃ lu g) ∙ (f ◃ ru g)
luruLB : O1 → O1 → Bi
luruLB f g = lcB Q5 (σ5 f g) (id2 (fQ5 ⨾ gQ5)) ((fQ5 ◃ luO gQ5) ∙ (fQ5 ◃ ruO gQ5))

rn3 : E
rn3 = vR (lf 0) (vR (lf 1) (lf 2))
xbB : Tm
xbB = srcS
-- J1 at y in the body (an X-free source: o_L ; π_i ⇒ y) and its β⁻.
sOB : O1
sOB = o1 sv srcS (Xv iS)
J1Ob J1IOb : O2
J1Ob  = o2 J1t srcS (Xv iS) (tm (oLB ⨾ πO iS)) sv
J1IOb = o2 (βcI srcS iS sv) srcS (Xv iS) sv (tm (oLB ⨾ πO iS))
βGOB : O2   -- β_G : o_L ; π_G,i ⇒ o_L
βGOB = o2 (whArg (P3.lt (nthLf RL 1))) srcS Li (tm (oLB ⨾ πgO iS)) oL
rn3B : Bi   -- R1 R2 R3 ⇛ (o_L ◃ cX) ∙ J1, and back
rn3B = P3.vc3 xbB yb (P3.cstep xbB yb RL (lnest 0 3) rn3) (asC3B cYXb) ,
       P3.vc3 xbB yb cYXc (P3.cstep xbB yb RL rn3 (lnest 0 3))
-- (frame) α ⇛ α ∙ J1 ∙ J1⁻, its target o_L ; π_i
βframeB : O2 → List Op
βframeB α = op 0 1 (unitInsRB α) (lfO α ∷ lfO (id2 (oLB ⨾ πO iS)) ∷ [])
          ∷ op 1 1 (revB (lawBb (βLawR srcS iS sv))) (lfO J1Ob ∷ lfO J1IOb ∷ [])
          ∷ []

-- E_o by transfer (W = C).
ABo BBo : O2
ABo = (oLB ◃ eO iS) ∙ βGOB
BBo = U2 oLB ∙ ruO oLB
PathAB PathBB : Bi × List Leaf
PathAB = runP xbB yb (lfO (ABo ▹ πO iS) ∷ lfO J1Ob ∷ [])
  ( op 0 1 (rwDistNB ((oLB ◃ eO iS) ∷ βGOB ∷ []) (πO iS)) (lfO ((oLB ◃ eO iS) ▹ πO iS) ∷ lfO (βGOB ▹ πO iS) ∷ [])
  ∷ op 0 1 (lrB oLB (eO iS) (πO iS)) (lfO (asL oLB (idLO iS) (πO iS)) ∷ lfO (oLB ◃ (eO iS ▹ πO iS)) ∷ lfO (asR oLB (πgO iS) (πO iS)) ∷ [])
  ∷ op 1 1 (vcsB xbB yb (lw3y oLB (Xv iS) (F1B iS) ∷ lwDistB oLB (ruπ iS) (cXIO iS) ∷ [])) (lfO (oLB ◃ ruπ iS) ∷ lfO (oLB ◃ cXIO iS) ∷ [])
  ∷ op 3 3 rn3B (lfO (oLB ◃ cXO iS) ∷ lfO J1Ob ∷ [])
  ∷ op 2 2 (vcsB xbB yb (revB (lwDistB oLB (cXIO iS) (cXO iS)) ∷ lw3y oLB (Xv iS) (lawBb (cXlawL iS)) ∷ revB (idLwB oLB (πO iS)) ∷ []))
           (lfO (id2 (oLB ⨾ πO iS)) ∷ [])
  ∷ op 1 2 (unitDelB (oLB ◃ ruπ iS)) (lfO (oLB ◃ ruπ iS) ∷ [])
  ∷ [])
PathBB = runP xbB yb (lfO (BBo ▹ πO iS) ∷ lfO J1Ob ∷ [])
  ( op 0 1 (rwDistNB (U2 oLB ∷ ruO oLB ∷ []) (πO iS)) (lfO (U2 oLB ▹ πO iS) ∷ lfO (ruO oLB ▹ πO iS) ∷ [])
  ∷ op 0 2 (cohAB oLB (πO iS)) (lfO (asL oLB (idLO iS) (πO iS)) ∷ lfO (oLB ◃ ruπ iS) ∷ [])
  ∷ [])
ΦBB : Bi
ΦBB = fst (runP xbB yb (lfO (ABo ▹ πO iS) ∷ [])
  (βframeB (ABo ▹ πO iS) ++
  ( op 0 2 (vcsB xbB yb (fst PathAB ∷ revB (fst PathBB) ∷ [])) (lfO (BBo ▹ πO iS) ∷ lfO J1Ob ∷ [])
  ∷ op 1 2 (lawBb (βLawR srcS iS sv)) (lfO (id2 (oLB ⨾ πO iS)) ∷ [])
  ∷ op 0 2 (unitDelB (BBo ▹ πO iS)) (lfO (BBo ▹ πO iS) ∷ [])
  ∷ [])))

-- transfer at W.
ηTel2W : Tm → O2 → Ctx
ηTel2W W α = θtel Δ iS ▸ tag ⋆ W ▸ tag (ty2 α) (tm α)
ηcellW : Tm → O2 → Bi
ηcellW W α = asC3 (bnd (old (brep kEta pt)) 0 (ηTel2W W α) ⟨⟩) , asC3 (bnd (old (brep kEtaI pt)) 0 (ηTel2W W α) ⟨⟩)
ΛOW : Tm → O2 → O2
ΛOW W α = o2 (lamOf (θtel Δ iS) W (ty2 (α ▹ πO iS)) (tm (α ▹ πO iS))) W Li
             (lamMapW W iS (s (α ▹ πO iS))) (lamMapW W iS (t (α ▹ πO iS)))
Λ3W : Tm → C3 → Tm
Λ3W W Φ = bnd (old (brep kLam pt)) 0 (θtel Δ iS ▸ tag ⋆ W ▸ tag (P3.ty3 W (Xv iS) Φ) (P3.ct Φ)) ⟨⟩
transferW : Tm → O2 → O2 → Bi → Bi
transferW W A B Φ = fst (runP W Li (lfO A ∷ [])
  ( op 0 1 (unitInsB A) (lfO (id2 (o1 (s A) W Li)) ∷ lfO A ∷ [])
  ∷ op 0 1 (revB (lawB Γ (ηLawL W iS (s A)))) (lfO (ηIO W iS (s A)) ∷ lfO (ηO W iS (s A)) ∷ [])
  ∷ op 1 2 (revB (ηcellW W A)) (lfO (ΛOW W A) ∷ lfO (ηO W iS (t A)) ∷ [])
  ∷ op 1 1 (asC3 (Λ3W W (fst Φ)) , asC3 (Λ3W W (snd Φ))) (lfO (ΛOW W B) ∷ [])
  ∷ op 1 2 (ηcellW W B) (lfO (ηO W iS (s A)) ∷ lfO B ∷ [])
  ∷ op 0 2 (lawB Γ (ηLawL W iS (s A))) (lfO (id2 (o1 (s A) W Li)) ∷ [])
  ∷ op 0 2 (unitDelLB B) (lfO B ∷ [])
  ∷ []))
EoBB : Bi     -- (o_L ◃ e_i) ∙ β_G ⇛ U ∙ ru
EoBB = transferW srcS ABo BBo ΦBB

-- E⁻_o by transfer.
BIBo : O2
BIBo = ((oLB ◃ eIO iS) ∙ U2 oLB) ∙ ruO oLB
PathBIB : Bi × List Leaf
PathBIB = runP xbB yb (lfO (asL oLB (πgO iS) (πO iS)) ∷ lfO (asR oLB (πgO iS) (πO iS)) ∷ lfO (BIBo ▹ πO iS) ∷ lfO J1Ob ∷ [])
  ( op 2 1 (rwDistNB ((oLB ◃ eIO iS) ∷ U2 oLB ∷ ruO oLB ∷ []) (πO iS))
           (lfO ((oLB ◃ eIO iS) ▹ πO iS) ∷ lfO (U2 oLB ▹ πO iS) ∷ lfO (ruO oLB ▹ πO iS) ∷ [])
  ∷ op 1 2 (lr2B oLB (eIO iS) (πO iS)) (lfO (oLB ◃ (eIO iS ▹ πO iS)) ∷ lfO (asR oLB (idLO iS) (πO iS)) ∷ [])
  ∷ op 2 3 (cohBB oLB (πO iS)) (lfO (oLB ◃ ruπ iS) ∷ [])
  ∷ op 1 1 (vcsB xbB yb (lw3y oLB (Xv iS) (F1IB iS) ∷ lwDistB oLB (cXO iS) (luπ iS) ∷ [])) (lfO (oLB ◃ cXO iS) ∷ lfO (oLB ◃ luπ iS) ∷ [])
  ∷ op 2 2 (revB (luruLB oLB (πO iS))) (lfO (id2 (oLB ⨾ πO iS)) ∷ [])
  ∷ op 1 2 (unitDelB (oLB ◃ cXO iS)) (lfO (oLB ◃ cXO iS) ∷ [])
  ∷ [])
ΦIBB : Bi
ΦIBB = fst (runP xbB yb (lfO (βGOB ▹ πO iS) ∷ [])
  ( op 0 1 (unitInsB (βGOB ▹ πO iS)) (lfO (id2 ((oLB ⨾ πgO iS) ⨾ πO iS)) ∷ lfO (βGOB ▹ πO iS) ∷ [])
  ∷ op 0 1 (revB (asLRB oLB (πgO iS) (πO iS))) (lfO (asL oLB (πgO iS) (πO iS)) ∷ lfO (asR oLB (πgO iS) (πO iS)) ∷ [])
  ∷ op 2 1 (unitInsRB (βGOB ▹ πO iS)) (lfO (βGOB ▹ πO iS) ∷ lfO (id2 (oLB ⨾ πO iS)) ∷ [])
  ∷ op 3 1 (revB (lawBb (βLawR srcS iS sv))) (lfO J1Ob ∷ lfO J1IOb ∷ [])
  ∷ op 1 3 rn3B (lfO (oLB ◃ cXO iS) ∷ lfO J1Ob ∷ [])
  ∷ op 0 3 (revB (fst PathBIB)) (lfO (asL oLB (πgO iS) (πO iS)) ∷ lfO (asR oLB (πgO iS) (πO iS)) ∷ lfO (BIBo ▹ πO iS) ∷ lfO J1Ob ∷ [])
  ∷ op 3 2 (lawBb (βLawR srcS iS sv)) (lfO (id2 (oLB ⨾ πO iS)) ∷ [])
  ∷ op 2 2 (unitDelB (BIBo ▹ πO iS)) (lfO (BIBo ▹ πO iS) ∷ [])
  ∷ op 0 2 (asLRB oLB (πgO iS) (πO iS)) (lfO (id2 ((oLB ⨾ πgO iS) ⨾ πO iS)) ∷ [])
  ∷ op 0 2 (unitDelLB (BIBo ▹ πO iS)) (lfO (BIBo ▹ πO iS) ∷ [])
  ∷ []))
EIoBB : Bi    -- β_G ⇛ ((o_L ◃ e⁻_i) ∙ U) ∙ ru
EIoBB = transferW srcS βGOB BIBo ΦIBB

-- S2: o_L ◃ ru(h_i) ⇛ (o_L ◃ (e_i ▹ h_i)) ∙ asR ∙ (β_G ▹ h_i) (run backwards).
S2BB : Bi
S2BB = revB (fst (runP srcS y0 (lfO (oLB ◃ (eO iS ▹ hi)) ∷ lfO (asR oLB (πgO iS) hi) ∷ lfO (βGOB ▹ hi) ∷ [])
  ( op 0 1 (revB (lr3B oLB (eO iS) hi)) (lfO (asR oLB (idLO iS) hi) ∷ lfO ((oLB ◃ eO iS) ▹ hi) ∷ lfO (asL oLB (πgO iS) hi) ∷ [])
  ∷ op 2 2 (asLRB oLB (πgO iS) hi) (lfO (id2 ((oLB ⨾ πgO iS) ⨾ hi)) ∷ [])
  ∷ op 1 2 (unitDelB ((oLB ◃ eO iS) ▹ hi)) (lfO ((oLB ◃ eO iS) ▹ hi) ∷ [])
  ∷ op 1 2 (rwDistIB (oLB ◃ eO iS) βGOB hi) (lfO (ABo ▹ hi) ∷ [])
  ∷ op 1 1 (rw3B srcS EoBB hi) (lfO (BBo ▹ hi) ∷ [])
  ∷ op 1 1 (rwDistNB (U2 oLB ∷ ruO oLB ∷ []) hi) (lfO (U2 oLB ▹ hi) ∷ lfO (ruO oLB ▹ hi) ∷ [])
  ∷ op 0 3 (cohBB oLB hi) (lfO (oLB ◃ ruO hi) ∷ [])
  ∷ [])))

-- S5: asR ∙ (β_G ▹ h′_i) ⇛ (o_L ◃ (e⁻_i ▹ h′_i)) ∙ (o_L ◃ ru(h′_i)).
S5BB : Bi
S5BB = fst (runP srcS y0 (lfO (asR oLB (πgO iS) h′i) ∷ lfO (βGOB ▹ h′i) ∷ [])
  ( op 1 1 (rw3B srcS EIoBB h′i) (lfO (BIBo ▹ h′i) ∷ [])
  ∷ op 1 1 (rwDistNB ((oLB ◃ eIO iS) ∷ U2 oLB ∷ ruO oLB ∷ []) h′i)
           (lfO ((oLB ◃ eIO iS) ▹ h′i) ∷ lfO (U2 oLB ▹ h′i) ∷ lfO (ruO oLB ▹ h′i) ∷ [])
  ∷ op 0 2 (lr2B oLB (eIO iS) h′i) (lfO (oLB ◃ (eIO iS ▹ h′i)) ∷ lfO (asR oLB (idLO iS) h′i) ∷ [])
  ∷ op 1 3 (cohBB oLB h′i) (lfO (oLB ◃ ruO h′i) ∷ [])
  ∷ []))

-- S3 (three leaves) and S4.
S3cB : Maybe (C3 × List Leaf)
S3cB with mS3
... | just (a , b , f , g) =
  let ls = fixLast g (unR 3 a) in
  just (P3.vc3 srcS y0 (P3.cstep srcS y0 ls (lnest 0 3) rn3) (c3 S3 a b f g) , ls)
... | nothing = nothing
S3coreB : C3
S3coreB = maybe′ fst (c3 junk junk junk junk junk) S3cB
S4goB : Tm → Tm → Tm → Tm → C3 × List Leaf
S4goB a b f g = go (fixLast g (unR 2 a)) (fixLast g (unR 3 b))
  where
  go : List Leaf → List Leaf → C3 × List Leaf
  go PL QL = P3.vcs srcS y0 (fst r1) (fst r2 ∷ fst r3 ∷ []) , snd r3
    where
    βl = lastOf PL
    βOw = o2 (lastLeaf PL) srcS y0 (P3.ls βl) (P3.lu βl)
    cY = P3.vc3 srcS y0 (c3 coneYh′ a b f g) (P3.cstep srcS y0 QL rn3 (lnest 0 3))
    r1 = rwr srcS y0 (βl ∷ []) 0 1 (unitIns βOw) (lfO (id2 (oLB ⨾ πσO iS)) ∷ βl ∷ [])
    θu = P3.vcs srcS y0 (idLw oLB (πσO iS)) (lw3 oLB y0 mdL ∷ lwDist oLB (p4O iS) (c′O iS) ∷ [])
    r2 = rwr srcS y0 (snd r1) 0 1 θu (lfO (oLB ◃ p4O iS) ∷ lfO (oLB ◃ c′O iS) ∷ [])
    r3 = rwr srcS y0 (snd r2) 1 2 cY QL
S4B : C3 × List Leaf
S4B = maybe′ (λ { (a , b , f , g) → S4goB a b f g }) (c3 junk junk junk junk junk , []) mS4

KaOB : O2
KaOB = o2 Ka srcS y0 (tm (oLB ⨾ hi)) (tm (oLB ⨾ h′i))
uniYPB : Bi × List Leaf
uniYPB = runP srcS y0 (lfO ho2B ∷ [])
  (( op 0 1 (dup (unitIns ho2B)) (lfO (id2 (oLB ⨾ hi)) ∷ lfO ho2B ∷ [])
  ∷ op 0 1 (dup (luruL oLB hi)) (lfO (oLB ◃ luO hi) ∷ lfO (oLB ◃ ruO hi) ∷ [])
  ∷ op 1 1 S2BB (lfO (oLB ◃ (eO iS ▹ hi)) ∷ lfO (asR oLB (πgO iS) hi) ∷ lfO (βGOB ▹ hi) ∷ [])
  ∷ op 2 3 (dup S3coreB) (lfO (oLB ◃ p3O iS) ∷ lastOf2 ∷ [])
  ∷ op 3 1 (dup (fst S4B)) (lfO (oLB ◃ p4O iS) ∷ dropL 1 (snd S4B))
  ∷ op 4 2 S5BB (lfO (oLB ◃ (eIO iS ▹ h′i)) ∷ lfO (oLB ◃ ruO h′i) ∷ [])
  ∷ [])
  ++ (op 0 6 (revB (fst (runP srcS y0 (lfO (oLB ◃ uO iS) ∷ []) (lwDistL oLB (pO iS))))) (lfO (oLB ◃ uO iS) ∷ [])
  ∷ op 0 1 (dup (swapCoh caC)) (lfO KaOB ∷ []) ∷ []))
  where
  lastOf2 : Leaf
  lastOf2 = leaf (P3.lt bb) (P3.ls bb) (P3.lu bb)
    where bb = lastOf (fixLast (P3.h1 S3coreB) (unR 2 (P3.cu S3coreB)))

uniYCB : C3
uniYCB = fst (fst uniYPB)

------------------------------------------------------------------------
-- The term: by y's source.
sortSource : Bool
sortSource = maybe′ (λ p → is-just (srtL nΔ (snd p))) false (opShape Δ yE)
uniYCC : C3
uniYCC = if sortSource then uniYC else uniYCB
-- Only at an operation (opShape Δ yE is just): elsewhere, including
-- an index past Δ, uni_y's image is the closed junk coherence, so the
-- construction's defaults never leak an ill-scoped term (BrepUniYOp's
-- uYok holds there trivially).
uniYTm : Tm
uniYTm = maybe′ (λ _ → P3.ct uniYCC) junk (opShape Δ yE)
xU : Tm      -- the hom the cell lives in: W → X_i
xU = if sortSource then x0 else srcS

-- The memo (BrepUniYMemo): what its fields stand for.
leavesOf : Nat → C3 → List Leaf
leavesOf k c = fixLast (P3.h1 c) (unR k (P3.cu c))
nQ : Nat     -- leaves of coneY's composite side
nQ = if sortSource then 6 else 3
memo : Memo
memo = record
  { mS3 = bnd3 Γ S3 ; mS4 = bnd3 Γ coneYh′
  ; mdL = asC3 (dstT Des.linvK (coneLawL iS) (tyH Γ (coneLawL iS)))
  ; mLawR = asC3 (coneLawR jS)
  ; mcYX = asC3B cYXf ; mcYh′ = asC3 coneYh′
  ; mRL = leavesOf nQ (asC3B cYXf) ; mQL = leavesOf nQ (asC3 coneYh′)
  ; mcb = asC3 cb ; mca = asC3 ca }
