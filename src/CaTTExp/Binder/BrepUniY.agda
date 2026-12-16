------------------------------------------------------------------------
-- uni_y over BREP with BrepCoh (ledger S52 (b3), B.1 step 5;
-- notes/brep-uni-y.md), at ℕ's successor s : X → X.
--
-- INIT's uni_y at s (CaTTExp.Binder.InitExamples' Γu: a model σ and
-- model morphisms h, h′ out of the generic model) has, translated, the
-- type  h_s ∗ K_b ⇛ K_a ∗ h′_s,  K_b, K_a the K₁ cylinders of the two
-- composites along J2's cell u : h_X ⇒ h′_X (BrepInit `j2`). `uniYC`
-- is a 3-cell of exactly that type (`checks`). It is
--
--   * the end conversions K_b ⇛ u ▹ s and K_a ⇛ o_L ◃ u (coherences
--     over the lifted pasting contexts, K₁'s filler read off generically);
--   * the paste of six squares S1–S6 along J2's six steps
--     (lu, e ▹ h, cone_h, cone⁻_h′, e⁻ ▹ h′, ru): S1, S6 unit
--     coherences; S3 coneY (BrepCoh (C2)) backwards; S4 its mate for
--     cone⁻, with the cone laws and the (DES) unit of one;
--   * S2, S5 from E_o : U ∙ (e ▹ o_L) ⇛ (o_L ◃ e) ∙ β_G and
--     E⁻_o : β_G ∙ (e⁻ ▹ o_L) ⇛ (o_L ◃ e⁻) ∙ U, each by transfer
--     through η (`transfer`): η's law and its (DES) unit, η on 2-cells,
--     and Λ on a body 3-cell Φ : A ▹ π ⇛ B ▹ π. Φ is built in the body
--     (the variable model) from F1 : e ▹ π ⇛ ru ∙ cone⁻ (tri, its mate,
--     β on 2-cell bodies, β's laws and units), the mate of coneY along
--     π_X, and the β laws at J1, by two paths to a common normal form.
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
-- What is checked: `checks` below, evaluated by the compiled runner
-- tools/agda-run/BrepUniYRun.agda (a `refl` proof cannot afford it):
-- the certified checker CaTTExp.Binder.CheckWith with the head mark
-- judgment at BrepCoh's `cohInv?` (so (DES) applies to the laws) types
-- uniYC at exactly the translation of INIT's uni_y type. This is one
-- example (ℕ's s), not a translation for every telescope; BrepInit's
-- `trB uniY` is still junk.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import Agda.Builtin.String
open import CaTTExp.Binder.Init using (Former; uniY; uni)
import CaTTExp.Binder.InitExamples as IE

module CaTTExp.Binder.BrepUniY where

open IE using (Δℕ; Γu; NK; ⊤c)
import CaTTExp.Binder.Syntax IE.NK Former as S
open import CaTTExp.Binder.Brep using (BF; brep; pt; kCone; kConeI; kBeta; kBetaI; kEta; kEtaI; kLam)
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Des as Des
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckWith 𝕊 cattSide headMark as H
open import CaTTExp.Binder.BrepInit NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  CF _==CF_ ==CF-sound old
  (λ Tel σ → bnd (cell pTri bwd pt) 0 Tel σ) (λ Tel → bnd (law lawL pEta pt) 0 Tel ⟨⟩)
  (λ Tel σ → bnd (cell pTri fwd pt) 0 Tel σ) (λ Tel σ → bnd (law lawL pBeta pt) 0 Tel σ)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy
import CaTTExp.Binder.Paste3 𝕊 as P3
open Cy using (fillK)
open import CaTTExp.Naturality.Raw using (◇; _◂_)
open CohConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (comp; c1; aLR; aRL; tag; lamOf) renaming (vc to vcC; rw to rwC; lw to lwC)

tyH : Ctx → Tm → Maybe Ty
tyH Γ t = H.infer Γ t >>= λ r → just (fst r)


v : Nat → Tm
v = var

Δ Γ : Ctx
Δ = trCtx Δℕ
Γ = trCtx Γu
σ hs hs′ : Sub
σ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2
hs = ⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5
hs′ = ⟨⟩ ,ₛ var 6 ,ₛ var 7 ,ₛ var 8
G : Sub
G = genModel Δ
L0 oL : Tm
L0 = allX Δ 0
oL = genOp Δ 2
maybe′ : {A B : Set} → (A → B) → B → Maybe A → B
maybe′ f d (just a) = f a
maybe′ f d nothing = d

Tgt : Maybe Ty
Tgt = IE.tyOf Γu (S.bnd uniY 2 Δℕ (S.fresh 0 9)) >>= λ A → just (trTy A)

S3 : Tm
S3 = bnd (cell pConeY bwd pt) 2 Δ (G ++ₛ σ ++ₛ hs)

uX : Tm   -- INIT's uni at X, translated: J2
uX = j2 Δ 0 (σ ++ₛ hs ++ₛ hs′)

lastS : Sub → Tm
lastS ⟨⟩ = var 77
lastS (_ ,ₛ t) = t

parts : Maybe Ty → Tm × Tm
parts (just (arr _ (coh _ _ a) (coh _ _ (((((_ ,ₛ _) ,ₛ _) ,ₛ b) ,ₛ _) ,ₛ _)))) = lastS a , b
parts _ = var 55 , var 55

Kb Ka : Tm
Kb = fst (parts Tgt)
Ka = snd (parts Tgt)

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
ok3′ Γ′ xx yy Φ = maybe′ (λ A → A ==Ty P3.ty3 xx yy Φ) false (tyH Γ′ (P3.ct Φ))

------------------------------------------------------------------------
-- Atoms at ℕ's s.
Xo : Tm
Xo = v 0
oL1 h1 h1′ s1 : O1
oL1 = o1 oL L0 L0
h1  = o1 (v 3) L0 Xo
h1′ = o1 (v 6) L0 Xo
s1  = o1 (v 2) Xo Xo
ho2 ho2′ : O2
ho2  = o2 (v 5) L0 Xo (tm (oL1 ⨾ h1)) (tm (h1 ⨾ s1))
ho2′ = o2 (v 8) L0 Xo (tm (oL1 ⨾ h1′)) (tm (h1′ ⨾ s1))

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

x0 y0 : Tm
x0 = L0
y0 = Xo

S1 : C3
S1 = P3.vcs x0 y0 (fst r1) (fst r2 ∷ P3.cstep x0 y0 (snd r2) (lnest 0 4) (vR (lf 0) (lnest 1 3)) ∷ [])
  where
  l0 = lfO ho2 ∷ lfO (luO h1 ▹ s1) ∷ []
  r1 = rwr x0 y0 l0 0 1 (unitIns ho2) (lfO (id2 (oL1 ⨾ h1)) ∷ lfO ho2 ∷ [])
  r2 = rwr x0 y0 (snd r1) 0 1 (luruL oL1 h1) (lfO (oL1 ◃ luO h1) ∷ lfO (oL1 ◃ ruO h1) ∷ [])

foldr : {A B : Set} → (A → B → B) → B → List A → B
foldr f z [] = z
foldr f z (x ∷ xs) = f x (foldr f z xs)
-- j2's pieces at X.
πg0 : Tm
πg0 = legX Δ 0 G
g1 g2 g3 g4 g5 : Tm
g1 = idComp L0 (v 0) (v 3)
g2 = comp πg0 (arr ⋆ L0 L0) (v 0) (v 3)
g3 = legX Δ 0 σ
g4 = comp πg0 (arr ⋆ L0 L0) (v 0) (v 6)
g5 = idComp L0 (v 0) (v 6)
p1 p2 p3 p4 p5 p6 : Tm
p1 = lu L0 (v 0) (v 3)
p2 = whisk (e Δ 0) L0 L0 (idT L0) πg0 (v 0) (v 3)
p3 = coneAt Δ 0 G σ hs
p4 = coneIAt Δ 0 G σ hs′
p5 = whisk (e⁻ Δ 0) L0 L0 πg0 (idT L0) (v 0) (v 6)
p6 = ru L0 (v 0) (v 6)
-- End conversions: K_b ⇛ u ▹ s and K_a ⇛ o_L ◃ u.
cohQB : Tm → Ctx × Ty
cohQB (coh Q B _) = Q , B
cohQB _ = ε , ⋆
QB : Ctx × Ty
QB = cohQB (comp (v 3) (arr ⋆ L0 (v 0)) (v 0) (v 2))
QA : Ctx × Ty
QA = cohQB (comp oL (arr ⋆ L0 L0) (v 0) (v 3))
H0 : Ty
H0 = arr ⋆ (v 0) (v 1)
-- x y f⁻ f⁺ f↑ z k
QBu : Ctx
QBu = ε ▸ ⋆ ▸ ⋆ ▸ H0 ▸ H0 ▸ arr H0 (v 2) (v 3) ▸ ⋆ ▸ arr ⋆ (v 1) (v 5)
KgB : Tm
KgB = fillK (fst QB) (snd QB) (◇ ◂ false ◂ false ◂ true ◂ false ◂ false)
cb : Tm
cb = coh QBu (arr (arr (arr ⋆ (v 0) (v 5)) (comp (v 2) H0 (v 5) (v 6)) (comp (v 3) H0 (v 5) (v 6)))
               KgB (Cy.rwT 0 1 (v 4) (arr H0 (v 2) (v 3)) (v 5) (v 6)))
         (⟨⟩ ,ₛ L0 ,ₛ v 0 ,ₛ v 3 ,ₛ v 6 ,ₛ uX ,ₛ v 0 ,ₛ v 2)
-- w x f y g⁻ g⁺ g↑
QAu : Ctx
QAu = ε ▸ ⋆ ▸ ⋆ ▸ H0 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
KgA : Tm
KgA = fillK (fst QA) (snd QA) (◇ ◂ false ◂ false ◂ false ◂ false ◂ true)
ca : Tm
ca = coh QAu (arr (arr (arr ⋆ (v 0) (v 3)) (comp (v 2) H0 (v 3) (v 4)) (comp (v 2) H0 (v 3) (v 5)))
               KgA (Cy.lwT 0 1 (v 2) (v 0) (v 6) (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5))))
         (⟨⟩ ,ₛ L0 ,ₛ L0 ,ₛ oL ,ₛ v 0 ,ₛ v 3 ,ₛ v 6 ,ₛ uX)
-- Decompose a right-nested vertical composite into n leaves.
unR : Nat → Tm → List Leaf
unR (suc (suc n)) (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ a ,ₛ b ,ₛ α ,ₛ c ,ₛ β)) = leaf α a b ∷ unR (suc n) β
unR _ t = leaf t (var 500) (var 500) ∷ []   -- last leaf: boundaries patched below

-- The 2-cell boundaries of a 3-cell, from its inferred type.
bnd3 : Ctx → Tm → Maybe (Tm × Tm × Tm × Tm)
bnd3 Γ t with tyH Γ t
... | just (arr (arr _ f g) a b) = just (a , b , f , g)
... | _ = nothing

-- Fix the last leaf's boundaries: its source is the previous target.
fixLast : Tm → List Leaf → List Leaf
fixLast g [] = []
fixLast g (leaf α a b ∷ []) = leaf α a g ∷ []
fixLast g (l ∷ (leaf α _ _ ∷ [])) = l ∷ leaf α (P3.lu l) g ∷ []
fixLast g (l ∷ ls) = l ∷ fixLast g ls

S3t : Tm
S3t = S3

-- S3: lnest [Q1..Q6] ⇛ (o_L ◃ cone) ∙ β_σ.
S3c : Maybe (C3 × List Leaf)
S3c with bnd3 Γ S3t
... | just (a , b , f , g) =
  let ls = fixLast g (unR 6 a) in
  just (P3.vc3 x0 y0 (P3.cstep x0 y0 ls (lnest 0 6) rn6) (c3 S3t a b f g) , ls)
  where rn6 = vR (lf 0) (vR (lf 1) (vR (lf 2) (vR (lf 3) (vR (lf 4) (lf 5)))))
... | nothing = nothing

p3O : O2
p3O = o2 p3 L0 Xo (tm (o1 πg0 L0 L0 ⨾ h1)) g3

eqLs : List Leaf → List Leaf → Bool
eqLs [] [] = true
eqLs (a ∷ as) (b ∷ bs′) = (P3.lt a ==Tm P3.lt b) ∧ eqLs as bs′
eqLs _ _ = false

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

-- f ◃ Θ for Θ : α ⇛ β (α, β : a ⇒ b in x → y), f : w → x.
Q3w : Ctx   -- w x f y a b α β Θ
Q3w = ε ▸ ⋆ ▸ ⋆ ▸ H01 ▸ ⋆ ▸ arr ⋆ (v 1) (v 3) ▸ arr ⋆ (v 1) (v 3)
        ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5) ▸ arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)
        ▸ arr (arr (arr ⋆ (v 1) (v 3)) (v 4) (v 5)) (v 6) (v 7)
lw3 : O1 → C3 → C3
lw3 f Θ = lc Q3w (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ yy ,ₛ P3.h0 Θ ,ₛ P3.h1 Θ ,ₛ P3.cs Θ ,ₛ P3.cu Θ ,ₛ P3.ct Θ)
             (o1 (v 2) (v 0) (v 1) ◃ o2 (v 6) (v 1) (v 3) (v 4) (v 5))
             (o1 (v 2) (v 0) (v 1) ◃ o2 (v 7) (v 1) (v 3) (v 4) (v 5))
  where yy = y0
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

-- S6: str5 ∙ (ru′ ▹ s) ⇛ (o_L ◃ ru′) ∙ h′_o, str5 = ((o_L ◃ ru′) ∙ h′_o) ∙ (lu′ ▹ s).
S6 : C3
S6 = P3.vcs x0 y0 (fst r1) (fst r2 ∷ [])
  where
  l0 = lfO (oL1 ◃ ruO h1′) ∷ lfO ho2′ ∷ lfO (luO h1′ ▹ s1) ∷ lfO (ruO h1′ ▹ s1) ∷ []
  r1 = rwr x0 y0 l0 2 2 (luruR h1′ s1) (lfO (id2 (h1′ ⨾ s1)) ∷ [])
  r2 = rwr x0 y0 (snd r1) 1 2 (unitDel ho2′) (lfO ho2′ ∷ [])

-- The cone laws at h′ and their types.
coneLawL coneLawR : Tm
coneLawL = bnd (law lawL pCone pt) 0 (θtel Δ 0) (G ++ₛ σ ++ₛ hs′)
coneLawR = bnd (law lawR pCone pt) 0 (θtel Δ 0) (G ++ₛ σ ++ₛ hs′)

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
coneYh′ = bnd (cell pConeY fwd pt) 2 Δ (G ++ₛ σ ++ₛ hs′)
rn6 : E
rn6 = vR (lf 0) (vR (lf 1) (vR (lf 2) (vR (lf 3) (vR (lf 4) (lf 5)))))

πσO πgh′O : O1
πσO = o1 g3 L0 Xo
πgh′O = o1 πg0 L0 L0 ⨾ h1′
p4O : O2
p4O = o2 p4 L0 Xo g3 (tm πgh′O)
c′O : O2
c′O = o2 (coneAt Δ 0 G σ hs′) L0 Xo (tm πgh′O) g3

S4go : Tm → Tm → Tm → Tm → List (String × C3)
S4go a b f g =
  let PL = fixLast g (unR 2 a)      -- [o_L ◃ c′, β_σ]
      QL = fixLast g (unR 6 b)      -- [Q1′ .. Q6′]
      βσ = lastLeaf PL
      βl = lastOf PL
      βO = o2 βσ L0 Xo (P3.ls βl) (P3.lu βl)
      cY = P3.vc3 x0 y0 (c3 coneYh′ a b f g) (P3.cstep x0 y0 QL rn6 (lnest 0 6))
      l0 = βl ∷ lfO (p4O ▹ s1) ∷ []
      r1 = rwr x0 y0 l0 0 1 (unitIns βO) (lfO (id2 (oL1 ⨾ πσO)) ∷ βl ∷ [])
      θu = P3.vcs x0 y0 (idLw oL1 πσO) (lw3 oL1 (asC3 (dstT Des.linvK coneLawL (tyH Γ coneLawL))) ∷ lwDist oL1 p4O c′O ∷ [])
      r2 = rwr x0 y0 (snd r1) 0 1 θu (lfO (oL1 ◃ p4O) ∷ lfO (oL1 ◃ c′O) ∷ [])
      r3 = rwr x0 y0 (snd r2) 1 2 cY QL
      θl = P3.vcs x0 y0 (rwDistI c′O p4O s1) (rw3 L0 (asC3 coneLawR) s1 ∷ idRw πgh′O s1 ∷ [])
      r4 = rwr x0 y0 (snd r3) 6 2 θl (lfO (id2 (πgh′O ⨾ s1)) ∷ [])
      Q5L = o2 (P3.lt (lastOf (takeL 6 (snd r3)))) L0 Xo (P3.ls (lastOf (takeL 6 (snd r3)))) (P3.lu (lastOf (takeL 6 (snd r3))))
      r5 = rwr x0 y0 (snd r4) 5 2 (unitDel Q5L) (lastOf (takeL 6 (snd r3)) ∷ [])
  in ("idLw" , idLw oL1 πσO) ∷ ("des" , asC3 (dstT Des.linvK coneLawL (tyH Γ coneLawL))) ∷
     ("lw3des" , lw3 oL1 (asC3 (dstT Des.linvK coneLawL (tyH Γ coneLawL)))) ∷ ("lwDist" , lwDist oL1 p4O c′O) ∷
     ("θu" , θu) ∷ ("cY" , cY) ∷ ("rwDistI" , rwDistI c′O p4O s1) ∷ ("rw3law" , rw3 L0 (asC3 coneLawR) s1) ∷
     ("idRw" , idRw πgh′O s1) ∷ ("θl" , θl) ∷
     ("r1" , fst r1) ∷ ("r2" , fst r2) ∷ ("r3" , fst r3) ∷ ("r4" , fst r4) ∷ ("r5" , fst r5) ∷
     ("core" , P3.vcs x0 y0 (fst r1) (fst r2 ∷ fst r3 ∷ fst r4 ∷ fst r5 ∷ [])) ∷
     ("all" , P3.vcs x0 y0 (fst r1) (fst r2 ∷ fst r3 ∷ fst r4 ∷ fst r5 ∷
            P3.cstep x0 y0 (snd r5) (lnest 0 6) (vR (lf 0) (lnest 1 5)) ∷ [])) ∷ []

S4 : Maybe (List (String × C3))
S4 = bnd3 Γ coneYh′ >>= λ { (a , b , f , g) → just (S4go a b f g) }

------------------------------------------------------------------------
-- Body level (inside Λ over Δ): the variable model is bvar 0 0..2.
Γd : Ctx
Γd = openTel 0 Δ
opB : Tm → Tm
opB = opTm 0 (fresh 0 3)
opC3 : C3 → C3
opC3 c = c3 (opB (P3.ct c)) (opB (P3.cs c)) (opB (P3.cu c)) (opB (P3.h0 c)) (opB (P3.h1 c))
okB : C3 → Bool
okB c = ok3′ Γd L0 (var 0) (opC3 c)
tyB : Tm → Maybe Ty
tyB t = tyH Γd (opB t)
mutual
  clTm : Nat → Tm → Tm      -- close: var j ↦ bvar d j (Γd's variables are the model)
  clTm d (var i) = bvar d i
  clTm d (coh Q A τ) = coh Q A (clSub d τ)
  clTm d (bnd b y D τ) = bnd b y (clTel (suc d) D) (clSub d τ)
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

Xv πv sv : Tm
Xv = bvar 0 0
πv = πX Δ 0
sv = bvar 0 2
πO sO : O1
πO = o1 πv L0 Xv
sO = o1 sv Xv Xv
πgO idLO oLO : O1
πgO = o1 πg0 L0 L0
idLO = idO L0
oLO = oL1
-- η's and β's telescopes at a map f : L → L (η) and a body c : L → X (β).
ηTel : Tm → Ctx
ηTel f = θtel Δ 0 ▸ tag ⋆ L0 ▸ tag (arr ⋆ L0 L0) f
βTel : Tm → Ctx
βTel c = θtel Δ 0 ▸ tag ⋆ L0 ▸ tag (arr ⋆ L0 Xv) c
βTel2 : O2 → Ctx
βTel2 α = θtel Δ 0 ▸ tag ⋆ L0 ▸ tag (ty2 α) (tm α)
bvM : Sub
bvM = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2
triF triB : Tm → Tm      -- η_f ▹ π ⇛ β_{f;π} and back
triF f = bnd (cell pTri fwd pt) 0 (ηTel f) bvM
triB f = bnd (cell pTri bwd pt) 0 (ηTel f) bvM
βc βcI : Tm → Tm
βc c  = bnd (old (brep kBeta pt)) 0 (βTel c) bvM
βcI c = bnd (old (brep kBetaI pt)) 0 (βTel c) bvM
βLawL βLawR : Tm → Tm
βLawL c = bnd (law lawL pBeta pt) 0 (βTel c) bvM
βLawR c = bnd (law lawR pBeta pt) 0 (βTel c) bvM
ηLawL : Tm → Tm
ηLawL f = bnd (law lawL pEta pt) 0 (ηTel f) ⟨⟩
βcell : O2 → Tm
βcell α = bnd (old (brep kBeta pt)) 0 (βTel2 α) bvM

-- e's pieces.
eP1 eP2 eP3 : Tm
eP1 = etaIAt Δ 0 (idT L0)
eP2 = lamCell Δ 0 (iX Δ 0) πv (ru L0 Xv πv)
eP3 = lamCell Δ 0 πv (gX Δ 0) (cXI Δ 0)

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

-- Body-level 2-cells.
LmO : Tm → O1
LmO c = o1 (lamMap Δ 0 c) L0 L0
βO βIO : Tm → O2
βO  c = o2 (βc c)  L0 Xv (tm (LmO c ⨾ πO)) c
βIO c = o2 (βcI c) L0 Xv c (tm (LmO c ⨾ πO))
iπ gπ : Tm
iπ = iX Δ 0
gπ = gX Δ 0
E1 E2 E3 E4 eO : O2
E1 = o2 eP1 L0 L0 (idT L0) (lamMap Δ 0 iπ)
E2 = o2 eP2 L0 L0 (lamMap Δ 0 iπ) (lamMap Δ 0 πv)
E3 = o2 eP3 L0 L0 (lamMap Δ 0 πv) (lamMap Δ 0 gπ)
E4 = o2 (etaAt Δ 0 πg0) L0 L0 (lamMap Δ 0 gπ) πg0
eO = ((E1 ∙ E2) ∙ E3) ∙ E4
ηidO : O2
ηidO = o2 (etaAt Δ 0 (idT L0)) L0 L0 (lamMap Δ 0 iπ) (idT L0)
ruπ cXIO : O2
ruπ = ruO πO
cXIO = o2 (cXI Δ 0) L0 Xv πv gπ

xb yb : Tm
xb = L0
yb = Xv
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
lawB Γ′ t = mkC3′ t (bnd3 Γ′ t) , revC Γ′ (mkC3′ t (bnd3 Γ′ t))
  where mkC3′ = mkC3
lawBb : Tm → Bi           -- body level (types read off the opened term)
lawBb t = asC3B t , c3 (dstT Des.linvK t (tyB t >>= λ A → just (clTy 0 A))) (P3.cu (asC3B t)) (P3.cs (asC3B t)) (P3.h0 (asC3B t)) (P3.h1 (asC3B t))
pairB : Tm → Tm → Bi      -- body level fwd / bwd cells
pairB f r = asC3B f , asC3B r
rw3B : Tm → Bi → O1 → Bi
rw3B xx b g = rw3 xx (fst b) g , rw3 xx (snd b) g
lw3B : O1 → Bi → Bi
lw3B f b = lw3 f (fst b) , lw3 f (snd b)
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

βcellI : O2 → Tm
βcellI α = bnd (old (brep kBetaI pt)) 0 (βTel2 α) bvM

idc : Tm → O2
idc c = id2 (o1 c L0 Xv)

-- M1 (Bi): η⁻_id ▹ π ⇛ β⁻_{id;π}.
M1B : Bi
M1B = fst (runP xb yb (lfO (E1 ▹ πO) ∷ [])
  ( op 0 1 (unitInsRB (E1 ▹ πO)) (lfO (E1 ▹ πO) ∷ lfO (id2 (LmO iπ ⨾ πO)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR iπ))) (lfO (βO iπ) ∷ lfO (βIO iπ) ∷ [])
  ∷ op 1 1 (pairB (triB (idT L0)) (triF (idT L0))) (lfO (ηidO ▹ πO) ∷ [])
  ∷ op 0 2 (vcsB xb yb (rwDistIB E1 ηidO πO ∷ rw3B L0 (lawBb (ηLawL (idT L0))) πO ∷ idRwB idLO πO ∷ []))
           (lfO (id2 (idLO ⨾ πO)) ∷ [])
  ∷ op 0 2 (unitDelLB (βIO iπ)) (lfO (βIO iπ) ∷ [])
  ∷ []))

MβB : O2 → O2 → Bi
MβB E α = fst (runP xb yb (lfO (E ▹ πO) ∷ [])
  ( op 0 1 (unitInsRB (E ▹ πO)) (lfO (E ▹ πO) ∷ lfO (id2 (LmO (t α) ⨾ πO)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR (t α)))) (lfO (βO (t α)) ∷ lfO (βIO (t α)) ∷ [])
  ∷ op 0 2 (pairB (βcell α) (βcellI α)) (lfO (βO (s α)) ∷ lfO α ∷ [])
  ∷ []))

F1B : Bi
F1B = vcsB xb yb (rwDistNB (E1 ∷ E2 ∷ E3 ∷ E4 ∷ []) πO ∷ fst (runP xb yb
  (mapL (λ E → lfO (E ▹ πO)) (E1 ∷ E2 ∷ E3 ∷ E4 ∷ []))
  ( op 3 1 (pairB (triF πg0) (triB πg0)) (lfO (βO gπ) ∷ [])
  ∷ op 2 1 (MβB E3 cXIO) (lfO (βO πv) ∷ lfO cXIO ∷ lfO (βIO gπ) ∷ [])
  ∷ op 1 1 (MβB E2 ruπ) (lfO (βO iπ) ∷ lfO ruπ ∷ lfO (βIO πv) ∷ [])
  ∷ op 0 1 M1B (lfO (βIO iπ) ∷ [])
  ∷ op 0 2 (lawBb (βLawL iπ)) (lfO (idc iπ) ∷ [])
  ∷ op 0 2 (unitDelLB ruπ) (lfO ruπ ∷ [])
  ∷ op 1 2 (lawBb (βLawL πv)) (lfO (idc πv) ∷ [])
  ∷ op 0 2 (unitDelB ruπ) (lfO ruπ ∷ [])
  ∷ op 2 2 (lawBb (βLawL gπ)) (lfO (idc gπ) ∷ [])
  ∷ op 1 2 (unitDelB cXIO) (lfO cXIO ∷ [])
  ∷ [])) ∷ [])

okBB : Bi → Bool
okBB b = okB (fst b) ∧ okB (snd b)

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

-- Body atoms for Φ.
J1t : Tm
J1t = pickOr (j1CompsC Δ bvM) 2 junk
J1O : O2
J1O = o2 J1t L0 Xv (tm (oLO ⨾ πO)) (tm (πO ⨾ sO))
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
cYXf cYXb cXlawL cXlawR : Tm
cYXf = bnd (cell pConeY fwd pt) 2 Δ πXmor
cYXb = bnd (cell pConeY bwd pt) 2 Δ πXmor
cXlawL = bnd (law lawL pCone pt) 0 (θtel Δ 0) πXmor
cXlawR = bnd (law lawR pCone pt) 0 (θtel Δ 0) πXmor
cYXc : C3
cYXc = asC3B cYXf
RL : List Leaf          -- R1 .. R6 (closed)
RL = fixLast (P3.h1 cYXc) (unR 6 (P3.cu cYXc))
nthLf : List Leaf → Nat → Leaf
nthLf [] _ = leaf junk junk junk
nthLf (l ∷ _) zero = l
nthLf (_ ∷ ls) (suc n) = nthLf ls n
-- β_G from R2 = β_G ▹ π (a right whisker: its 5th argument).
whArg : Tm → Tm
whArg (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ α ,ₛ _ ,ₛ _)) = α
whArg _ = junk
βGO : O2
βGO = o2 (whArg (P3.lt (nthLf RL 1))) L0 L0 (tm (oLO ⨾ πgO)) (tm (πgO ⨾ oLO))
cXO : O2
cXO = o2 (cX Δ 0) L0 Xv gπ πv

LHSO RHSO : O2
LHSO = (U2 oLO ∙ (eO ▹ oLO)) ▹ πO
RHSO = ((oLO ◃ eO) ∙ βGO) ▹ πO

lw3y : O1 → Tm → Bi → Bi    -- f ◃ Θ, Θ's 2-cells into yy
lw3y f yy b = go (fst b) , go (snd b)
  where go : C3 → C3
        go Θ = lc Q3w (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ yy ,ₛ P3.h0 Θ ,ₛ P3.h1 Θ ,ₛ P3.cs Θ ,ₛ P3.cu Θ ,ₛ P3.ct Θ)
                 (o1 (v 2) (v 0) (v 1) ◃ o2 (v 6) (v 1) (v 3) (v 4) (v 5))
                 (o1 (v 2) (v 0) (v 1) ◃ o2 (v 7) (v 1) (v 3) (v 4) (v 5))

-- id((πg;π);s) part: id(g;(f;k)) ⇛ asR ∙ cX▹s ∙ cXI▹s ∙ asL
θbB : Bi
θbB = fst (runP xb yb (lfO (id2 (πgO ⨾ (πO ⨾ sO))) ∷ [])
  ( op 0 1 (idAsB πgO πO sO) (lfO (asR πgO πO sO) ∷ lfO (id2 ((πgO ⨾ πO) ⨾ sO)) ∷ lfO (asL πgO πO sO) ∷ [])
  ∷ op 1 1 (revB (idRwB (πgO ⨾ πO) sO)) (lfO (id2 (πgO ⨾ πO) ▹ sO) ∷ [])
  ∷ op 1 1 (rw3B L0 (revB (lawBb cXlawR)) sO) (lfO ((cXO ∙ cXIO) ▹ sO) ∷ [])
  ∷ op 1 1 (rwDistNB (cXO ∷ cXIO ∷ []) sO) (lfO (cXO ▹ sO) ∷ lfO (cXIO ▹ sO) ∷ [])
  ∷ []))
rn6B : Bi   -- rnest R ⇛ (o_L ◃ cX) ∙ J1, from lnest R
rn6B = P3.vc3 xb yb (P3.cstep xb yb RL (lnest 0 6) rn6) (asC3B cYXb) ,
       P3.vc3 xb yb cYXc (P3.cstep xb yb RL rn6 (lnest 0 6))
R4O : O2
R4O = o2 (P3.lt (nthLf RL 3)) L0 Xv (P3.ls (nthLf RL 3)) (P3.lu (nthLf RL 3))
-- The mate of coneY along π_X for cone⁻.
M2pB : Bi
M2pB = fst (runP xb yb (lfO (oLO ◃ cXIO) ∷ takeL 4 RL)
  ( op 4 1 (unitInsRB R4O) (nthLf RL 3 ∷ lfO (id2 (πgO ⨾ (πO ⨾ sO))) ∷ [])
  ∷ op 5 1 θbB (lfO (asR πgO πO sO) ∷ lfO (cXO ▹ sO) ∷ lfO (cXIO ▹ sO) ∷ lfO (asL πgO πO sO) ∷ [])
  ∷ op 1 6 rn6B (lfO (oLO ◃ cXO) ∷ lfO J1O ∷ [])
  ∷ op 0 2 (vcsB xb yb (revB (lwDistB oLO cXIO cXO) ∷ lw3y oLO Xv (lawBb cXlawL) ∷ revB (idLwB oLO πO) ∷ []))
           (lfO (id2 (oLO ⨾ πO)) ∷ [])
  ∷ op 0 2 (unitDelLB J1O) (lfO J1O ∷ [])
  ∷ []))

PathB : Bi × List Leaf
PathB = runP xb yb (lfO RHSO ∷ lfO (asL πgO oLO πO) ∷ lfO (πgO ◃ J1O) ∷ [])
  ( op 0 1 (rwDistNB ((oLO ◃ eO) ∷ βGO ∷ []) πO) (lfO ((oLO ◃ eO) ▹ πO) ∷ lfO (βGO ▹ πO) ∷ [])
  ∷ op 0 1 (lrB oLO eO πO) (lfO (asL oLO idLO πO) ∷ lfO (oLO ◃ (eO ▹ πO)) ∷ lfO (asR oLO πgO πO) ∷ [])
  ∷ op 1 1 (vcsB xb yb (lw3y oLO Xv F1B ∷ lwDistB oLO ruπ cXIO ∷ [])) (lfO (oLO ◃ ruπ) ∷ lfO (oLO ◃ cXIO) ∷ [])
  ∷ op 2 5 M2pB (lfO J1O ∷ lfO (cXIO ▹ sO) ∷ lfO (asL πgO πO sO) ∷ [])
  ∷ [])

PathA : Bi × List Leaf
PathA = runP xb yb (lfO LHSO ∷ lfO (asL πgO oLO πO) ∷ lfO (πgO ◃ J1O) ∷ [])
  ( op 0 1 (rwDistNB (U2 oLO ∷ (eO ▹ oLO) ∷ []) πO) (lfO (U2 oLO ▹ πO) ∷ lfO ((eO ▹ oLO) ▹ πO) ∷ [])
  ∷ op 1 1 (rwAssocB eO oLO πO) (lfO (asL idLO oLO πO) ∷ lfO (eO ▹ (oLO ⨾ πO)) ∷ lfO (asR πgO oLO πO) ∷ [])
  ∷ op 3 2 (asRLB πgO oLO πO) (lfO (id2 (πgO ⨾ (oLO ⨾ πO))) ∷ [])
  ∷ op 2 2 (unitDelB (eO ▹ (oLO ⨾ πO))) (lfO (eO ▹ (oLO ⨾ πO)) ∷ [])
  ∷ op 2 2 (interB eO J1O) (lfO (idLO ◃ J1O) ∷ lfO (eO ▹ (πO ⨾ sO)) ∷ [])
  ∷ op 3 1 (rwAssoc2B eO πO sO) (lfO (asR idLO πO sO) ∷ lfO ((eO ▹ πO) ▹ sO) ∷ lfO (asL πgO πO sO) ∷ [])
  ∷ op 4 1 (vcsB xb yb (rw3B L0 F1B sO ∷ rwDistNB (ruπ ∷ cXIO ∷ []) sO ∷ [])) (lfO (ruπ ▹ sO) ∷ lfO (cXIO ▹ sO) ∷ [])
  ∷ op 2 1 (idLαB J1O) (lfO (ruO (oLO ⨾ πO)) ∷ lfO J1O ∷ lfO (luO (πO ⨾ sO)) ∷ [])
  ∷ op 0 3 (A8B oLO πO) (lfO (asL oLO (idO L0) πO) ∷ lfO (oLO ◃ ruπ) ∷ [])
  ∷ op 3 3 (A9B πO sO) (lfO (id2 (πO ⨾ sO)) ∷ [])
  ∷ op 2 2 (unitDelB J1O) (lfO J1O ∷ [])
  ∷ [])

idAs2B : O1 → O1 → O1 → Bi   -- id((g;f);k) ⇛ asL ∙ id(g;(f;k)) ∙ asR
idAs2B g f k = lcB Qch (σch g f k) (id2 ((gC ⨾ fC) ⨾ kC)) ((asL gC fC kC ∙ id2 (gC ⨾ (fC ⨾ kC))) ∙ asR gC fC kC)
J1IO : O2
J1IO = o2 (βcI (tm (πO ⨾ sO))) L0 Xv (tm (πO ⨾ sO)) (tm (oLO ⨾ πO))
θTB : Bi
θTB = fst (runP xb yb (lfO (id2 ((πgO ⨾ oLO) ⨾ πO)) ∷ [])
  ( op 0 1 (idAs2B πgO oLO πO) (lfO (asL πgO oLO πO) ∷ lfO (id2 (πgO ⨾ (oLO ⨾ πO))) ∷ lfO (asR πgO oLO πO) ∷ [])
  ∷ op 1 1 (idLwB πgO (oLO ⨾ πO)) (lfO (πgO ◃ id2 (oLO ⨾ πO)) ∷ [])
  ∷ op 1 1 (lw3y πgO Xv (revB (lawBb (βLawR (tm (πO ⨾ sO)))))) (lfO (πgO ◃ (J1O ∙ J1IO)) ∷ [])
  ∷ op 1 1 (lwDistB πgO J1O J1IO) (lfO (πgO ◃ J1O) ∷ lfO (πgO ◃ J1IO) ∷ [])
  ∷ []))
ΦB : Bi       -- (U ∙ (e ▹ o_L)) ▹ π ⇛ ((o_L ◃ e) ∙ β_G) ▹ π, body level
ΦB = fst (runP xb yb (lfO LHSO ∷ [])
  ( op 0 1 (unitInsRB LHSO) (lfO LHSO ∷ lfO (id2 ((πgO ⨾ oLO) ⨾ πO)) ∷ [])
  ∷ op 1 1 θTB (lfO (asL πgO oLO πO) ∷ lfO (πgO ◃ J1O) ∷ lfO (πgO ◃ J1IO) ∷ lfO (asR πgO oLO πO) ∷ [])
  ∷ op 0 3 (vcsB xb yb (fst PathA ∷ revB (fst PathB) ∷ [])) (lfO RHSO ∷ lfO (asL πgO oLO πO) ∷ lfO (πgO ◃ J1O) ∷ [])
  ∷ op 1 4 (revB θTB) (lfO (id2 ((πgO ⨾ oLO) ⨾ πO)) ∷ [])
  ∷ op 0 2 (unitDelB RHSO) (lfO RHSO ∷ [])
  ∷ []))

------------------------------------------------------------------------
-- E_o by transfer through η (hom L → L, top level).
AO BO : O2
AO = U2 oLO ∙ (eO ▹ oLO)
BO = (oLO ◃ eO) ∙ βGO
fA f′A : O1
fA = o1 (s AO) L0 L0
f′A = o1 (t AO) L0 L0
ηO ηIO : Tm → O2
ηO f  = o2 (etaAt Δ 0 f) L0 L0 (lamMap Δ 0 (tm (o1 f L0 L0 ⨾ πO))) f
ηIO f = o2 (etaIAt Δ 0 f) L0 L0 f (lamMap Δ 0 (tm (o1 f L0 L0 ⨾ πO)))
ηTel2 : O2 → Ctx
ηTel2 α = θtel Δ 0 ▸ tag ⋆ L0 ▸ tag (ty2 α) (tm α)
ηcellB : O2 → Bi      -- Λ(α ▹ π) ∙ η_{f₁} ⇛ η_{f₀} ∙ α
ηcellB α = asC3 (bnd (old (brep kEta pt)) 0 (ηTel2 α) ⟨⟩) , asC3 (bnd (old (brep kEtaI pt)) 0 (ηTel2 α) ⟨⟩)
ΛO : O2 → O2         -- Λ(α ▹ π) as a 2-cell between maps L → L
ΛO α = o2 (lamOf (θtel Δ 0) L0 (ty2 (α ▹ πO)) (tm (α ▹ πO))) L0 L0
          (lamMap Δ 0 (s (α ▹ πO))) (lamMap Δ 0 (t (α ▹ πO)))
Λ3 : C3 → Tm
Λ3 Φ = bnd (old (brep kLam pt)) 0 (θtel Δ 0 ▸ tag ⋆ L0 ▸ tag (P3.ty3 L0 Xv Φ) (P3.ct Φ)) ⟨⟩
ΛΦB : Bi
ΛΦB = asC3 (Λ3 (fst ΦB)) , asC3 (Λ3 (snd ΦB))
x1 y1 : Tm
x1 = L0
y1 = L0
EoB : Bi      -- U ∙ (e ▹ o_L) ⇛ (o_L ◃ e) ∙ β_G
EoB = fst (runP x1 y1 (lfO AO ∷ [])
  ( op 0 1 (unitInsB AO) (lfO (id2 fA) ∷ lfO AO ∷ [])
  ∷ op 0 1 (revB (lawB Γ (ηLawL (s AO)))) (lfO (ηIO (s AO)) ∷ lfO (ηO (s AO)) ∷ [])
  ∷ op 1 2 (revB (ηcellB AO)) (lfO (ΛO AO) ∷ lfO (ηO (t AO)) ∷ [])
  ∷ op 1 1 ΛΦB (lfO (ΛO BO) ∷ [])
  ∷ op 1 2 (ηcellB BO) (lfO (ηO (s AO)) ∷ lfO BO ∷ [])
  ∷ op 0 2 (lawB Γ (ηLawL (s AO))) (lfO (id2 fA) ∷ [])
  ∷ op 0 2 (unitDelLB BO) (lfO BO ∷ [])
  ∷ []))
okT : Bi → Bool
okT b = ok3′ Γ x1 y1 (fst b) ∧ ok3′ Γ x1 y1 (snd b)

------------------------------------------------------------------------
-- S2 (top level, hom L → X): str1 ∙ ((e ▹ h) ▹ s) ⇛ (o_L ◃ (e ▹ h)) ∙ str2.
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

S2B : Bi × List Leaf
S2B = runP x0 y0 (lfO (oL1 ◃ ruO h1) ∷ lfO ho2 ∷ lfO (luO h1 ▹ s1) ∷ lfO ((eO ▹ h1) ▹ s1) ∷ [])
  ( op 3 1 (rwAssocB eO h1 s1) (lfO (asL idLO h1 s1) ∷ lfO (eO ▹ (h1 ⨾ s1)) ∷ lfO (asR πgO h1 s1) ∷ [])
  ∷ op 2 2 (LuAsB h1 s1) (lfO (luO (h1 ⨾ s1)) ∷ [])
  ∷ op 1 2 (natLuB ho2) (lfO (luO (oL1 ⨾ h1)) ∷ lfO (idLO ◃ ho2) ∷ [])
  ∷ op 2 2 (revB (interB eO ho2)) (lfO (eO ▹ (oL1 ⨾ h1)) ∷ lfO (πgO ◃ ho2) ∷ [])
  ∷ op 2 1 (rwAssoc2B eO oL1 h1) (lfO (asR idLO oL1 h1) ∷ lfO ((eO ▹ oL1) ▹ h1) ∷ lfO (asL πgO oL1 h1) ∷ [])
  ∷ op 0 3 (E5B oL1 h1) (lfO (asR oL1 idLO h1) ∷ lfO (U2 oL1 ▹ h1) ∷ [])
  ∷ op 1 2 (vcsB x0 y0 (rwDistIB (U2 oL1) (eO ▹ oL1) h1 ∷ rw3B L0 EoB h1 ∷ rwDistNB ((oL1 ◃ eO) ∷ βGO ∷ []) h1 ∷ []))
           (lfO ((oL1 ◃ eO) ▹ h1) ∷ lfO (βGO ▹ h1) ∷ [])
  ∷ op 0 2 (lr2B oL1 eO h1) (lfO (oL1 ◃ (eO ▹ h1)) ∷ lfO (asR oL1 πgO h1) ∷ [])
  ∷ [])

------------------------------------------------------------------------
-- e⁻ and F1⁻: e⁻ ▹ π ⇛ cX ∙ lu(π) (body level).
D1 D2 D3 D4 eIO : O2
D1 = ηIO πg0
D2 = o2 (lamCell Δ 0 gπ πv (cX Δ 0)) L0 L0 (lamMap Δ 0 gπ) (lamMap Δ 0 πv)
D3 = o2 (lamCell Δ 0 πv iπ (lu L0 Xv πv)) L0 L0 (lamMap Δ 0 πv) (lamMap Δ 0 iπ)
D4 = ηO (idT L0)
eIO = ((D1 ∙ D2) ∙ D3) ∙ D4
luπ : O2
luπ = luO πO
-- the mate of tri: η⁻_f ▹ π ⇛ β⁻_{f;π}
M1g : Tm → Bi
M1g f = fst (runP xb yb (lfO (ηIO f ▹ πO) ∷ [])
  ( op 0 1 (unitInsRB (ηIO f ▹ πO)) (lfO (ηIO f ▹ πO) ∷ lfO (id2 (LmO c ⨾ πO)) ∷ [])
  ∷ op 1 1 (revB (lawBb (βLawR c))) (lfO (βO c) ∷ lfO (βIO c) ∷ [])
  ∷ op 1 1 (pairB (triB f) (triF f)) (lfO (ηO f ▹ πO) ∷ [])
  ∷ op 0 2 (vcsB xb yb (rwDistIB (ηIO f) (ηO f) πO ∷ rw3B L0 (lawBb (ηLawL f)) πO ∷ idRwB (o1 f L0 L0) πO ∷ []))
           (lfO (id2 (o1 f L0 L0 ⨾ πO)) ∷ [])
  ∷ op 0 2 (unitDelLB (βIO c)) (lfO (βIO c) ∷ [])
  ∷ []))
  where c = tm (o1 f L0 L0 ⨾ πO)
F1IB : Bi
F1IB = vcsB xb yb (rwDistNB (D1 ∷ D2 ∷ D3 ∷ D4 ∷ []) πO ∷ fst (runP xb yb
  (mapL (λ E → lfO (E ▹ πO)) (D1 ∷ D2 ∷ D3 ∷ D4 ∷ []))
  ( op 3 1 (pairB (triF (idT L0)) (triB (idT L0))) (lfO (βO iπ) ∷ [])
  ∷ op 2 1 (MβB D3 luπ) (lfO (βO πv) ∷ lfO luπ ∷ lfO (βIO iπ) ∷ [])
  ∷ op 1 1 (MβB D2 cXO) (lfO (βO gπ) ∷ lfO cXO ∷ lfO (βIO πv) ∷ [])
  ∷ op 0 1 (M1g πg0) (lfO (βIO gπ) ∷ [])
  ∷ op 0 2 (lawBb (βLawL gπ)) (lfO (idc gπ) ∷ [])
  ∷ op 0 2 (unitDelLB cXO) (lfO cXO ∷ [])
  ∷ op 1 2 (lawBb (βLawL πv)) (lfO (idc πv) ∷ [])
  ∷ op 0 2 (unitDelB cXO) (lfO cXO ∷ [])
  ∷ op 2 2 (lawBb (βLawL iπ)) (lfO (idc iπ) ∷ [])
  ∷ op 1 2 (unitDelB luπ) (lfO luπ ∷ [])
  ∷ [])) ∷ [])

asLRB : O1 → O1 → O1 → Bi
asLRB g f k = lcB Qch (σch g f k) (asL gC fC kC ∙ asR gC fC kC) (id2 ((gC ⨾ fC) ⨾ kC))
CB9 : O1 → O1 → Bi
CB9 f k = lcB Q5 (σ5 f k) (((((fQ5 ◃ luO gQ5) ∙ asR fQ5 (idO (v 1)) gQ5) ∙ (U2 fQ5 ▹ gQ5)) ∙ asL (idO (v 0)) fQ5 gQ5) ∙ ruO (fQ5 ⨾ gQ5))
                     (id2 (fQ5 ⨾ gQ5))
AIO BIO : O2
AIO = βGO ∙ (eIO ▹ oLO)
BIO = (oLO ◃ eIO) ∙ U2 oLO
startI : O2 → List Leaf
startI X = lfO (asR oLO πgO πO) ∷ lfO (X ▹ πO) ∷ lfO (asL idLO oLO πO) ∷ lfO (idLO ◃ J1O) ∷ []
PathAI PathBI : Bi × List Leaf
PathAI = runP xb yb (startI AIO)
  ( op 1 1 (rwDistNB (βGO ∷ (eIO ▹ oLO) ∷ []) πO) (lfO (βGO ▹ πO) ∷ lfO ((eIO ▹ oLO) ▹ πO) ∷ [])
  ∷ op 2 1 (rwAssocB eIO oLO πO) (lfO (asL πgO oLO πO) ∷ lfO (eIO ▹ (oLO ⨾ πO)) ∷ lfO (asR idLO oLO πO) ∷ [])
  ∷ op 4 2 (asRLB idLO oLO πO) (lfO (id2 (idLO ⨾ (oLO ⨾ πO))) ∷ [])
  ∷ op 3 2 (unitDelB (eIO ▹ (oLO ⨾ πO))) (lfO (eIO ▹ (oLO ⨾ πO)) ∷ [])
  ∷ op 3 2 (interB eIO J1O) (lfO (πgO ◃ J1O) ∷ lfO (eIO ▹ (πO ⨾ sO)) ∷ [])
  ∷ op 4 1 (rwAssoc2B eIO πO sO) (lfO (asR πgO πO sO) ∷ lfO ((eIO ▹ πO) ▹ sO) ∷ lfO (asL idLO πO sO) ∷ [])
  ∷ op 5 1 (vcsB xb yb (rw3B L0 F1IB sO ∷ rwDistNB (cXO ∷ luπ ∷ []) sO ∷ [])) (lfO (cXO ▹ sO) ∷ lfO (luπ ▹ sO) ∷ [])
  ∷ op 0 6 rn6B (lfO (oLO ◃ cXO) ∷ lfO J1O ∷ [])
  ∷ [])
PathBI = runP xb yb (startI BIO)
  ( op 1 1 (rwDistNB ((oLO ◃ eIO) ∷ U2 oLO ∷ []) πO) (lfO ((oLO ◃ eIO) ▹ πO) ∷ lfO (U2 oLO ▹ πO) ∷ [])
  ∷ op 1 1 (lrB oLO eIO πO) (lfO (asL oLO πgO πO) ∷ lfO (oLO ◃ (eIO ▹ πO)) ∷ lfO (asR oLO idLO πO) ∷ [])
  ∷ op 0 2 (asRLB oLO πgO πO) (lfO (id2 (oLO ⨾ (πgO ⨾ πO))) ∷ [])
  ∷ op 0 2 (unitDelLB (oLO ◃ (eIO ▹ πO))) (lfO (oLO ◃ (eIO ▹ πO)) ∷ [])
  ∷ op 0 1 (vcsB xb yb (lw3y oLO Xv F1IB ∷ lwDistB oLO cXO luπ ∷ [])) (lfO (oLO ◃ cXO) ∷ lfO (oLO ◃ luπ) ∷ [])
  ∷ op 5 1 (idLαB J1O) (lfO (ruO (oLO ⨾ πO)) ∷ lfO J1O ∷ lfO (luO (πO ⨾ sO)) ∷ [])
  ∷ op 1 5 (CB9 oLO πO) (lfO (id2 (oLO ⨾ πO)) ∷ [])
  ∷ op 1 2 (unitDelLB J1O) (lfO J1O ∷ [])
  ∷ op 2 1 (revB (LuAsB πO sO)) (lfO (luπ ▹ sO) ∷ lfO (asL idLO πO sO) ∷ [])
  ∷ [])

θT2B : Bi
θT2B = fst (runP xb yb (lfO (id2 ((idLO ⨾ oLO) ⨾ πO)) ∷ [])
  ( op 0 1 (idAs2B idLO oLO πO) (lfO (asL idLO oLO πO) ∷ lfO (id2 (idLO ⨾ (oLO ⨾ πO))) ∷ lfO (asR idLO oLO πO) ∷ [])
  ∷ op 1 1 (idLwB idLO (oLO ⨾ πO)) (lfO (idLO ◃ id2 (oLO ⨾ πO)) ∷ [])
  ∷ op 1 1 (lw3y idLO Xv (revB (lawBb (βLawR (tm (πO ⨾ sO)))))) (lfO (idLO ◃ (J1O ∙ J1IO)) ∷ [])
  ∷ op 1 1 (lwDistB idLO J1O J1IO) (lfO (idLO ◃ J1O) ∷ lfO (idLO ◃ J1IO) ∷ [])
  ∷ []))
ΦIB : Bi
ΦIB = fst (runP xb yb (lfO (AIO ▹ πO) ∷ [])
  ( op 0 1 (unitInsB (AIO ▹ πO)) (lfO (id2 ((oLO ⨾ πgO) ⨾ πO)) ∷ lfO (AIO ▹ πO) ∷ [])
  ∷ op 0 1 (revB (asLRB oLO πgO πO)) (lfO (asL oLO πgO πO) ∷ lfO (asR oLO πgO πO) ∷ [])
  ∷ op 2 1 (unitInsRB (AIO ▹ πO)) (lfO (AIO ▹ πO) ∷ lfO (id2 ((idLO ⨾ oLO) ⨾ πO)) ∷ [])
  ∷ op 3 1 θT2B (lfO (asL idLO oLO πO) ∷ lfO (idLO ◃ J1O) ∷ lfO (idLO ◃ J1IO) ∷ lfO (asR idLO oLO πO) ∷ [])
  ∷ op 1 4 (vcsB xb yb (fst PathAI ∷ revB (fst PathBI) ∷ [])) (startI BIO)
  ∷ op 3 4 (revB θT2B) (lfO (id2 ((idLO ⨾ oLO) ⨾ πO)) ∷ [])
  ∷ op 2 2 (unitDelB (BIO ▹ πO)) (lfO (BIO ▹ πO) ∷ [])
  ∷ op 0 2 (asLRB oLO πgO πO) (lfO (id2 ((oLO ⨾ πgO) ⨾ πO)) ∷ [])
  ∷ op 0 2 (unitDelLB (BIO ▹ πO)) (lfO (BIO ▹ πO) ∷ [])
  ∷ []))

transfer : O2 → O2 → Bi → Bi    -- A ⇛ B from a body cell A ▹ π ⇛ B ▹ π
transfer A B Φ = fst (runP x1 y1 (lfO A ∷ [])
  ( op 0 1 (unitInsB A) (lfO (id2 (o1 (s A) L0 L0)) ∷ lfO A ∷ [])
  ∷ op 0 1 (revB (lawB Γ (ηLawL (s A)))) (lfO (ηIO (s A)) ∷ lfO (ηO (s A)) ∷ [])
  ∷ op 1 2 (revB (ηcellB A)) (lfO (ΛO A) ∷ lfO (ηO (t A)) ∷ [])
  ∷ op 1 1 (asC3 (Λ3 (fst Φ)) , asC3 (Λ3 (snd Φ))) (lfO (ΛO B) ∷ [])
  ∷ op 1 2 (ηcellB B) (lfO (ηO (s A)) ∷ lfO B ∷ [])
  ∷ op 0 2 (lawB Γ (ηLawL (s A))) (lfO (id2 (o1 (s A) L0 L0)) ∷ [])
  ∷ op 0 2 (unitDelLB B) (lfO B ∷ [])
  ∷ []))
EIoB : Bi      -- β_G ∙ (e⁻ ▹ o_L) ⇛ (o_L ◃ e⁻) ∙ U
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
cYh′c = asC3 coneYh′
QLh′ : List Leaf
QLh′ = fixLast (P3.h1 cYh′c) (unR 6 (P3.cu cYh′c))
Qn′ : Nat → O2
Qn′ i = o2 (P3.lt (nthLf QLh′ i)) L0 Xo (P3.ls (nthLf QLh′ i)) (P3.lu (nthLf QLh′ i))
S5B : Bi × List Leaf
S5B = runP x0 y0 (takeL 5 QLh′ ++ (lfO ((eIO ▹ h1′) ▹ s1) ∷ []))
  ( op 5 1 (rwAssocB eIO h1′ s1) (lfO (asL πgO h1′ s1) ∷ lfO (eIO ▹ (h1′ ⨾ s1)) ∷ lfO (asR idLO h1′ s1) ∷ [])
  ∷ op 4 2 (asRLB πgO h1′ s1) (lfO (id2 (πgO ⨾ (h1′ ⨾ s1))) ∷ [])
  ∷ op 3 2 (unitDelB (Qn′ 3)) (nthLf QLh′ 3 ∷ [])
  ∷ op 3 2 (revB (interB eIO ho2′)) (lfO (eIO ▹ (oL1 ⨾ h1′)) ∷ lfO (idLO ◃ ho2′) ∷ [])
  ∷ op 4 1 (idLαB ho2′) (lfO (ruO (oL1 ⨾ h1′)) ∷ lfO ho2′ ∷ lfO (luO (h1′ ⨾ s1)) ∷ [])
  ∷ op 6 2 (LuAs2B h1′ s1) (lfO (luO h1′ ▹ s1) ∷ [])
  ∷ op 3 1 (rwAssoc2B eIO oL1 h1′) (lfO (asR πgO oL1 h1′) ∷ lfO ((eIO ▹ oL1) ▹ h1′) ∷ lfO (asL idLO oL1 h1′) ∷ [])
  ∷ op 2 2 (asLRB πgO oL1 h1′) (lfO (id2 ((πgO ⨾ oL1) ⨾ h1′)) ∷ [])
  ∷ op 1 2 (unitDelB (Qn′ 1)) (nthLf QLh′ 1 ∷ [])
  ∷ op 1 2 (vcsB x0 y0 (rwDistIB βGO (eIO ▹ oL1) h1′ ∷ rw3B L0 EIoB h1′ ∷ rwDistNB ((oL1 ◃ eIO) ∷ U2 oL1 ∷ []) h1′ ∷ []))
           (lfO ((oL1 ◃ eIO) ▹ h1′) ∷ lfO (U2 oL1 ▹ h1′) ∷ [])
  ∷ op 2 3 (A8B oL1 h1′) (lfO (asL oL1 idLO h1′) ∷ lfO (oL1 ◃ ruO h1′) ∷ [])
  ∷ op 0 3 (lr3B oL1 eIO h1′) (lfO (oL1 ◃ (eIO ▹ h1′)) ∷ [])
  ∷ [])

------------------------------------------------------------------------
-- The paste: uni_y at ℕ's s.
dup : C3 → Bi
dup c = c , c
lookupC : String → List (String × C3) → C3
lookupC k [] = c3 junk junk junk junk junk
lookupC k ((n , c) ∷ cs) = if primStringEquality k n then c else lookupC k cs
S4core : C3
S4core = maybe′ (lookupC "core") (c3 junk junk junk junk junk) S4
S3core : C3
S3core = maybe′ fst (c3 junk junk junk junk junk) S3c
pO : List O2
pO = luO h1 ∷ (eO ▹ h1) ∷ p3O ∷ p4O ∷ (eIO ▹ h1′) ∷ ruO h1′ ∷ []
uO : O2
uO = lnO pO
swapCoh : C3 → C3
swapCoh (c3 (coh Q (arr A l r) τ) a b f g) = c3 (coh Q (arr A r l) τ) b a f g
swapCoh c = c
cbC caC : C3
cbC = asC3 cb
caC = asC3 ca
KbO KaO : O2
KbO = o2 Kb L0 Xo (tm (h1 ⨾ s1)) (tm (h1′ ⨾ s1))
KaO = o2 Ka L0 Xo (tm (oL1 ⨾ h1)) (tm (oL1 ⨾ h1′))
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
  (( op 1 1 (dup cbC) (lfO (uO ▹ s1) ∷ [])
  ∷ op 1 1 (rwDistNB pO s1) (mapL (λ p → lfO (p ▹ s1)) pO)
  -- S1
  ∷ op 0 1 (dup (unitIns ho2)) (lfO (id2 (oL1 ⨾ h1)) ∷ lfO ho2 ∷ [])
  ∷ op 0 1 (dup (luruL oL1 h1)) (lfO (oL1 ◃ luO h1) ∷ lfO (oL1 ◃ ruO h1) ∷ [])
  -- S2 (positions 1..4)
  ∷ op 1 4 (dup (fst (fst S2B))) (lfO (oL1 ◃ (eO ▹ h1)) ∷ dropL 1 (snd S2B))
  -- S3 (positions 2..7)
  ∷ op 2 6 (dup S3core) (lfO (oL1 ◃ p3O) ∷ lastOf2 ∷ [])
  -- S4 (positions 3..4)
  ∷ op 3 2 (dup S4core) (lfO (oL1 ◃ p4O) ∷ takeL 5 QLh′)
  -- S5 (positions 4..9)
  ∷ op 4 6 (dup (fst (fst S5B))) (snd S5B)
  -- S6 (positions 5..8)
  ∷ op 5 4 (dup S6) (lfO (oL1 ◃ ruO h1′) ∷ lfO ho2′ ∷ [])
  ∷ [])
  ++ (op 0 6 (revB (fst (runP x0 y0 (lfO (oL1 ◃ uO) ∷ []) (lwDistL oL1 pO)))) (lfO (oL1 ◃ uO) ∷ [])
  ∷ op 0 1 (dup (swapCoh caC)) (lfO KaO ∷ []) ∷ []))
  where
  lastOf2 : Leaf
  lastOf2 = leaf (P3.lt bb) (P3.ls bb) (P3.lu bb)
    where bb = maybe′ (λ r → lastOf (fixLast (P3.h1 S3core) (unR 2 (P3.cu S3core)))) (leaf junk junk junk) S3c

uniYC : C3
uniYC = fst (fst uniYP)
tyEq : Maybe Ty → Maybe Ty → Bool
tyEq (just A) (just B) = A ==Ty B
tyEq _ _ = false


-- The checks: the final cell types at INIT's type; and its parts.
checks : List Bool
checks = ok3′ Γ x0 y0 uniYC ∷ tyEq (tyH Γ (P3.ct uniYC)) Tgt
       ∷ is-just (tyH Γ cb) ∷ is-just (tyH Γ ca)
       ∷ okT EoB ∷ okT EIoB ∷ ok3′ Γ x0 y0 (fst (fst S2B)) ∷ ok3′ Γ x0 y0 (fst (fst S5B)) ∷ []
