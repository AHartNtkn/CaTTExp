{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- J₂: a parallel comparison between two closures of one 2-cell, in
-- closed BrepCoh (S79 (b′), the 2-cell case of the response's J_k).
--
-- γN and γR close the same open 2-cell η⁻_g : g ⇒ Λ(g;π) over
-- Γ = (A, X, x, Z) differently: γN by minimal closure (closeIn), γR as a
-- p = 4 head.  They have the same type and are distinct terms.
--
-- J2 : γR ⇛ γN is the 3-cell
--   γR ⇛ η⁻_g∗η_g∗γR ⇛ η⁻_g∗Λc∗η₁ ⇛ η⁻_g∗η_g∗γN ⇛ γN
-- where Λc and η₁ are the middle and right 1-cells of ηγN's source.
-- built from η on the 2-cell γ in the kernel direction: the declared
-- instance ηγR (target entry γR at the γ occurrence, minimal elsewhere,
-- used through its (DES) inverse) and the minimal instance ηγN share
-- their source, because the Λ occurrence is reclosed minimally either
-- way.  The outer steps use η's map-level law lawL at g and its (DES)
-- inverse.  The chain is built openly over the placeholder context Ph.Ξ
-- and substituted; the whole result is checked by the certified closed
-- checker CE.tyE.
--
-- checks-ok (refl):
--   probe0  γN, γR typed, same type, distinct;
--   probe1  η on γ closes minimally;
--   probe2  ηγR typed, shares its source with ηγN, different target;
--   probe3  the ingredients type and J2 has the exact type γR ⇛ γN;
--   J2Bad   using ηγR instead of its inverse is rejected.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftParallelJ2 where
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kEta; kEtaI; kAll; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; d2r; r2d; unitL; comp3)
open import CaTTExp.Binder.Des using (des; linvK)
import CaTTExp.Binder.Des as Des
open import CaTTExp.Binder.BrepCohExamples using (NK)
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; ct; leaf; vc3; lf; vR; vL; L′; R′; gstep; cstep)
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; vars; markᶜ)
open import CaTTExp.Binder.LiftMixedLaw using (Γ; TθU; occTy; code; Γᶜ; Pᶜ; upTel; stars; entry; isJ; eqM)
open import CaTTExp.Binder.LiftParallelJ using (U; g; gN; tgtT; srcT)
open import CaTTExp.Binder.LiftParallelJAll using (TelE; TelLE; ηg; ηIg)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp; idc to didc)

tyc : Tmᶜ → Maybe Tyᶜ
tyc = CE.tyE Γᶜ

-- Two closures of the 2-cell γ := η⁻_g : g ⇒ Λ(g ; π) in hom(A, U).
γN γR : Tmᶜ
γN = closeIn Γ ηIg
γR = CS.bnd (old (brep kEtaI pt) , 4 , 0) 0 (Pᶜ CS.⧺ TelLE) (vars 4)

-- η on the 2-cell γ (open), its occurrences.
γ : Tm
γ = ηIg

γTy : Ty
γTy = arr (arr ⋆ (var 0) U) g (bnd (old (brep kAll pt)) 0 TθU ⟨⟩)

probe0 : List Bool
probe0 = isJ (tyc γN) ∷ isJ (tyc γR) ∷ eqM (tyc γN) (tyc γR) ∷ (γN CS.==Tm γR) ∷ []

γTyO : Maybe Ty
γTyO = just (LC.uTy (fromM (tyc γN)))
  where
  fromM : Maybe Tyᶜ → Tyᶜ
  fromM (just a) = a
  fromM nothing = CS.⋆

TelE2 : Ty → Ctx
TelE2 B = TθU ▸ tg ⋆ (var 0) ▸ tg B γ

codes2 : Ty → List Nat
codes2 B = mapL code (occTy (bres (old (brep kEta pt)) 0 (TelE2 B)))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

Bγ : Ty
Bγ = fromJ γTyO
  where
  fromJ : Maybe Ty → Ty
  fromJ (just a) = a
  fromJ nothing = ⋆

ηγ : Tm
ηγ = bnd (old (brep kEta pt)) 0 (TelE2 Bγ) ⟨⟩

ηγN : Tmᶜ
ηγN = closeIn Γ ηγ

cs2 : List Nat
cs2 = codes2 Bγ

probe1 : List Bool
probe1 = isJ (tyc ηγN) ∷ []

dbg : Maybe Tyᶜ
dbg = tyc ηγN

code′ : Tm → Nat
code′ (bnd (old (brep kEta _)) _ _ _) = 6
code′ (bnd (old (brep kEtaI _)) _ _ _) = 7
code′ t = code t

cs3 : List Nat
cs3 = mapL code′ (occTy (bres (old (brep kEta pt)) 0 (TelE2 Bγ)))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

isγ : List Bool
isγ = mapL (λ t → t ==Tm γ) (occTy (bres (old (brep kEta pt)) 0 (TelE2 Bγ)))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

-- γ is the 15th (last) output occurrence of η on γ (computed above, isγ).
ηγR : Tmᶜ
ηγR = CS.bnd (old (brep kEta pt) , 4 , 15) 0 (Pᶜ CS.⧺ (stars 14 CS.ε CS.▸ entry γR) CS.⧺ upTel 15 (LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ (TelE2 Bγ)))) (vars 4)

shape : Maybe Tyᶜ → List Nat
shape (just (CS.arr _ (CS.coh Q _ σ) (CS.coh Q′ _ σ′))) = CS.len Q ∷ CS.lenₛ σ ∷ CS.len Q′ ∷ CS.lenₛ σ′ ∷ []
shape _ = 0 ∷ []

probe2 : List Bool
probe2 = isJ (tyc ηγR) ∷ (srcT (tyc ηγR) CS.==Tm srcT (tyc ηγN)) ∷ (tgtT (tyc ηγR) CS.==Tm tgtT (tyc ηγN)) ∷ []

------------------------------------------------------------------------
-- J₂ : γR ⇛ γN, openly over placeholders, then substituted.
module Ph where
  a b f0 f1 L L1 e0 e0⁻ γR′ γN′ Λc ηf1 ERi EN N0 LL : Tm
  a = var 0
  b = var 1
  f0 = var 2
  f1 = var 3
  L = var 4
  L1 = var 5
  e0 = var 6
  e0⁻ = var 7
  γR′ = var 8
  γN′ = var 9
  Λc = var 10
  ηf1 = var 11
  ERi = var 12
  EN = var 13
  N0 = var 14
  LL = var 15

  ab : Sub
  ab = ⟨⟩ ,ₛ a ,ₛ b
  hab : Ty
  hab = arr ⋆ a b

  Ξ : Ctx
  Ξ = ε ▸ ⋆ ▸ ⋆ ▸ hab ▸ hab ▸ hab ▸ hab
        ▸ arr hab L f0 ▸ arr hab f0 L ▸ arr hab f0 f1 ▸ arr hab f0 f1 ▸ arr hab L L1 ▸ arr hab L1 f1
        ▸ arr (arr hab L f1) (dcomp 1 ab L f0 e0 f1 γR′) (dcomp 1 ab L L1 Λc f1 ηf1)
        ▸ arr (arr hab L f1) (dcomp 1 ab L L1 Λc f1 ηf1) (dcomp 1 ab L f0 e0 f1 γN′)
        ▸ arr (arr hab f0 f0) (didc 1 ab f0) (dcomp 1 ab f0 L e0⁻ f0 e0)
        ▸ arr (arr hab f0 f0) (dcomp 1 ab f0 L e0⁻ f0 e0) (didc 1 ab f0)

  LγR LγN Le0 Le0⁻ LΛ Lη1 Lid : P3.Leaf
  LγR = leaf γR′ f0 f1
  LγN = leaf γN′ f0 f1
  Le0 = leaf e0 L f0
  Le0⁻ = leaf e0⁻ f0 L
  LΛ = leaf Λc L L1
  Lη1 = leaf ηf1 L1 f1
  Lid = leaf (didc 1 ab f0) f0 f0

  N0′ ERi′ EN′ LL′ : C3
  N0′  = vc3 a b (P3.c3 N0 (didc 1 ab f0) (dcomp 1 ab f0 L e0⁻ f0 e0) f0 f0) (d2r Le0⁻ Le0 a b)
  ERi′ = vc3 a b (vc3 a b (r2d Le0 LγR a b) (P3.c3 ERi (dcomp 1 ab L f0 e0 f1 γR′) (dcomp 1 ab L L1 Λc f1 ηf1) L f1)) (d2r LΛ Lη1 a b)
  EN′  = vc3 a b (vc3 a b (r2d LΛ Lη1 a b) (P3.c3 EN (dcomp 1 ab L L1 Λc f1 ηf1) (dcomp 1 ab L f0 e0 f1 γN′) L f1)) (d2r Le0 LγN a b)
  LL′  = vc3 a b (r2d Le0⁻ Le0 a b) (P3.c3 LL (dcomp 1 ab f0 L e0⁻ f0 e0) (didc 1 ab f0) f0 f0)

  t3 : P3.E
  t3 = vL (lf 0) (vR (lf 1) (lf 2))
  t3′ : P3.E
  t3′ = vR (vR (lf 0) (lf 1)) (lf 2)

  chain : C3
  chain = comp3 a b
    ( unitL 1 (lf 0) (vR (lf 0) (lf 1)) (LγR ∷ []) a b true
    ∷ gstep a b (Lid ∷ LγR ∷ []) (vR (lf 0) (lf 1)) (L′ ∷ []) N0′ (Le0⁻ ∷ Le0 ∷ LγR ∷ []) t3′
    ∷ cstep a b (Le0⁻ ∷ Le0 ∷ LγR ∷ []) t3′ t3
    ∷ gstep a b (Le0⁻ ∷ Le0 ∷ LγR ∷ []) t3 (R′ ∷ []) ERi′ (Le0⁻ ∷ LΛ ∷ Lη1 ∷ []) t3
    ∷ gstep a b (Le0⁻ ∷ LΛ ∷ Lη1 ∷ []) t3 (R′ ∷ []) EN′ (Le0⁻ ∷ Le0 ∷ LγN ∷ []) t3
    ∷ cstep a b (Le0⁻ ∷ Le0 ∷ LγN ∷ []) t3 t3′
    ∷ gstep a b (Le0⁻ ∷ Le0 ∷ LγN ∷ []) t3′ (L′ ∷ []) LL′ (Lid ∷ LγN ∷ []) (vR (lf 0) (lf 1))
    ∷ unitL 1 (lf 0) (vR (lf 0) (lf 1)) (LγN ∷ []) a b false
    ∷ [])

  chainTy : Ty
  chainTy = arr (arr hab f0 f1) γR′ γN′

-- Closed cells.
sphᶜ : Tyᶜ → Subᶜ
sphᶜ CS.⋆ = CS.⟨⟩
sphᶜ (CS.arr B s t) = sphᶜ B CS.,ₛ s CS.,ₛ t

tyOr : Maybe Tyᶜ → Tyᶜ
tyOr (just B) = B
tyOr nothing = CS.⋆

linvᶜ : Tmᶜ → Tmᶜ
linvᶜ t = CS.bnd (dz (des linvK 3) , 0 , 0) 0 CS.ε (sphᶜ (tyOr (tyc t)) CS.,ₛ t)

nthS : Nat → Subᶜ → Tmᶜ
nthS i σ = go (CS.lenₛ σ ∸ suc i) σ
  where
  go : Nat → Subᶜ → Tmᶜ
  go _ CS.⟨⟩ = CS.var 0
  go zero (τ CS.,ₛ t) = t
  go (suc k) (τ CS.,ₛ t) = go k τ

srcArgs : Maybe Tyᶜ → Subᶜ
srcArgs (just (CS.arr _ (CS.coh _ _ σ) _)) = σ
srcArgs _ = CS.⟨⟩

e0c lawL0 : Tmᶜ
e0c = closeIn Γ ηg
lawL0 = closeIn Γ (bnd (law lawL pEta pt) 0 TelE ⟨⟩)

σJ2 : Subᶜ
σJ2 = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ closeIn Γ U CS.,ₛ gN CS.,ₛ tgtT (tyc γN) CS.,ₛ srcT (tyc e0c)
        CS.,ₛ nthS 3 (srcArgs (tyc ηγN))
        CS.,ₛ e0c CS.,ₛ γN CS.,ₛ γR CS.,ₛ γN
        CS.,ₛ nthS 4 (srcArgs (tyc ηγN)) CS.,ₛ nthS 6 (srcArgs (tyc ηγN))
        CS.,ₛ linvᶜ ηγR CS.,ₛ ηγN CS.,ₛ linvᶜ lawL0 CS.,ₛ lawL0

J2 : Tmᶜ
J2 = closeIn Ph.Ξ (ct Ph.chain) CS.[ σJ2 ]tm

AU : Tyᶜ
AU = CS.arr CS.⋆ (CS.var 0) (closeIn Γ U)

probe3 : List Bool
probe3 = isJ (tyc e0c) ∷ isJ (tyc lawL0) ∷ isJ (tyc (linvᶜ lawL0)) ∷ isJ (tyc (linvᶜ ηγR))
  ∷ eqM (tyc J2) (just (CS.arr (CS.arr AU gN (tgtT (tyc γN))) γR γN))
  ∷ []

-- Negative: the η-cylinder for γR used in the wrong direction.
σBad : Subᶜ
σBad = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ closeIn Γ U CS.,ₛ gN CS.,ₛ tgtT (tyc γN) CS.,ₛ srcT (tyc e0c)
        CS.,ₛ nthS 3 (srcArgs (tyc ηγN))
        CS.,ₛ e0c CS.,ₛ γN CS.,ₛ γR CS.,ₛ γN
        CS.,ₛ nthS 4 (srcArgs (tyc ηγN)) CS.,ₛ nthS 6 (srcArgs (tyc ηγN))
        CS.,ₛ ηγR CS.,ₛ ηγN CS.,ₛ linvᶜ lawL0 CS.,ₛ lawL0

J2Bad : Tmᶜ
J2Bad = closeIn Ph.Ξ (ct Ph.chain) CS.[ σBad ]tm

checks : List Bool
checks = probe0 ++ probe1 ++ probe2 ++ probe3 ++ isJ (tyc J2Bad) ∷ []

checks-ok : checks ≡ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
checks-ok = refl
