{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The parallel comparison J₁ in closed BrepCoh (ledger S79 (b′);
-- notes/conjectures/closed-binder-comparison-verification.md §4).
--
-- The translation of open derivations studied there inserts, where a
-- β's instantiated face R meets the closure N its typing requires, a
-- 2-cell J(R, N) : R ⇒ N between parallel 1-cells with equal erasure.
-- For a variable target B it is
--
--   J(R, N) := ρ⁻¹_R ∗ β⁻ ∗ β ∗ ρ_N
--
-- over H := ∀(Y, y : B → Y).Y at the model (B, 1_B): β is at the body
-- N ; y (plain closure), β⁻ at the same body and model, closed over
-- all of Γ (a target must be closed over P, and R's head mentions Z),
-- with the binder occurrence of R in its instantiated face declared (Binder/Lift's
-- declared targets), so both share the composite face Λ_H(N ; y) ; π.
--
-- Instance: over Γ := (A, X, x : A → X, Z), U := ∀(Y, y : A → Y).Y,
-- g := Λ_U(y), u := g ; π^U_{(X,x)} : A → X. N := u closed minimally;
-- R := the same composite with g closed over all of Γ. They have the
-- same type and erasure and differ as closed terms. B := X. Checked by
-- refl: the pieces are typed and match end to end, J has exactly the
-- type R ⇒ N, and (negative) the same chain with the undeclared β⁻ is
-- rejected: that β⁻ types, but its source N ; 1 misses ρ⁻¹_R's target
-- R ; 1 (the chain J(N, N) built with it is accepted, `JNN`). One instance; the ∀-target branch (η, η⁻) and the
-- cancellation J(R, N) ∗ J(N, R) ⇛ id are not built.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftParallelJ where
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLeg; kLam; kBeta; kBetaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; NK)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; cmp)
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeTyIn; closeCtx; asIdx; vars)
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (leaf; lf; vR; ev; trm)
open import CaTTExp.Binder.LiftMixedLaw
  using (Γ; TθU; Telg; σx; occTy; code; Γᶜ; Pᶜ; upTel; stars; entry; tyOr; isJ; eqM)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftClose 𝕊 using (markᶜ)
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)

A X : Tm
A = var 0
X = var 1

U g π u : Tm
U = bnd (old (brep kAll pt)) 0 TθU ⟨⟩
g = bnd (old (brep kLam pt)) 0 Telg ⟨⟩
π = bnd (old (brep kLeg pt)) 0 TθU σx
u = cmp g (arr ⋆ A U) X π

TθH TelH : Ctx
TθH  = ε ▸ ⋆ ▸ arr ⋆ (var 1) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)
TelH = TθH ▸ tg ⋆ A ▸ tg (arr ⋆ A (bvar 0 0)) (cmp u (arr ⋆ A X) (bvar 0 0) (bvar 0 1))

idX : Tm
idX = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X)

σH : Sub
σH = ⟨⟩ ,ₛ X ,ₛ idX

βH βIH : Tm
βH  = bnd (old (brep kBeta pt))  0 TelH σH
βIH = bnd (old (brep kBetaI pt)) 0 TelH σH

-- Occurrences of β⁻'s output in lift's order: (∀_U, Λ_U = g, π_U)
-- in the instantiated face, then (∀_H, Λ_H, π_H); g is the 2nd.
codesI : List Nat
codesI = mapL code (occTy (bres (old (brep kBetaI pt)) 0 TelH))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs


------------------------------------------------------------------------
-- Closed side.

TelLg TelLH : Ctxᶜ
TelLg = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ Telg)
TelLH = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ TelH)

-- g closed minimally (gN) and over all of Γ (g₄); u's two closures.
gN g₄ uN uR : Tmᶜ
gN = closeIn Γ g
g₄ = CS.bnd (old (brep kLam pt) , 4 , 0) 0 (Pᶜ CS.⧺ TelLg) (vars 4)
uN = closeIn Γ u
uR = repl uN
  where
  replS : Subᶜ → Subᶜ
  replS CS.⟨⟩ = CS.⟨⟩
  replS (σ CS.,ₛ t) = replS σ CS.,ₛ (if t CS.==Tm gN then g₄ else t)
  repl : Tmᶜ → Tmᶜ
  repl (CS.coh Q B σ) = CS.coh Q B (replS σ)
  repl t = t

argsH : Subᶜ
argsH = vars 4 CS.++ₛ closeSubH
  where
  closeSubH : Subᶜ
  closeSubH = CS.⟨⟩ CS.,ₛ CS.var 1 CS.,ₛ closeIn Γ idX

-- β at the body uN ; y (plain closure), and β⁻ at the same body and
-- model, closed over all of Γ, with the occurrence of g in its instantiated face declared g₄.
βc βIc : Tmᶜ
βc  = closeIn Γ βH
βIc = CS.bnd (old (brep kBetaI pt) , 4 , 2) 0 (Pᶜ CS.⧺ (stars 1 CS.ε CS.▸ entry g₄) CS.⧺ upTel 2 TelLH) argsH

tyc : Tmᶜ → Maybe Tyᶜ
tyc = CE.tyE Γᶜ

srcT tgtT : Maybe Tyᶜ → Tmᶜ
srcT (just (CS.arr _ s _)) = s
srcT _ = CS.var 0
tgtT (just (CS.arr _ _ t)) = t
tgtT _ = CS.var 0

probeJ : List Bool
probeJ = isJ (tyc g₄) ∷ isJ (tyc uN) ∷ isJ (tyc uR) ∷ eqM (tyc uN) (tyc uR) ∷ (uN CS.==Tm uR) ∷ (LC.uTm uN ==Tm LC.uTm uR)
  ∷ isJ (tyc βc) ∷ isJ (tyc βIc)
  ∷ (tgtT (tyc βIc) CS.==Tm srcT (tyc βc))
  ∷ []

-- The unitors, openly over (a, b, f) and substituted.
Q₁ : Ctx
Q₁ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

fid : Tm
fid = cmp (var 2) (arr ⋆ (var 0) (var 1)) (var 1) (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 1))

ρI ρ : Tm
ρI = coh Q₁ (arr (arr ⋆ (var 0) (var 1)) (var 2) fid) (idS 3)
  where
  idS : Nat → Sub
  idS zero = ⟨⟩
  idS (suc n) = idS n ,ₛ var n
ρ  = coh Q₁ (arr (arr ⋆ (var 0) (var 1)) fid (var 2)) (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2)

at₁ : Tmᶜ → Tm → Tmᶜ
at₁ f t = closeIn Q₁ t CS.[ CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ f ]tm

ρIc ρc : Tmᶜ
ρIc = at₁ uR ρI
ρc  = at₁ uN ρ

-- J(uR, uN) := ρ⁻¹ ∗ β⁻ ∗ β ∗ ρ, the composite over Paste3's chain
-- context of four 2-cells, substituted.
J₀ : Tm
J₀ = trm (ev (var 0) (var 1) (P3.varLeaves 4) (vR (vR (vR (lf 0) (lf 1)) (lf 2)) (lf 3)))

σJ : Subᶜ
σJ = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uR
       CS.,ₛ tgtT (tyc ρIc) CS.,ₛ ρIc
       CS.,ₛ tgtT (tyc βIc) CS.,ₛ βIc
       CS.,ₛ tgtT (tyc βc) CS.,ₛ βc
       CS.,ₛ uN CS.,ₛ ρc

Jc : Tmᶜ
Jc = closeIn (P3.Qn 4) J₀ CS.[ σJ ]tm

probeJ2 : List Bool
probeJ2 = isJ (tyc ρIc) ∷ isJ (tyc ρc)
  ∷ (tgtT (tyc ρIc) CS.==Tm srcT (tyc βIc)) ∷ (tgtT (tyc βc) CS.==Tm srcT (tyc ρc))
  ∷ eqM (tyc Jc) (just (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) uR uN))
  ∷ []

-- The chain with the undeclared β⁻ (its face is N ; 1, not R ; 1).
JBad : Tmᶜ
JBad = closeIn (P3.Qn 4) J₀ CS.[ σB ]tm
  where
  βIu : Tmᶜ
  βIu = closeIn Γ βIH
  σB : Subᶜ
  σB = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uR
         CS.,ₛ tgtT (tyc ρIc) CS.,ₛ ρIc
         CS.,ₛ tgtT (tyc βIu) CS.,ₛ βIu
         CS.,ₛ tgtT (tyc βc) CS.,ₛ βc
         CS.,ₛ uN CS.,ₛ ρc

_ : codesI ≡ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 3 ∷ 2 ∷ []
_ = refl

-- g₄, uN, uR typed; uN, uR same type, different terms, same unclose;
-- β and the declared β⁻ typed; they share the composite face.
_ : probeJ ≡ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The unitors typed and the pieces match end to end; J : uR ⇒ uN.
_ : probeJ2 ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

JNN : Tmᶜ
JNN = closeIn (P3.Qn 4) J₀ CS.[ σNN ]tm
  where
  βIu ρIN : Tmᶜ
  βIu = closeIn Γ βIH
  ρIN = at₁ uN ρI
  σNN : Subᶜ
  σNN = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uN
         CS.,ₛ tgtT (tyc ρIN) CS.,ₛ ρIN
         CS.,ₛ tgtT (tyc βIu) CS.,ₛ βIu
         CS.,ₛ tgtT (tyc βc) CS.,ₛ βc
         CS.,ₛ uN CS.,ₛ ρc

_ : isJ (tyc JBad) ∷ isJ (tyc JNN) ∷ [] ≡ false ∷ true ∷ []
_ = refl
