{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The parallel comparison J₁, ∀ branch, in closed BrepCoh (ledger S79
-- (b′); notes/conjectures/closed-binder-comparison-verification.md §4).
--
-- For two closures R, N : D → B of one map into a ∀ B (same type,
-- same erasure), J(R, N) := η⁻_R ∗ η_N : R ⇒ Λ_B(N ; π_gen) ⇒ N (the
-- kernel's direction η_f : Λ(f ; π) ⇒ f). The abstraction is shared:
-- `lift` recloses the body f ; π_gen inside Λ's index minimally, so
-- both are Λ_B(N ; π_gen); only the occurrence of f in η⁻'s output is
-- declared R.
--
-- Instance: over Γ := (A, X, x, Z), R := g₄ and N := gN, the closures
-- of g := Λ_U(y) : A → U over all of Γ and minimally (U := ∀(Y, y :
-- A → Y).Y). Checked by refl: the pieces are typed and match end to
-- end, J has exactly type g₄ ⇒ gN, and (negative) the composite with
-- the undeclared η⁻ (source gN) does not have that type. One instance.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftParallelJAll where
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kEta; kEtaI; kAll; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg)
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; vars; markᶜ)
open import CaTTExp.Binder.LiftMixedLaw using (Γ; TθU; occTy; code; Γᶜ; Pᶜ; upTel; stars; entry; isJ; eqM)
open import CaTTExp.Binder.LiftParallelJ using (U; g; gN; g₄; tgtT; srcT)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)

TelE : Ctx
TelE = TθU ▸ tg ⋆ (var 0) ▸ tg (arr ⋆ (var 0) U) g

ηg ηIg : Tm
ηg  = bnd (old (brep kEta pt))  0 TelE ⟨⟩
ηIg = bnd (old (brep kEtaI pt)) 0 TelE ⟨⟩

-- Output occurrences in lift's order: η: (∀_U, Λ(f ; π), f);
-- η⁻: (∀_U, f, Λ(f ; π)) (Brep's η⁻ result type is f ⇒ Λ(f ; π)).
-- The codes cannot tell f (itself a Λ) from Λ(f ; π); that the
-- declaration lands on f is `probe`'s 5th entry (η⁻'s source is g₄).
codesE codesEI : List Nat
codesE  = mapL code (occTy (bres (old (brep kEta pt)) 0 TelE))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs
codesEI = mapL code (occTy (bres (old (brep kEtaI pt)) 0 TelE))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

TelLE : Ctxᶜ
TelLE = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ TelE)

ηc ηIc ηIu : Tmᶜ
ηc  = closeIn Γ ηg
ηIc = CS.bnd (old (brep kEtaI pt) , 4 , 2) 0 (Pᶜ CS.⧺ (stars 1 CS.ε CS.▸ entry g₄) CS.⧺ upTel 2 TelLE) (vars 4)
ηIu = closeIn Γ ηIg

tyc : Tmᶜ → Maybe Tyᶜ
tyc = CE.tyE Γᶜ

-- J(g₄, gN) := η⁻ ∗ η, the vertical composite of two 2-cells in
-- hom(A, U), written as Des's composite over its pasting context.
AU : Tyᶜ
AU = CS.arr CS.⋆ (CS.var 0) (closeIn Γ U)

open import CaTTExp.Binder.BrepCohExamples using (NK)
import CaTTExp.Binder.Des as Des
open Des.DesConstruction NK CF (λ _ → old (brep kAll pt)) using () renaming (comp to dcomp)

J₀ : Tm
J₀ = dcomp 1 (⟨⟩ ,ₛ var 0 ,ₛ var 1) (var 2) (var 3) (var 4) (var 5) (var 6)

Q2 : Ctx
Q2 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)
       ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 3) (var 5)

mk : Tmᶜ → Tmᶜ → Tmᶜ
mk e₁ e₂ = closeIn Q2 J₀ CS.[ CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ closeIn Γ U CS.,ₛ srcT (tyc e₁) CS.,ₛ tgtT (tyc e₁) CS.,ₛ e₁ CS.,ₛ tgtT (tyc e₂) CS.,ₛ e₂ ]tm

Jc JBad : Tmᶜ
Jc   = mk ηIc ηc
JBad = mk ηIu ηc

probe : List Bool
probe = isJ (tyc g₄) ∷ isJ (tyc ηc) ∷ isJ (tyc ηIc) ∷ isJ (tyc ηIu)
  ∷ (srcT (tyc ηIc) CS.==Tm g₄) ∷ (tgtT (tyc ηIc) CS.==Tm srcT (tyc ηc)) ∷ (tgtT (tyc ηc) CS.==Tm gN)
  ∷ eqM (tyc Jc) (just (CS.arr AU g₄ gN))
  ∷ eqM (tyc JBad) (just (CS.arr AU g₄ gN))
  ∷ []

_ : codesE ∷ codesEI ∷ [] ≡ (1 ∷ 3 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ 3 ∷ []) ∷ []
_ = refl

_ : probe ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl
