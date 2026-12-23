------------------------------------------------------------------------
-- Chapter 6's limit heads as BREP's Δ-empty instance (ledger S52 (b);
-- notes/binder-representability.md §1 "Instances", Δ empty).
--
-- A translation from the syntax with the heads of
-- CaTTExp.Binder.LimHeads to the syntax with BREP's formers
-- (CaTTExp.Binder.Brep), the identity on variables, constants and
-- coherences, and on heads
--
--   lim_Θ[γ]     ↦  ∀().Φ    with telescope the θ-tags of γ
--   λ_{Θ,g}[γ]   ↦  π_g      at the empty model
--
-- where the θ-tags are tag (Θ_i[γ_0, …, γ_{i-1}]) γ_i. With Δ empty
-- the diagram, which lim takes as arguments, sits in BREP's telescope
-- (there is no bound variable for it to mention), and the legs take no
-- arguments. That the images are well typed with the translated types
-- is checked on examples (CaTTExp.Binder.BrepLimExamples), not proved
-- for every diagram. The factorisation uni (CaTTExp.Binder.UniHeads)
-- is not translated: BREP's β and η (and Λ on cells) are encoded for
-- the one-object diagram only; Λ at dimension 0 exists for every Θ
-- but without β/η it does not give uni (CaTTExp.Binder.Brep, scope
-- notes).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.LimHeads using (LimF; limF; legF; module PureEmb)
open import CaTTExp.Binder.Brep

module CaTTExp.Binder.BrepLim
  (K : Set) (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  where

module L = Syntax K LimF
open Syntax K BF
open PureEmb K BF
open BrepConstruction K BF _==K_ ==K-sound _==BF_ ==BF-sound (λ x → x) top? shape (limSrcO (λ x → x) limBF)
  using (tag)

subList : Sub → List Tm
subList ⟨⟩       = []
subList (σ ,ₛ t) = subList σ ++ (t ∷ [])

listSub : List Tm → Sub
listSub = go ⟨⟩
  where
  go : Sub → List Tm → Sub
  go σ []       = σ
  go σ (t ∷ ts) = go (σ ,ₛ t) ts

-- The θ-tags of a diagram Θ at the terms γ: entry i is
-- tag (Θ_i [γ_0 … γ_{i-1}]) γ_i.
θTags : P.Ctx → List Tm → Ctx
θTags P.ε         γs = ε
θTags (Θ P.▸ A)   γs = θTags Θ γs ▸ tag (peTy A [ listSub (takeL (P.len Θ) γs) ]ty) (nthOr (P.len Θ) γs)
  where
  takeL : ∀ {A : Set} → Nat → List A → List A
  takeL zero    xs       = []
  takeL (suc n) []       = []
  takeL (suc n) (x ∷ xs) = x ∷ takeL n xs
  nthOr : Nat → List Tm → Tm
  nthOr n       []       = coh ε ⋆ ⟨⟩
  nthOr zero    (x ∷ _)  = x
  nthOr (suc n) (_ ∷ xs) = nthOr n xs

mutual
  trTy : L.Ty → Ty
  trTy L.⋆           = ⋆
  trTy (L.arr A t u) = arr (trTy A) (trTm t) (trTm u)

  trTm : L.Tm → Tm
  trTm (L.var i)       = var i
  trTm (L.bvar d j)    = bvar d j
  trTm (L.coh Γ A σ)   = coh (trCtx Γ) (trTy A) (trSub σ)
  trTm (L.cst c)       = cst c
  trTm (L.bnd (limF Θ) y Δ σ) = bnd (brep kAll Θ) y (θTags Θ (subList (trSub σ))) ⟨⟩
  trTm (L.bnd (legF Θ) y Δ σ) = bnd (brep kLeg Θ) y (θTags Θ (subList (trSub σ))) ⟨⟩

  trCtx : L.Ctx → Ctx
  trCtx L.ε             = ε
  trCtx (Γ L.▸[ ms ] A) = trCtx Γ ▸[ ms ] trTy A

  trSub : L.Sub → Sub
  trSub L.⟨⟩       = ⟨⟩
  trSub (σ L.,ₛ t) = trSub σ ,ₛ trTm t
