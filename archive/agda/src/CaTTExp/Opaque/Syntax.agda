------------------------------------------------------------------------
-- Raw syntax for CaTT with heads and sealed definitions
-- (notes/opaque-definitions.md).
--
-- As CaTTExp.Syntax, with marked context entries (as in
-- CaTTExp.Binder.Syntax) and one more term former:
--
--   hd j σ   head number j of the signature, applied to σ.
--
-- A head is anything typed by an interface (Δ, B) and applied to a
-- substitution: a primitive operation (CaTTExp.Ops.Typing) or a sealed
-- definition. Nothing in the syntax or the typing rules tells the two
-- apart; a sealed definition differs only in that it comes with a body,
-- which no rule reads. `unf` below replaces one sealed head by its body.
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Opaque.Syntax (Mark : Set) where

infixl 5 _▸[_]_ _,ₛ_

mutual
  data Ty : Set where
    ⋆   : Ty
    arr : Ty → Tm → Tm → Ty

  data Tm : Set where
    var : Nat → Tm
    coh : Ctx → Ty → Sub → Tm
    hd  : Nat → Sub → Tm

  data Ctx : Set where
    ε      : Ctx
    _▸[_]_ : Ctx → List Mark → Ty → Ctx

  data Sub : Set where
    ⟨⟩   : Sub
    _,ₛ_ : Sub → Tm → Sub

len : Ctx → Nat
len ε             = 0
len (Γ ▸[ _ ] _)  = suc (len Γ)

lenₛ : Sub → Nat
lenₛ ⟨⟩       = 0
lenₛ (σ ,ₛ _) = suc (lenₛ σ)

lookup : Ctx → Nat → Maybe Ty
lookup ε              i = nothing
lookup (Γ ▸[ _ ] A)   i = if i ==ℕ len Γ then just A else lookup Γ i

lookupₛ : Sub → Nat → Tm
lookupₛ ⟨⟩       i = var i
lookupₛ (σ ,ₛ t) i = if i ==ℕ lenₛ σ then t else lookupₛ σ i

-- The interface of head j: the j-th entry of a list, counted from 0.
lookupI : List (Ctx × Ty) → Nat → Maybe (Ctx × Ty)
lookupI []       j       = nothing
lookupI (x ∷ xs) zero    = just x
lookupI (x ∷ xs) (suc j) = lookupI xs j

length : ∀ {a} {A : Set a} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- Substitution: closed parts (a coh's context and type, a head's
-- interface) are not acted on.

mutual
  _[_]ty : Ty → Sub → Ty
  ⋆         [ σ ]ty = ⋆
  arr A t u [ σ ]ty = arr (A [ σ ]ty) (t [ σ ]tm) (u [ σ ]tm)

  _[_]tm : Tm → Sub → Tm
  var i     [ σ ]tm = lookupₛ σ i
  coh Γ A τ [ σ ]tm = coh Γ A (τ ∘ σ)
  hd j τ    [ σ ]tm = hd j (τ ∘ σ)

  _∘_ : Sub → Sub → Sub
  ⟨⟩       ∘ σ = ⟨⟩
  (τ ,ₛ t) ∘ σ = (τ ∘ σ) ,ₛ (t [ σ ]tm)

------------------------------------------------------------------------
-- Head-freeness (spec §1.4, ledger S69): no head anywhere, at any depth.
-- Stricter than S69, which forbids heads of positive arity only: here a
-- head of empty arity (a sealed constant) is excluded too. The native
-- checker is as strict (a coherence's context and type may contain only
-- variables and coherences, review K-R2).

mutual
  hfTy : Ty → Bool
  hfTy ⋆           = true
  hfTy (arr A t u) = hfTy A ∧ hfTm t ∧ hfTm u

  hfTm : Tm → Bool
  hfTm (var _)     = true
  hfTm (coh Δ A τ) = hfCtx Δ ∧ hfTy A ∧ hfSub τ
  hfTm (hd _ _)    = false

  hfCtx : Ctx → Bool
  hfCtx ε             = true
  hfCtx (Γ ▸[ _ ] A)  = hfCtx Γ ∧ hfTy A

  hfSub : Sub → Bool
  hfSub ⟨⟩       = true
  hfSub (σ ,ₛ t) = hfSub σ ∧ hfTm t

-- Free of head n.
mutual
  nfTy : Nat → Ty → Bool
  nfTy n ⋆           = true
  nfTy n (arr A t u) = nfTy n A ∧ nfTm n t ∧ nfTm n u

  nfTm : Nat → Tm → Bool
  nfTm n (var _)     = true
  nfTm n (coh Δ A τ) = nfCtx n Δ ∧ nfTy n A ∧ nfSub n τ
  nfTm n (hd j τ)    = not (j ==ℕ n) ∧ nfSub n τ

  nfCtx : Nat → Ctx → Bool
  nfCtx n ε             = true
  nfCtx n (Γ ▸[ _ ] A)  = nfCtx n Γ ∧ nfTy n A

  nfSub : Nat → Sub → Bool
  nfSub n ⟨⟩       = true
  nfSub n (σ ,ₛ t) = nfSub n σ ∧ nfTm n t

------------------------------------------------------------------------
-- Unfolding head n into the body b (a term over the head's context).

module Unfold (n : Nat) (b : Tm) where
  mutual
    unfTy : Ty → Ty
    unfTy ⋆           = ⋆
    unfTy (arr A t u) = arr (unfTy A) (unfTm t) (unfTm u)

    unfTm : Tm → Tm
    unfTm (var i)     = var i
    unfTm (coh Δ A τ) = coh (unfCtx Δ) (unfTy A) (unfSub τ)
    unfTm (hd j τ)    = if j ==ℕ n then b [ unfSub τ ]tm else hd j (unfSub τ)

    unfCtx : Ctx → Ctx
    unfCtx ε             = ε
    unfCtx (Γ ▸[ m ] A)  = unfCtx Γ ▸[ m ] unfTy A

    unfSub : Sub → Sub
    unfSub ⟨⟩       = ⟨⟩
    unfSub (σ ,ₛ t) = unfSub σ ,ₛ unfTm t
