------------------------------------------------------------------------
-- Closed binders (ledger S79, notes/catt-aesthetic-audit.md §3).
--
-- CaTT's coh has closed data: in coh Δ A σ, only σ is in the
-- surrounding scope, so substitution never enters Δ or A. A binder
-- occurrence `bnd b y Δ ts` of CaTTExp.Binder has an *open* telescope
-- Δ (its `var i` are parameters from the surrounding context), so
-- substitution enters Δ, and every former must prove the stability
-- laws `BinderLaws` (CaTTExp.Binder.Laws).
--
-- This module turns any binder signature 𝕊 into one with closed
-- binders, 𝕊ᶜ (`liftSig`), whose formers are pairs (b , p):
--
--   bnd (b , p) y Δᶜ (ρ ++ ts)
--
--   Δᶜ = P ⧺ Δ′   a *closed* telescope: its first p entries P are the
--                 parameter context, Δ′ is b's telescope written over P
--                 (P's entry j is bvar 0 j, Δ′'s own entry k is
--                 bvar 0 (p + k));
--   ρ             the p parameters, in the surrounding scope;
--   ts            b's own arguments.
--
-- b's interface is read on the *reopened* telescope Δₒ: Δ′ with P's
-- entries replaced by the free variables var 0 … var (p - 1), i.e. b's
-- open telescope in the context P (`reopen`). Nested closed binders
-- inside Δᶜ are first turned back into open ones (`unclose`), so b's
-- side condition sees ordinary 𝕊 syntax. b's argument telescope and
-- result type, which are 𝕊 syntax over P and b's arguments, are
-- closed again (`lift`): P's variable j becomes argument j, b's
-- argument i becomes argument p + i, and a nested binder occurrence
-- becomes a closed one with the same parameter context P, applied to
-- P's arguments.
--
-- `lift` is partial: it fails (and the side condition of (b , p) then
-- fails) on a nested occurrence whose telescope mentions anything other
-- than P and its own entries (b's arguments, or the entries of an
-- enclosing nested binder), on a free variable ≥ p, and on a coh whose
-- data contain a binder (excluded anyway by S69). BREP's outputs (the ∀ in Λ's
-- and π's types) have telescopes over P only; the examples in
-- CaTTExp.Binder.LiftExamples check them.
--
-- Result (`liftSig-laws`): for EVERY binder signature 𝕊, 𝕊ᶜ satisfies
-- BinderLaws, because every former of 𝕊ᶜ is a head in the sense of
-- CaTTExp.Binder.Heads (closed index, arity and type) and `head-laws`
-- applies. No hypothesis on 𝕊's own interface is used. The closedness
-- of the arity and type is a Boolean conjunct of the side condition
-- (`bsideᶜ`), so it holds by construction; what is not by construction
-- is that the side condition still accepts the intended terms, which
-- the examples check.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.Lift (𝕊 : Signature) where

module S = Signature 𝕊

BL : Set
BL = S.B × Nat

import CaTTExp.Binder.Syntax S.K BL as L

------------------------------------------------------------------------
-- Small helpers.

fromMaybe : ∀ {a} {A : Set a} → A → Maybe A → A
fromMaybe d nothing  = d
fromMaybe d (just x) = x

_≤ℕ_ : Nat → Nat → Bool
m ≤ℕ n = m <ℕ suc n

-- Leftmost p entries / all but the leftmost p (contexts are snoc lists).
takeS : Nat → S.Ctx → S.Ctx
takeS p S.ε = S.ε
takeS p (Δ S.▸[ ms ] A) = if S.len Δ <ℕ p then (takeS p Δ S.▸[ ms ] A) else takeS p Δ

dropS : Nat → S.Ctx → S.Ctx
dropS p S.ε = S.ε
dropS p (Δ S.▸[ ms ] A) = if S.len Δ <ℕ p then S.ε else (dropS p Δ S.▸[ ms ] A)

takeL : Nat → L.Ctx → L.Ctx
takeL p L.ε = L.ε
takeL p (Δ L.▸[ ms ] A) = if L.len Δ <ℕ p then (takeL p Δ L.▸[ ms ] A) else takeL p Δ

takeₛ : Nat → S.Sub → S.Sub
takeₛ p S.⟨⟩ = S.⟨⟩
takeₛ p (σ S.,ₛ t) = if S.lenₛ σ <ℕ p then (takeₛ p σ S.,ₛ t) else takeₛ p σ

dropₛ : Nat → S.Sub → S.Sub
dropₛ p S.⟨⟩ = S.⟨⟩
dropₛ p (σ S.,ₛ t) = if S.lenₛ σ <ℕ p then S.⟨⟩ else (dropₛ p σ S.,ₛ t)

------------------------------------------------------------------------
-- Instantiating a prefix (𝕊 syntax): in the binder at depth d, entry
-- j < p becomes ρ's term j and entry p + k becomes entry k.

mutual
  ipTy : Nat → S.Sub → Nat → S.Ty → S.Ty
  ipTy d ρ p S.⋆           = S.⋆
  ipTy d ρ p (S.arr A t u) = S.arr (ipTy d ρ p A) (ipTm d ρ p t) (ipTm d ρ p u)

  ipTm : Nat → S.Sub → Nat → S.Tm → S.Tm
  ipTm d ρ p (S.var i)       = S.var i
  ipTm d ρ p (S.bvar e j)    =
    if e ==ℕ d then (if j <ℕ p then S.pickOr ρ j (S.bvar e j) else S.bvar e (j ∸ p))
    else S.bvar e j
  ipTm d ρ p (S.coh Γ A σ)   = S.coh Γ A (ipSub d ρ p σ)
  ipTm d ρ p (S.cst k)       = S.cst k
  ipTm d ρ p (S.bnd b y Δ σ) = S.bnd b y (ipTel (suc d) (S.shSub 0 ρ) p Δ) (ipSub d ρ p σ)

  ipTel : Nat → S.Sub → Nat → S.Ctx → S.Ctx
  ipTel d ρ p S.ε             = S.ε
  ipTel d ρ p (Δ S.▸[ ms ] A) = ipTel d ρ p Δ S.▸[ ms ] ipTy d ρ p A

  ipSub : Nat → S.Sub → Nat → S.Sub → S.Sub
  ipSub d ρ p S.⟨⟩       = S.⟨⟩
  ipSub d ρ p (σ S.,ₛ t) = ipSub d ρ p σ S.,ₛ ipTm d ρ p t

------------------------------------------------------------------------
-- unclose: closed-binder syntax back to 𝕊's open syntax.
-- bnd (b , p) y (P ⧺ Δ′) (ρ ++ ts)  ↦  bnd b y Δ′[ρ / P] ts.

mutual
  uTy : L.Ty → S.Ty
  uTy L.⋆           = S.⋆
  uTy (L.arr A t u) = S.arr (uTy A) (uTm t) (uTm u)

  uTm : L.Tm → S.Tm
  uTm (L.var i)              = S.var i
  uTm (L.bvar d j)           = S.bvar d j
  uTm (L.coh Γ A σ)          = S.coh (uTel Γ) (uTy A) (uSub σ)
  uTm (L.cst k)              = S.cst k
  uTm (L.bnd (b , p) y Δ ts) = openAt b y p (uTel Δ) (uSub ts)

  uTel : L.Ctx → S.Ctx
  uTel L.ε             = S.ε
  uTel (Δ L.▸[ ms ] A) = uTel Δ S.▸[ ms ] uTy A

  uSub : L.Sub → S.Sub
  uSub L.⟨⟩       = S.⟨⟩
  uSub (σ L.,ₛ t) = uSub σ S.,ₛ uTm t

  openAt : S.B → Nat → Nat → S.Ctx → S.Sub → S.Tm
  openAt b y p Δ ts = S.bnd b y (ipTel 0 (takeₛ p ts) p (dropS p Δ)) (dropₛ p ts)

-- b's open telescope over P: P's entries become var 0 … var (p - 1).
reopen : Nat → L.Ctx → S.Ctx
reopen p Δᶜ = ipTel 0 (S.fresh 0 p) p (dropS p (uTel Δᶜ))

------------------------------------------------------------------------
-- lift: 𝕊 syntax over P (free variables < p) and b's arguments (at
-- depth d; every call in this module uses d = 0, since a nested
-- telescope is lifted at its own depth 0) to closed-binder syntax.
-- Free variable j < p becomes bvar d j and bvar d k becomes
-- bvar d (p + k); a bound variable past depth d, or a free variable
-- ≥ p, makes lift fail. Inner binders' telescopes are lifted at their
-- own depth 0, so their own entries are shifted by p, after their
-- copy of P.
--
-- A nested occurrence bnd b′ y′ Δn tsn becomes bnd (b′ , p) y′
-- (Pᶜ ⧺ Δn′) (P's references ++ tsn′), with Δn′ lifted at its own
-- depth 0 (so it may mention only P and its own entries).
--
-- coh's data are closed and head-free in every typable term (S69);
-- they are copied when binder-free and make lift fail otherwise.

refsP : Nat → Nat → L.Sub
refsP d zero    = L.⟨⟩
refsP d (suc p) = refsP d p L.,ₛ L.bvar d p

mutual
  embTy : S.Ty → Maybe L.Ty
  embTy S.⋆           = just L.⋆
  embTy (S.arr A t u) = embTy A >>= λ A′ → embTm t >>= λ t′ → embTm u >>= λ u′ → just (L.arr A′ t′ u′)

  embTm : S.Tm → Maybe L.Tm
  embTm (S.var i)       = just (L.var i)
  embTm (S.bvar d j)    = just (L.bvar d j)
  embTm (S.coh Γ A σ)   = embTel Γ >>= λ Γ′ → embTy A >>= λ A′ → embSub σ >>= λ σ′ → just (L.coh Γ′ A′ σ′)
  embTm (S.cst k)       = just (L.cst k)
  embTm (S.bnd _ _ _ _) = nothing

  embTel : S.Ctx → Maybe L.Ctx
  embTel S.ε             = just L.ε
  embTel (Δ S.▸[ ms ] A) = embTel Δ >>= λ Δ′ → embTy A >>= λ A′ → just (Δ′ L.▸[ ms ] A′)

  embSub : S.Sub → Maybe L.Sub
  embSub S.⟨⟩       = just L.⟨⟩
  embSub (σ S.,ₛ t) = embSub σ >>= λ σ′ → embTm t >>= λ t′ → just (σ′ L.,ₛ t′)

module _ (p : Nat) (Pᶜ : L.Ctx) where
  mutual
    liftTy : Nat → S.Ty → Maybe L.Ty
    liftTy d S.⋆           = just L.⋆
    liftTy d (S.arr A t u) =
      liftTy d A >>= λ A′ → liftTm d t >>= λ t′ → liftTm d u >>= λ u′ → just (L.arr A′ t′ u′)

    liftTm : Nat → S.Tm → Maybe L.Tm
    liftTm d (S.var j)         = if j <ℕ p then just (L.bvar d j) else nothing
    liftTm d (S.bvar e k)      =
      if e ==ℕ d then just (L.bvar e (p + k))
      else (if e <ℕ d then just (L.bvar e k) else nothing)
    liftTm d (S.coh Γ A σ)     =
      embTel Γ >>= λ Γ′ → embTy A >>= λ A′ → liftSub d σ >>= λ σ′ → just (L.coh Γ′ A′ σ′)
    liftTm d (S.cst k)         = just (L.cst k)
    liftTm d (S.bnd b y Δn ts) =
      liftTel 0 Δn >>= λ Δ′ → liftSub d ts >>= λ ts′ →
      just (L.bnd (b , p) y (Pᶜ L.⧺ Δ′) (refsP d p L.++ₛ ts′))

    liftTel : Nat → S.Ctx → Maybe L.Ctx
    liftTel d S.ε             = just L.ε
    liftTel d (Δ S.▸[ ms ] A) = liftTel d Δ >>= λ Δ′ → liftTy d A >>= λ A′ → just (Δ′ L.▸[ ms ] A′)

    liftSub : Nat → S.Sub → Maybe L.Sub
    liftSub d S.⟨⟩       = just L.⟨⟩
    liftSub d (σ S.,ₛ t) = liftSub d σ >>= λ σ′ → liftTm d t >>= λ t′ → just (σ′ L.,ₛ t′)

------------------------------------------------------------------------
-- The interface of the closed former (b , p).

argsM : S.B → Nat → Nat → L.Ctx → Maybe L.Ctx
argsM b y p Δᶜ = liftTel p (takeL p Δᶜ) 0 (S.bargs b y (reopen p Δᶜ)) >>= λ A′ → just (takeL p Δᶜ L.⧺ A′)

resM : S.B → Nat → Nat → L.Ctx → Maybe L.Ty
resM b y p Δᶜ = liftTy p (takeL p Δᶜ) 0 (S.bres b y (reopen p Δᶜ))

bargsᶜ : BL → Nat → L.Ctx → L.Ctx
bargsᶜ (b , p) y Δᶜ = fromMaybe L.ε (argsM b y p Δᶜ)

bresᶜ : BL → Nat → L.Ctx → L.Ty
bresᶜ (b , p) y Δᶜ = fromMaybe L.⋆ (resM b y p Δᶜ)

bsideᶜ : BL → Nat → L.Ctx → Bool
bsideᶜ (b , p) y Δᶜ =
  (p ≤ℕ L.len Δᶜ) ∧ L.scTel? 0 Δᶜ ∧ S.bside b y (reopen p Δᶜ) ∧
  is-just (argsM b y p Δᶜ) ∧ is-just (resM b y p Δᶜ) ∧
  L.scTel? 0 (bargsᶜ (b , p) y Δᶜ) ∧ L.scTy? 0 (bresᶜ (b , p) y Δᶜ)

------------------------------------------------------------------------
-- The signature.

_==BL_ : BL → BL → Bool
(b , p) ==BL (c , q) = (b S.==B c) ∧ (p ==ℕ q)

==BL-sound : ∀ x z → T (x ==BL z) → x ≡ z
==BL-sound (b , p) (c , q) h with S.==B-sound b c (∧-fst h) | ==ℕ-sound p q (∧-snd {b S.==B c} h)
... | refl | refl = refl

-- Constants keep their types, which must be binder-free (true of every
-- signature in the development: constants have closed types, S70).
-- A constant whose type contains a binder would get type ⋆ here, so
-- for such a signature liftSig differs from 𝕊 on constants; the laws
-- are unaffected.
liftSig : Signature
liftSig = record
  { K         = S.K
  ; _==K_     = S._==K_
  ; ==K-sound = S.==K-sound
  ; B         = BL
  ; _==B_     = _==BL_
  ; ==B-sound = ==BL-sound
  ; ty        = λ k → fromMaybe L.⋆ (embTy (S.ty k))
  ; Valid     = S.Valid
  ; valid?    = S.valid?
  ; bside     = bsideᶜ
  ; bargs     = bargsᶜ
  ; bres      = bresᶜ
  }

------------------------------------------------------------------------
-- Every closed former is a head, so BinderLaws hold for liftSig, for
-- every 𝕊.

open import CaTTExp.Binder.Heads liftSig using (HeadAt; head-laws)
open import CaTTExp.Binder.Laws liftSig using (BinderLaws)

private
  T∧₃ : ∀ {a b c} → T (a ∧ b ∧ c) → T a × T b × T c
  T∧₃ {a} {b} h = ∧-fst h , ∧-fst {b} (∧-snd {a} h) , ∧-snd {b} (∧-snd {a} h)

closed-head : ∀ x → HeadAt x
closed-head (b , p) y Δᶜ h =
  let h₁ = ∧-snd {p ≤ℕ L.len Δᶜ} h
      sc = ∧-fst {L.scTel? 0 Δᶜ} h₁
      h₂ = ∧-snd {L.scTel? 0 Δᶜ} h₁
      h₃ = ∧-snd {S.bside b y (reopen p Δᶜ)} h₂
      h₄ = ∧-snd {is-just (argsM b y p Δᶜ)} h₃
      h₅ = ∧-snd {is-just (resM b y p Δᶜ)} h₄
  in sc , ∧-fst {L.scTel? 0 (bargsᶜ (b , p) y Δᶜ)} h₅ , ∧-snd {L.scTel? 0 (bargsᶜ (b , p) y Δᶜ)} h₅

liftSig-laws : BinderLaws
liftSig-laws = head-laws closed-head
