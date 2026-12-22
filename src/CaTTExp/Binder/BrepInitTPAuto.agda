------------------------------------------------------------------------
-- S52(b4): closed pure coherences in binder syntax typed by
-- computation, with no hand-written pure preimage.
--
-- `unTm`/`unTy`/`unCtx`/`unSub` read binder syntax back as pure CaTT
-- syntax (variables, ⋆, arr, coh, unmarked entries; anything else
-- fails), and the readback is sound: what it returns embeds back to
-- the input (`un*-sound`). `autoB Q A` runs the pure checker on the
-- readback of a coherence's context and type (pasting context,
-- context, type, CaTT's side condition). `coh-auto`: if it accepts,
-- coh Q A σ has type A [ σ ] at any σ typed at Q, in any context, for
-- any side condition accepting pure CaTT's (SidePure).
--
-- At a concrete closed Q and A, T (autoB Q A) is discharged by tt.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPAuto
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark 

mutual
  unTy : Ty → Maybe P.Ty
  unTy ⋆           = just P.⋆
  unTy (arr A t u) = unTy A >>= λ A₀ → unTm t >>= λ t₀ → unTm u >>= λ u₀ → just (P.arr A₀ t₀ u₀)

  unTm : Tm → Maybe P.Tm
  unTm (var i)     = just (P.var i)
  unTm (coh Q A σ) = unCtx Q >>= λ Q₀ → unTy A >>= λ A₀ → unSub σ >>= λ σ₀ → just (P.coh Q₀ A₀ σ₀)
  unTm _           = nothing

  unCtx : Ctx → Maybe P.Ctx
  unCtx ε              = just P.ε
  unCtx (Q ▸[ [] ] A)  = unCtx Q >>= λ Q₀ → unTy A >>= λ A₀ → just (Q₀ P.▸ A₀)
  unCtx (Q ▸[ _ ∷ _ ] A) = nothing

  unSub : Sub → Maybe P.Sub
  unSub ⟨⟩       = just P.⟨⟩
  unSub (σ ,ₛ t) = unSub σ >>= λ σ₀ → unTm t >>= λ t₀ → just (σ₀ P.,ₛ t₀)

private
  just-inj′ : ∀ {A : Set} {a c : A} → just a ≡ just c → a ≡ c
  just-inj′ refl = refl

mutual
  unTy-sound : ∀ A {A₀} → unTy A ≡ just A₀ → embTy A₀ ≡ A
  unTy-sound ⋆ refl = refl
  unTy-sound (arr A t u) e with unTy A in eA | unTm t in et | unTm u in eu
  unTy-sound (arr A t u) refl | just _ | just _ | just _ =
    cong₂ (λ X (p : Tm × Tm) → arr X (fst p) (snd p)) (unTy-sound A eA) (cong₂ _,_ (unTm-sound t et) (unTm-sound u eu))

  unTm-sound : ∀ t {t₀} → unTm t ≡ just t₀ → embTm t₀ ≡ t
  unTm-sound (var i) refl = refl
  unTm-sound (coh Q A σ) e with unCtx Q in eQ | unTy A in eA | unSub σ in eσ
  unTm-sound (coh Q A σ) refl | just _ | just _ | just _ =
    cong₂ (λ X (p : Ty × Sub) → coh X (fst p) (snd p)) (unCtx-sound Q eQ) (cong₂ _,_ (unTy-sound A eA) (unSub-sound σ eσ))

  unCtx-sound : ∀ Q {Q₀} → unCtx Q ≡ just Q₀ → embCtx Q₀ ≡ Q
  unCtx-sound ε refl = refl
  unCtx-sound (Q ▸[ [] ] A) e with unCtx Q in eQ | unTy A in eA
  unCtx-sound (Q ▸[ [] ] A) refl | just _ | just _ = cong₂ _▸_ (unCtx-sound Q eQ) (unTy-sound A eA)

  unSub-sound : ∀ σ {σ₀} → unSub σ ≡ just σ₀ → embSub σ₀ ≡ σ
  unSub-sound ⟨⟩ refl = refl
  unSub-sound (σ ,ₛ t) e with unSub σ in eσ | unTm t in et
  unSub-sound (σ ,ₛ t) refl | just _ | just _ = cong₂ _,ₛ_ (unSub-sound σ eσ) (unTm-sound t et)

-- The pure checker's verdict on a coherence's context and type.
chk : P.Ctx → P.Ty → Bool
chk Q₀ P.⋆ = false
chk Q₀ (P.arr A t u) with P.checkCtx Q₀
... | nothing = false
... | just w with P.checkPs Q₀
...   | nothing = false
...   | just _ with P.checkTy Q₀ w (P.arr A t u)
...     | nothing = false
...     | just _ = P.cattSide Q₀ A t u

autoB : Ctx → Ty → Bool
autoB Q A with unCtx Q | unTy A
... | just Q₀ | just A₀ = chk Q₀ A₀
... | _       | _       = false

module _ (sp : SidePure) where

  private
    chk-ok : ∀ {Γ σ} Q₀ A₀ → T (chk Q₀ A₀) → Γ ⊢sub σ ∶ embCtx Q₀ →
             Γ ⊢tm coh (embCtx Q₀) (embTy A₀) σ ∶ embTy A₀ [ σ ]ty
    chk-ok Q₀ (P.arr A t u) c dσ with P.checkCtx Q₀
    ... | just w with P.checkPs Q₀
    ...   | just pd with P.checkTy Q₀ w (P.arr A t u)
    ...     | just dd = coh-wf (ps-emb₀ pd) (ctx-emb sp w) (ty-emb sp dd) (sp Q₀ A t u c) dσ

  -- A closed coherence the pure checker accepts is typed at every σ.
  coh-auto : ∀ {Γ σ} Q A → T (autoB Q A) → Γ ⊢sub σ ∶ Q → Γ ⊢tm coh Q A σ ∶ A [ σ ]ty
  coh-auto {Γ} {σ} Q A c dσ with unCtx Q in eQ | unTy A in eA
  ... | just Q₀ | just A₀ =
    subst (λ Q′ → Γ ⊢tm coh Q′ A σ ∶ A [ σ ]ty) (unCtx-sound Q eQ)
      (subst (λ A′ → Γ ⊢tm coh (embCtx Q₀) A′ σ ∶ A′ [ σ ]ty) (unTy-sound A eA)
        (chk-ok Q₀ A₀ c (subst (λ Q′ → Γ ⊢sub σ ∶ Q′) (sym (unCtx-sound Q eQ)) dσ)))

------------------------------------------------------------------------
-- Check: Paste3's associator step over three 2-cells (the coherence of
-- BrepInitTPPaste3C's Part 5) is accepted with no pure preimage given.

private
  module Test where
    open import CaTTExp.Naturality.DimOne using (K₁)
    import CaTTExp.Binder.Paste3 (cohSig b shape) as P3
    open P3 using (lf; vR; ev; trm; varLeaves; gIx; Qn)
    H′ = arr ⋆ (var 0) (var 1)
    A3 = arr (arr H′ (var 2) (var (gIx 3)))
             (trm (ev (var 0) (var 1) (varLeaves 3) (vR (vR (lf 0) (lf 1)) (lf 2))))
             (trm (ev (var 0) (var 1) (varLeaves 3) (vR (lf 0) (vR (lf 1) (lf 2)))))
    ok : T (autoB (Qn 3) A3)
    ok = tt
