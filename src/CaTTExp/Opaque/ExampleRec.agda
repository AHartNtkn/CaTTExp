------------------------------------------------------------------------
-- The mark hypotheses of CaTTExp.Opaque.Conservative, discharged for a
-- mark judgment that recurses into the arguments of coherences, in the
-- shape of the kernel's (OP-inv)/(INV-fac) clauses:
--
--   (MARK)      x has the marks declared on its entry;
--   (opq-mark)  hd j σ has the marks Mⱼ stored when head j was sealed;
--   (ARGS)      coh Δ A σ has m when every argument in σ has m.
--
-- Unlike CaTTExp.Opaque.Example, unfolding must here be pushed through
-- the arguments of a coherence, and a sealed head may occur at any
-- depth below one. The occurrence form of MarkUnf covers this by
-- structural induction. (ARGS) is chosen for its shape, not as a sound
-- clause for every mark; the theorem holds for any judgment.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Opaque.Syntax as S
import CaTTExp.Opaque.Typing as Typ
import CaTTExp.Opaque.Subst as Sb
import CaTTExp.Opaque.Conservative as Cons
open import CaTTExp.Opaque.Example using (Mark; entryMarks; all-elem)

module CaTTExp.Opaque.ExampleRec where

open S Mark

mutual
  markR : (Nat → List Mark) → Ctx → Mark → Tm → Bool
  markR M Γ m (var i)     = elem m (entryMarks Γ i)
  markR M Γ m (coh _ _ σ) = argsR M Γ m σ
  markR M Γ m (hd j _)    = elem m (M j)

  argsR : (Nat → List Mark) → Ctx → Mark → Sub → Bool
  argsR M Γ m ⟨⟩       = true
  argsR M Γ m (σ ,ₛ t) = argsR M Γ m σ ∧ markR M Γ m t

∧-intro′ : ∀ {a c} → T a → T c → T (a ∧ c)
∧-intro′ {true} _ q = q

module Instance
  (ps   : Ctx → Bool)
  (side : Ctx → Ty → Tm → Tm → Bool)
  (M    : Nat → List Mark)
  where

  module Base (I : List (Ctx × Ty)) where
    open Typ Mark ps side (markR M) I
    open Sb Mark ps side (markR M) I using (MarkSub)

    sub-len : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
    sub-len (⟨⟩-wf _)    = refl
    sub-len (,-wf s _ _) = cong suc (sub-len s)

    lookup-marks : ∀ {Δ σ Γ m} i → Δ ⊢sub σ ∶ Γ → T (elem m (entryMarks Γ i)) →
                   T (markR M Δ m (lookupₛ σ i))
    lookup-marks i (⟨⟩-wf _) ()
    lookup-marks {Δ} {σ ,ₛ t} {Γ ▸[ ms ] A} {m} i (,-wf s d mk) e
      rewrite sub-len s with i ==ℕ len Γ
    ... | true  = all-elem {λ k → markR M Δ k t} m ms e mk
    ... | false = lookup-marks i s e

    mutual
      markSub : MarkSub
      markSub (var-wf {i} _ _) h s = lookup-marks i s h
      markSub (coh-wf _ _ _ _ _ _ sτ) h s = argsSub sτ h s
      markSub (hd-wf _ _) h s = h

      argsSub : ∀ {Γ Θ Δ τ σ m} → Γ ⊢sub τ ∶ Θ → T (argsR M Γ m τ) → Δ ⊢sub σ ∶ Γ →
                T (argsR M Δ m (τ ∘ σ))
      argsSub (⟨⟩-wf _) _ _ = tt
      argsSub {τ = τ ,ₛ t} {m = m} (,-wf sτ d _) h s =
        ∧-intro′ (argsSub sτ (∧-fst h) s) (markSub d (∧-snd {argsR M _ m τ} h) s)

  module Seal
    (I  : List (Ctx × Ty))
    (Δₙ : Ctx) (Bₙ : Ty) (b : Tm)
    where
    open Cons Mark ps side (markR M) I Δₙ Bₙ b

    len-unf' : ∀ Γ → len (unfCtx Γ) ≡ len Γ
    len-unf' ε            = refl
    len-unf' (Γ ▸[ _ ] _) = cong suc (len-unf' Γ)

    entry-unf : ∀ Γ i → entryMarks (unfCtx Γ) i ≡ entryMarks Γ i
    entry-unf ε             i = refl
    entry-unf (Γ ▸[ ms ] _) i rewrite len-unf' Γ with i ==ℕ len Γ
    ... | true  = refl
    ... | false = entry-unf Γ i

    module _ (bodyMarks : ∀ m → T (elem m (M n)) → T (markR M Δₙ m b))
             (body : Δₙ B.⊢tm b ∶ Bₙ) where

      mutual
        markUnf : MarkUnfOcc
        markUnf {Γ} {var i} {m} _ h = subst (λ X → T (elem m X)) (sym (entry-unf Γ i)) h
        markUnf {t = coh _ _ σ} (_ , o) h = argsUnf σ o h
        markUnf {Γ} {hd j σ} {m} (g , _) h with j ==ℕ n in q
        ... | false = h
        ... | true  rewrite ==ℕ-sound j n (subst T (sym q) tt) =
          Base.markSub I body (bodyMarks m h) g

        argsUnf : ∀ {Γ m} σ → OccSub (Good Γ) σ → T (argsR M Γ m σ) →
                  T (argsR M (unfCtx Γ) m (unfSub σ))
        argsUnf ⟨⟩       _       _ = tt
        argsUnf {m = m} (σ ,ₛ t) (o , ot) h =
          ∧-intro′ (argsUnf σ o (∧-fst h)) (markUnf ot (∧-snd {argsR M _ m σ} h))

      conservativeRec : BS.WFI → NFI → T (nfCtx n Δₙ) → T (nfTy n Bₙ) →
                        ∀ {Γ t A} → T (nfCtx n Γ) → T (nfTm n t) → T (nfTy n A) →
                        Γ E.⊢tm t ∶ A → Γ B.⊢tm t ∶ A
      conservativeRec wfi nfi nfΔ nfB =
        conservative wfi (Base.markSub I) nfi nfΔ nfB body (occ⇒MarkUnf markUnf)
