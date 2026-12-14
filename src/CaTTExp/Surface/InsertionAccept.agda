------------------------------------------------------------------------
-- Partial substitution, and acceptance of the support generator's
-- candidate from its remaining structural inputs (S19, Prop. 5.2,
-- notes/surface-conservativity.md §5.5). Plain CaTT over ∅.
--
--   ptm[] : Γ ⊢tm t ∶ A → (every free variable of t is in S) →
--           PSub Δ ρ Γ S → Δ ⊢tm t [ ρ ]tm ∶ A [ ρ ]ty
--
-- where PSub Δ ρ Γ S says Δ ⊢ctx and ρ sends every variable i ∈ S of
-- type A in Γ to a term of type A[ρ] over Δ. This is the substitution
-- lemma of CaTTExp.Subst (tm[]) for a substitution that is typed only
-- on the variables actually used: the strengthening step of Prop. 5.2
-- step 2.
--
--   genVar-accepted : given Γ ⊢tm u, u′ ∶ C, u′ supported in u's
--     support, and, for Δ = supCtx Γ qs, ρ = ren Γ qs, ι = incl qs:
--       Δ ⊢ps, PSub Δ ρ Γ qs (which includes Δ ⊢ctx), Γ ⊢sub ι ∶ Δ,
--       and the side condition on (Δ, C[ρ], u[ρ], u′[ρ]),
--     the candidate genVar Γ C u u′ is accepted by tryCand at the gap
--     u ⇝ u′ : C. (That `insert` then succeeds on any list containing
--     it follows by InsertionComplete.insert-complete; that corollary
--     is not stated here.)
--
-- The proof types the head by coh-wf: of its five premises only
-- Δ ⊢ty arr (C[ρ]) (u[ρ]) (u′[ρ]) is derived here (by ptm[] and
-- support-covers); Δ ⊢ps, Δ ⊢ctx (from PSub), the side condition and
-- the typing of ι are hypotheses. The head's type is then rewritten
-- with InsertionRename.gap-roundtrip, and the checker's completeness
-- (InsertionComplete.tryCand-complete) gives acceptance.
--
-- NOT proved here (hypotheses of genVar-accepted):
--  * Δ ⊢ps: the restricted-order and sub-pasting facts (Prop. 5.2
--    step 4; on paper).
--  * Δ ⊢ctx, PSub Δ ρ Γ qs, Γ ⊢sub ι ∶ Δ: the construction of the
--    support context (downward closure of Var(u : C), the lookup
--    behaviour of supCtx, and for ι the round-trip on the types of
--    support variables). PSub itself amounts to the lookup facts
--    lookup (supCtx Γ qs) (pos qs i) ≡ just (A [ ρ ]ty) for i ∈ qs
--    with lookup Γ i ≡ just A; none of these is proved here.
--  * The side condition: from Var(u′ : C) = Var(u : C) (step 1, Lemma L)
--    and fullness by construction (step 3).
--  * The bridge from fvTm u′ ⊆ fvTmTy u C to the InSupp hypothesis.
--  * Hence Prop. 5.2 (completeness of gen_Var) itself remains open,
--    and genVar is still not plugged into InsertionUnit.FromGenerator.
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionAccept where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Surface.Insertion ∅ cattSide using (Candidate; headOf; tryCand)
open import CaTTExp.Surface.InsertionSupport using (support; ren; incl; supCtx; genVar)
open import CaTTExp.Surface.InsertionRename
  using (All; []; _∷_; all-l; all-r; InSupp; gap-roundtrip; support-covers)
open import CaTTExp.Surface.InsertionComplete using (Succeeds; tryCand-complete)

------------------------------------------------------------------------
-- Partial substitution.

PSub : Ctx → Sub → Ctx → (Nat → Set) → Set
PSub Δ ρ Γ S = (Δ ⊢ctx) ×
  (∀ {i A} → lookup Γ i ≡ just A → S i → Δ ⊢tm lookupₛ ρ i ∶ A [ ρ ]ty)

module _ {Δ ρ Γ} {S : Nat → Set} (ps : PSub Δ ρ Γ S) where
  mutual
    ptm[] : ∀ {t A} → Γ ⊢tm t ∶ A → All S (fvTm t) → Δ ⊢tm t [ ρ ]tm ∶ A [ ρ ]ty
    ptm[] (var-wf w eq) (s ∷ []) = snd ps eq s
    ptm[] (coh-wf {Δ = Θ} {A} {t} {u} {τ} p w a ok sτ) h =
      subst (Δ ⊢tm coh Θ (arr A t u) (τ ∘ ρ) ∶_)
        (sym (Sb.assoc-ty (arr A t u) τ ρ
               (subst (λ n → Sb.ScTy n (arr A t u)) (sym (snd (Sb.sub-sc D.closed sτ)))
                      (Sb.ty-sc D.closed a))))
        (coh-wf p w a ok (psub∘ w sτ h))
    ptm[] (cst-wf {()} _ _) _

    psub∘ : ∀ {Θ τ} → Θ ⊢ctx → Γ ⊢sub τ ∶ Θ → All S (fvSub τ) → Δ ⊢sub τ ∘ ρ ∶ Θ
    psub∘ _ (⟨⟩-wf _) _ = ⟨⟩-wf (fst ps)
    psub∘ {Θ ▸ A} {τ ,ₛ t} (▸-wf w a) (,-wf sτ d) h =
      ,-wf (psub∘ w sτ (all-l (fvSub τ) h))
        (subst (Δ ⊢tm t [ ρ ]tm ∶_)
          (Sb.assoc-ty A τ ρ
             (subst (λ n → Sb.ScTy n A) (sym (snd (Sb.sub-sc D.closed sτ))) (Sb.ty-sc D.closed a)))
          (ptm[] d (all-r (fvSub τ) h)))

------------------------------------------------------------------------
-- Acceptance of genVar's candidate.

module _ {Γ C u u′} (wΓ : Γ ⊢ctx) (du : Γ ⊢tm u ∶ C) (du′ : Γ ⊢tm u′ ∶ C) where
  private
    qs = support Γ C u
    ρ  = ren Γ qs
    ι  = incl qs
    Δs = supCtx Γ qs

  genVar-accepted :
    All (InSupp Γ C u) (fvTm u′) →
    Δs ⊢ps → (pρ : PSub Δs ρ Γ (InSupp Γ C u)) →
    Γ ⊢sub ι ∶ Δs →
    T (cattSide Δs (C [ ρ ]ty) (u [ ρ ]tm) (u′ [ ρ ]tm)) →
    Succeeds (tryCand Γ wΓ C u u′ (genVar Γ C u u′))
  genVar-accepted hu′ pΔ pρ sι side =
    tryCand-complete wΓ (genVar Γ C u u′)
      (subst (Γ ⊢tm headOf (genVar Γ C u u′) ∶_) (gap-roundtrip du hu′)
        (coh-wf pΔ (fst pρ) (arr-wf (ptm[] pρ du (fst (support-covers du))) (ptm[] pρ du′ hu′)) side sι))
