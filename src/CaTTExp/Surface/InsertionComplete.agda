------------------------------------------------------------------------
-- One-head insertion: checker-backed completeness, and step 3 of
-- Proposition 5.2 (notes/surface-conservativity.md §5.5, S19) in the
-- case Δ = Γ, ι = id. Plain CaTT over the empty signature (∅, cattSide).
--
--   insert-complete : c ∈ᶜ cs → Γ ⊢tm headOf c ∶ arr C u u′ →
--                     insert Γ wΓ C u u′ cs succeeds
--     (`insert` finds a candidate whenever some listed candidate's head
--     has the requested type; this rests on the completeness of the
--     certified checker, CaTTExp.Completeness)
--
--   full-gap : Γ ⊢ps → (wΓ : Γ ⊢ctx) → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C →
--              T (isCoh Γ C u u′) →
--              insert Γ wΓ C u u′ (filterCoh (fullCand Γ C u u′ ∷ [])) succeeds
--     (when u and u′ are both full on the pasting context Γ, the
--     self-candidate coh_Γ(u → u′)[id] is accepted and survives the
--     coherence-case filter of CaTTExp.Surface.InsertionUnit; no ≈
--     hypothesis is used)
--
-- These are building blocks for the support generator gen_Var of
-- Proposition 5.2, which applies full-gap over Δ = Var(u : C) after
-- renaming. No instance of InsertionUnit.FromGenerator.Complete is
-- given here: the self-candidate generator alone gives Complete only
-- at the single point D⁰, since ≈ is reflexive and already var 0 : ⋆
-- is not full in any larger pasting context.
--
-- NOT proved here:
--  * Step 1 of Proposition 5.2 (u ≈ u′ and u full give u′ full); it
--    needs Lemma L. full-gap assumes both u and u′ full.
--  * Gaps whose support Var(u : C) is a proper sub-context: renaming to
--    the sub-context (not yet in the repo for plain CaTT), and for
--    "every pasting Γ" the active/inert fact (step 4).
--  * Complete, hence kernel conversion, at any pasting context other
--    than D⁰; conservativity (EL at every pasting context, plus (SC)).
--  * Non-pasting contexts; two-tier or uniform L; ImageCatt's ν(λΓ)
--    caveat applies to every ≈ statement downstream.
--  * The link to the actual elaborator.
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionComplete where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
import CaTTExp.Derived as D
open import CaTTExp.Typing ∅
open import CaTTExp.CheckWith ∅ cattSide
open import CaTTExp.Completeness ∅ cattSide (λ ()) (λ ())
  using (inferTm-complete; tm-unique; ==Ty-refl)
import CaTTExp.Subst ∅ cattSide as Sb
import CaTTExp.Strict.CaTT ∅ D.closed (λ ()) as SC
open import CaTTExp.Surface.Insertion ∅ cattSide
  using (Candidate; cand; headOf; tryCand; _∈ᶜ_; here; there; insert)
open import CaTTExp.Surface.InsertionUnit using (filterCoh)

Succeeds : ∀ {a} {A : Set a} → Maybe A → Set
Succeeds m = T (is-just m)

------------------------------------------------------------------------
-- insert finds any listed candidate whose head has the requested type.

private
  castWith-ok : ∀ {Γ t A B} b (e : T b → A ≡ B) (d : Γ ⊢tm t ∶ A) → T b →
                Succeeds (castWith b e d)
  castWith-ok true _ _ _ = tt

  castTy-ok : ∀ {Γ t} A B (d : Γ ⊢tm t ∶ A) → A ≡ B → Succeeds (castTy A B d)
  castTy-ok A .A d refl = castWith-ok (A ==Ty A) (==Ty-sound A A) d (==Ty-refl A)

tryCand-complete : ∀ {Γ} (wΓ : Γ ⊢ctx) {C u u′} (c : Candidate) →
                   Γ ⊢tm headOf c ∶ arr C u u′ → Succeeds (tryCand Γ wΓ C u u′ c)
tryCand-complete {Γ} wΓ {C} {u} {u′} c d with inferTm Γ wΓ (headOf c) | inferTm-complete d wΓ
... | just (B , d′) | _ = castTy-ok B (arr C u u′) d′ (tm-unique d′ d)

insert-complete : ∀ {Γ} (wΓ : Γ ⊢ctx) {C u u′ c} (cs : List Candidate) → c ∈ᶜ cs →
                  Γ ⊢tm headOf c ∶ arr C u u′ → Succeeds (insert Γ wΓ C u u′ cs)
insert-complete {Γ} wΓ {C} {u} {u′} {c} (c₀ ∷ cs) m d with tryCand Γ wΓ C u u′ c₀ in e
... | just _  = tt
... | nothing with m
...   | here = ⊥-elim (no (subst (λ x → Succeeds x) e (tryCand-complete wΓ c₀ d)))
  where
  no : Succeeds {A = Γ ⊢tm headOf c₀ ∶ arr C u u′} nothing → ⊥
  no ()
...   | there m′ with insert Γ wΓ C u u′ cs | insert-complete wΓ cs m′ d
...     | just _ | _ = tt

just-of : ∀ {a} {A : Set a} (m : Maybe A) → Succeeds m → Σ A λ r → m ≡ just r
just-of (just r) _ = r , refl

------------------------------------------------------------------------
-- Full-support gaps over a pasting context.

fullCand : Ctx → Ty → Tm → Tm → Candidate
fullCand Γ C u u′ = cand Γ C u u′ (D.idS (len Γ))

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt

  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  not-false : ∀ {b} → b ≡ false → not b ≡ true
  not-false refl = refl

full-head : ∀ {Γ C u u′} → Γ ⊢ps → Γ ⊢ctx → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C →
            T (isCoh Γ C u u′) → Γ ⊢tm headOf (fullCand Γ C u u′) ∶ arr C u u′
full-head {Γ} {C} {u} {u′} p wΓ du du′ full =
  subst (Γ ⊢tm headOf (fullCand Γ C u u′) ∶_)
        (D.id-ty (len Γ) (arr C u u′) (Sb.ty-sc D.closed (arr-wf du du′)))
        (coh-wf p wΓ (arr-wf du du′) (∨-l full) (D.id-wf wΓ))

full-kept : ∀ {Γ C u u′} → Γ ⊢ps → Γ ⊢tm u ∶ C → T (isCoh Γ C u u′) →
            filterCoh (fullCand Γ C u u′ ∷ []) ≡ fullCand Γ C u u′ ∷ []
full-kept {Γ} {C} {u} {u′} (ps d) du full
  rewrite SC.coh-not-op d du (∧-l full) = refl

full-gap : ∀ {Γ C u u′} → Γ ⊢ps → (wΓ : Γ ⊢ctx) → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C →
           T (isCoh Γ C u u′) →
           Succeeds (insert Γ wΓ C u u′ (filterCoh (fullCand Γ C u u′ ∷ [])))
full-gap {Γ} {C} {u} {u′} p wΓ du du′ full =
  subst (λ cs → Succeeds (insert Γ wΓ C u u′ cs)) (sym (full-kept p du full))
        (insert-complete wΓ (fullCand Γ C u u′ ∷ []) here (full-head p wΓ du du′ full))
