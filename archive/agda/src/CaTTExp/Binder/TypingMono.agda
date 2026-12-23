------------------------------------------------------------------------
-- Monotonicity of the binder typing rules in the mark judgment.
--
-- Marks occur in CaTTExp.Binder.TypingWith only positively: as the
-- premises `marksOK Γ ms t` of a substitution entry and of a binder
-- argument. So if every judgment of `mark` is one of `mark′`, every
-- derivation with `mark` is one with `mark′` (same contexts, terms,
-- types, side condition and pasting judgment).
--
-- Used for ledger S78(b′): the SubTail kernel (SubOnly's marks with the
-- grpd atom withheld from Sub occurrences) embeds into SubOnly's, so
-- SubOnly's MarkSub / MarkRen apply to its derivations.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.TypingWith
import CaTTExp.Binder.Rename

module CaTTExp.Binder.TypingMono
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (mark mark′ : Signature.Ctx 𝕊 → BM.Mark → Signature.Tm 𝕊 → Bool)
  (⊆ : ∀ Γ m t → T (mark Γ m t) → T (mark′ Γ m t))
  where

open Signature 𝕊 hiding (ty)
module A = CaTTExp.Binder.TypingWith 𝕊 side mark
module B = CaTTExp.Binder.TypingWith 𝕊 side mark′
module RA = CaTTExp.Binder.Rename 𝕊 side mark
module RB = CaTTExp.Binder.Rename 𝕊 side mark′

private
  all-mono : ∀ Γ ms t → T (A.marksOK Γ ms t) → T (B.marksOK Γ ms t)
  all-mono Γ []       t p = tt
  all-mono Γ (m ∷ ms) t p with mark Γ m t in e
  ... | true  = ∧-intro (⊆ Γ m t (subst T (sym e) tt)) (all-mono Γ ms t p)
    where
      ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
      ∧-intro {true} {true} _ _ = tt

mutual
  ctx : ∀ {Γ} → Γ A.⊢ctx → Γ B.⊢ctx
  ctx A.ε-wf       = B.ε-wf
  ctx (A.▸-wf w a) = B.▸-wf (ctx w) (ty a)

  ty : ∀ {Γ X} → Γ A.⊢ty X → Γ B.⊢ty X
  ty (A.⋆-wf w)     = B.⋆-wf (ctx w)
  ty (A.arr-wf t u) = B.arr-wf (tm t) (tm u)

  tm : ∀ {Γ t X} → Γ A.⊢tm t ∶ X → Γ B.⊢tm t ∶ X
  tm (A.var-wf w e)               = B.var-wf (ctx w) e
  tm (A.coh-wf ps w a sd s)       = B.coh-wf ps (ctx w) (ty a) sd (sub s)
  tm (A.cst-wf w v)               = B.cst-wf (ctx w) v
  tm (A.bnd-wf sc lc w bs as)     = B.bnd-wf sc lc (ctx w) bs (args as)

  sub : ∀ {Γ σ Δ} → Γ A.⊢sub σ ∶ Δ → Γ B.⊢sub σ ∶ Δ
  sub (A.⟨⟩-wf w)                 = B.⟨⟩-wf (ctx w)
  sub (A.,-wf {t = t} {ms = ms} s d o) = B.,-wf (sub s) (tm d) (all-mono _ ms t o)

  args : ∀ {Γ ts Θ} → Γ A.⊢args ts ∶ Θ → Γ B.⊢args ts ∶ Θ
  args (A.⟨⟩-a w)                 = B.⟨⟩-a (ctx w)
  args (A.,-a {t = t} {ms = ms} a d o) = B.,-a (args a) (tm d) (all-mono _ ms t o)

ren : ∀ {Γ′ ρ Γ} → Γ′ RA.⊢ren ρ ∶ Γ → Γ′ RB.⊢ren ρ ∶ Γ
ren r = RB.mkRen (ctx (RA._⊢ren_∶_.ctx r)) (RA._⊢ren_∶_.leq r) (RA._⊢ren_∶_.lc r)
                 (RA._⊢ren_∶_.sc r) (RA._⊢ren_∶_.look r)
