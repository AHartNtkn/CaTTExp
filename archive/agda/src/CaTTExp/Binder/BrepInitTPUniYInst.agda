------------------------------------------------------------------------
-- S52(b4), uni_y: the instantiation half of uni_y's type-preservation
-- case (notes/archive/brep-type-preservation.md).
--
-- BrepUniYTr translates uni_y at telescope Δ and arguments ts to G[ts],
-- for a generic cell G built once in the argument telescope Tel opened
-- in the empty context. This module proves, for any closed telescope
-- Tel, closed result type R (over Tel, arguments as bvar 0 j) and term
-- G, over BrepCoh's signature restricted to any set S of formers whose
-- laws hold (CaTTExp.Binder.BrepCohLaws: `stage3-laws`, …, `stage5`):
--
--   openTel 0 Tel ⊢ G ∶ R opened at the fresh variables
--   Γ′ ⊢args τ ∶ Tel
--   ─────────────────────────────────────────────── (over cohSig)
--   Γ′ ⊢ G[τ] ∶ R opened at τ
--
-- by substitution admissibility (CaTTExp.Binder.Subst) for the
-- restricted signature and `Transport` to the full one. So uni_y's TP
-- case reduces to typing G once per telescope in the generic context
-- (`generic-inst`), with no dependence on the actual arguments or the
-- ambient context Γ′.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh using (CBase; CF; cohSig)
open import CaTTExp.Binder.BrepCohLaws using (cohSigOn; module Transport)
import CaTTExp.Binder.Laws as Laws
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.TypingWith as TW

module CaTTExp.Binder.BrepInitTPUniYInst
  (base : CBase) (shape : P.Ctx → Maybe P.Ctx) (S : CF → Bool)
  (side : Syntax.Ctx (CBase.K base) CF → Syntax.Ty (CBase.K base) CF →
          Syntax.Tm (CBase.K base) CF → Syntax.Tm (CBase.K base) CF → Bool)
  (mark : Syntax.Ctx (CBase.K base) CF → BM.Mark → Syntax.Tm (CBase.K base) CF → Bool)
  where

RSig : Signature
RSig = cohSigOn base shape S

open Signature RSig
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Binder.TypingWith RSig side mark
open import CaTTExp.Binder.Scoping RSig side mark using (args-lc)
open import CaTTExp.Binder.Rename RSig side mark using (MarkRen)
open import CaTTExp.Binder.Subst RSig side mark using (MarkSub; MarkVar; tm[])
open import CaTTExp.Binder.Presup RSig side mark using (tm-ctx; args-len; fresh-∘-++)
import CaTTExp.Binder.Heads RSig as Hd
open Hd.Typed side mark using (args-sub₀; ++ₛ-idl)
open Laws RSig using (Closed; BinderLaws)
module TR = Transport base shape S side mark
module F = TW (cohSig base shape) side mark

-- Opening a closed type at 0, then substituting ts, is opening it
-- with ts.
open-inst₀ : ∀ ts A → LC ts → T (scTy? 0 A) →
             (opTy 0 (fresh 0 (lenₛ ts)) A) [ ts ]ty ≡ opTy 0 ts A
open-inst₀ ts A lts p =
  trans (op-[]ty 0 (fresh 0 (lenₛ ts)) A ts lts)
        (cong₂ (opTy 0)
          (subst (λ ρ → fresh 0 (lenₛ ts) ∘ ρ ≡ ts) (++ₛ-idl ts) (fresh-∘-++ ⟨⟩ ts))
          (closed-ty A ts p))

module _ (closed : Closed) (laws : BinderLaws)
         (mren : MarkRen) (msub : MarkSub) (mvar : MarkVar) where

  -- A cell typed once in the generic context of a closed telescope is
  -- typed at every instance of the telescope, over the full signature.
  generic-inst : ∀ {Γ′ Tel R G τ} → T (scTel? 0 Tel) → T (scTy? 0 R) →
                 openTel 0 Tel ⊢tm G ∶ opTy 0 (fresh 0 (len Tel)) R →
                 Γ′ ⊢args τ ∶ Tel →
                 Γ′ F.⊢tm G [ τ ]tm ∶ opTy 0 τ R
  generic-inst {Γ′} {Tel} {R} {G} {τ} pT pR d a =
    TR.tm (subst (Γ′ ⊢tm G [ τ ]tm ∶_) eq (tm[] closed laws mren msub mvar d s))
    where
    s = args-sub₀ closed laws mren msub mvar a pT (tm-ctx d)
    eq : (opTy 0 (fresh 0 (len Tel)) R) [ τ ]ty ≡ opTy 0 τ R
    eq = subst (λ k → (opTy 0 (fresh 0 k) R) [ τ ]ty ≡ opTy 0 τ R)
               (args-len a) (open-inst₀ τ R (args-lc a) pR)
