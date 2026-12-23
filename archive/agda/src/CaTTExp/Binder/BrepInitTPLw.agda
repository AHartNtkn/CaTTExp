------------------------------------------------------------------------
-- S52(b4): typing of the whisker coherence lwT 0 0 (composition of two
-- 1-cells h : x → a and c : a → b along a 0-cell) in the binder kernel,
-- for any signature, coh side condition and mark judgment whose side
-- condition accepts pure CaTT's on embedded syntax (SidePure). This is
-- the body π_j ; o of η at a sort source (CaTTExp.Binder.BrepInit's
-- bodyOf, an operation o : X_j → X_k with h = π_j), and of every other
-- place where BrepInit whiskers an operation by a leg.
--
-- The coherence's pasting context, its context formation and its type
-- are pure CaTT derivations (CaTTExp.Derived) embedded by
-- CaTTExp.Binder.PureEmbed; only the substitution is typed in Γ.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
import CaTTExp.Pure as P
import CaTTExp.Derived as Dv
open import CaTTExp.Naturality.Raw using (Filler)

module CaTTExp.Binder.BrepInitTPLw
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (mark : Signature.Ctx 𝕊 → BM.Mark → Signature.Tm 𝕊 → Bool)
  (KF : Filler)
  where

open Signature 𝕊
open import CaTTExp.Binder.TypingWith 𝕊 side mark
open import CaTTExp.Binder.PureEmbed 𝕊 side mark
import CaTTExp.Binder.Cyl 𝕊 KF as Cy

module _ (sp : SidePure) where

  -- h ; c : x → b, for h : x → a and c : a → b.
  lw0-wf : ∀ {Γ x a b h c} →
           Γ ⊢tm x ∶ ⋆ → Γ ⊢tm a ∶ ⋆ → Γ ⊢tm b ∶ ⋆ →
           Γ ⊢tm h ∶ arr ⋆ x a → Γ ⊢tm c ∶ arr ⋆ a b →
           Γ ⊢tm Cy.lwT 0 0 h x c (arr ⋆ a b) ∶ arr ⋆ x b
  lw0-wf {Γ} {x} {a} {b} {h} {c} dx da db dh dc =
    coh-wf (ps-emb₀ (Dv.LK-ps 0 0)) (ctx-emb sp (Dv.wLK 0 0)) (ty-emb sp (Dv.lK-wf 0 0))
           (sp _ _ _ _ (Dv.sideLK 0 0)) σ-wf
    where
    wΓ : Γ ⊢ctx
    wΓ = tm-ctx dx
      where
      tm-ctx : ∀ {t A} → Γ ⊢tm t ∶ A → Γ ⊢ctx
      tm-ctx (var-wf w _) = w
      tm-ctx (coh-wf _ _ _ _ s) = sub-ctx s
        where
        sub-ctx : ∀ {σ Δ} → Γ ⊢sub σ ∶ Δ → Γ ⊢ctx
        sub-ctx (⟨⟩-wf w) = w
        sub-ctx (,-wf s _ _) = sub-ctx s
      tm-ctx (cst-wf w _) = w
      tm-ctx (bnd-wf _ _ _ _ as) = args-ctx as
        where
        args-ctx : ∀ {ts Θ} → Γ ⊢args ts ∶ Θ → Γ ⊢ctx
        args-ctx (⟨⟩-a w) = w
        args-ctx (,-a s _ _) = args-ctx s
    σ-wf : Γ ⊢sub (⟨⟩ ,ₛ x ,ₛ a ,ₛ h ,ₛ b ,ₛ c) ∶ embCtx (Dv.LK 0 0)
    σ-wf = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf wΓ) dx tt) da tt) dh tt) db tt) dc tt
