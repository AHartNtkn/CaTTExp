------------------------------------------------------------------------
-- Lemma G for a nested whisker (ledger C1d, Theorem A piece A1, move
-- (c′) of notes/rc-generator.md stage 3c).
--
-- Data in Γ (RCProc.NestSub): chains τ₁ : a ⇝ v₁, τ₀ : v₁ ⇝ v,
-- x : s ⇒ t over v → w, chains τs₀ : w ⇝ w₁, τs₁ : w₁ ⇝ b, of 1-cells
-- (composites allowed). The inner whisker H₀ = H_{m₀,n₀}[θ₀],
-- θ₀ = colSub τ₀ w s t x τs₀, whiskered again by τ₁ and τs₁, is
--
--   Wθ₁ = H_{m₁,n₁}[θ₁],   θ₁ = appCh (τ₁, w₁, c⁻₀[θ₀], c⁺₀[θ₀], H₀) τs₁.
--
-- With θ = θg Γ a (pathCh τ₁ ++ pathCh τ₀) w s t x (pathCh τs₀ ++ pathCh τs₁),
-- the flat column substitution (single-edge whiskers), and Hθ = H_{M,N}[θ]
-- the flat whiskered generator,
--
--   nestE : Wθ₁ ⇄ κ̃⁻[θ] ∗₁ Hθ ∗₁ κ̃⁺[θ]
--
-- by the two coherences of RCProc.NestCoh pulled back along θ. The κ̃∓[θ]
-- are chain fillers (low cells).
------------------------------------------------------------------------
module CaTTExp.RCProc.Nest where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (idS; id-tm; sphSub)
open import CaTTExp.DerivedBoundary using (rwT; idS∘)
open import CaTTExp.GraphFillerTotal using (pathCh; ∣_∣; walkCh; walk-++; Walk)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx)
open import CaTTExp.RCProc.Column using (colCtx)
open import CaTTExp.RCProc.ColSub using (colSub; appCh)
open import CaTTExp.RCProc.Walk using (θg; θg-wf; θg-0; θg-end)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv)
open import CaTTExp.RCProc.LemmaG using (c⁻-sc; c⁺-sc)
open import CaTTExp.RCProc.NestSub using (cmC; cpC; module Defs; module Typing; module Factor)
open import CaTTExp.RCProc.NestCoh using (module NestCmp)
import CaTTExp.RCProc.Whisker as W

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a' b b' c c'} →
          a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
  cong₃ f refl refl refl = refl

  idS-incl : ∀ (ρ : Sub) n → lenₛ ρ ≡ n → idS n ∘ ρ ≡ ρ
  idS-incl ρ .(lenₛ ρ) refl = idS∘ ρ ρ (λ _ _ → refl)

  sph-sub : ∀ C θ → sphSub C ∘ θ ≡ sphSub (C [ θ ]ty)
  sph-sub ⋆           θ = refl
  sph-sub (arr C s t) θ = cong (λ X → X ,ₛ s [ θ ]tm ,ₛ t [ θ ]tm) (sph-sub C θ)

  rwT-sub : ∀ k j c C z h θ →
            rwT k j c C z h [ θ ]tm ≡ rwT k j (c [ θ ]tm) (C [ θ ]ty) (z [ θ ]tm) (h [ θ ]tm)
  rwT-sub k j c C z h θ =
    cong (λ X → coh _ _ (X ,ₛ c [ θ ]tm ,ₛ z [ θ ]tm ,ₛ h [ θ ]tm)) (sph-sub C θ)

module _ {Γ a v₁ v w w₁ b s t x m₁ m₀ n₀ n₁ τ₁ τ₀ τs₀ τs₁}
         (da : Γ ⊢tm var a ∶ ⋆)
         (sτ₁ : Γ ⊢sub τ₁ ∶ chainC m₁) (l1 : lookupₛ τ₁ 0 ≡ var a) (lv1 : lookupₛ τ₁ (vtx m₁) ≡ var v₁)
         (sτ₀ : Γ ⊢sub τ₀ ∶ chainC m₀) (l0 : lookupₛ τ₀ 0 ≡ var v₁) (lv : lookupₛ τ₀ (vtx m₀) ≡ var v)
         (dx : Γ ⊢tm var x ∶ arr (arr ⋆ (var v) (var w)) s t)
         (sτs₀ : Γ ⊢sub τs₀ ∶ chainC n₀) (lw : lookupₛ τs₀ 0 ≡ var w) (lw1 : lookupₛ τs₀ (vtx n₀) ≡ var w₁)
         (sτs₁ : Γ ⊢sub τs₁ ∶ chainC n₁) (lw1′ : lookupₛ τs₁ 0 ≡ var w₁) (lb : lookupₛ τs₁ (vtx n₁) ≡ var b) where
  open Defs τ₁ τ₀ τs₀ τs₁ m₀ n₀ using (M; N; ρN)
  open Typing sτ₁ sτ₀ sτs₀ sτs₁ using (ρN-wf; Π)
  open Factor {s = s} {t = t} {x = x} sτ₁ l1 lv1 sτ₀ l0 sτs₀ lw lw1 sτs₁ lw1′ public using (θ; θ₀; θ₁; λ′; ρ′)
  open Factor {s = s} {t = t} {x = x} sτ₁ l1 lv1 sτ₀ l0 sτs₀ lw lw1 sτs₁ lw1′ using (factor)
  open NestCmp sτ₁ sτ₀ sτs₀ sτs₁ public using (κ̃⁻; κ̃⁺; Q⇒; Q⇐)
  open NestCmp sτ₁ sτ₀ sτs₀ sτs₁ using (ιd; A_Π; c⁻′; c⁺′; c⁻₀; c⁺₀; X; H₀; Y; Bnd; Q⇒-wf; Q⇐-wf; dκ⁻; dκ⁺)

  A : Ty
  A = arr ⋆ (var a) (var b)

  c⁻θ₁ c⁺θ₁ c⁻θ c⁺θ Wθ₁ Hθ Yθ : Tm
  c⁻θ₁ = cmC m₁ n₁ [ θ₁ ]tm
  c⁺θ₁ = cpC m₁ n₁ [ θ₁ ]tm
  c⁻θ  = cmC M N [ θ ]tm
  c⁺θ  = cpC M N [ θ ]tm
  Wθ₁  = W.Col.H m₁ n₁ θ₁
  Hθ   = W.Col.H M N θ
  Yθ   = vcomp A c⁻θ₁ c⁻θ c⁺θ₁ (κ̃⁻ [ θ ]tm) (vcomp A c⁻θ c⁺θ c⁺θ₁ Hθ (κ̃⁺ [ θ ]tm))

  private
    wλ : Walk Γ a λ′ v
    wλ = walk-++ (walkCh m₁ τ₁ sτ₁ l1 lv1) (walkCh m₀ τ₀ sτ₀ l0 lv)
    wρ : Walk Γ w ρ′ b
    wρ = walk-++ (walkCh n₀ τs₀ sτs₀ lw lw1) (walkCh n₁ τs₁ sτs₁ lw1′ lb)

  θ-wf : Γ ⊢sub θ ∶ Π
  θ-wf = θg-wf da wλ dx wρ

  private
    lθ : lenₛ θ ≡ len Π
    lθ = snd (S.sub-sc closed θ-wf)

    lρ : lenₛ ρN ≡ len (colCtx m₁ n₁)
    lρ = snd (S.sub-sc closed ρN-wf)

    eA : A_Π [ θ ]ty ≡ A
    eA = cong₂ (arr ⋆) (θg-0 da wλ dx wρ) (θg-end da wλ dx wρ)

    e⁻′ : c⁻′ [ θ ]tm ≡ c⁻θ₁
    e⁻′ = trans (S.assoc-tm (cmC m₁ n₁) ρN θ (subst (λ k → S.ScTm k (cmC m₁ n₁)) (sym lρ) (c⁻-sc m₁ n₁)))
                (cong (cmC m₁ n₁ [_]tm) factor)
    e⁺′ : c⁺′ [ θ ]tm ≡ c⁺θ₁
    e⁺′ = trans (S.assoc-tm (cpC m₁ n₁) ρN θ (subst (λ k → S.ScTm k (cpC m₁ n₁)) (sym lρ) (c⁺-sc m₁ n₁)))
                (cong (cpC m₁ n₁ [_]tm) factor)

    e⁻₀ : c⁻₀ [ θ ]tm ≡ c⁻θ
    e⁻₀ = cong (_[ θ ]tm) (id-tm (len Π) (cmC M N) (c⁻-sc M N))
    e⁺₀ : c⁺₀ [ θ ]tm ≡ c⁺θ
    e⁺₀ = cong (_[ θ ]tm) (id-tm (len Π) (cpC M N) (c⁺-sc M N))

    eX : X [ θ ]tm ≡ Wθ₁
    eX = cong (W.Col.H m₁ n₁) factor

    eH : H₀ [ θ ]tm ≡ Hθ
    eH = cong (W.Col.H M N) (idS-incl θ (len Π) lθ)

    Y₂ : Tm
    Y₂ = vcomp A_Π c⁻₀ c⁺₀ c⁺′ H₀ κ̃⁺

    eY₂ : Y₂ [ θ ]tm ≡ vcomp A c⁻θ c⁺θ c⁺θ₁ Hθ (κ̃⁺ [ θ ]tm)
    eY₂ = trans (rwT-sub 1 0 H₀ (arr A_Π c⁻₀ c⁺₀) c⁺′ κ̃⁺ θ)
                (cong₃ (λ c C z → rwT 1 0 c C z (κ̃⁺ [ θ ]tm)) eH (cong₃ arr eA e⁻₀ e⁺₀) e⁺′)

    eY : Y [ θ ]tm ≡ Yθ
    eY = trans (rwT-sub 1 0 κ̃⁻ (arr A_Π c⁻′ c⁻₀) c⁺′ Y₂ θ)
               (cong₃ (λ C z h → rwT 1 0 (κ̃⁻ [ θ ]tm) C z h) (cong₃ arr eA e⁻′ e⁻₀) e⁺′ eY₂)

    eBnd : Bnd [ θ ]ty ≡ arr A c⁻θ₁ c⁺θ₁

    eBnd = cong₃ arr eA e⁻′ e⁺′

  nest⇒ : Γ ⊢tm Q⇒ θ ∶ arr (arr A c⁻θ₁ c⁺θ₁) Wθ₁ Yθ
  nest⇒ = subst (Γ ⊢tm Q⇒ θ ∶_) (cong₃ arr eBnd eX eY) (Q⇒-wf θ-wf)

  nest⇐ : Γ ⊢tm Q⇐ θ ∶ arr (arr A c⁻θ₁ c⁺θ₁) Yθ Wθ₁
  nest⇐ = subst (Γ ⊢tm Q⇐ θ ∶_) (cong₃ arr eBnd eY eX) (Q⇐-wf θ-wf)

  nestE : Eqv Γ (arr A c⁻θ₁ c⁺θ₁) Wθ₁ Yθ
  nestE = (Q⇒ θ , nest⇒) , (Q⇐ θ , nest⇐)

  -- The two outer factors of Yθ.
  κ̃⁻-wf : Γ ⊢tm κ̃⁻ [ θ ]tm ∶ arr A c⁻θ₁ c⁻θ
  κ̃⁻-wf = subst (Γ ⊢tm κ̃⁻ [ θ ]tm ∶_) (cong₃ arr eA e⁻′ e⁻₀) (S.tm[] closed dκ⁻ θ-wf)

  κ̃⁺-wf : Γ ⊢tm κ̃⁺ [ θ ]tm ∶ arr A c⁺θ c⁺θ₁
  κ̃⁺-wf = subst (Γ ⊢tm κ̃⁺ [ θ ]tm ∶_) (cong₃ arr eA e⁺₀ e⁺′) (S.tm[] closed dκ⁺ θ-wf)
