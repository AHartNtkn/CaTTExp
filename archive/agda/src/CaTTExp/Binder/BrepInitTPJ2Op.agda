------------------------------------------------------------------------
-- S52(b4), uni_y item (ii): opening commutes with J2.
--
-- BrepInit's J2 at sort k over a telescope D, `j2 D k ts`, reads its
-- 3m arguments σ, h, h′ off ts by position and wraps them in a fixed
-- vertical composite whose other parts (L = ∀D.X_k, π_gen, the chains
-- e, e⁻ and the generic model) depend on D only. When those parts are
-- locally closed, opening at any depth d by any τ moves through J2 to
-- its arguments:
--
--   opTm d τ (j2 D k ts) ≡ j2 D k (opSub d τ ts).
--
-- This is the opening fact for uni atoms (trB uni = j2). The local
-- closure of e, e⁻ and the generic model is a hypothesis here; at a
-- typed telescope it follows from their typings (Scoping.tm-lc).
------------------------------------------------------------------------

open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Base)
open import CaTTExp.Binder.Brep using (brep; kAll; kLeg; kCone; kConeI; pt)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPJ2Op
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  where

open Base β
open Syntax K CF
open import CaTTExp.Binder.SyntaxLemmas K CF using (lcTm-suc; lcTel-suc; lcSub-suc; opTm-lc; opTel-lc; opSub-lc; ∧T)
open CohConstruction K _==K_ ==K-sound top? shape using (comp)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI

------------------------------------------------------------------------
-- Local closure at depth 0 gives it at every depth.

lcTm-at : ∀ d t → T (lcTm? 0 t) → T (lcTm? d t)
lcTm-at zero    t p = p
lcTm-at (suc d) t p = lcTm-suc t (lcTm-at d t p)

lcTel-at : ∀ d Δ → T (lcTel? 1 Δ) → T (lcTel? (suc d) Δ)
lcTel-at zero    Δ p = p
lcTel-at (suc d) Δ p = lcTel-suc Δ (lcTel-at d Δ p)

lcSub-at : ∀ d σ → T (lcSub? 0 σ) → T (lcSub? d σ)
lcSub-at zero    σ p = p
lcSub-at (suc d) σ p = lcSub-suc σ (lcSub-at d σ p)

------------------------------------------------------------------------
-- Opening and the argument plumbing.

op-++ : ∀ d ts σ τ → opSub d ts (σ ++ₛ τ) ≡ opSub d ts σ ++ₛ opSub d ts τ
op-++ d ts σ ⟨⟩       = refl
op-++ d ts σ (τ ,ₛ t) = cong (_,ₛ opTm d ts t) (op-++ d ts σ τ)

lenₛ-op : ∀ d ts σ → lenₛ (opSub d ts σ) ≡ lenₛ σ
lenₛ-op d ts ⟨⟩       = refl
lenₛ-op d ts (σ ,ₛ _) = cong suc (lenₛ-op d ts σ)

pick-op : ∀ d τ ts i → opTm d τ (pickOr ts i BI.junk) ≡ pickOr (opSub d τ ts) i BI.junk
pick-op d τ ⟨⟩        i = refl
pick-op d τ (ts ,ₛ t) i rewrite lenₛ-op d τ ts with i ==ℕ lenₛ ts
... | true  = refl
... | false = pick-op d τ ts i

upTo-op : ∀ D d τ (f g : Nat → Tm) → (∀ i → opTm d τ (f i) ≡ g i) → ∀ n →
          opSub d τ (BI.upTo D f n) ≡ BI.upTo D g n
upTo-op D d τ f g h zero    = refl
upTo-op D d τ f g h (suc n) = cong₂ _,ₛ_ (upTo-op D d τ f g h n) (h n)

------------------------------------------------------------------------
-- J2's body with its parts as variables. Opening goes through it
-- by computation (it is coherences all the way down).

J2B : (L πg e e⁻ cσ cσ′ πσ σk hk hk′ : Tm) → Tm
J2B L πg e e⁻ cσ cσ′ πσ σk hk hk′ =
  BI.vcL L σk hk
    ( (BI.lu L σk hk , BI.idComp L σk hk)
    ∷ (BI.whisk e L L (BI.idT L) πg σk hk , comp πg (arr ⋆ L L) σk hk)
    ∷ (cσ , πσ)
    ∷ (cσ′ , comp πg (arr ⋆ L L) σk hk′)
    ∷ (BI.whisk e⁻ L L πg (BI.idT L) σk hk′ , BI.idComp L σk hk′)
    ∷ (BI.ru L σk hk′ , hk′)
    ∷ [])

J2B-op : ∀ d τ L πg e e⁻ cσ cσ′ πσ σk hk hk′ →
  opTm d τ (J2B L πg e e⁻ cσ cσ′ πσ σk hk hk′)
  ≡ J2B (opTm d τ L) (opTm d τ πg) (opTm d τ e) (opTm d τ e⁻) (opTm d τ cσ) (opTm d τ cσ′)
        (opTm d τ πσ) (opTm d τ σk) (opTm d τ hk) (opTm d τ hk′)
J2B-op d τ L πg e e⁻ cσ cσ′ πσ σk hk hk′ = refl

J2B-≡ : ∀ {L πg e e⁻ cσ cσ′ πσ σk hk hk′ L′ πg′ e′ e⁻′ cσ₁ cσ′₁ πσ′ σk′ hk₁ hk′₁} →
  L ≡ L′ → πg ≡ πg′ → e ≡ e′ → e⁻ ≡ e⁻′ → cσ ≡ cσ₁ → cσ′ ≡ cσ′₁ → πσ ≡ πσ′ →
  σk ≡ σk′ → hk ≡ hk₁ → hk′ ≡ hk′₁ →
  J2B L πg e e⁻ cσ cσ′ πσ σk hk hk′ ≡ J2B L′ πg′ e′ e⁻′ cσ₁ cσ′₁ πσ′ σk′ hk₁ hk′₁
J2B-≡ refl refl refl refl refl refl refl refl refl refl = refl

------------------------------------------------------------------------
-- J2 is J2B at its parts.

module _ (D : Ctx) (k : Nat) where
  private
    m = len D
  slice : Sub → Nat → Sub
  slice ts o = BI.upTo D (λ i → pickOr ts (o + i) BI.junk) m

  j2-eq : ∀ ts → BI.j2 D k ts ≡
    J2B (BI.allX D k) (BI.legX D k (BI.genModel D)) (BI.e D k) (BI.e⁻ D k)
        (BI.coneAt D k (BI.genModel D) (slice ts 0) (slice ts m))
        (BI.coneIAt D k (BI.genModel D) (slice ts 0) (slice ts (m + m)))
        (BI.legX D k (slice ts 0))
        (pickOr ts k BI.junk) (pickOr ts (m + k) BI.junk) (pickOr ts (m + m + k) BI.junk)
  j2-eq ts = refl

  ----------------------------------------------------------------------
  -- The opening fact.

  module _ (lcD : T (lcTel? 1 D)) (lgm : T (lcSub? 0 (BI.genModel D)))
           (le : T (lcTm? 0 (BI.e D k))) (le⁻ : T (lcTm? 0 (BI.e⁻ D k))) where

    lcθ : ∀ d → T (lcTel? (suc d) (BI.θtel D k))
    lcθ d = lcTel-at d (BI.θtel D k) (∧T lcD tt)

    op-θ : ∀ d τ → opTel (suc d) (shSub 0 τ) (BI.θtel D k) ≡ BI.θtel D k
    op-θ d τ = opTel-lc (suc d) (shSub 0 τ) (BI.θtel D k) (lcθ d)

    op-slice : ∀ d τ ts o → opSub d τ (slice ts o) ≡ slice (opSub d τ ts) o
    op-slice d τ ts o = upTo-op D d τ (λ i → pickOr ts (o + i) BI.junk) (λ i → pickOr (opSub d τ ts) (o + i) BI.junk) (λ i → pick-op d τ ts (o + i)) m

    op-gm : ∀ d τ → opSub d τ (BI.genModel D) ≡ BI.genModel D
    op-gm d τ = opSub-lc d τ (BI.genModel D) (lcSub-at d (BI.genModel D) lgm)

    -- The cone arguments gen ++ σ ++ hs.
    op-args : ∀ d τ ts o → opSub d τ ((BI.genModel D ++ₛ slice ts 0) ++ₛ slice ts o)
                         ≡ (BI.genModel D ++ₛ slice (opSub d τ ts) 0) ++ₛ slice (opSub d τ ts) o
    op-args d τ ts o =
      trans (op-++ d τ (BI.genModel D ++ₛ slice ts 0) (slice ts o))
            (cong₂ _++ₛ_ (trans (op-++ d τ (BI.genModel D) (slice ts 0))
                                (cong₂ _++ₛ_ (op-gm d τ) (op-slice d τ ts 0)))
                         (op-slice d τ ts o))

    j2-op : ∀ d τ ts → opTm d τ (BI.j2 D k ts) ≡ BI.j2 D k (opSub d τ ts)
    j2-op d τ ts =
      J2B-≡ (cong (λ Θ → bnd (old (brep kAll pt)) 0 Θ ⟨⟩) (op-θ d τ))
            (cong₂ (bnd (old (brep kLeg pt)) 0) (op-θ d τ) (op-gm d τ))
            (opTm-lc d τ (BI.e D k) (lcTm-at d (BI.e D k) le))
            (opTm-lc d τ (BI.e⁻ D k) (lcTm-at d (BI.e⁻ D k) le⁻))
            (cong₂ (bnd (old (brep kCone pt)) 0) (op-θ d τ) (op-args d τ ts m))
            (cong₂ (bnd (old (brep kConeI pt)) 0) (op-θ d τ) (op-args d τ ts (m + m)))
            (cong₂ (bnd (old (brep kLeg pt)) 0) (op-θ d τ) (op-slice d τ ts 0))
            (pick-op d τ ts k) (pick-op d τ ts (m + k)) (pick-op d τ ts (m + m + k))
