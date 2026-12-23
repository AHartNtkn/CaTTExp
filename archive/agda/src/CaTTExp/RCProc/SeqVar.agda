------------------------------------------------------------------------
-- Sequentialization of a 2-variable (ledger C1d, Theorem A piece A1,
-- case (S1) of notes/rc-generator.md's stage 3c plan).
--
-- A 2-variable x : s ⇒ t over a → w, with path s ≡ Ps and
-- path t ≡ Pt, is connected both ways to its normal form
--
--   NF = κ(s, Bs) ∗₁ e_x ∗₁ κ(Bt, t)        Bs = B Γ a Ps, Bt = B Γ a Pt
--
-- where e_x is the whiskered-generator cell of ([], x, []) (RCProc.Eg)
-- and the κ's are chain fillers (`seqVar`).
--
-- Proof. Over the 2-disc D = colCtx 0 0 = (x₀, y₀, f, g, Z : f ⇒ g),
-- Z and κ̃(f, c⁻) ∗₁ H ∗₁ κ̃(c⁺, g) are parallel and full (H the unary
-- column coherence), so `FullE.fullE` connects them; both are typed
-- and checked full by evaluation. Pull back along
-- θ = (a, w, s, t, x) = θ_g. What separates the result from NF is
-- κ̃(f, c⁻)[θ] against κ(s, Bs) ∗₁ κ₁ (and the same on the right),
-- low parallel 2-cells (`cancelE`), and reassociation (`assocE`).
------------------------------------------------------------------------
module CaTTExp.RCProc.SeqVar where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (idS; tm-ty; sphSub; dskSub)
open import CaTTExp.DerivedBoundary using (rwT; idS∘; dim[])
open import CaTTExp.GraphFillerTotal using (path; ∣_∣; Walk; nil; walk; fill₁; total)
open import CaTTExp.GraphFillerTotal.Higher using (Graph)
open import CaTTExp.GraphFillerTotal.Chains using (chainC)
open import CaTTExp.PsRaiseCongr using (c⁻; c⁺)
open import CaTTExp.RCProc.Column using (colCtx; flagAt; leaves)
open import CaTTExp.RCProc.Path1 using (B; B-wf)
open import CaTTExp.RCProc.Eg using (vcomp; eg; module EgTm; eg-wf; eg-κ₁-wf; eg-H-wf; eg-κ₂-wf; path-B)
open import CaTTExp.RCProc.Glue3 using (LowT; low-coh; low-vcomp; graph-chain)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv; _⊙_; symE; substE; congLE; congRE; assocE; cancelE; vc-wf)
open import CaTTExp.RCProc.FullE using (fullE; Full)
import CaTTExp.RCProc.Whisker as W

------------------------------------------------------------------------
-- Substitution commutes with vertical composition.

sph-∘ : ∀ C σ → sphSub C ∘ σ ≡ sphSub (C [ σ ]ty)
sph-∘ ⋆           σ = refl
sph-∘ (arr C s t) σ rewrite sph-∘ C σ = refl

rwT-[] : ∀ k j c C z h σ → rwT k j c C z h [ σ ]tm ≡ rwT k j (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
rwT-[] k j c C z h σ rewrite sph-∘ C σ = refl

vcomp-[] : ∀ A t s u c h σ →
           vcomp A t s u c h [ σ ]tm ≡ vcomp (A [ σ ]ty) (t [ σ ]tm) (s [ σ ]tm) (u [ σ ]tm) (c [ σ ]tm) (h [ σ ]tm)
vcomp-[] A t s u c h σ rewrite rwT-[] (dim A) 0 c (arr A t s) u h σ | dim[] A σ = refl

------------------------------------------------------------------------
-- The comparison over the 2-disc.

D : Ctx
D = colCtx 0 0

A₀ : Ty
A₀ = arr ⋆ (var 0) (var 1)

cmD cpD HD K₁D K₂D vD : Tm
cmD = c⁻ (flagAt 0) (node []) (leaves 0) ⋆ (var 0) (var 1)
cpD = c⁺ (flagAt 0) (node []) (leaves 0) ⋆ (var 0) (var 1)
HD  = W.Col.H 0 0 (idS 5)
K₁D = fill₁ D (var 2) cmD A₀
K₂D = fill₁ D cpD (var 3) A₀
vD  = vcomp A₀ (var 2) cmD (var 3) K₁D (vcomp A₀ cmD cpD (var 3) HD K₂D)


private
  dZ  = snd (from-just (infer D (var 4)))
  dvD = snd (from-just (infer D vD))
  dK₁ = snd (from-just (infer D K₁D))
  dK₂ = snd (from-just (infer D K₂D))
  D-ps = from-just (checkPs D)
  D-wf = from-just (checkCtx D)

  fZ : T (Full D (var 4) (arr A₀ (var 2) (var 3)))
  fZ = tt
  fv : T (Full D vD (arr A₀ (var 2) (var 3)))
  fv = tt

------------------------------------------------------------------------
-- The lemma.

private
  ++-[] : ∀ {X : Set} (xs : List X) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (y ∷ ys) = cong (y ∷_) (++-[] ys)

  tm-ctx′ : ∀ {Γ u X} → Γ ⊢tm u ∶ X → Γ ⊢ctx
  tm-ctx′ (var-wf w _)       = w
  tm-ctx′ (coh-wf _ _ _ _ s) = S.sub-ctx closed s
  tm-ctx′ (cst-wf {()} _ _)

module _ {Γ a w s t x} (da : Γ ⊢tm var a ∶ ⋆)
         (dx : Γ ⊢tm var x ∶ arr (arr ⋆ (var a) (var w)) s t)
         {Ps Pt} (ps : path s ≡ Ps) (pt : path t ≡ Pt) where
  open EgTm Γ a [] w s t x [] w Ps Pt hiding (eg)

  private
    tys : Σ (Γ ⊢tm s ∶ A) λ _ → Γ ⊢tm t ∶ A
    tys with tm-ty dx
    ... | arr-wf ds dt = ds , dt
    ds = fst tys
    dt = snd tys

    dw : Γ ⊢tm var w ∶ ⋆
    dw with tm-ty ds
    ... | arr-wf _ d = d

    sθ : Γ ⊢sub θ ∶ D
    sθ = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx′ da)) da) dw) ds) dt) dx

    dκ₁ = eg-κ₁-wf da nil dx nil ps pt
    dH  = eg-H-wf  da nil dx nil ps pt
    dκ₂ = eg-κ₂-wf da nil dx nil ps pt

    dBs : Γ ⊢tm Bs ∶ A
    dBs with tm-ty dκ₁
    ... | arr-wf d _ = d
    dBt : Γ ⊢tm Bt ∶ A
    dBt with tm-ty dκ₂
    ... | arr-wf _ d = d

    psB : path s ≡ path Bs
    psB = trans (trans ps (sym (++-[] Ps))) (sym (path-B Γ a (Ps ++ [])))
    ptB : path Bt ≡ path t
    ptB = trans (path-B Γ a (Pt ++ [])) (trans (++-[] Pt) (sym pt))

  κs κt : Tm
  κs = fill₁ Γ s Bs A
  κt = fill₁ Γ Bt t A

  -- The normal form of x.
  NF : Tm
  NF = vcomp A s Bs t κs (vcomp A Bs Bt t (eg Γ a [] w s t x [] w Ps Pt) κt)

  -- The two outer fillers, typed.
  dκs : Γ ⊢tm κs ∶ arr A s Bs
  dκs = total ds dBs psB
  dκt : Γ ⊢tm κt ∶ arr A Bt t
  dκt = total dBt dt ptB

  private
    K₁ K₂ : Tm
    K₁ = K₁D [ θ ]tm
    K₂ = K₂D [ θ ]tm

    Hθ-eq : HD [ θ ]tm ≡ Hθ
    Hθ-eq = cong (coh _ _) (idS∘ θ θ (λ _ _ → refl))

    vD-eq : vD [ θ ]tm ≡ vcomp A s c⁻θ t K₁ (vcomp A c⁻θ c⁺θ t Hθ K₂)
    vD-eq = trans (vcomp-[] A₀ (var 2) cmD (var 3) K₁D (vcomp A₀ cmD cpD (var 3) HD K₂D) θ)
                  (cong (vcomp A s c⁻θ t K₁) (trans (vcomp-[] A₀ cmD cpD (var 3) HD K₂D θ)
                                                    (cong (λ h → vcomp A c⁻θ c⁺θ t h K₂) Hθ-eq)))

    dK₁θ : Γ ⊢tm K₁ ∶ arr A s c⁻θ
    dK₁θ = S.tm[] closed dK₁ sθ
    dK₂θ : Γ ⊢tm K₂ ∶ arr A c⁺θ t
    dK₂θ = S.tm[] closed dK₂ sθ

    step₁ : Eqv Γ (arr A s t) (var x) (vcomp A s c⁻θ t K₁ (vcomp A c⁻θ c⁺θ t Hθ K₂))
    step₁ = substE refl vD-eq (fullE D-ps D-wf dZ dvD fZ fv sθ)

    c₁ : Eqv Γ (arr A s c⁻θ) K₁ (vcomp A s Bs c⁻θ κs κ₁)
    c₁ = cancelE dK₁θ (vc-wf dκs dκ₁) (low-coh dK₁θ (graph-chain 1))
                 (low-vcomp dκs dκ₁ (low-coh dκs (graph-chain ∣ path s ∣)) (low-coh dκ₁ (graph-chain ∣ path Bs ∣)))
    c₂ : Eqv Γ (arr A c⁺θ t) K₂ (vcomp A c⁺θ Bt t κ₂ κt)
    c₂ = cancelE dK₂θ (vc-wf dκ₂ dκt) (low-coh dK₂θ (graph-chain ∣ path cpD ∣))
                 (low-vcomp dκ₂ dκt (low-coh dκ₂ (graph-chain ∣ path c⁺θ ∣)) (low-coh dκt (graph-chain ∣ path Bt ∣)))

    dHK₂ = vc-wf dH dK₂θ
    dκ₂t = vc-wf dκ₂ dκt
    dHκ₂ = vc-wf dH dκ₂

  seqVar : Eqv Γ (arr A s t) (var x) NF
  seqVar =
    step₁ ⊙
    congLE dHK₂ c₁ ⊙
    congRE (vc-wf dκs dκ₁) (congRE dH c₂) ⊙
    assocE dκs dκ₁ (vc-wf dH dκ₂t) ⊙
    congRE dκs (congRE dκ₁ (symE (assocE dH dκ₂ dκt)) ⊙ symE (assocE dκ₁ dHκ₂ dκt))
