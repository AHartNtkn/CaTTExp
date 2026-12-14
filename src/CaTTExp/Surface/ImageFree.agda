------------------------------------------------------------------------
-- Images of CaTT terms in the free algebra F_P(Γ) of an all-degree
-- presentation P (CaTTExp.Uniform.FreeAll), in every degree.
--
-- The uniform kernel interprets a coherence by the value its side
-- condition provides, transported along its substitution (spec/02
-- §2.2, "Interpretation of the coherence"; requirement 5):
--
--   ⟦var i⟧ρ               = ρ(i)
--   ⟦coh Δ (t →_A u) σ⟧ρ   = θ ⊛ val Δ A t u,   θ = ⟦σ⟧ρ (as a map on generators)
--
-- where `val Δ A t u` is a cell of F_P(Δ) on the generators of Δ (a
-- module parameter: the head valuation of whatever layer decides the
-- side condition, e.g. the forced lift of spec §2.2), and θ ⊛ replaces
-- each generator i by θ(i).
--
-- Contents:
--   * substitution and weakening of images (as in Surface.Image);
--   * the generators of a context Γ (`genSet Γ`: variable i of type
--     t →_A u is a generator of dimension dim A + 1 with faces ⟦t⟧, ⟦u⟧)
--     and the generic environment η Γ, which is good with no hypothesis
--     (`GoodEnv-η`);
--   * soundness: if every accepted head's value is a cell of F_P(Δ) (using
--     only Δ's generators) with the boundary its type prescribes (`ValSound`), then every
--     well-typed term t : A over Γ has an image that is a cell of
--     F_P(Γ) with the boundary A prescribes (`Sound.sound-tm`). The
--     step from heads to their instances is requirement 5
--     (FreeAll.Subst), so the only hypothesis is about heads over their
--     own pasting contexts.
--
-- Nothing here decides equality in F_P: Good, Bd and ≐ are inductive
-- evidence.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
import CaTTExp.Subst as SubstM
open import CaTTExp.Uniform.FreeAll hiding (Sub; sub)

module CaTTExp.Surface.ImageFree
  (side : Ctx → Ty → Tm → Tm → Bool)
  (closedS : SubstM.Closed ∅ side)
  (P : Pres)
  (val : Ctx → Ty → Tm → Tm → FTm)
  where

open import CaTTExp.TypingWith ∅ side
import CaTTExp.Subst ∅ side as Sb
open Sb using (ScTy; ScTm; ScSub)
open import CaTTExp.Weakening ∅ side using (wk-ty)

------------------------------------------------------------------------
-- Arithmetic.

private
  ==-refl : ∀ n → (n ==ℕ n) ≡ true
  ==-refl zero    = refl
  ==-refl (suc n) = ==-refl n

  ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡ a b p = ==ℕ-sound a b (subst T (sym p) tt)

  <→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢ zero    (suc n) _ = refl
  <→≢ (suc i) (suc n) p = <→≢ i n p

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) zero    p _ = ⊥-elim (z a p)
    where
    z : ∀ a → T (suc a <ℕ 1) → ⊥
    z zero    ()
    z (suc a) ()
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

  just-inj : ∀ {x y : Ty} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
  suc-inj refl = refl

lookup-wf : ∀ {Γ i A} → Γ ⊢ctx → lookup Γ i ≡ just A → Γ ⊢ty A
lookup-wf {Γ ▸ B} {i} (▸-wf w b) eq with i ==ℕ len Γ
... | true  = subst (λ X → (Γ ▸ B) ⊢ty X) (just-inj eq) (wk-ty b (▸-wf w b))
... | false = wk-ty (lookup-wf w eq) (▸-wf w b)

------------------------------------------------------------------------
-- Environments.

data Env : Set where
  []ₑ  : Env
  _,ₑ_ : Env → FTm → Env

lenₑ : Env → Nat
lenₑ []ₑ      = 0
lenₑ (ρ ,ₑ _) = suc (lenₑ ρ)

lookupₑ : Env → Nat → FTm
lookupₑ []ₑ      i = gen 0 0
lookupₑ (ρ ,ₑ X) i = if i ==ℕ lenₑ ρ then X else lookupₑ ρ i

mapₑ : (FTm → FTm) → Env → Env
mapₑ f []ₑ      = []ₑ
mapₑ f (ρ ,ₑ X) = mapₑ f ρ ,ₑ f X

lenₑ-map : ∀ f ρ → lenₑ (mapₑ f ρ) ≡ lenₑ ρ
lenₑ-map f []ₑ      = refl
lenₑ-map f (ρ ,ₑ X) = cong suc (lenₑ-map f ρ)

lookupₑ-map : ∀ f ρ i → T (i <ℕ lenₑ ρ) → lookupₑ (mapₑ f ρ) i ≡ f (lookupₑ ρ i)
lookupₑ-map f (ρ ,ₑ X) i p rewrite lenₑ-map f ρ with i ==ℕ lenₑ ρ in e
... | true  = refl
... | false = lookupₑ-map f ρ i (<suc-≢ i (lenₑ ρ) p e)

------------------------------------------------------------------------
-- The interpretation.

valW : Ctx → Ty → FTm
valW Δ ⋆           = gen 0 0
valW Δ (arr A t u) = val Δ A t u

mutual
  ⟦_⟧ : Tm → Env → FTm
  ⟦ var i ⟧               ρ = lookupₑ ρ i
  ⟦ coh Δ ⋆ σ ⟧           ρ = gen 0 0
  ⟦ coh Δ (arr A t u) σ ⟧ ρ = lookupₑ (⟦ σ ⟧ₛ ρ) ⊛ val Δ A t u
  ⟦ cst () ⟧              ρ

  ⟦_⟧ₛ : Sub → Env → Env
  ⟦ ⟨⟩ ⟧ₛ     ρ = []ₑ
  ⟦ σ ,ₛ t ⟧ₛ ρ = ⟦ σ ⟧ₛ ρ ,ₑ ⟦ t ⟧ ρ

------------------------------------------------------------------------
-- Lookup and substitution.

lenₑ-⟦⟧ₛ : ∀ σ ρ → lenₑ (⟦ σ ⟧ₛ ρ) ≡ lenₛ σ
lenₑ-⟦⟧ₛ ⟨⟩       ρ = refl
lenₑ-⟦⟧ₛ (σ ,ₛ t) ρ = cong suc (lenₑ-⟦⟧ₛ σ ρ)

lookup-⟦⟧ₛ : ∀ σ ρ i → T (i <ℕ lenₛ σ) → lookupₑ (⟦ σ ⟧ₛ ρ) i ≡ ⟦ lookupₛ σ i ⟧ ρ
lookup-⟦⟧ₛ (σ ,ₛ t) ρ i p rewrite lenₑ-⟦⟧ₛ σ ρ with i ==ℕ lenₛ σ in e
... | true  = refl
... | false = lookup-⟦⟧ₛ σ ρ i (<suc-≢ i (lenₛ σ) p e)

coh-env : ∀ Δ A σ ρ σ′ ρ′ → ⟦ σ ⟧ₛ ρ ≡ ⟦ σ′ ⟧ₛ ρ′ → ⟦ coh Δ A σ ⟧ ρ ≡ ⟦ coh Δ A σ′ ⟧ ρ′
coh-env Δ ⋆           σ ρ σ′ ρ′ p = refl
coh-env Δ (arr A t u) σ ρ σ′ ρ′ p rewrite p = refl

-- a coherence over an arrow type is its value transported
img-coh : ∀ Δ A σ ρ → (∃ λ B → ∃ λ t → ∃ λ u → A ≡ arr B t u) →
          ⟦ coh Δ A σ ⟧ ρ ≡ lookupₑ (⟦ σ ⟧ₛ ρ) ⊛ valW Δ A
img-coh Δ .(arr B t u) σ ρ (B , t , u , refl) = refl

mutual
  ⟦⟧-[] : ∀ t σ ρ → ScTm (lenₛ σ) t → ⟦ t [ σ ]tm ⟧ ρ ≡ ⟦ t ⟧ (⟦ σ ⟧ₛ ρ)
  ⟦⟧-[] (var i)     σ ρ p = sym (lookup-⟦⟧ₛ σ ρ i p)
  ⟦⟧-[] (coh Δ A τ) σ ρ p = coh-env Δ A (τ ∘ σ) ρ τ (⟦ σ ⟧ₛ ρ) (⟦⟧ₛ-∘ τ σ ρ p)
  ⟦⟧-[] (cst ())    σ ρ _

  ⟦⟧ₛ-∘ : ∀ τ σ ρ → ScSub (lenₛ σ) τ → ⟦ τ ∘ σ ⟧ₛ ρ ≡ ⟦ τ ⟧ₛ (⟦ σ ⟧ₛ ρ)
  ⟦⟧ₛ-∘ ⟨⟩       σ ρ _       = refl
  ⟦⟧ₛ-∘ (τ ,ₛ t) σ ρ (p , q) = cong₂ _,ₑ_ (⟦⟧ₛ-∘ τ σ ρ p) (⟦⟧-[] t σ ρ q)

-- Images depend only on the entries below the scope.
mutual
  ⟦⟧-ext : ∀ t ρ ρ′ m → (∀ i → T (i <ℕ m) → lookupₑ ρ i ≡ lookupₑ ρ′ i) → ScTm m t → ⟦ t ⟧ ρ ≡ ⟦ t ⟧ ρ′
  ⟦⟧-ext (var i)     ρ ρ′ m e p = e i p
  ⟦⟧-ext (coh Δ A σ) ρ ρ′ m e p = coh-env Δ A σ ρ σ ρ′ (⟦⟧ₛ-ext σ ρ ρ′ m e p)
  ⟦⟧-ext (cst ())    ρ ρ′ m e p

  ⟦⟧ₛ-ext : ∀ σ ρ ρ′ m → (∀ i → T (i <ℕ m) → lookupₑ ρ i ≡ lookupₑ ρ′ i) → ScSub m σ → ⟦ σ ⟧ₛ ρ ≡ ⟦ σ ⟧ₛ ρ′
  ⟦⟧ₛ-ext ⟨⟩       ρ ρ′ m e _       = refl
  ⟦⟧ₛ-ext (σ ,ₛ t) ρ ρ′ m e (p , q) = cong₂ _,ₑ_ (⟦⟧ₛ-ext σ ρ ρ′ m e p) (⟦⟧-ext t ρ ρ′ m e q)

------------------------------------------------------------------------
-- Weakening.

mutual
  ⟦⟧-wk : ∀ t ρ X → ScTm (lenₑ ρ) t → ⟦ t ⟧ (ρ ,ₑ X) ≡ ⟦ t ⟧ ρ
  ⟦⟧-wk (var i)     ρ X p rewrite <→≢ i (lenₑ ρ) p = refl
  ⟦⟧-wk (coh Δ A σ) ρ X p = coh-env Δ A σ (ρ ,ₑ X) σ ρ (⟦⟧ₛ-wk σ ρ X p)
  ⟦⟧-wk (cst ())    ρ X _

  ⟦⟧ₛ-wk : ∀ σ ρ X → ScSub (lenₑ ρ) σ → ⟦ σ ⟧ₛ (ρ ,ₑ X) ≡ ⟦ σ ⟧ₛ ρ
  ⟦⟧ₛ-wk ⟨⟩       ρ X _       = refl
  ⟦⟧ₛ-wk (σ ,ₛ t) ρ X (p , q) = cong₂ _,ₑ_ (⟦⟧ₛ-wk σ ρ X p) (⟦⟧-wk t ρ X q)

------------------------------------------------------------------------
-- The generic environment and the generators of a context.

η : Ctx → Env
η ε       = []ₑ
η (Γ ▸ A) = η Γ ,ₑ gen (dim A) (len Γ)

lenₑ-η : ∀ Γ → lenₑ (η Γ) ≡ len Γ
lenₑ-η ε       = refl
lenₑ-η (Γ ▸ A) = cong suc (lenₑ-η Γ)

lookup-η : ∀ Γ i A → lookup Γ i ≡ just A → lookupₑ (η Γ) i ≡ gen (dim A) i
lookup-η ε       i A ()
lookup-η (Γ ▸ B) i A e rewrite lenₑ-η Γ with i ==ℕ len Γ in q
... | true  rewrite ==→≡ i (len Γ) q | just-inj e = refl
... | false = lookup-η Γ i A e

-- every entry below len Γ is a generator with its own index
lookup-η-lt : ∀ Γ i → T (i <ℕ len Γ) → ∃ λ d → lookupₑ (η Γ) i ≡ gen d i
lookup-η-lt (Γ ▸ B) i p rewrite lenₑ-η Γ with i ==ℕ len Γ in q
... | true  rewrite ==→≡ i (len Γ) q = dim B , refl
... | false = lookup-η-lt Γ i (<suc-≢ i (len Γ) p q)

srcI tgtI : Maybe Ty → Env → FTm
srcI (just (arr A s u)) ρ = ⟦ s ⟧ ρ
srcI _                  ρ = gen 0 0
tgtI (just (arr A s u)) ρ = ⟦ u ⟧ ρ
tgtI _                  ρ = gen 0 0

genSet : Ctx → GenSet
genSet Γ = record
  { G  = λ d i → Σ Ty λ A → (lookup Γ i ≡ just A) × (dim A ≡ d)
  ; gs = λ i → srcI (lookup Γ i) (η Γ)
  ; gt = λ i → tgtI (lookup Γ i) (η Γ)
  }

------------------------------------------------------------------------
-- Cells with prescribed boundaries, in the free algebra on any
-- generators.

dim-[] : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-[] ⋆           σ = refl
dim-[] (arr A t u) σ = cong suc (dim-[] A σ)

module Judg (GS : GenSet) where
  open Free P GS

  -- X has the boundary the type prescribes
  Bd : FTm → Ty → Env → Set
  Bd X ⋆           ρ = ⊤
  Bd X (arr A t u) ρ = (sF (suc (dim A)) X ≐ ⟦ t ⟧ ρ) × (tF (suc (dim A)) X ≐ ⟦ u ⟧ ρ)

  -- X is a cell of the dimension and boundary the type prescribes
  Good : FTm → Ty → Env → Set
  Good X A ρ = Typed X × (dimF X ≡ dim A) × Bd X A ρ

  GoodEnv : Env → Ctx → Set
  GoodEnv ρ Γ = ∀ i A → lookup Γ i ≡ just A → Good (lookupₑ ρ i) A ρ

  Bd-[]→ : ∀ X A σ ρ → ScTy (lenₛ σ) A → Bd X (A [ σ ]ty) ρ → Bd X A (⟦ σ ⟧ₛ ρ)
  Bd-[]→ X ⋆           σ ρ _ b = b
  Bd-[]→ X (arr A t u) σ ρ (_ , p , q) (b₁ , b₂)
    rewrite ⟦⟧-[] t σ ρ p | ⟦⟧-[] u σ ρ q | dim-[] A σ = b₁ , b₂

  Bd-[]← : ∀ X A σ ρ → ScTy (lenₛ σ) A → Bd X A (⟦ σ ⟧ₛ ρ) → Bd X (A [ σ ]ty) ρ
  Bd-[]← X ⋆           σ ρ _ b = b
  Bd-[]← X (arr A t u) σ ρ (_ , p , q) (b₁ , b₂)
    rewrite ⟦⟧-[] t σ ρ p | ⟦⟧-[] u σ ρ q | dim-[] A σ = b₁ , b₂

  Good-[]→ : ∀ X A σ ρ → ScTy (lenₛ σ) A → Good X (A [ σ ]ty) ρ → Good X A (⟦ σ ⟧ₛ ρ)
  Good-[]→ X A σ ρ sc (d , e , b) = d , trans e (dim-[] A σ) , Bd-[]→ X A σ ρ sc b

  Good-[]← : ∀ X A σ ρ → ScTy (lenₛ σ) A → Good X A (⟦ σ ⟧ₛ ρ) → Good X (A [ σ ]ty) ρ
  Good-[]← X A σ ρ sc (d , e , b) = d , trans e (sym (dim-[] A σ)) , Bd-[]← X A σ ρ sc b

  Bd-wk : ∀ Y A ρ X → ScTy (lenₑ ρ) A → Bd Y A ρ → Bd Y A (ρ ,ₑ X)
  Bd-wk Y ⋆           ρ X _ b = b
  Bd-wk Y (arr A t u) ρ X (_ , p , q) (b₁ , b₂)
    rewrite ⟦⟧-wk t ρ X p | ⟦⟧-wk u ρ X q = b₁ , b₂

  Good-wk : ∀ Y A ρ X → ScTy (lenₑ ρ) A → Good Y A ρ → Good Y A (ρ ,ₑ X)
  Good-wk Y A ρ X sc (d , e , b) = d , e , Bd-wk Y A ρ X sc b

  private
    lookupₑ-top : ∀ ρ X n → lenₑ ρ ≡ n → lookupₑ (ρ ,ₑ X) n ≡ X
    lookupₑ-top ρ X n refl rewrite ==-refl (lenₑ ρ) = refl

    lookupₑ-skip : ∀ ρ X v → (v ==ℕ lenₑ ρ) ≡ false → lookupₑ (ρ ,ₑ X) v ≡ lookupₑ ρ v
    lookupₑ-skip ρ X v e rewrite e = refl

    lookup-skip : ∀ Δ B v → (v ==ℕ len Δ) ≡ false → lookup (Δ ▸ B) v ≡ lookup Δ v
    lookup-skip Δ B v e rewrite e = refl

    lookup-top : ∀ Δ B → lookup (Δ ▸ B) (len Δ) ≡ just B
    lookup-top Δ B rewrite ==-refl (len Δ) = refl

  GoodEnv-▸ : ∀ {Δ B ρ X} → Δ ⊢ctx → Δ ⊢ty B → lenₑ ρ ≡ len Δ →
              GoodEnv ρ Δ → Good X B ρ → GoodEnv (ρ ,ₑ X) (Δ ▸ B)
  GoodEnv-▸ {Δ} {B} {ρ} {X} wΔ bB lρ IH gX v A eq = split (v ==ℕ len Δ) refl
    where
    split : ∀ b → (v ==ℕ len Δ) ≡ b → Good (lookupₑ (ρ ,ₑ X) v) A (ρ ,ₑ X)
    split true e with ==→≡ v (len Δ) e
    ... | refl with just-inj (trans (sym eq) (lookup-top Δ B))
    ...   | refl =
      subst (λ Y → Good Y B (ρ ,ₑ X)) (sym (lookupₑ-top ρ X (len Δ) lρ))
        (Good-wk X B ρ X (subst (λ m → ScTy m B) (sym lρ) (Sb.ty-sc closedS bB)) gX)
    split false e =
      let eqΔ = trans (sym (lookup-skip Δ B v e)) eq
          (_ , sc) = Sb.ctx-lookup closedS wΔ eqΔ
      in subst (λ Y → Good Y A (ρ ,ₑ X))
           (sym (lookupₑ-skip ρ X v (trans (cong (v ==ℕ_) lρ) e)))
           (Good-wk (lookupₑ ρ v) A ρ X (subst (λ m → ScTy m A) (sym lρ) sc) (IH v A eqΔ))

------------------------------------------------------------------------
-- The generic environment is good, with no hypothesis.

GoodEnv-η : ∀ Γ → Judg.GoodEnv (genSet Γ) (η Γ) Γ
GoodEnv-η Γ i A eq rewrite lookup-η Γ i A eq = Free.t-gen (A , eq , refl) , refl , bd A eq
  where
  open Free P (genSet Γ)
  bd : ∀ A → lookup Γ i ≡ just A → Judg.Bd (genSet Γ) (gen (dim A) i) A (η Γ)
  bd ⋆           e = tt
  bd (arr B s u) e =
    subst (λ m → sF (suc (dim B)) (gen (suc (dim B)) i) ≐ srcI m (η Γ)) e (≐-gsrc (arr B s u , e , refl)) ,
    subst (λ m → tF (suc (dim B)) (gen (suc (dim B)) i) ≐ tgtI m (η Γ)) e (≐-gtgt (arr B s u , e , refl))

------------------------------------------------------------------------
-- The hypothesis on heads, and soundness.

-- Every accepted head's value is a cell of F_P(Δ) on Δ's generators,
-- with the boundary its type prescribes.
ValSound : Set
ValSound = ∀ {Δ A t u} → Δ ⊢ps → Δ ⊢ctx → Δ ⊢ty arr A t u → T (side Δ A t u) →
           Judg.Good (genSet Δ) (val Δ A t u) (arr A t u) (η Δ) × GensBelow (len Δ) (val Δ A t u)

module Sound (nv : OpsNV P) (vs : ValSound) where

  private
    tm-ctx : ∀ {Γ t A} → Γ ⊢tm t ∶ A → Γ ⊢ctx
    tm-ctx (var-wf w _)       = w
    tm-ctx (coh-wf _ _ _ _ s) = Sb.sub-ctx closedS s
    tm-ctx (cst-wf {()} _ _)

  -- Transporting along a map of generators commutes with images.
  mutual
    ⊛-img : ∀ {Γ t A} → Γ ⊢tm t ∶ A → ∀ θ E → lenₑ E ≡ len Γ → θ ⊛ ⟦ t ⟧ E ≡ ⟦ t ⟧ (mapₑ (θ ⊛_) E)
    ⊛-img (var-wf {i} w eq) θ E l =
      sym (lookupₑ-map (θ ⊛_) E i (subst (λ m → T (i <ℕ m)) (sym l) (fst (Sb.ctx-lookup closedS w eq))))
    ⊛-img (coh-wf {Δ = Δ} {A = B} {t = s} {u = u} {σ = σ} pΔ wΔ wA sd sσ) θ E l =
      trans (⊛-⊛ θ (lookupₑ (⟦ σ ⟧ₛ E)) (val Δ B s u))
     (trans (⊛-ext (λ i p → sym (lookupₑ-map (θ ⊛_) (⟦ σ ⟧ₛ E) i
                                   (subst (λ m → T (i <ℕ m)) (sym lF) p)))
                   (snd (vs pΔ wΔ wA sd)))
            (cong (λ F → lookupₑ F ⊛ val Δ B s u) (⊛-imgₛ sσ θ E l)))
      where
      lF : lenₑ (⟦ σ ⟧ₛ E) ≡ len Δ
      lF = trans (lenₑ-⟦⟧ₛ σ E) (snd (Sb.sub-sc closedS sσ))
    ⊛-img (cst-wf {()} _ _) θ E l

    ⊛-imgₛ : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → ∀ θ E → lenₑ E ≡ len Γ → mapₑ (θ ⊛_) (⟦ σ ⟧ₛ E) ≡ ⟦ σ ⟧ₛ (mapₑ (θ ⊛_) E)
    ⊛-imgₛ (⟨⟩-wf _)   θ E l = refl
    ⊛-imgₛ (,-wf sσ dt) θ E l = cong₂ _,ₑ_ (⊛-imgₛ sσ θ E l) (⊛-img dt θ E l)

  -- Transporting a boundary image of Δ along an environment of Γ.
  transp : ∀ {Δ s B} → Δ ⊢tm s ∶ B → ∀ ρ → lookupₑ ρ ⊛ ⟦ s ⟧ (η Δ) ≡ ⟦ s ⟧ ρ
  transp {Δ} {s} ds ρ =
    trans (⊛-img ds (lookupₑ ρ) (η Δ) (lenₑ-η Δ))
          (⟦⟧-ext s (mapₑ (lookupₑ ρ ⊛_) (η Δ)) ρ (len Δ) agree (Sb.tm-sc closedS ds))
    where
    agree : ∀ i → T (i <ℕ len Δ) → lookupₑ (mapₑ (lookupₑ ρ ⊛_) (η Δ)) i ≡ lookupₑ ρ i
    agree i p with lookup-η-lt Δ i p
    ... | d , e = trans (lookupₑ-map (lookupₑ ρ ⊛_) (η Δ) i (subst (λ m → T (i <ℕ m)) (sym (lenₑ-η Δ)) p))
                        (cong (lookupₑ ρ ⊛_) e)

  module _ (GS : GenSet) where
    open Free P GS
    open Judg GS

    -- an accepted head, in any good environment
    head-good : ∀ {Δ A t u ρ} → Δ ⊢ps → (wΔ : Δ ⊢ctx) → Δ ⊢ty arr A t u → T (side Δ A t u) →
                GoodEnv ρ Δ → Good (lookupₑ ρ ⊛ val Δ A t u) (arr A t u) ρ
    head-good {Δ} {A} {t} {u} {ρ} pΔ wΔ (arr-wf dt du) sd gρ =
      Sθ.typed⊛ (fst gv) , trans (Sθ.dim⊛ (fst gv)) (fst (snd gv)) ,
      subst (sF (suc (dim A)) (θ ⊛ val Δ A t u) ≐_) (transp dt ρ) (Sθ.≐⊛ (fst (snd (snd gv)))) ,
      subst (tF (suc (dim A)) (θ ⊛ val Δ A t u) ≐_) (transp du ρ) (Sθ.≐⊛ (snd (snd (snd gv))))
      where
      θ = lookupₑ ρ
      gv = fst (vs pΔ wΔ (arr-wf dt du) sd)
      θ-src : ∀ {n i} → GenSet.G (genSet Δ) (suc n) i → sF (suc n) (θ i) ≐ θ ⊛ GenSet.gs (genSet Δ) i
      θ-src {n} {i} (⋆ , eq , ())
      θ-src {n} {i} (arr B s v , eq , de) with lookup-wf wΔ eq | snd (snd (gρ i (arr B s v) eq))
      ... | arr-wf ds dv | b₁ , b₂ rewrite eq | suc-inj de =
        subst (sF (suc n) (θ i) ≐_) (sym (transp ds ρ)) b₁
      θ-tgt : ∀ {n i} → GenSet.G (genSet Δ) (suc n) i → tF (suc n) (θ i) ≐ θ ⊛ GenSet.gt (genSet Δ) i
      θ-tgt {n} {i} (⋆ , eq , ())
      θ-tgt {n} {i} (arr B s v , eq , de) with lookup-wf wΔ eq | snd (snd (gρ i (arr B s v) eq))
      ... | arr-wf ds dv | b₁ , b₂ rewrite eq | suc-inj de =
        subst (tF (suc n) (θ i) ≐_) (sym (transp dv ρ)) b₂
      module Sθ = Subst P nv (genSet Δ) GS θ
                    (λ { (A′ , eq , de) → fst (gρ _ A′ eq) })
                    (λ { (A′ , eq , de) → trans (fst (snd (gρ _ A′ eq))) de })
                    θ-src θ-tgt

    -- Soundness: images of well-typed terms are cells with the
    -- boundary their type prescribes, in every good environment.
    mutual
      sound-tm : ∀ {Γ t A ρ} → Γ ⊢tm t ∶ A → GoodEnv ρ Γ → Good (⟦ t ⟧ ρ) A ρ
      sound-tm (var-wf {i} w eq) gρ = gρ i _ eq
      sound-tm {ρ = ρ} (coh-wf {Δ = Θ} {A = B} {t = s} {u = u} {σ = σ} pΘ wΘ wB sd sσ) gρ =
        Good-[]← (lookupₑ (⟦ σ ⟧ₛ ρ) ⊛ val Θ B s u) (arr B s u) σ ρ scC
          (head-good pΘ wΘ wB sd (sound-sub sσ gρ wΘ))
        where
        lσ : lenₛ σ ≡ len Θ
        lσ = snd (Sb.sub-sc closedS sσ)
        scC : ScTy (lenₛ σ) (arr B s u)
        scC = subst (λ n → ScTy n (arr B s u)) (sym lσ) (Sb.ty-sc closedS wB)
      sound-tm (cst-wf {()} _ _) _

      sound-sub : ∀ {Γ σ Δ ρ} → Γ ⊢sub σ ∶ Δ → GoodEnv ρ Γ → Δ ⊢ctx → GoodEnv (⟦ σ ⟧ₛ ρ) Δ
      sound-sub (⟨⟩-wf _) gρ _ v A ()
      sound-sub {ρ = ρ} (,-wf {σ = σ} {Δ = Δ} {t = t} {A = B} sσ dt) gρ (▸-wf wΔ bB) =
        GoodEnv-▸ wΔ bB lσ (sound-sub sσ gρ wΔ)
          (Good-[]→ (⟦ t ⟧ ρ) B σ ρ (subst (λ m → ScTy m B) (sym lσ′) (Sb.ty-sc closedS bB)) (sound-tm dt gρ))
        where
        lσ′ : lenₛ σ ≡ len Δ
        lσ′ = snd (Sb.sub-sc closedS sσ)
        lσ : lenₑ (⟦ σ ⟧ₛ ρ) ≡ len Δ
        lσ = trans (lenₑ-⟦⟧ₛ σ ρ) lσ′

  -- In particular, over Γ itself at the generic environment.
  sound-η : ∀ {Γ t A} → Γ ⊢tm t ∶ A → Judg.Good (genSet Γ) (⟦ t ⟧ (η Γ)) A (η Γ)
  sound-η {Γ} dt = sound-tm (genSet Γ) dt (GoodEnv-η Γ)
