------------------------------------------------------------------------
-- S52(b4) step 1 (notes/archive/brep-type-preservation.md): the images of
-- CaTTExp.Binder.BrepInit's translation commute with substituting the
-- parameters, for a locally closed σ. This file: the building blocks
-- and the images at sorts and maps (∀Δ.X_k, π_σ, the whiskers, Λ and β
-- of an operation's body).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInitSubst
  (K : Set) (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (B : Set) (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B)
  (triBF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawEtaLF : Syntax.Ctx K B → Syntax.Tm K B)
  (triFF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  (lawBetaLF : Syntax.Ctx K B → Syntax.Sub K B → Syntax.Tm K B)
  where

open Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape B _==B_ ==B-sound inj triBF lawEtaLF triFF lawBetaLF
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (𝕊c; sorts; srt; entryTy; isStar; base; bvPre; mty)
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylLaws 𝕊c K₁ as CL

module _ (σ : Sub) where

  θtel-[] : ∀ Δ k → θtel Δ k [ σ ]tel ≡ θtel (Δ [ σ ]tel) k
  θtel-[] Δ k = refl

  allX-[] : ∀ Δ k → allX Δ k [ σ ]tm ≡ allX (Δ [ σ ]tel) k
  allX-[] Δ k = refl

  legX-[] : ∀ Δ k τ → legX Δ k τ [ σ ]tm ≡ legX (Δ [ σ ]tel) k (τ ∘ σ)
  legX-[] Δ k τ = refl

  lwT-[] : ∀ k j h x c C → Cy.lwT k j h x c C [ σ ]tm
                         ≡ Cy.lwT k j (h [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (C [ σ ]ty)
  lwT-[] k j h x c C rewrite CL.Whisk.σLp-∘ σ k j h x C = refl

  rwT-[] : ∀ k j c C z h → Cy.rwT k j c C z h [ σ ]tm
                         ≡ Cy.rwT k j (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
  rwT-[] k j c C z h rewrite CL.Whisk.σR-∘ σ c C z h = refl

  dim-[] : ∀ A → dim (A [ σ ]ty) ≡ dim A
  dim-[] A = CL.dim-[]′ A σ

  isStar-[] : ∀ A → isStar (A [ σ ]ty) ≡ isStar A
  isStar-[] ⋆           = refl
  isStar-[] (arr _ _ _) = refl

  sorts-[] : ∀ Δ → sorts (Δ [ σ ]tel) ≡ sorts Δ
  sorts-[] ε             = refl
  sorts-[] (Δ ▸[ _ ] A) rewrite sorts-[] Δ | len-tel[] Δ σ | isStar-[] A = refl

  mapTy : Maybe Ty → Maybe Ty
  mapTy nothing  = nothing
  mapTy (just A) = just (A [ σ ]ty)

  lookup-[] : ∀ Δ i → lookup (Δ [ σ ]tel) i ≡ mapTy (lookup Δ i)
  lookup-[] ε             i = refl
  lookup-[] (Δ ▸[ _ ] A) i rewrite len-tel[] Δ σ with i ==ℕ len Δ
  ... | true  = refl
  ... | false = lookup-[] Δ i

  entryTy-[] : ∀ Δ i → entryTy (Δ [ σ ]tel) i ≡ entryTy Δ i [ σ ]ty
  entryTy-[] Δ i rewrite lookup-[] Δ i with lookup Δ i
  ... | nothing = refl
  ... | just A  = refl

  bvPre-∘ : ∀ k → bvPre k ∘ σ ≡ bvPre k
  bvPre-∘ zero    = refl
  bvPre-∘ (suc k) rewrite bvPre-∘ k = refl

  -- A locally closed σ never produces a bound variable at depth 0.
  srt-[] : LC σ → ∀ n t → srt n (t [ σ ]tm) ≡ srt n t
  srt-[] l n (var i) with lookupₛ σ i | lc-lookup σ i l
  ... | var _      | _ = refl
  ... | coh _ _ _  | _ = refl
  ... | cst _      | _ = refl
  ... | bnd _ _ _ _ | _ = refl
  srt-[] l n (bvar d j)    = refl
  srt-[] l n (coh _ _ _)   = refl
  srt-[] l n (cst _)       = refl
  srt-[] l n (bnd _ _ _ _) = refl

  mapB : Maybe (Tm × Tm) → Maybe (Tm × Tm)
  mapB nothing        = nothing
  mapB (just (s , t)) = just (s [ σ ]tm , t [ σ ]tm)

  base-[] : ∀ A → base (A [ σ ]ty) ≡ mapB (base A)
  base-[] ⋆                     = refl
  base-[] (arr ⋆ s t)           = refl
  base-[] (arr (arr A a b) _ _) = base-[] (arr A a b)

  mapS : Maybe (Nat × Tm) → Maybe (Nat × Tm)
  mapS nothing        = nothing
  mapS (just (k , S)) = just (k , S [ σ ]tm)

  opShape-[] : LC σ → ∀ Δ y → opShape (Δ [ σ ]tel) y ≡ mapS (opShape Δ y)
  opShape-[] l Δ y rewrite entryTy-[] Δ y | base-[] (entryTy Δ y) with base (entryTy Δ y)
  ... | nothing      = refl
  ... | just (S , T′) rewrite sorts-[] Δ | srt-[] l (sorts Δ) T′ with srt (sorts Δ) T′
  ...   | nothing = refl
  ...   | just k  = refl

  module _ (l : LC σ) where

    wOf-[] : ∀ Δ S → wOf (Δ [ σ ]tel) (S [ σ ]tm) ≡ wOf Δ S [ σ ]tm
    wOf-[] Δ S rewrite sorts-[] Δ | srt-[] l (sorts Δ) S with srt (sorts Δ) S
    ... | just j  = refl
    ... | nothing = refl

    lw-[] : ∀ Δ h x c C → lw (Δ [ σ ]tel) (h [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (C [ σ ]ty) ≡ lw Δ h x c C [ σ ]tm
    lw-[] Δ h x c C rewrite dim-[] C = sym (lwT-[] 0 (dim C ∸ 1) h x c C)

    lwTy-[] : ∀ Δ h x C → lwTy (Δ [ σ ]tel) (h [ σ ]tm) (x [ σ ]tm) (C [ σ ]ty) ≡ lwTy Δ h x C [ σ ]ty
    lwTy-[] Δ h x ⋆                     = refl
    lwTy-[] Δ h x (arr ⋆ s t)           = refl
    lwTy-[] Δ h x (arr (arr A a b) s t)
      rewrite lwTy-[] Δ h x (arr A a b) | lw-[] Δ h x s (arr A a b) | lw-[] Δ h x t (arr A a b) = refl

    bodyOf-[] : ∀ Δ y S → bodyOf (Δ [ σ ]tel) y (S [ σ ]tm) ≡ bodyOf Δ y S [ σ ]tm
    bodyOf-[] Δ y S rewrite sorts-[] Δ | srt-[] l (sorts Δ) S with srt (sorts Δ) S
    ... | nothing = refl
    ... | just j rewrite entryTy-[] Δ y | len-tel[] Δ σ =
      trans (cong (λ τ → lw (Δ [ σ ]tel) (legX (Δ [ σ ]tel) j τ) (allX (Δ [ σ ]tel) j) (bvar 0 y) (entryTy Δ y [ σ ]ty))
                  (sym (bvPre-∘ (len Δ))))
            (lw-[] Δ (legX Δ j (bvPre (len Δ))) (allX Δ j) (bvar 0 y) (entryTy Δ y))

    bodyTy-[] : ∀ Δ y S → bodyTy (Δ [ σ ]tel) y (S [ σ ]tm) ≡ bodyTy Δ y S [ σ ]ty
    bodyTy-[] Δ y S rewrite sorts-[] Δ | srt-[] l (sorts Δ) S with srt (sorts Δ) S
    ... | nothing = entryTy-[] Δ y
    ... | just j rewrite entryTy-[] Δ y | len-tel[] Δ σ =
      trans (cong (λ τ → lwTy (Δ [ σ ]tel) (legX (Δ [ σ ]tel) j τ) (allX (Δ [ σ ]tel) j) (entryTy Δ y [ σ ]ty))
                  (sym (bvPre-∘ (len Δ))))
            (lwTy-[] Δ (legX Δ j (bvPre (len Δ))) (allX Δ j) (entryTy Δ y))

    lamTel-[] : ∀ Δ y → lamTel (Δ [ σ ]tel) y ≡ lamTel Δ y [ σ ]tel
    lamTel-[] Δ y rewrite opShape-[] l Δ y with opShape Δ y
    ... | nothing      = refl
    ... | just (k , S) rewrite wOf-[] Δ S | bodyTy-[] Δ y S | bodyOf-[] Δ y S = refl

    lamOp-[] : ∀ Δ y → lamOp (Δ [ σ ]tel) y ≡ lamOp Δ y [ σ ]tm
    lamOp-[] Δ y rewrite lamTel-[] Δ y = refl

    j1Op-[] : ∀ Δ y τ → j1Op (Δ [ σ ]tel) y (τ ∘ σ) ≡ j1Op Δ y τ [ σ ]tm
    j1Op-[] Δ y τ rewrite lamTel-[] Δ y = refl

-- At an operation (an entry whose type is a map S → T), the generic
-- model's component is Λ of the body: no boundary correction.
isMapTy : Ty → Bool
isMapTy (arr ⋆ _ _) = true
isMapTy _           = false

genOp-map : ∀ Δ y k s t → lookup Δ y ≡ just (arr ⋆ s t) → srt (n Δ) t ≡ just k →
            genOp Δ y ≡ lamOp Δ y
genOp-map Δ y k s t e₃ e₄ rewrite e₃ | e₄ | e₃ | e₄ | e₃ | e₄ | e₃ | e₃ | e₄ | e₄ = refl

-- genOp at an operation commutes with σ.
genOp-[] : ∀ σ → LC σ → ∀ Δ y k s t → lookup Δ y ≡ just (arr ⋆ s t) → srt (n Δ) t ≡ just k →
           genOp (Δ [ σ ]tel) y ≡ genOp Δ y [ σ ]tm
genOp-[] σ l Δ y k s t e₃ e₄ =
  trans (genOp-map (Δ [ σ ]tel) y k (s [ σ ]tm) (t [ σ ]tm) e₃′ e₄′)
        (trans (lamOp-[] σ l Δ y) (cong (_[ σ ]tm) (sym (genOp-map Δ y k s t e₃ e₄))))
  where
  e₃′ : lookup (Δ [ σ ]tel) y ≡ just (arr ⋆ (s [ σ ]tm) (t [ σ ]tm))
  e₃′ rewrite lookup-[] σ Δ y | e₃ = refl
  e₄′ : srt (n (Δ [ σ ]tel)) (t [ σ ]tm) ≡ just k
  e₄′ = trans (cong (λ m′ → srt m′ (t [ σ ]tm)) (sorts-[] σ Δ)) (trans (srt-[] σ l (n Δ) t) e₄)

------------------------------------------------------------------------
-- Map-only telescopes: every entry is a sort or an operation into a
-- sort.

data MapEntry (Δ : Ctx) (y : Nat) : Set where
  sortE : T (y <ℕ n Δ) → MapEntry Δ y
  opE   : ∀ k s t → T (not (y <ℕ n Δ)) → lookup Δ y ≡ just (arr ⋆ s t) → srt (n Δ) t ≡ just k → MapEntry Δ y

MapOnly : Ctx → Set
MapOnly Δ = ∀ y → T (y <ℕ len Δ) → MapEntry Δ y

module _ (σ : Sub) (l : LC σ) (Δ : Ctx) where

  genAtP-[] : ∀ i → MapEntry Δ i →
              genAtP (Δ [ σ ]tel) (genPre (Δ [ σ ]tel) i) i ≡ genAtP Δ (genPre Δ i) i [ σ ]tm
  genAtP-[] i (sortE p) rewrite sorts-[] σ Δ with i <ℕ n Δ
  ... | true  = refl
  ... | false = ⊥-elim p
  genAtP-[] i (opE k s t q e₃ e₄) rewrite sorts-[] σ Δ with i <ℕ n Δ
  ... | false = genOp-[] σ l Δ i k s t e₃ e₄
  ... | true  = ⊥-elim q

  genPre-[] : ∀ i → (∀ y → T (y <ℕ i) → MapEntry Δ y) → genPre (Δ [ σ ]tel) i ≡ genPre Δ i ∘ σ
  genPre-[] zero    _  = refl
  genPre-[] (suc i) me =
    cong₂ _,ₛ_ (genPre-[] i (λ y p → me y (<-suc y i p))) (genAtP-[] i (me i (<-self i)))

-- J1 at an operation is β on its body.
j1Cell-map : ∀ Δ y k s t τ → lookup Δ y ≡ just (arr ⋆ s t) → srt (n Δ) t ≡ just k →
             j1Cell Δ y τ ≡ j1Op Δ y τ
j1Cell-map Δ y k s t τ e₃ e₄ rewrite e₃ | e₄ | e₃ | e₄ | e₃ | e₄ | e₃ | e₃ | e₄ | e₄ = refl

upTo-∘ : ∀ σ Δ Δ′ (f g : Nat → Tm) k → (∀ i → T (i <ℕ k) → g i ≡ f i [ σ ]tm) → upTo Δ′ g k ≡ upTo Δ f k ∘ σ
upTo-∘ σ Δ Δ′ f g zero    h = refl
upTo-∘ σ Δ Δ′ f g (suc k) h = cong₂ _,ₛ_ (upTo-∘ σ Δ Δ′ f g k (λ i p → h i (<-suc i k p))) (h k (<-self k))

module _ (σ : Sub) (l : LC σ) (Δ : Ctx) where

  j1AtC-[] : ∀ τ i → MapEntry Δ i → j1AtC (Δ [ σ ]tel) (τ ∘ σ) i ≡ j1AtC Δ τ i [ σ ]tm
  j1AtC-[] τ i (sortE p) rewrite sorts-[] σ Δ with i <ℕ n Δ
  ... | true  = refl
  ... | false = ⊥-elim p
  j1AtC-[] τ i (opE k s t q e₃ e₄) rewrite sorts-[] σ Δ with i <ℕ n Δ
  ... | true  = ⊥-elim q
  ... | false =
    trans (j1Cell-map (Δ [ σ ]tel) i k (s [ σ ]tm) (t [ σ ]tm) (τ ∘ σ) e₃′ e₄′)
          (trans (j1Op-[] σ l Δ i τ) (cong (_[ σ ]tm) (sym (j1Cell-map Δ i k s t τ e₃ e₄))))
    where
    e₃′ : lookup (Δ [ σ ]tel) i ≡ just (arr ⋆ (s [ σ ]tm) (t [ σ ]tm))
    e₃′ rewrite lookup-[] σ Δ i | e₃ = refl
    e₄′ : srt (n (Δ [ σ ]tel)) (t [ σ ]tm) ≡ just k
    e₄′ = trans (cong (λ m′ → srt m′ (t [ σ ]tm)) (sorts-[] σ Δ)) (trans (srt-[] σ l (n Δ) t) e₄)

  j1CompsC-[] : MapOnly Δ → ∀ τ → j1CompsC (Δ [ σ ]tel) (τ ∘ σ) ≡ j1CompsC Δ τ ∘ σ
  j1CompsC-[] mo τ rewrite len-tel[] Δ σ =
    upTo-∘ σ Δ (Δ [ σ ]tel) (j1AtC Δ τ) (j1AtC (Δ [ σ ]tel) (τ ∘ σ)) (len Δ) (λ i p → j1AtC-[] τ i (mo i p))

  genModel-[] : MapOnly Δ → genModel (Δ [ σ ]tel) ≡ genModel Δ ∘ σ
  genModel-[] mo rewrite len-tel[] Δ σ = genPre-[] σ l Δ (len Δ) mo

++ₛ-∘ : ∀ ρ τ σ → (ρ ++ₛ τ) ∘ σ ≡ (ρ ∘ σ) ++ₛ (τ ∘ σ)
++ₛ-∘ ρ ⟨⟩       σ = refl
++ₛ-∘ ρ (τ ,ₛ t) σ rewrite ++ₛ-∘ ρ τ σ = refl

module _ (σ : Sub) (l : LC σ) (Δ : Ctx) (mo : MapOnly Δ) where

  j1Ups-[] : upTo (Δ [ σ ]tel) (j1AtC (Δ [ σ ]tel) (bvPre (len Δ))) (len Δ)
           ≡ upTo Δ (j1AtC Δ (bvPre (len Δ))) (len Δ) ∘ σ
  j1Ups-[] = upTo-∘ σ Δ (Δ [ σ ]tel) (j1AtC Δ (bvPre (len Δ))) (j1AtC (Δ [ σ ]tel) (bvPre (len Δ))) (len Δ)
               (λ i p → trans (cong (λ τ → j1AtC (Δ [ σ ]tel) τ i) (sym (bvPre-∘ σ (len Δ))))
                              (j1AtC-[] σ l Δ (bvPre (len Δ)) i (mo i p)))

  e⁻-[] : ∀ k → e⁻ (Δ [ σ ]tel) k ≡ e⁻ Δ k [ σ ]tm
  e⁻-[] k rewrite len-tel[] Δ σ | genPre-[] σ l Δ (len Δ) mo | j1Ups-[]
                | ++ₛ-∘ (genPre Δ (len Δ) ++ₛ bvPre (len Δ)) (upTo Δ (j1AtC Δ (bvPre (len Δ))) (len Δ)) σ
                | ++ₛ-∘ (genPre Δ (len Δ)) (bvPre (len Δ)) σ | bvPre-∘ σ (len Δ) = refl

  e-[] : ∀ k → e (Δ [ σ ]tel) k ≡ e Δ k [ σ ]tm
  e-[] k rewrite len-tel[] Δ σ | genPre-[] σ l Δ (len Δ) mo | j1Ups-[]
               | ++ₛ-∘ (genPre Δ (len Δ) ++ₛ bvPre (len Δ)) (upTo Δ (j1AtC Δ (bvPre (len Δ))) (len Δ)) σ
               | ++ₛ-∘ (genPre Δ (len Δ)) (bvPre (len Δ)) σ | bvPre-∘ σ (len Δ) = refl

  slice-[] : ∀ ts o k → upTo (Δ [ σ ]tel) (λ i → pickOr (ts ∘ σ) (o + i) junk) k
                      ≡ upTo Δ (λ i → pickOr ts (o + i) junk) k ∘ σ
  slice-[] ts o k = upTo-∘ σ Δ (Δ [ σ ]tel) (λ i → pickOr ts (o + i) junk) (λ i → pickOr (ts ∘ σ) (o + i) junk) k
                      (λ i _ → sym (pickOr-∘ ts σ (o + i) junk))

  S0 S1 S2 : Sub → Sub
  S0 ts = upTo Δ (λ i → pickOr ts i junk) (len Δ)
  S1 ts = upTo Δ (λ i → pickOr ts (len Δ + i) junk) (len Δ)
  S2 ts = upTo Δ (λ i → pickOr ts (len Δ + len Δ + i) junk) (len Δ)

  j2-[] : ∀ k ts → j2 (Δ [ σ ]tel) k (ts ∘ σ) ≡ j2 Δ k ts [ σ ]tm
  j2-[] k ts rewrite len-tel[] Δ σ | e-[] k | e⁻-[] k
               | slice-[] ts 0 (len Δ) | slice-[] ts (len Δ) (len Δ) | slice-[] ts (len Δ + len Δ) (len Δ)
               | sym (pickOr-∘ ts σ k junk) | sym (pickOr-∘ ts σ (len Δ + k) junk)
               | sym (pickOr-∘ ts σ (len Δ + len Δ + k) junk)
               | genPre-[] σ l Δ (len Δ) mo | j1Ups-[]
               | ++ₛ-∘ (genPre Δ (len Δ) ++ₛ bvPre (len Δ)) (upTo Δ (j1AtC Δ (bvPre (len Δ))) (len Δ)) σ
               | ++ₛ-∘ (genPre Δ (len Δ)) (bvPre (len Δ)) σ | bvPre-∘ σ (len Δ)
               | ++ₛ-∘ (genPre Δ (len Δ) ++ₛ S0 ts) (S1 ts) σ | ++ₛ-∘ (genPre Δ (len Δ) ++ₛ S0 ts) (S2 ts) σ
               | ++ₛ-∘ (genPre Δ (len Δ)) (S0 ts) σ = refl


-- rec_y's image at an operation commutes with σ. (η's image, genOp, is
-- only reached at operations: INIT's η at a sort is μ's.)
j1Cell-[] : ∀ σ → LC σ → ∀ Δ y k s t τ → lookup Δ y ≡ just (arr ⋆ s t) → srt (n Δ) t ≡ just k →
            j1Cell (Δ [ σ ]tel) y (τ ∘ σ) ≡ j1Cell Δ y τ [ σ ]tm
j1Cell-[] σ l Δ y k s t τ e₃ e₄ =
  trans (j1Cell-map (Δ [ σ ]tel) y k (s [ σ ]tm) (t [ σ ]tm) (τ ∘ σ) e₃′ e₄′)
        (trans (j1Op-[] σ l Δ y τ) (cong (_[ σ ]tm) (sym (j1Cell-map Δ y k s t τ e₃ e₄))))
  where
  e₃′ : lookup (Δ [ σ ]tel) y ≡ just (arr ⋆ (s [ σ ]tm) (t [ σ ]tm))
  e₃′ rewrite lookup-[] σ Δ y | e₃ = refl
  e₄′ : srt (n (Δ [ σ ]tel)) (t [ σ ]tm) ≡ just k
  e₄′ = trans (cong (λ m′ → srt m′ (t [ σ ]tm)) (sorts-[] σ Δ)) (trans (srt-[] σ l (n Δ) t) e₄)
