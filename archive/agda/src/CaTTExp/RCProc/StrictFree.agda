------------------------------------------------------------------------
-- The complex of a context, and 3-cells between 2-cells (ledger C1d,
-- Theorem A piece A2).
--
-- Any context G gives boundary data K(G) with a basis (∂∂ = 0 is not
-- checked and not needed: Strict.Sound takes arbitrary ∂ and Bas): one basis
-- element tup v of degree dim A for each variable v : A of G, with
-- ∂⁻(tup v) = top ⟦s⟧ and ∂⁺(tup v) = top ⟦t⟧ for v : s → t (the top
-- chains of the strict images of its boundaries, so these may be
-- composites). The generic environment η G is then valid in ν(K(G))
-- (`η-valid`): every variable is a cell with the boundary its type
-- prescribes. So CaTTExp.Strict.Sound applies to every typed term of G.
--
-- Consequence (`top3`): if G has no variable of dimension 3, then any
-- 3-cell c : u ⇛ v of G between 2-cells has an empty top chain, so u
-- and v have the same top chain in the strict image:
--
--   top3 : (no 3-variables) → G ⊢ c : u ⇛ v → top ⟦u⟧(η G) ≈ top ⟦v⟧(η G).
------------------------------------------------------------------------
module CaTTExp.RCProc.StrictFree where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Derived using (tm-ty)
open import CaTTExp.Weakening ∅ cattSide using (lookup-top; lookup-wk)
open import CaTTExp.GraphFillerTotal.Range using (lookup-cases)
open import CaTTExp.GraphFillerTotal.Chains using (inj₁; inj₂)
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell
open import CaTTExp.Strict.PsFacts ∅ using (tup; ==-refl)
open import CaTTExp.Strict.Interp ∅ (λ ())
open import CaTTExp.Strict.CaTT ∅ closed (λ ()) using (ValidEnv; Par-Bd)
import CaTTExp.Strict.Sound ∅ closed (λ ()) as Snd

------------------------------------------------------------------------
-- Prefixes.

data _≼_ : Ctx → Ctx → Set where
  ≼-refl : ∀ {Γ} → Γ ≼ Γ
  ≼-step : ∀ {Γ G B} → Γ ≼ G → Γ ≼ (G ▸ B)

≼-len : ∀ {Γ G} → Γ ≼ G → ∀ t → Sb.ScTm (len Γ) t → Sb.ScTm (len G) t
≼-len ≼-refl     t p = p
≼-len (≼-step h) t p = Sb.scTm-suc t (≼-len h t p)

lookup-≼ : ∀ {Γ G i A} → Γ ≼ G → lookup Γ i ≡ just A → lookup G i ≡ just A
lookup-≼ ≼-refl e = e
lookup-≼ {G = G ▸ B} {i} (≼-step h) e = lookup-wk G i B (lookup-≼ h e)

η-≼ : ∀ {Γ G} → Γ ≼ G → ∀ t → Sb.ScTm (len Γ) t → ⟦ t ⟧ (η G) ≡ ⟦ t ⟧ (η Γ)
η-≼ ≼-refl t p = refl
η-≼ {Γ} {G ▸ B} (≼-step h) t p =
  trans (⟦⟧-wk t (η G) (gen (len G) B (η G)) (subst (λ n → Sb.ScTm n t) (sym (lenₑ-η G)) (≼-len h t p)))
        (η-≼ h t p)

------------------------------------------------------------------------
-- The complex of a context G.

module Cx (G : Ctx) where

  side : Bool → Maybe Ty → Bag
  side true  (just (arr _ s t)) = top (⟦ t ⟧ (η G))
  side false (just (arr _ s t)) = top (⟦ s ⟧ (η G))
  side _     _                  = []

  ∂G : Bool → Tuple → Bag
  ∂G b (v ∷ []) = side b (lookup G v)
  ∂G b _        = []

  Bas : Nat → Tuple → Set
  Bas n w = Σ Nat λ v → (w ≡ tup v) × Σ Ty λ A → (lookup G v ≡ just A) × (dim A ≡ n)

  open Cells ∂G Bas

  model : Snd.IsModel ∂G Bas
  model ()

  private
    lk-new : ∀ Γ A → lookupₑ (η (Γ ▸ A)) (len Γ) ≡ gen (len Γ) A (η Γ)
    lk-new Γ A rewrite lenₑ-η Γ | ==-refl (len Γ) = refl

    lk-old : ∀ Γ A v → T (v <ℕ len Γ) → lookupₑ (η (Γ ▸ A)) v ≡ lookupₑ (η Γ) v
    lk-old Γ A v p = ⟦⟧-wk (var v) (η Γ) (gen (len Γ) A (η Γ)) (subst (λ n → T (v <ℕ n)) (sym (lenₑ-η Γ)) p)

    scη : ∀ Γ {t} → Sb.ScTm (len Γ) t → Sb.ScTm (lenₑ (η Γ)) t
    scη Γ {t} = subst (λ n → Sb.ScTm n t) (sym (lenₑ-η Γ))

    scηT : ∀ Γ {A} → Sb.ScTy (len Γ) A → Sb.ScTy (lenₑ (η Γ)) A
    scηT Γ {A} = subst (λ n → Sb.ScTy n A) (sym (lenₑ-η Γ))

    swap : ∀ X Y → (X ++ []) ++ Y ≈ (Y ++ []) ++ X
    swap X Y rewrite ++-[]L X | ++-[]L Y = ++-comm X Y

    ≼-pre : ∀ {Γ B} → (Γ ▸ B) ≼ G → Γ ≼ G
    ≼-pre h = go h
      where
      go : ∀ {Γ B H} → (Γ ▸ B) ≼ H → Γ ≼ H
      go ≼-refl     = ≼-step ≼-refl
      go (≼-step k) = ≼-step (go k)

    wkη : ∀ Γ A t → Sb.ScTm (len Γ) t → ⟦ t ⟧ (η (Γ ▸ A)) ≡ ⟦ t ⟧ (η Γ)
    wkη Γ A t p = ⟦⟧-wk t (η Γ) (gen (len Γ) A (η Γ)) (scη Γ {t} p)

  η-valid′ : ∀ {Γ} → Γ ≼ G → Γ ⊢ctx → ValidEnv ∂G Bas (η Γ) Γ
  η-valid′ {ε} _ _ v A ()
  η-valid′ {Γ ▸ A} h (▸-wf w dA) v A′ l with lookup-cases Γ A v l
  ... | inj₂ (_ , l′) =
    subst (λ X → IsCell (dim A′) X × Bd X A′ (η (Γ ▸ A))) (sym (lk-old Γ A v lt))
          (fst vo , Bd-wk (lookupₑ (η Γ) v) A′ (η Γ) _ (scηT Γ (snd cl)) (snd vo))
    where
    cl = Sb.ctx-lookup closed w l′
    lt = fst cl
    vo = η-valid′ (≼-pre h) w v A′ l′
  ... | inj₁ (refl , refl) =
    subst (λ X → IsCell (dim A) X × Bd X A (η (Γ ▸ A))) (sym (lk-new Γ A)) (new dA h)
    where
    h′ = ≼-pre h
    vΓ = η-valid′ h′ w

    new : ∀ {A} → Γ ⊢ty A → (Γ ▸ A) ≼ G → IsCell (dim A) (gen (len Γ) A (η Γ)) × Bd (gen (len Γ) A (η Γ)) A (η (Γ ▸ A))
    new (⋆-wf _) k = (tup (len Γ) , ≈-refl , (len Γ , refl , ⋆ , lookup-≼ k (lookup-top Γ ⋆) , refl)) , tt
    new {arr B s t} (arr-wf ds dt) k =
      (fst S , fst U , Par-Bd (⟦ s ⟧ (η Γ)) (⟦ t ⟧ (η Γ)) B (η Γ) (snd S) (snd U) , chain ,
       ((len Γ , refl , arr B s t , lG , refl) , tt)) ,
      (subst (⟦ s ⟧ (η Γ) ≈w_) (sym (wkη Γ (arr B s t) s (Sb.tm-sc closed ds))) (≈w-refl _) ,
       subst (⟦ t ⟧ (η Γ) ≈w_) (sym (wkη Γ (arr B s t) t (Sb.tm-sc closed dt))) (≈w-refl _))
      where
      S = Snd.sound ∂G Bas model ds vΓ
      U = Snd.sound ∂G Bas model dt vΓ
      lG : lookup G (len Γ) ≡ just (arr B s t)
      lG = lookup-≼ k (lookup-top Γ (arr B s t))
      chain : ChainEq (tup (len Γ) ∷ []) (top (⟦ s ⟧ (η Γ))) (top (⟦ t ⟧ (η Γ)))
      chain rewrite lG | η-≼ h′ s (Sb.tm-sc closed ds) | η-≼ h′ t (Sb.tm-sc closed dt) =
        swap (top (⟦ t ⟧ (η Γ))) (top (⟦ s ⟧ (η Γ)))

  η-valid : G ⊢ctx → ValidEnv ∂G Bas (η G) G
  η-valid = η-valid′ ≼-refl

  ----------------------------------------------------------------------
  -- 3-cells between 2-cells.

  NoDim3 : Set
  NoDim3 = ∀ v A → lookup G v ≡ just A → dim A ≡ 3 → ⊥

  private
    cell3 : NoDim3 → ∀ X B u v ρ → IsCell 3 X → dim B ≡ 2 → Bd X (arr B u v) ρ → top (⟦ u ⟧ ρ) ≈ top (⟦ v ⟧ ρ)
    cell3 no (step S U [])      B u v ρ (_ , _ , _ , ce , _) _ (bS , bU) =
      ≈-trans (≈-sym (≈w-top S (⟦ u ⟧ ρ) bS)) (≈-trans ce (≈w-top U (⟦ v ⟧ ρ) bU))
    cell3 no (step S U (w ∷ c)) B u v ρ (_ , _ , _ , _ , ((x , _ , A , l , d) , _)) _ _ = ⊥-elim (no x A l d)

  top3 : NoDim3 → G ⊢ctx → ∀ {c B u v} → G ⊢tm c ∶ arr B u v → dim B ≡ 2 →
         top (⟦ u ⟧ (η G)) ≈ top (⟦ v ⟧ (η G))
  top3 no wG {c} {B} {u} {v} d e =
    cell3 no (⟦ c ⟧ (η G)) B u v (η G) (subst (λ n → IsCell n (⟦ c ⟧ (η G))) (cong suc e) (fst sd)) e (snd sd)
    where sd = Snd.sound ∂G Bas model d (η-valid wG)
