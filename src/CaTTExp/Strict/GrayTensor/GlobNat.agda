------------------------------------------------------------------------
-- Naturality of the cells built from globe-pair data (ledger E16,
-- increment 5d).
--
-- For globular shapes S = globS D₁, S′ = globS E₁, T = globS D₂ and a
-- map of shapes θ : S → S′ that sends every generator k of S to some
-- generator k′ of S′ (`AtomSend.Sends θ k k′`: the rows of ⟨k⟩ to those of
-- ⟨k′⟩; e.g. every atom map λDᵈ → S, `atomMap-gens`),
--   cell (x⟨θ⟩, y) ≃F cell (x, y) ⟨θ ⊗ id⟩        (`NatL.natL`),
-- and the same on the right (`NatR.natR`). Maps that send a generator
-- to a composite (e.g. λD¹ → a string of two arrows) and non-globular shapes are not covered:
-- for them the condition is the composite compatibility of the outbox
-- prompt `crans-presentation-gray.md`. Proof: both sides are functors
-- out of ν(S ⊗ T) (ShapeFree.unique), on an atom ⟨k ⊗ l⟩ the right side
-- is cell (x, y) on ⟨k′ ⊗ l⟩ (`AtomSend.νM-atom`, `Send⊗`), and the
-- values κ₀(x⟨θ⟩⟨ι_k⟩, y⟨ι_l⟩), κ₀(x⟨ι_k′⟩, y⟨ι_l⟩) agree by
-- `GlobExist.Transport.H`. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.GlobNat where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit; module Atom)
open import CaTTExp.Strict.NuWords using (ιν)
open import CaTTExp.Strict.TensorBasis using (flatA; outer)
open import CaTTExp.Strict.GlobBasis using (GData; module GB)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM; νS; CellOf)
open import CaTTExp.Strict.GrayTensor.ShapeMaps using (_⊗M_; idM)
open import CaTTExp.Strict.GrayTensor.Compose using (_∘M_)
open import CaTTExp.Strict.GrayTensor.Enriched using (_⟨_⟩; ⟨⟩-app)
open import CaTTExp.Strict.GrayTensor.Globes using (globeShape)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atomMap)
open import CaTTExp.Strict.GrayTensor.AtomSend
open import CaTTExp.Strict.GrayTensor.GlobSends using (sends-∘; module Images)
open import CaTTExp.Strict.GrayTensor.Cellwise using (pos; degB; sends-id)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree using (atom) renaming (unique to uniqueS)
open import CaTTExp.Strict.GrayTensor.GlobExist

-- θ sends every generator to a generator
SendsGens : ∀ {S S′ : Shape} → ShapeMap S S′ → Set
SendsGens {S} {S′} θ = ∀ k → k < Shape.N S → Σ Nat λ k′ → (k′ < Shape.N S′) × Sends θ k k′

-- atom maps into globular shapes send generators to generators
atomMap-gens : ∀ (D : GData) (L : Nat) (lim : ∀ i → i < GData.N D → GData.gd D i < L) k (kN : k < GData.N D) →
               SendsGens {globeShape (Atom.deg (GB.basis D) k)} {globS D L lim} (atomMap (globS D L lim) k kN)
atomMap-gens D L lim k kN a aN =
  fst r , fst (snd r) , fst (snd (snd r))
  where
  r = Images.img (Atom.deg (GB.basis D) k) D L lim (atomMap (globS D L lim) k kN) (atomMap (globS D L lim) k kN) k kN
        (SendsGlobe.sendsι (globS D L lim) k kN) (SendsGlobe.sendsι (globS D L lim) k kN) a aN

module NatL {𝒞 𝒟 ℰ : ωCat≈} (Dat : GlobePairData 𝒞 𝒟 ℰ)
            (D₁ : GData) (L₁ : Nat) (lim₁ : ∀ i → i < GData.N D₁ → GData.gd D₁ i < L₁)
            (E₁ : GData) (M₁ : Nat) (mim₁ : ∀ i → i < GData.N E₁ → GData.gd E₁ i < M₁)
            (D₂ : GData) (L₂ : Nat) (lim₂ : ∀ i → i < GData.N D₂ → GData.gd D₂ i < L₂)
            (θ : ShapeMap (globS D₁ L₁ lim₁) (globS E₁ M₁ mim₁)) (hθ : SendsGens {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} θ)
            (x : CellOf (globS E₁ M₁ mim₁) 𝒞) (y : CellOf (globS D₂ L₂ lim₂) 𝒟) where
  open GlobePairData Dat
  private
    module ℰ = ωCat≈ ℰ
    module TR′ = Transport Dat E₁ M₁ mim₁ D₂ L₂ lim₂
    ≡→≈ : ∀ {a b : ℰ.C} → a ≡ b → a ℰ.≈ b
    ≡→≈ refl = ℰ.≈-refl

    -- the value of the left side on ⟨k ⊗ l⟩, moved to S′
    lhs : ∀ k l (kN : k < GData.N D₁) (lM : l < GData.N D₂) (k′ : Nat) (k′N : k′ < GData.N E₁) → Sends θ k k′ →
          (i′ : Nat) (i′N : i′ < GData.N E₁ * GData.N D₂) →
          flatA (Basis.gdeg (GB.basis E₁)) (outer (unit {GData.N E₁} k′) (unit {GData.N D₂} l)) ≡ unit {GData.N E₁ * GData.N D₂} i′ →
          Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y k l kN lM
          ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) x y (fst (dec (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ i′N)) (fst (snd (dec (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ i′N)))
                (fst (snd (snd (dec (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ i′N)))) (fst (snd (snd (snd (dec (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ i′N)))))
    lhs k l kN lM k′ k′N hk i′ i′N ei′ = go (dec (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ i′N)
      where
      go : (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globS E₁ M₁ mim₁)) × ((l < Shape.N (globS D₂ L₂ lim₂)) ×
               ((flatA (Basis.gdeg (Shape.B (globS E₁ M₁ mim₁))) (outer (unit {Shape.N (globS E₁ M₁ mim₁)} k) (unit {Shape.N (globS D₂ L₂ lim₂)} l)) ≡ unit {Shape.N (globS E₁ M₁ mim₁) * Shape.N (globS D₂ L₂ lim₂)} i′) ×
                (at 0 (Basis.gdeg (Shape.B ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂)))) i′ ≡ at 0 (Basis.gdeg (Shape.B (globS E₁ M₁ mim₁))) k + at 0 (Basis.gdeg (Shape.B (globS D₂ L₂ lim₂))) l)))))) →
           Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y k l kN lM
           ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) x y (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
      go (k″ , l″ , k″N , l″M , e″ , _) =
        ℰ.≈-trans
          (κ₀-cong (Atom.deg (GB.basis D₁) k) (Atom.deg (GB.basis D₂) l)
             {_⟨_⟩ {𝒞} {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) (atomMap (globS D₁ L₁ lim₁) k kN)}
             {_⟨_⟩ {𝒞} {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS E₁ M₁ mim₁)} x (_∘M_ {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} θ (atomMap (globS D₁ L₁ lim₁) k kN))}
             {_⟨_⟩ {𝒟} {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} y (atomMap (globS D₂ L₂ lim₂) l lM)} {_⟨_⟩ {𝒟} {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} y (atomMap (globS D₂ L₂ lim₂) l lM)}
             (⟨⟩-∘ {𝒞} {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ (atomMap (globS D₁ L₁ lim₁) k kN)) (λ c → ωCat≈.≈-refl 𝒟))
          (TR′.H (Atom.deg (GB.basis D₁) k) (Atom.deg (GB.basis D₂) l)
             (_∘M_ {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} θ (atomMap (globS D₁ L₁ lim₁) k kN)) (atomMap (globS D₂ L₂ lim₂) l lM) k″ l″ k″N l″M
             (subst (Sends (_∘M_ {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} θ (atomMap (globS D₁ L₁ lim₁) k kN)) (Atom.deg (GB.basis D₁) k)) (fst U)
                (sends-∘ {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} θ (atomMap (globS D₁ L₁ lim₁) k kN) (Atom.deg (GB.basis D₁) k) k k′ (SendsGlobe.sendsι (globS D₁ L₁ lim₁) k kN) hk))
             (subst (Sends (atomMap (globS D₂ L₂ lim₂) l lM) (Atom.deg (GB.basis D₂) l)) (snd U) (SendsGlobe.sendsι (globS D₂ L₂ lim₂) l lM))
             x y)
        where
        U : (k′ ≡ k″) × (l ≡ l″)
        U = dec-uniq (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) i′ k′ l k″ l″ k′N k″N lM l″M ei′ e″

  natL : _≃F_ {νS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {ℰ} (GlobCell.cell Dat D₁ L₁ lim₁ D₂ L₂ lim₂ (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y)
                           (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂))))
  natL = uniqueS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)) ℰ (GlobCell.cell Dat D₁ L₁ lim₁ D₂ L₂ lim₂ (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y)
                       (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂))))
           (λ g → ℰ.≈-trans (GlobCell.cell-atom′ Dat D₁ L₁ lim₁ D₂ L₂ lim₂ (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y g)
                            (onAtom (fst g) (fst (snd g)) (snd (snd g)) (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) (fst g) (fst (snd g)))))
    where
    onAtom : ∀ i (iN : i < GData.N D₁ * GData.N D₂) (iL : Atom.deg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) i ≤ len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) → (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globS D₁ L₁ lim₁)) × ((l < Shape.N (globS D₂ L₂ lim₂)) ×
               ((flatA (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) (outer (unit {Shape.N (globS D₁ L₁ lim₁)} k) (unit {Shape.N (globS D₂ L₂ lim₂)} l)) ≡ unit {Shape.N (globS D₁ L₁ lim₁) * Shape.N (globS D₂ L₂ lim₂)} i) ×
                (at 0 (Basis.gdeg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)))) i ≡ at 0 (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) k + at 0 (Basis.gdeg (Shape.B (globS D₂ L₂ lim₂))) l)))))) →
             Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) (_⟨_⟩ {𝒞} {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} x θ) y (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
             ℰ.≈ Functor≈.F (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂))))
                   (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
    onAtom i iN iL (k , l , kN , lM , ei , _) =
      ℰ.≈-trans (lhs k l kN lM k′ k′N hk (fst P′) (fst (snd P′)) (snd (snd P′)))
        (ℰ.≈-sym (ℰ.≈-trans (≡→≈ r₁) (GlobCell.cell-atom′ Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y (fst P′ , fst (snd P′) , degB ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂)) (fst P′) (fst (snd P′))))))
      where
      k′ = fst (hθ k kN)
      k′N = fst (snd (hθ k kN))
      hk = snd (snd (hθ k kN))
      P′ = pos (globS E₁ M₁ mim₁) (globS D₂ L₂ lim₂) k′ l k′N lM
      r₁ : Functor≈.F (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂))))
             (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
           ≡ Functor≈.F (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y)
               (ιν (Shape.B ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))) (fst P′ , fst (snd P′) , degB ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂)) (fst P′) (fst (snd P′))))
      r₁ = trans (⟨⟩-app {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂)))
                    (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL)))
                 (cong (Functor≈.F (GlobCell.cell Dat E₁ M₁ mim₁ D₂ L₂ lim₂ x y))
                   (νM-atom {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂))} (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂))) i (fst P′) iN (fst (snd P′)) iL (degB ((globS E₁ M₁ mim₁) ⊗S (globS D₂ L₂ lim₂)) (fst P′) (fst (snd P′)))
                     (Send⊗.sends⊗ {(globS D₁ L₁ lim₁)} {(globS E₁ M₁ mim₁)} {(globS D₂ L₂ lim₂)} {(globS D₂ L₂ lim₂)} θ (idM (globS D₂ L₂ lim₂)) k k′ l l kN k′N lM lM hk (sends-id (globS D₂ L₂ lim₂) l) i (fst P′) ei (snd (snd P′)))))


module NatR {𝒞 𝒟 ℰ : ωCat≈} (Dat : GlobePairData 𝒞 𝒟 ℰ)
            (D₁ : GData) (L₁ : Nat) (lim₁ : ∀ i → i < GData.N D₁ → GData.gd D₁ i < L₁)
            (D₂ : GData) (L₂ : Nat) (lim₂ : ∀ i → i < GData.N D₂ → GData.gd D₂ i < L₂)
            (E₂ : GData) (M₂ : Nat) (mim₂ : ∀ i → i < GData.N E₂ → GData.gd E₂ i < M₂)
            (φ : ShapeMap (globS D₂ L₂ lim₂) (globS E₂ M₂ mim₂)) (hφ : SendsGens {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} φ)
            (x : CellOf (globS D₁ L₁ lim₁) 𝒞) (y : CellOf (globS E₂ M₂ mim₂) 𝒟) where
  open GlobePairData Dat
  private
    module ℰ = ωCat≈ ℰ
    module TR′ = Transport Dat D₁ L₁ lim₁ E₂ M₂ mim₂
    ≡→≈ : ∀ {a b : ℰ.C} → a ≡ b → a ℰ.≈ b
    ≡→≈ refl = ℰ.≈-refl

    rhs : ∀ k l (kN : k < GData.N D₁) (lM : l < GData.N D₂) (l′ : Nat) (l′M : l′ < GData.N E₂) → Sends φ l l′ →
          (i′ : Nat) (i′N : i′ < GData.N D₁ * GData.N E₂) →
          flatA (Basis.gdeg (GB.basis D₁)) (outer (unit {GData.N D₁} k) (unit {GData.N E₂} l′)) ≡ unit {GData.N D₁ * GData.N E₂} i′ →
          Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ) k l kN lM
          ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) x y (fst (dec (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ i′N)) (fst (snd (dec (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ i′N)))
                (fst (snd (snd (dec (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ i′N)))) (fst (snd (snd (snd (dec (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ i′N)))))
    rhs k l kN lM l′ l′M hl i′ i′N ei′ = go (dec (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ i′N)
      where
      go : (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globS D₁ L₁ lim₁)) × ((l < Shape.N (globS E₂ M₂ mim₂)) ×
               ((flatA (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) (outer (unit {Shape.N (globS D₁ L₁ lim₁)} k) (unit {Shape.N (globS E₂ M₂ mim₂)} l)) ≡ unit {Shape.N (globS D₁ L₁ lim₁) * Shape.N (globS E₂ M₂ mim₂)} i′) ×
                (at 0 (Basis.gdeg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂)))) i′ ≡ at 0 (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) k + at 0 (Basis.gdeg (Shape.B (globS E₂ M₂ mim₂))) l)))))) →
           Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ) k l kN lM
           ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) x y (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
      go (k″ , l″ , k″N , l″M , e″ , _) =
        ℰ.≈-trans
          (κ₀-cong (Atom.deg (GB.basis D₁) k) (Atom.deg (GB.basis D₂) l)
             {_⟨_⟩ {𝒞} {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} x (atomMap (globS D₁ L₁ lim₁) k kN)} {_⟨_⟩ {𝒞} {(globeShape (Atom.deg (GB.basis D₁) k))} {(globS D₁ L₁ lim₁)} x (atomMap (globS D₁ L₁ lim₁) k kN)}
             {_⟨_⟩ {𝒟} {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ) (atomMap (globS D₂ L₂ lim₂) l lM)}
             {_⟨_⟩ {𝒟} {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS E₂ M₂ mim₂)} y (_∘M_ {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} φ (atomMap (globS D₂ L₂ lim₂) l lM))}
             (λ c → ωCat≈.≈-refl 𝒞) (⟨⟩-∘ {𝒟} {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ (atomMap (globS D₂ L₂ lim₂) l lM)))
          (TR′.H (Atom.deg (GB.basis D₁) k) (Atom.deg (GB.basis D₂) l)
             (atomMap (globS D₁ L₁ lim₁) k kN) (_∘M_ {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} φ (atomMap (globS D₂ L₂ lim₂) l lM)) k″ l″ k″N l″M
             (subst (Sends (atomMap (globS D₁ L₁ lim₁) k kN) (Atom.deg (GB.basis D₁) k)) (fst U) (SendsGlobe.sendsι (globS D₁ L₁ lim₁) k kN))
             (subst (Sends (_∘M_ {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} φ (atomMap (globS D₂ L₂ lim₂) l lM)) (Atom.deg (GB.basis D₂) l)) (snd U)
                (sends-∘ {(globeShape (Atom.deg (GB.basis D₂) l))} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} φ (atomMap (globS D₂ L₂ lim₂) l lM) (Atom.deg (GB.basis D₂) l) l l′ (SendsGlobe.sendsι (globS D₂ L₂ lim₂) l lM) hl))
             x y)
        where
        U : (k ≡ k″) × (l′ ≡ l″)
        U = dec-uniq (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) i′ k l′ k″ l″ kN k″N l′M l″M ei′ e″

  natR : _≃F_ {νS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {ℰ} (GlobCell.cell Dat D₁ L₁ lim₁ D₂ L₂ lim₂ x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ))
                           (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ))
  natR = uniqueS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)) ℰ (GlobCell.cell Dat D₁ L₁ lim₁ D₂ L₂ lim₂ x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ))
                       (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ))
           (λ g → ℰ.≈-trans (GlobCell.cell-atom′ Dat D₁ L₁ lim₁ D₂ L₂ lim₂ x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ) g)
                            (onAtom (fst g) (fst (snd g)) (snd (snd g)) (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) (fst g) (fst (snd g)))))
    where
    onAtom : ∀ i (iN : i < GData.N D₁ * GData.N D₂) (iL : Atom.deg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) i ≤ len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) → (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globS D₁ L₁ lim₁)) × ((l < Shape.N (globS D₂ L₂ lim₂)) ×
               ((flatA (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) (outer (unit {Shape.N (globS D₁ L₁ lim₁)} k) (unit {Shape.N (globS D₂ L₂ lim₂)} l)) ≡ unit {Shape.N (globS D₁ L₁ lim₁) * Shape.N (globS D₂ L₂ lim₂)} i) ×
                (at 0 (Basis.gdeg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)))) i ≡ at 0 (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) k + at 0 (Basis.gdeg (Shape.B (globS D₂ L₂ lim₂))) l)))))) →
             Vals.valAt {𝒞} {𝒟} {ℰ} κ₀ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x (_⟨_⟩ {𝒟} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} y φ) (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
             ℰ.≈ Functor≈.F (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ))
                   (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
    onAtom i iN iL (k , l , kN , lM , ei , _) =
      ℰ.≈-trans (rhs k l kN lM l′ l′M hl (fst P′) (fst (snd P′)) (snd (snd P′)))
        (ℰ.≈-sym (ℰ.≈-trans (≡→≈ r₁) (GlobCell.cell-atom′ Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y (fst P′ , fst (snd P′) , degB ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂)) (fst P′) (fst (snd P′))))))
      where
      l′ = fst (hφ l lM)
      l′M = fst (snd (hφ l lM))
      hl = snd (snd (hφ l lM))
      P′ = pos (globS D₁ L₁ lim₁) (globS E₂ M₂ mim₂) k l′ kN l′M
      r₁ : Functor≈.F (_⟨_⟩ {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ))
             (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
           ≡ Functor≈.F (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y)
               (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))) (fst P′ , fst (snd P′) , degB ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂)) (fst P′) (fst (snd P′))))
      r₁ = trans (⟨⟩-app {ℰ} {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y) (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ)
                    (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL)))
                 (cong (Functor≈.F (GlobCell.cell Dat D₁ L₁ lim₁ E₂ M₂ mim₂ x y))
                   (νM-atom {((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂))} (_⊗M_ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ) i (fst P′) iN (fst (snd P′)) iL (degB ((globS D₁ L₁ lim₁) ⊗S (globS E₂ M₂ mim₂)) (fst P′) (fst (snd P′)))
                     (Send⊗.sends⊗ {(globS D₁ L₁ lim₁)} {(globS D₁ L₁ lim₁)} {(globS D₂ L₂ lim₂)} {(globS E₂ M₂ mim₂)} (idM (globS D₁ L₁ lim₁)) φ k k l l′ kN kN lM l′M (sends-id (globS D₁ L₁ lim₁) k) hl i (fst P′) ei (snd (snd P′)))))
