------------------------------------------------------------------------
-- Every bimorphism gives globe-pair data (ledger E16, increment 5d).
--
-- For a bimorphism Φ : (𝒞, 𝒟) → ℰ, κ₀(x, y) = Φ(x, y) on the top atom of
-- λDᵖ ⊗ λDᵠ is globe-pair data (GlobExist.GlobePairData): (K) is F-cong
-- of Φ, (D) and (B) are the dimension and boundary conditions of the atom
-- values of Φ(x, y) (ShapeFree.WithWords.restrictW), whose values on the
-- lower atoms ⟨a ⊗ b⟩ are κ₀(x⟨ι_a⟩, y⟨ι_b⟩) by Cellwise.Atomic.
--
-- `Recover.recover`: for globular S, T, the cell GlobExist.GlobCell.cell
-- built from this data agrees with Φ(x, y) up to ≃F (both have the same
-- values on atoms; ShapeFree.unique). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.GlobExistBim where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.TensorBasis using (flatA; outer)
open import CaTTExp.Strict.Atoms using (module Atom)
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (νS; CellOf)
open import CaTTExp.Strict.GrayTensor.Enriched using (Bimorphism; _⟨_⟩)
open import CaTTExp.Strict.GrayTensor.Globes using (globeShape)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atomMap)
open import CaTTExp.Strict.GrayTensor.Cellwise using (module Atomic; pos; degB; topG)
open import CaTTExp.Strict.GrayTensor.Globes using (globe-top<)
open import CaTTExp.Strict.GlobBasis using (GData)
import CaTTExp.Strict.GrayTensor.Free.EvalS as ES
open import CaTTExp.Strict.GrayTensor.Free.BdElimS using (module SemS)
open import CaTTExp.Strict.NuWords using (ιν)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree
  using (Atom; atomDeg; atom; WordSys; stdWords; module WithWords; module Relabel) renaming (unique to uniqueS)
open import CaTTExp.Strict.GrayTensor.GlobExist

private
  ≤-irrel : ∀ {m n} (a b : m ≤ n) → a ≡ b
  ≤-irrel z≤n     z≤n     = refl
  ≤-irrel (s≤s a) (s≤s b) = cong s≤s (≤-irrel a b)

module FromBim {𝒞 𝒟 ℰ : ωCat≈} (Φ : Bimorphism 𝒞 𝒟 ℰ) where
  private
    subst₂ : ∀ {A B : Set} (P : A → B → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂ P refl refl p = p
    module ℰ = ωCat≈ ℰ
    module Φ = Bimorphism Φ
    ≡→≈ : ∀ {a b : ℰ.C} → a ≡ b → a ℰ.≈ b
    ≡→≈ refl = ℰ.≈-refl

  -- Φ(x, y) on the top atom
  κB : ∀ p q → CellOf (globeShape p) 𝒞 → CellOf (globeShape q) 𝒟 → ℰ.C
  κB p q x y = Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (topA p q))

  -- any proof of the side conditions of the top atom gives κB
  κB-top : ∀ p q (x : CellOf (globeShape p) 𝒞) (y : CellOf (globeShape q) 𝒟) (tL : Atom.deg (Shape.B (globeShape p ⊗S globeShape q)) (topG p q) ≤ len (globeShape p ⊗S globeShape q)) →
           Functor≈.F (Φ.F (globeShape p) (globeShape q) x y)
             (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (topG p q , fst (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q))) , tL))
           ≡ κB p q x y
  κB-top p q x y tL =
    trans (cong (λ z → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y)
                         (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (topG p q , fst (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q))) , z)))
                (≤-irrel tL (degB (globeShape p ⊗S globeShape q) (topG p q) (fst (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q)))))))
          (cong (λ t → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) t)) (sym (topA-def p q)))

  module _ (p q : Nat) (x : CellOf (globeShape p) 𝒞) (y : CellOf (globeShape q) 𝒟) where
    private
      -- the value of Φ(x, y) on an atom is κB on a pair of globes
      onAtom′ : ∀ i iN iL →
                Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (i , iN , iL))
                ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y
                      (fst (dec (globeShape p) (globeShape q) i iN)) (fst (snd (dec (globeShape p) (globeShape q) i iN)))
                      (fst (snd (snd (dec (globeShape p) (globeShape q) i iN)))) (fst (snd (snd (snd (dec (globeShape p) (globeShape q) i iN)))))
      onAtom′ i iN iL = go (dec (globeShape p) (globeShape q) i iN)
        where
        go : (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globeShape p)) × ((l < Shape.N (globeShape q)) ×
               ((flatA (Basis.gdeg (Shape.B (globeShape p))) (outer (unit {Shape.N (globeShape p)} k) (unit {Shape.N (globeShape q)} l)) ≡ unit {Shape.N (globeShape p) * Shape.N (globeShape q)} i) ×
                (at 0 (Basis.gdeg (Shape.B (globeShape p ⊗S globeShape q))) i ≡ at 0 (Basis.gdeg (Shape.B (globeShape p))) k + at 0 (Basis.gdeg (Shape.B (globeShape q))) l)))))) →
             Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (i , iN , iL))
             ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
        go (k , l , kN , lM , ei , _) =
          ℰ.≈-trans
            {x = Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (ιν (Shape.B (globeShape p ⊗S globeShape q)) (Shape.H (globeShape p ⊗S globeShape q)) (len (globeShape p ⊗S globeShape q)) (i , iN , iL))}
            {y = Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B (globeShape p)) k)) (globeShape (Atom.deg (Shape.B (globeShape q)) l)) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globeShape p)) k)} {globeShape p} x (atomMap (globeShape p) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globeShape q)) l)} {globeShape q} y (atomMap (globeShape q) l lM)))
                   (ιν (Shape.B (globeShape (Atom.deg (Shape.B (globeShape p)) k) ⊗S globeShape (Atom.deg (Shape.B (globeShape q)) l))) (Shape.H (globeShape (Atom.deg (Shape.B (globeShape p)) k) ⊗S globeShape (Atom.deg (Shape.B (globeShape q)) l))) (len (globeShape (Atom.deg (Shape.B (globeShape p)) k) ⊗S globeShape (Atom.deg (Shape.B (globeShape q)) l)))
                     (topG (Atom.deg (Shape.B (globeShape p)) k) (Atom.deg (Shape.B (globeShape q)) l) ,
                      fst (snd (pos (globeShape (Atom.deg (Shape.B (globeShape p)) k)) (globeShape (Atom.deg (Shape.B (globeShape q)) l))
                                    (Atom.deg (Shape.B (globeShape p)) k) (Atom.deg (Shape.B (globeShape q)) l)
                                    (globe-top< (Atom.deg (Shape.B (globeShape p)) k)) (globe-top< (Atom.deg (Shape.B (globeShape q)) l)))) ,
                      Atomic.j₀L Φ (globeShape p) (globeShape q) x y k l kN lM))}
            {z = κB (Atom.deg (Shape.B (globeShape p)) k) (Atom.deg (Shape.B (globeShape q)) l) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globeShape p)) k)} {globeShape p} x (atomMap (globeShape p) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globeShape q)) l)} {globeShape q} y (atomMap (globeShape q) l lM))}
            (Atomic.atomic Φ (globeShape p) (globeShape q) x y k l kN lM i iN iL ei)
            (≡→≈ (κB-top (Atom.deg (Shape.B (globeShape p)) k) (Atom.deg (Shape.B (globeShape q)) l) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globeShape p)) k)} {globeShape p} x (atomMap (globeShape p) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globeShape q)) l)} {globeShape q} y (atomMap (globeShape q) l lM))
                    (Atomic.j₀L Φ (globeShape p) (globeShape q) x y k l kN lM)))

      rW = WithWords.restrictW (globeShape p ⊗S globeShape q) (stdWords (globeShape p ⊗S globeShape q)) ℰ (Φ.F (globeShape p) (globeShape q) x y)

      onAtom : ∀ g → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (atom (globeShape p ⊗S globeShape q) g) ℰ.≈ Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y g
      onAtom g = ℰ.≈-trans (onAtom′ (fst g) (fst (snd g)) (snd (snd g))) (ℰ.≈-sym (≡→≈ (Vals.val-def {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y g)))

      bd′ : ∀ s → 1 ≤ topD p q →
            ES.Eval.Ev ℰ (Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y) (WordSys.W (stdWords (globeShape p ⊗S globeShape q)) s (topA p q))
              (SemS.bdC (atomDeg (globeShape p ⊗S globeShape q)) (WordSys.W (stdWords (globeShape p ⊗S globeShape q))) ℰ (λ g → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (atom (globeShape p ⊗S globeShape q) g))
                 s (atomDeg (globeShape p ⊗S globeShape q) (topA p q) ∸ 1) (κB p q x y))
      bd′ s h =
        Relabel.relabel ℰ (λ g → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (atom (globeShape p ⊗S globeShape q) g))
          (Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y) onAtom
          (WithWords.AtomDataW.bdκ rW s (topA p q) (subst (1 ≤_) (topD-def p q) h))

    κB-bd : ∀ s → 1 ≤ topD p q →
            ES.Eval.Ev ℰ (Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y) (topW p q s) (bdS ℰ s (topD p q ∸ 1) (κB p q x y))
    κB-bd σ⁻ h = subst₂ (λ w d → ES.Eval.Ev ℰ (Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y) w (ℰ.src (d ∸ 1) (κB p q x y)))
                        (sym (topW-def p q σ⁻)) (sym (topD-def p q)) (bd′ σ⁻ h)
    κB-bd σ⁺ h = subst₂ (λ w d → ES.Eval.Ev ℰ (Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y) w (ℰ.tgt (d ∸ 1) (κB p q x y)))
                        (sym (topW-def p q σ⁺)) (sym (topD-def p q)) (bd′ σ⁺ h)

    κB-dim : ℰ.src (p + q) (κB p q x y) ℰ.≈ κB p q x y
    κB-dim = subst (λ d → ℰ.src d (κB p q x y) ℰ.≈ κB p q x y) (trans (sym (topD-def p q)) (topD-sum p q))
               (WithWords.AtomDataW.dimκ rW (topA p q))

  globeData : GlobePairData 𝒞 𝒟 ℰ
  globeData = record
    { κ₀      = κB
    ; κ₀-cong = λ p q ex ey → Φ.F-cong ex ey (atom (globeShape p ⊗S globeShape q) (topA p q))
    ; κ₀-dim  = κB-dim
    ; κ₀-bd   = κB-bd
    }

------------------------------------------------------------------------
-- The cells built from the globe-pair data of Φ are those of Φ, on all
-- pairs of globular shapes.

module Recover {𝒞 𝒟 ℰ : ωCat≈} (Φ : Bimorphism 𝒞 𝒟 ℰ)
               (D₁ : GData) (L₁ : Nat) (lim₁ : ∀ i → i < GData.N D₁ → GData.gd D₁ i < L₁)
               (D₂ : GData) (L₂ : Nat) (lim₂ : ∀ i → i < GData.N D₂ → GData.gd D₂ i < L₂)
               (x : CellOf (globS D₁ L₁ lim₁) 𝒞) (y : CellOf (globS D₂ L₂ lim₂) 𝒟) where
  private
    module ℰ = ωCat≈ ℰ
    module Φ = Bimorphism Φ
    open FromBim Φ using (κB; κB-top; globeData)
    ≡→≈ : ∀ {a b : ℰ.C} → a ≡ b → a ℰ.≈ b
    ≡→≈ refl = ℰ.≈-refl

    onAtomG : ∀ i iN iL →
              Functor≈.F (Φ.F (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y) (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
              ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κB (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y
                    (fst (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) i iN)) (fst (snd (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) i iN)))
                    (fst (snd (snd (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) i iN)))) (fst (snd (snd (snd (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) i iN)))))
    onAtomG i iN iL = go (dec (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) i iN)
      where
      go : (d : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N (globS D₁ L₁ lim₁)) × ((l < Shape.N (globS D₂ L₂ lim₂)) ×
             ((flatA (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) (outer (unit {Shape.N (globS D₁ L₁ lim₁)} k) (unit {Shape.N (globS D₂ L₂ lim₂)} l)) ≡ unit {Shape.N (globS D₁ L₁ lim₁) * Shape.N (globS D₂ L₂ lim₂)} i) ×
              (at 0 (Basis.gdeg (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)))) i ≡ at 0 (Basis.gdeg (Shape.B (globS D₁ L₁ lim₁))) k + at 0 (Basis.gdeg (Shape.B (globS D₂ L₂ lim₂))) l)))))) →
           Functor≈.F (Φ.F (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y) (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))
           ℰ.≈ Vals.valAt {𝒞} {𝒟} {ℰ} κB (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y (fst d) (fst (snd d)) (fst (snd (snd d))) (fst (snd (snd (snd d))))
      go (k , l , kN , lM , ei , _) =
        ℰ.≈-trans
          {x = Functor≈.F (Φ.F (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y) (ιν (Shape.B ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (Shape.H ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (len ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))) (i , iN , iL))}
          {y = Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)) (globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)} {(globS D₁ L₁ lim₁)} x (atomMap (globS D₁ L₁ lim₁) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)} {(globS D₂ L₂ lim₂)} y (atomMap (globS D₂ L₂ lim₂) l lM)))
                 (ιν (Shape.B (globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) ⊗S globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l))) (Shape.H (globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) ⊗S globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l))) (len (globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) ⊗S globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)))
                   (topG (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l) ,
                    fst (snd (pos (globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)) (globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l))
                                  (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)
                                  (globe-top< (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)) (globe-top< (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)))) ,
                    Atomic.j₀L Φ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y k l kN lM))}
          {z = κB (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)} {(globS D₁ L₁ lim₁)} x (atomMap (globS D₁ L₁ lim₁) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)} {(globS D₂ L₂ lim₂)} y (atomMap (globS D₂ L₂ lim₂) l lM))}
          (Atomic.atomic Φ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y k l kN lM i iN iL ei)
          (≡→≈ (κB-top (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k) (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l) (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globS D₁ L₁ lim₁)) k)} {(globS D₁ L₁ lim₁)} x (atomMap (globS D₁ L₁ lim₁) k kN)) (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globS D₂ L₂ lim₂)) l)} {(globS D₂ L₂ lim₂)} y (atomMap (globS D₂ L₂ lim₂) l lM))
                  (Atomic.j₀L Φ (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y k l kN lM)))


  recover : _≃F_ {νS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂))} {ℰ}
              (GlobCell.cell globeData D₁ L₁ lim₁ D₂ L₂ lim₂ x y) (Φ.F (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y)
  recover =
    uniqueS ((globS D₁ L₁ lim₁) ⊗S (globS D₂ L₂ lim₂)) ℰ (GlobCell.cell globeData D₁ L₁ lim₁ D₂ L₂ lim₂ x y) (Φ.F (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂) x y)
      (λ g → ℰ.≈-trans (GlobCell.cell-atom′ globeData D₁ L₁ lim₁ D₂ L₂ lim₂ x y g)
                       (ℰ.≈-sym (onAtomG (fst g) (fst (snd g)) (snd (snd g)))))
