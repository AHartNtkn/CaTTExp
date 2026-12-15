------------------------------------------------------------------------
-- Every bimorphism gives globe-pair data (ledger E16, increment 5d).
--
-- For a bimorphism Φ : (𝒞, 𝒟) → ℰ, κ₀(x, y) = Φ(x, y) on the top atom of
-- λDᵖ ⊗ λDᵠ is globe-pair data (GlobExist.GlobePairData): (K) is F-cong
-- of Φ, (D) and (B) are the dimension and boundary conditions of the atom
-- values of Φ(x, y) (ShapeFree.WithWords.restrictW), whose values on the
-- lower atoms ⟨a ⊗ b⟩ are κ₀(x⟨ι_a⟩, y⟨ι_b⟩) by Cellwise.Atomic.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.GlobExistBim where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Atoms using (module Atom)
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (νS; CellOf)
open import CaTTExp.Strict.GrayTensor.Enriched using (Bimorphism; _⟨_⟩)
open import CaTTExp.Strict.GrayTensor.Globes using (globeShape)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atomMap)
open import CaTTExp.Strict.GrayTensor.Cellwise using (module Atomic)
import CaTTExp.Strict.GrayTensor.Free.EvalS as ES
open import CaTTExp.Strict.GrayTensor.Free.BdElimS using (module SemS)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree
  using (Atom; atomDeg; atom; WordSys; stdWords; module WithWords; module Relabel)
open import CaTTExp.Strict.GrayTensor.GlobExist

module FromBim {𝒞 𝒟 ℰ : ωCat≈} (Φ : Bimorphism 𝒞 𝒟 ℰ) where
  private
    subst₂ : ∀ {A B : Set} (P : A → B → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂ P refl refl p = p
    module ℰ = ωCat≈ ℰ
    module Φ = Bimorphism Φ
    ≡→≈ : ∀ {a b : ℰ.C} → a ≡ b → a ℰ.≈ b
    ≡→≈ refl = ℰ.≈-refl

  κB : ∀ p q → CellOf (globeShape p) 𝒞 → CellOf (globeShape q) 𝒟 → ℰ.C
  κB p q x y = Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (atom (globeShape p ⊗S globeShape q) (topA p q))

  module _ (p q : Nat) (x : CellOf (globeShape p) 𝒞) (y : CellOf (globeShape q) 𝒟) where
    private
      Φxy = Φ.F (globeShape p) (globeShape q) x y
      rW = WithWords.restrictW (globeShape p ⊗S globeShape q) (stdWords (globeShape p ⊗S globeShape q)) ℰ (Φ.F (globeShape p) (globeShape q) x y)

      -- the value of Φ(x, y) on an atom is κB on a pair of globes
      onAtom : ∀ g → Functor≈.F (Φ.F (globeShape p) (globeShape q) x y) (atom (globeShape p ⊗S globeShape q) g) ℰ.≈ Vals.val {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y g
      onAtom g =
        ℰ.≈-trans
          (ℰ.≈-trans (Atomic.atomic Φ (globeShape p) (globeShape q) x y K L KN LM (fst g) (fst (snd g)) (snd (snd g)) EK)
                     (≡→≈ (cong (λ t → Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B (globeShape p)) K)) (globeShape (Atom.deg (Shape.B (globeShape q)) L))
                                                       (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B (globeShape p)) K)} {globeShape p} x (atomMap (globeShape p) K KN))
                                                       (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B (globeShape q)) L)} {globeShape q} y (atomMap (globeShape q) L LM)))
                                             (atom (globeShape (Atom.deg (Shape.B (globeShape p)) K) ⊗S globeShape (Atom.deg (Shape.B (globeShape q)) L)) t))
                                (sym (topA-def (Atom.deg (Shape.B (globeShape p)) K) (Atom.deg (Shape.B (globeShape q)) L))))))
          (ℰ.≈-sym (≡→≈ (Vals.val-def {𝒞} {𝒟} {ℰ} κB (globeShape p) (globeShape q) x y g)))
        where
        D = dec (globeShape p) (globeShape q) (fst g) (fst (snd g))
        K = fst D
        L = fst (snd D)
        KN = fst (snd (snd D))
        LM = fst (snd (snd (snd D)))
        EK = fst (snd (snd (snd (snd D))))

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
