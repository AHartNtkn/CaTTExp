------------------------------------------------------------------------
-- Bimorphisms are determined by their values on pairs of globes
-- (ledger E16, increment 5c, uniqueness half of the cellwise form).
--
-- A bimorphism Φ : (𝒞, 𝒟) → ℰ assigns to cells x : S → 𝒞, y : T → 𝒟
-- (functors out of ν(S), ν(T)) a cell Φ(x, y) : S ⊗ T → ℰ, natural in
-- maps of shapes on each side (CaTTExp.Strict.GrayTensor.Enriched).
--
-- `atomic`: for an atom ⟨k ⊗ l⟩ of S ⊗ T (k of degree n in S, l of
-- degree m in T), the value of Φ(x, y) on ⟨k ⊗ l⟩ is the value of
-- Φ(x⟨ι_k⟩, y⟨ι_l⟩) on the top atom of λDⁿ ⊗ λDᵐ, up to ≈, where
-- ι_k : λDⁿ → S is the map of the atom ⟨k⟩ (CaTTExp.Strict.GrayTensor.AtomMap).
-- Proof: ν(ι_k ⊗ id) sends the top atom to ⟨k ⊗ τ⟩ and ν(id ⊗ ι_l)
-- sends that to ⟨k ⊗ l⟩ (CaTTExp.Strict.GrayTensor.AtomSend); then
-- naturality of Φ on the left (along ι_k) and on the right (along ι_l).
--
-- `unique`: two bimorphisms whose values Φ(x, y), Ψ(x, y) on every pair
-- of globes agree up to ≈ on the top atom agree up to ≃F on every pair
-- of shapes. With `atomic`, this is uniqueness of functors out of ν(S ⊗ T)
-- with given values on atoms (CaTTExp.Strict.GrayTensor.Free.ShapeFree).
-- The hypothesis is quantified over all proofs of the side conditions
-- of the top atom. Nothing is postulated.
--
-- Shapes such as λDⁿ ⊗ λDᵐ are spelled out in full instead of through
-- local abbreviations, and the steps of each chain carry their types:
-- when two spellings of the same cell differ, Agda expands the tensor
-- bases (or evaluates ν of a tensor map) to compare them, which takes
-- many minutes. Neither changes what is stated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Cellwise where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans; <→≤)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit; module Atom)
open import CaTTExp.Strict.NuWords using (ιν)
open import CaTTExp.Strict.TensorBasis using (flatA; outer; module TensorOrd)
open import CaTTExp.Strict.Cylinder using (lin-units)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM; νS; CellOf)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Compose using (module MapFacts)
open import CaTTExp.Strict.GrayTensor.Enriched using (Bimorphism; _⟨_⟩; ⟨⟩-app)
open import CaTTExp.Strict.GrayTensor.Globes using (globeShape; globe-top<)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atomMap; module AtomMapM)
open import CaTTExp.Strict.GrayTensor.AtomSend
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree using (atom) renaming (unique to uniqueS)

------------------------------------------------------------------------
-- Positions of generators and degree bounds.

pos : ∀ (S T : Shape) k l → k < Shape.N S → l < Shape.N T →
      Σ Nat (λ i → (i < Shape.N S * Shape.N T) ×
        (flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i))
pos S T = TensorOrd.pos⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T)

degB : ∀ (S : Shape) i → i < Shape.N S → Atom.deg (Shape.B S) i ≤ len S
degB S i iN = <→≤ (Shape.bound S i iN)

-- the top generator of λDⁿ ⊗ λDᵐ
topG : Nat → Nat → Nat
topG n m = fst (pos (globeShape n) (globeShape m) n m (globe-top< n) (globe-top< m))

-- the identity sends every atom to itself
sends-id : ∀ S k → Sends (idM S) k k
sends-id S k a = lin-units (fst (Atom.entK (Shape.B S) k a)) , lin-units (snd (Atom.entK (Shape.B S) k a))

------------------------------------------------------------------------
-- The value on an atom ⟨k ⊗ l⟩ is a value on a pair of globes.

module Atomic {𝒞 𝒟 ℰ : ωCat≈} (Φ : Bimorphism 𝒞 𝒟 ℰ) (S T : Shape) (x : CellOf S 𝒞) (y : CellOf T 𝒟)
              (k l : Nat) (kN : k < Shape.N S) (lM : l < Shape.N T) where
  private
    module E = ωCat≈ ℰ
    module Φ = Bimorphism Φ
    module Ik = AtomMapM S k kN
    module Il = AtomMapM T l lM
    θ₁ : ShapeMap ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))) (S ⊗S (globeShape (Atom.deg (Shape.B T) l)))
    θ₁ = _⊗M_ {(globeShape (Atom.deg (Shape.B S) k))} {S} {(globeShape (Atom.deg (Shape.B T) l))} {(globeShape (Atom.deg (Shape.B T) l))} (atomMap S k kN) (idM (globeShape (Atom.deg (Shape.B T) l)))
    θ₂ : ShapeMap (S ⊗S (globeShape (Atom.deg (Shape.B T) l))) (S ⊗S T)
    θ₂ = _⊗M_ {S} {S} {(globeShape (Atom.deg (Shape.B T) l))} {T} (idM S) (atomMap T l lM)
    P₁ = pos S (globeShape (Atom.deg (Shape.B T) l)) k (Atom.deg (Shape.B T) l) kN Il.τN
    j₁ = fst P₁
    j₁N = fst (snd P₁)

  j₀L : Atom.deg (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) ≤ len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))
  j₀L = degB ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l)))))

  private
    j₁L = degB (S ⊗S (globeShape (Atom.deg (Shape.B T) l))) j₁ j₁N

    c₁ : ωCat≈.C (νS (S ⊗S (globeShape (Atom.deg (Shape.B T) l))))
    c₁ = ιν (Shape.B (S ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H (S ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len (S ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (j₁ , j₁N , j₁L)

    -- ν(ι_k ⊗ id) sends the top atom to ⟨k ⊗ τ⟩
    e₁ : Functor≈.F (νM {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)) ≡ c₁
    e₁ = νM-atom {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁ (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) j₁ (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) j₁N j₀L j₁L
           (Send⊗.sends⊗ {(globeShape (Atom.deg (Shape.B S) k))} {S} {(globeShape (Atom.deg (Shape.B T) l))} {(globeShape (Atom.deg (Shape.B T) l))} (atomMap S k kN) (idM (globeShape (Atom.deg (Shape.B T) l))) Ik.τ k Il.τ Il.τ Ik.τN kN Il.τN Il.τN
              (SendsGlobe.sendsι S k kN) (sends-id (globeShape (Atom.deg (Shape.B T) l)) Il.τ) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) j₁ (snd (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) (snd (snd P₁)))

  private
    X : CellOf (S ⊗S T) ℰ
    X = Φ.F S T x y
    Y : CellOf (S ⊗S (globeShape (Atom.deg (Shape.B T) l))) ℰ
    Y = Φ.F S (globeShape (Atom.deg (Shape.B T) l)) x (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))
    s₁ : Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)) E.≈ Functor≈.F (_⟨_⟩ {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))
    s₁ = Φ.natL {(globeShape (Atom.deg (Shape.B S) k))} {S} {(globeShape (Atom.deg (Shape.B T) l))} (atomMap S k kN) x (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM)) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))

    s₂a : Functor≈.F (_⟨_⟩ {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)) ≡ Functor≈.F Y (Functor≈.F (νM {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)))
    s₂a = ⟨⟩-app {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁ (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))

    s₂b : Functor≈.F Y (Functor≈.F (νM {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))) ≡ Functor≈.F Y c₁
    s₂b = cong {A = ωCat≈.C (νS (S ⊗S (globeShape (Atom.deg (Shape.B T) l))))} {B = ωCat≈.C ℰ} (Functor≈.F Y)
               {x = Functor≈.F (νM {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))} {y = c₁} e₁

    s₂ : Functor≈.F (_⟨_⟩ {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)) ≡ Functor≈.F Y c₁
    s₂ = trans {x = Functor≈.F (_⟨_⟩ {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))}
               {y = Functor≈.F Y (Functor≈.F (νM {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L)))} {z = Functor≈.F Y c₁} s₂a s₂b

    s₃ : Functor≈.F Y c₁ E.≈ Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} X θ₂) c₁
    s₃ = Φ.natR {S} {(globeShape (Atom.deg (Shape.B T) l))} {T} (atomMap T l lM) x y c₁

    s₄ : Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} X θ₂) c₁ ≡ Functor≈.F X (Functor≈.F (νM {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂) c₁)
    s₄ = ⟨⟩-app {ℰ} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} X θ₂ c₁

  -- ν(id ⊗ ι_l) sends ⟨k ⊗ τ⟩ to ⟨k ⊗ l⟩
  e₂ : ∀ i (iN : i < Shape.N S * Shape.N T) (iL : Atom.deg (Shape.B (S ⊗S T)) i ≤ len (S ⊗S T)) →
       flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
       Functor≈.F (νM {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂) c₁ ≡ ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)
  e₂ i iN iL ei = νM-atom {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂ j₁ i j₁N iN j₁L iL
           (Send⊗.sends⊗ {S} {S} {(globeShape (Atom.deg (Shape.B T) l))} {T} (idM S) (atomMap T l lM) k k Il.τ l kN kN Il.τN lM
              (sends-id S k) (SendsGlobe.sendsι T l lM) j₁ i (snd (snd P₁)) ei)

  s₅ : ∀ i (iN : i < Shape.N S * Shape.N T) (iL : Atom.deg (Shape.B (S ⊗S T)) i ≤ len (S ⊗S T)) →
       flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
       Functor≈.F X (Functor≈.F (νM {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂) c₁) ≡ Functor≈.F X (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
  s₅ i iN iL ei = cong {A = ωCat≈.C (νS (S ⊗S T))} {B = ωCat≈.C ℰ} (Functor≈.F X)
              {x = Functor≈.F (νM {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂) c₁}
              {y = ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)} (e₂ i iN iL ei)

  -- the value on ⟨k ⊗ l⟩
  atomic : ∀ i (iN : i < Shape.N S * Shape.N T) (iL : Atom.deg (Shape.B (S ⊗S T)) i ≤ len (S ⊗S T)) →
           flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
           Functor≈.F (Φ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)) E.≈ Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))
  atomic i iN iL ei = E.≈-sym {x = vZ} {y = vX} r₁
    where
    vX = Functor≈.F X (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
    vZ = Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))
    v₁ = Functor≈.F (_⟨_⟩ {ℰ} {(globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} Y θ₁) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) ((topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , j₀L))
    v₂ = Functor≈.F Y c₁
    v₃ = Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} X θ₂) c₁
    v₄ = Functor≈.F X (Functor≈.F (νM {S ⊗S (globeShape (Atom.deg (Shape.B T) l))} {S ⊗S T} θ₂) c₁)
    t₄ : v₃ ≡ vX
    t₄ = trans {x = v₃} {y = v₄} {z = vX} s₄ (s₅ i iN iL ei)
    r₃ : v₂ E.≈ vX
    r₃ = E.≈-trans {x = v₂} {y = v₃} {z = vX} s₃ (E.≈-reflexive {x = v₃} {y = vX} t₄)
    r₂ : v₁ E.≈ vX
    r₂ = E.≈-trans {x = v₁} {y = v₂} {z = vX} (E.≈-reflexive {x = v₁} {y = v₂} s₂) r₃
    r₁ : vZ E.≈ vX
    r₁ = E.≈-trans {x = vZ} {y = v₁} {z = vX} s₁ r₂

------------------------------------------------------------------------
-- Uniqueness.

module _ {𝒞 𝒟 ℰ : ωCat≈} (Φ Ψ : Bimorphism 𝒞 𝒟 ℰ) where
  private
    module E = ωCat≈ ℰ
    module Φ = Bimorphism Φ
    module Ψ = Bimorphism Ψ

  -- agreement on the top atom of every pair of globes
  AgreeOnGlobes : Set
  AgreeOnGlobes =
    ∀ n m (x : CellOf (globeShape n) 𝒞) (y : CellOf (globeShape m) 𝒟)
      (tN : topG n m < Shape.N (globeShape n) * Shape.N (globeShape m))
      (tL : Atom.deg (Shape.B (globeShape n ⊗S globeShape m)) (topG n m) ≤ len (globeShape n ⊗S globeShape m)) →
    Functor≈.F (Φ.F (globeShape n) (globeShape m) x y)
               (ιν (Shape.B (globeShape n ⊗S globeShape m)) (Shape.H (globeShape n ⊗S globeShape m))
                   (len (globeShape n ⊗S globeShape m)) (topG n m , tN , tL))
    E.≈ Functor≈.F (Ψ.F (globeShape n) (globeShape m) x y)
               (ιν (Shape.B (globeShape n ⊗S globeShape m)) (Shape.H (globeShape n ⊗S globeShape m))
                   (len (globeShape n ⊗S globeShape m)) (topG n m , tN , tL))

  agree-top : AgreeOnGlobes → ∀ S T (x : CellOf S 𝒞) (y : CellOf T 𝒟) k l (kN : k < Shape.N S) (lM : l < Shape.N T) →
        Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , Atomic.j₀L Φ S T x y k l kN lM)) E.≈ Functor≈.F (Ψ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , Atomic.j₀L Φ S T x y k l kN lM))
  agree-top h S T x y k l kN lM = h (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM)) (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) (Atomic.j₀L Φ S T x y k l kN lM)

  agree-atom : AgreeOnGlobes → ∀ S T (x : CellOf S 𝒞) (y : CellOf T 𝒟) k l (kN : k < Shape.N S) (lM : l < Shape.N T) i iN iL
           (ei : flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i) →
           Functor≈.F (Φ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
           E.≈ Functor≈.F (Ψ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
  agree-atom h S T x y k l kN lM i iN iL ei =
      E.≈-trans {x = vΦ} {y = w} {z = vΨ} (Atomic.atomic Φ S T x y k l kN lM i iN iL ei)
        (E.≈-trans {x = w} {y = w′} {z = vΨ} (agree-top h S T x y k l kN lM)
          (E.≈-sym {x = vΨ} {y = w′} (Atomic.atomic Ψ S T x y k l kN lM i iN iL ei)))
      where
      c = ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)
      vΦ = Functor≈.F (Φ.F S T x y) c
      vΨ = Functor≈.F (Ψ.F S T x y) c
      w  = Functor≈.F (Φ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , Atomic.j₀L Φ S T x y k l kN lM))
      w′ = Functor≈.F (Ψ.F (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (_⟨_⟩ {𝒞} {(globeShape (Atom.deg (Shape.B S) k))} {S} x (atomMap S k kN)) (_⟨_⟩ {𝒟} {(globeShape (Atom.deg (Shape.B T) l))} {T} y (atomMap T l lM))) (ιν (Shape.B ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (Shape.H ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (len ((globeShape (Atom.deg (Shape.B S) k)) ⊗S (globeShape (Atom.deg (Shape.B T) l)))) (topG (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) , (fst (snd (pos (globeShape (Atom.deg (Shape.B S) k)) (globeShape (Atom.deg (Shape.B T) l)) (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l) (globe-top< (Atom.deg (Shape.B S) k)) (globe-top< (Atom.deg (Shape.B T) l))))) , Atomic.j₀L Φ S T x y k l kN lM))

  unique : AgreeOnGlobes → ∀ S T (x : CellOf S 𝒞) (y : CellOf T 𝒟) →
           _≃F_ {νS (S ⊗S T)} {ℰ} (Φ.F S T x y) (Ψ.F S T x y)
  unique h S T x y = uniqueS (S ⊗S T) ℰ (Φ.F S T x y) (Ψ.F S T x y) (λ g → onAtom (fst g) (fst (snd g)) (snd (snd g)))
    where
    onAtom : ∀ i iN iL →
             Functor≈.F (Φ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
             E.≈ Functor≈.F (Ψ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
    onAtom i iN iL = go (TensorOrd.gen⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T) i iN)
      where
      go : Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N S) × ((l < Shape.N T) ×
             ((flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i) ×
              (at 0 (Basis.gdeg (Shape.B (S ⊗S T))) i ≡ at 0 (Basis.gdeg (Shape.B S)) k + at 0 (Basis.gdeg (Shape.B T)) l))))) →
           Functor≈.F (Φ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
           E.≈ Functor≈.F (Ψ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
      go (k , l , kN , lM , ei , _) = agree-atom h S T x y k l kN lM i iN iL ei
