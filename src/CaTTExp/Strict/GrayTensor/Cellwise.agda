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
    n = Atom.deg (Shape.B S) k
    m = Atom.deg (Shape.B T) l
    Gk = globeShape n
    Gl = globeShape m
    module Ik = AtomMapM S k kN
    module Il = AtomMapM T l lM
    ιk : ShapeMap Gk S
    ιk = Ik.ι
    ιl : ShapeMap Gl T
    ιl = Il.ι
    θ₁ : ShapeMap (Gk ⊗S Gl) (S ⊗S Gl)
    θ₁ = _⊗M_ {Gk} {S} {Gl} {Gl} ιk (idM Gl)
    θ₂ : ShapeMap (S ⊗S Gl) (S ⊗S T)
    θ₂ = _⊗M_ {S} {S} {Gl} {T} (idM S) ιl
    P₀ = pos Gk Gl n m Ik.τN Il.τN
    P₁ = pos S Gl k m kN Il.τN
    j₀ = fst P₀
    j₀N = fst (snd P₀)
    j₁ = fst P₁
    j₁N = fst (snd P₁)

  j₀L : Atom.deg (Shape.B (Gk ⊗S Gl)) j₀ ≤ len (Gk ⊗S Gl)
  j₀L = degB (Gk ⊗S Gl) j₀ j₀N

  private
    j₁L = degB (S ⊗S Gl) j₁ j₁N

    -- ν(ι_k ⊗ id) sends the top atom to ⟨k ⊗ τ⟩
    e₁ : Functor≈.F (νM {Gk ⊗S Gl} {S ⊗S Gl} θ₁) (ιν (Shape.B (Gk ⊗S Gl)) (Shape.H (Gk ⊗S Gl)) (len (Gk ⊗S Gl)) (j₀ , j₀N , j₀L))
         ≡ ιν (Shape.B (S ⊗S Gl)) (Shape.H (S ⊗S Gl)) (len (S ⊗S Gl)) (j₁ , j₁N , j₁L)
    e₁ = νM-atom {Gk ⊗S Gl} {S ⊗S Gl} θ₁ j₀ j₁ j₀N j₁N j₀L j₁L
           (Send⊗.sends⊗ {Gk} {S} {Gl} {Gl} ιk (idM Gl) Ik.τ k Il.τ Il.τ Ik.τN kN Il.τN Il.τN
              (SendsGlobe.sendsι S k kN) (sends-id Gl Il.τ) j₀ j₁ (snd (snd P₀)) (snd (snd P₁)))

  -- the value on ⟨k ⊗ l⟩
  atomic : ∀ i (iN : i < Shape.N S * Shape.N T) (iL : Atom.deg (Shape.B (S ⊗S T)) i ≤ len (S ⊗S T)) →
           flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
           Functor≈.F (Φ.F S T x y) (ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL))
           E.≈ Functor≈.F (Φ.F Gk Gl (_⟨_⟩ {𝒞} {Gk} {S} x ιk) (_⟨_⟩ {𝒟} {Gl} {T} y ιl))
                          (ιν (Shape.B (Gk ⊗S Gl)) (Shape.H (Gk ⊗S Gl)) (len (Gk ⊗S Gl)) (j₀ , j₀N , j₀L))
  atomic i iN iL ei =
    E.≈-trans (E.≈-reflexive (cong (Functor≈.F X) (trans (sym e₂) (cong (Functor≈.F (νM {S ⊗S Gl} {S ⊗S T} θ₂)) (sym e₁)))))
      (E.≈-trans (E.≈-reflexive (sym (⟨⟩-app {ℰ} {S ⊗S Gl} {S ⊗S T} X θ₂ c₁)))
        (E.≈-trans (E.≈-sym (Φ.natR {S} {Gl} {T} ιl x y c₁))
          (E.≈-trans (E.≈-reflexive (sym (⟨⟩-app {ℰ} {Gk ⊗S Gl} {S ⊗S Gl} Y θ₁ c₀)))
            (E.≈-sym (Φ.natL {Gk} {S} {Gl} ιk x (_⟨_⟩ {𝒟} {Gl} {T} y ιl) c₀)))))
    where
    X = Φ.F S T x y
    Y = Φ.F S Gl x (_⟨_⟩ {𝒟} {Gl} {T} y ιl)
    c₀ = ιν (Shape.B (Gk ⊗S Gl)) (Shape.H (Gk ⊗S Gl)) (len (Gk ⊗S Gl)) (j₀ , j₀N , j₀L)
    c₁ = Functor≈.F (νM {Gk ⊗S Gl} {S ⊗S Gl} θ₁) c₀
    -- ν(id ⊗ ι_l) sends ⟨k ⊗ τ⟩ to ⟨k ⊗ l⟩
    e₂ : Functor≈.F (νM {S ⊗S Gl} {S ⊗S T} θ₂) (ιν (Shape.B (S ⊗S Gl)) (Shape.H (S ⊗S Gl)) (len (S ⊗S Gl)) (j₁ , j₁N , j₁L))
         ≡ ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)
    e₂ = νM-atom {S ⊗S Gl} {S ⊗S T} θ₂ j₁ i j₁N iN j₁L iL
           (Send⊗.sends⊗ {S} {S} {Gl} {T} (idM S) ιl k k Il.τ l kN kN Il.τN lM
              (sends-id S k) (SendsGlobe.sendsι T l lM) j₁ i (snd (snd P₁)) ei)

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

  unique : AgreeOnGlobes → ∀ S T (x : CellOf S 𝒞) (y : CellOf T 𝒟) →
           _≃F_ {νS (S ⊗S T)} {ℰ} (Φ.F S T x y) (Ψ.F S T x y)
  unique h S T x y = uniqueS (S ⊗S T) ℰ (Φ.F S T x y) (Ψ.F S T x y) onAtom
    where
    onAtom : ∀ g → Functor≈.F (Φ.F S T x y) (atom (S ⊗S T) g) E.≈ Functor≈.F (Ψ.F S T x y) (atom (S ⊗S T) g)
    onAtom (i , iN , iL) with TensorOrd.gen⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T) i iN
    ... | (k , l , kN , lM , ei , _) =
      E.≈-trans (AΦ.atomic i iN iL ei)
        (E.≈-trans (h (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)
                      (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B S) k)} {S} x (atomMap S k kN))
                      (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B T) l)} {T} y (atomMap T l lM))
                      _ AΦ.j₀L)
          (E.≈-sym (AΨ.atomic i iN iL ei)))
      where
      module AΦ = Atomic Φ S T x y k l kN lM
      module AΨ = Atomic Ψ S T x y k l kN lM
