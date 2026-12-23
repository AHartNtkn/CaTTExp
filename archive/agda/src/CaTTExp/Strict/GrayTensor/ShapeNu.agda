------------------------------------------------------------------------
-- ν of shapes and of maps of shapes (ledger E16, increment 1).
--
-- `νS S` is ν(S) as a setoid ω-category (≈ is ≡): the cells of the
-- shape's complex, as tables of length len S + 1 (CaTTExp.Strict.Nu,
-- nu K (len S)); every cell of ν(S) is one, since every degree of S is
-- below len S (argued, not formalized).
-- A cell of shape S in a setoid ω-category 𝒞 is a functor νS S → 𝒞
-- (`CellOf S 𝒞`).
--
-- A map of shapes θ : S → T (`ShapeMap`) is a morphism of augmented
-- directed complexes given on the basis (CaTTExp.Strict.NuMap.LinHom):
-- a matrix Q with the three checks ChainQ (chain map in the
-- ∂⁺/∂⁻-form, so θ need not respect ∂⁺ and ∂⁻ separately: Steiner's
-- morphisms, which include degeneracies), DegQ and AugQ. ν(θ) applies
-- θ to every table entry (NuMap) and changes the length from len S to
-- len T (Resize.resize; T has no chains above len T). By Steiner's
-- theorem (2004, §5, full faithfulness of ν on Steiner complexes; cited, not formalized) these are all the
-- functors ν(S) → ν(T) of strong Steiner complexes.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.ShapeNu where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (ωCat; _≤_; s≤s; _<_; ≤-suc)
open import CaTTExp.Strict.Tables using (Vec)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Expr using (Functor)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.Resize

νω : Shape → ωCat
νω S = ν (Shape.B S) (len S)

νS : Shape → ωCat≈
νS S = fromωCat (νω S)

CellOf : Shape → ωCat≈ → Set
CellOf S 𝒞 = Functor≈ (νS S) 𝒞

-- no chain above the length
top0S : ∀ S → ∀ t → len S < t → Cells.Top0 (adc (Shape.B S)) t
top0S S = top0-fin (Shape.B S) (len S) (λ i l → ≤-suc (Shape.bound S i l))

record ShapeMap (S T : Shape) : Set where
  private
    module S = Shape S
    module T = Shape T
  field
    Q  : Vec (Chn T.N) S.N
    ch : LinHom.ChainQ S.B T.B Q
    dq : LinHom.DegQ S.B T.B Q
    aq : LinHom.AugQ S.B T.B Q

  -- the underlying chain map
  qf : Chn S.N → Chn T.N
  qf = LinHom.qf S.B T.B Q

open ShapeMap public using (Q)

νMω : ∀ {S T} → ShapeMap S T → Functor (νω S) (νω T)
νMω {S} {T} θ =
  resize (adc (Shape.B T)) (len S) (len T) (top0S T)
  ∘E LinHom.νQ (Shape.B S) (Shape.B T) (ShapeMap.Q θ) (ShapeMap.ch θ) (ShapeMap.dq θ) (ShapeMap.aq θ) (len S)

νM : ∀ {S T} → ShapeMap S T → Functor≈ (νS S) (νS T)
νM θ = fromFunctor (νMω θ)
