------------------------------------------------------------------------
-- Atom data against any checked word system (ledger E16, 5c follow-up).
--
-- `CellwiseExist.AtomBim` asks for `ShapeFree.AtomData`, whose boundary
-- conditions are stated against the standard attaching words. Atom data
-- against another checked word system (`ShapeFree.WithWords`, e.g. the
-- explicit words of `Free.GlobeWords` for dims ≤ 2) gives atom data in
-- that sense with the same values up to ≈: extend along the given words
-- (`extendW`) and restrict (`restrict`). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.CellwiseWords where

open import CaTTExp.Prelude
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree
  using (Atom; atom; AtomData; restrict; WordSys; module WithWords)

module _ (S : Shape) (ws : WordSys S) (𝒞 : ωCat≈) where
  private
    module W = WithWords S ws 𝒞

  -- atom data against the words ws, as atom data against the standard words
  fromW : W.AtomDataW → AtomData S 𝒞
  fromW d = restrict S 𝒞 (W.extendW d)

  -- with the same values on atoms
  fromW-κ : ∀ d g → ωCat≈._≈_ 𝒞 (AtomData.κ (fromW d) g) (W.AtomDataW.κ d g)
  fromW-κ d g = W.extendW-atom d g
