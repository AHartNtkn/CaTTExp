------------------------------------------------------------------------
-- Bimorphisms from values on atoms (ledger E16, increment 5c, existence
-- half of the cellwise form).
--
-- `AtomBim 𝒞 𝒟 ℰ`: for every pair of shapes S, T and cells
-- x : S → 𝒞, y : T → 𝒟, values on the atoms of S ⊗ T (with their
-- dimension and boundary conditions: ShapeFree.AtomData), such that
--   * the values respect ≃F of x and y (`κ-cong`), and
--   * naturality holds on atoms: the value of (x⟨θ⟩, y) on an atom g
--     of S ⊗ T is the value of the extension of (x, y) on ν(θ ⊗ id)(g),
--     i.e. of its reindexing along θ ⊗ id on g (`κ-natL`), and likewise
--     on the right (`κ-natR`). Reindexing is the opaque _⟨_⟩ of
--     Enriched, so that Agda does not normalize ν(θ ⊗ id) in the field
--     types.
--
-- `toBim`: every AtomBim extends (ShapeFree.extend, here `extO`) to a bimorphism
-- whose value on each atom is the given one (`toBim-atom`).
-- `fromBim`: every bimorphism restricts to an AtomBim, and
-- `fromBim-toBim` says extending the restriction gives back the
-- bimorphism up to ≃F. So bimorphisms are exactly families of atom
-- values natural on atoms. By CaTTExp.Strict.GrayTensor.Cellwise, the
-- values on atoms of S ⊗ T are in turn the values on top atoms of pairs
-- of globes. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.CellwiseExist where

open import CaTTExp.Prelude
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM; νS; CellOf)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Enriched using (Bimorphism; _⟨_⟩; ⟨⟩-app)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree
  using (Atom; atom; AtomData; extend; extend-atom; restrict) renaming (unique to uniqueS)

-- The free extension of atom values, under an opaque name: Agda
-- normalizes record field types, and normalizing `extend` on a tensor
-- shape does not finish. `extO-atom` is all that is used of it.
opaque
  extO : ∀ S (ℰ : ωCat≈) → AtomData S ℰ → CellOf S ℰ
  extO S ℰ d = extend S ℰ d

  extO-atom : ∀ S (ℰ : ωCat≈) (d : AtomData S ℰ) g →
              ωCat≈._≈_ ℰ (Functor≈.F (extO S ℰ d) (atom S g)) (AtomData.κ d g)
  extO-atom S ℰ d g = extend-atom S ℰ d g

record AtomBim (𝒞 𝒟 ℰ : ωCat≈) : Set where
  private
    module E = ωCat≈ ℰ
  field
    κ : ∀ S T → CellOf S 𝒞 → CellOf T 𝒟 → AtomData (S ⊗S T) ℰ
    κ-cong : ∀ {S T} {x x′ : CellOf S 𝒞} {y y′ : CellOf T 𝒟} → _≃F_ {νS S} {𝒞} x x′ → _≃F_ {νS T} {𝒟} y y′ →
             ∀ g → AtomData.κ (κ S T x y) g E.≈ AtomData.κ (κ S T x′ y′) g
    κ-natL : ∀ {S S′ T} (θ : ShapeMap S S′) (x : CellOf S′ 𝒞) (y : CellOf T 𝒟) (g : Atom (S ⊗S T)) →
             AtomData.κ (κ S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y) g
             E.≈ Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S T} {S′ ⊗S T} (extO (S′ ⊗S T) ℰ (κ S′ T x y)) (_⊗M_ {S} {S′} {T} {T} θ (idM T)))
                            (atom (S ⊗S T) g)
    κ-natR : ∀ {S T T′} (φ : ShapeMap T T′) (x : CellOf S 𝒞) (y : CellOf T′ 𝒟) (g : Atom (S ⊗S T)) →
             AtomData.κ (κ S T x (_⟨_⟩ {𝒟} {T} {T′} y φ)) g
             E.≈ Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S T} {S ⊗S T′} (extO (S ⊗S T′) ℰ (κ S T′ x y)) (_⊗M_ {S} {S} {T} {T′} (idM S) φ))
                            (atom (S ⊗S T) g)

module _ {𝒞 𝒟 ℰ : ωCat≈} where
  private
    module E = ωCat≈ ℰ

  ----------------------------------------------------------------------
  -- Atom values extend to a bimorphism.

  module ToBim (A : AtomBim 𝒞 𝒟 ℰ) where
    private
      module A = AtomBim A

    Fx : ∀ S T → CellOf S 𝒞 → CellOf T 𝒟 → CellOf (S ⊗S T) ℰ
    Fx S T x y = extO (S ⊗S T) ℰ (A.κ S T x y)

    Fx-atom : ∀ S T x y g → Functor≈.F (Fx S T x y) (atom (S ⊗S T) g) E.≈ AtomData.κ (A.κ S T x y) g
    Fx-atom S T x y g = extO-atom (S ⊗S T) ℰ (A.κ S T x y) g

    Fx-cong : ∀ {S T} {x x′ : CellOf S 𝒞} {y y′ : CellOf T 𝒟} → _≃F_ {νS S} {𝒞} x x′ → _≃F_ {νS T} {𝒟} y y′ →
              _≃F_ {νS (S ⊗S T)} {ℰ} (Fx S T x y) (Fx S T x′ y′)
    Fx-cong {S} {T} {x} {x′} {y} {y′} ex ey =
      uniqueS (S ⊗S T) ℰ (Fx S T x y) (Fx S T x′ y′) λ g →
        E.≈-trans (Fx-atom S T x y g) (E.≈-trans (A.κ-cong ex ey g) (E.≈-sym (Fx-atom S T x′ y′ g)))

    Fx-natL : ∀ {S S′ T} (θ : ShapeMap S S′) (x : CellOf S′ 𝒞) (y : CellOf T 𝒟) →
              _≃F_ {νS (S ⊗S T)} {ℰ} (Fx S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y)
                   (_⟨_⟩ {ℰ} {S ⊗S T} {S′ ⊗S T} (Fx S′ T x y) (_⊗M_ {S} {S′} {T} {T} θ (idM T)))
    Fx-natL {S} {S′} {T} θ x y =
      uniqueS (S ⊗S T) ℰ (Fx S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y)
                         (_⟨_⟩ {ℰ} {S ⊗S T} {S′ ⊗S T} (Fx S′ T x y) θ⊗) λ g →
        E.≈-trans (Fx-atom S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y g)
          (A.κ-natL θ x y g)
      where θ⊗ = _⊗M_ {S} {S′} {T} {T} θ (idM T)

    Fx-natR : ∀ {S T T′} (φ : ShapeMap T T′) (x : CellOf S 𝒞) (y : CellOf T′ 𝒟) →
              _≃F_ {νS (S ⊗S T)} {ℰ} (Fx S T x (_⟨_⟩ {𝒟} {T} {T′} y φ))
                   (_⟨_⟩ {ℰ} {S ⊗S T} {S ⊗S T′} (Fx S T′ x y) (_⊗M_ {S} {S} {T} {T′} (idM S) φ))
    Fx-natR {S} {T} {T′} φ x y =
      uniqueS (S ⊗S T) ℰ (Fx S T x (_⟨_⟩ {𝒟} {T} {T′} y φ))
                         (_⟨_⟩ {ℰ} {S ⊗S T} {S ⊗S T′} (Fx S T′ x y) ⊗φ) λ g →
        E.≈-trans (Fx-atom S T x (_⟨_⟩ {𝒟} {T} {T′} y φ) g)
          (A.κ-natR φ x y g)
      where ⊗φ = _⊗M_ {S} {S} {T} {T′} (idM S) φ

  toBim : AtomBim 𝒞 𝒟 ℰ → Bimorphism 𝒞 𝒟 ℰ
  Bimorphism.F      (toBim A) = ToBim.Fx A
  Bimorphism.F-cong (toBim A) = ToBim.Fx-cong A
  Bimorphism.natL   (toBim A) = ToBim.Fx-natL A
  Bimorphism.natR   (toBim A) = ToBim.Fx-natR A

  -- the bimorphism takes the given values on atoms
  -- (Bimorphism.F (toBim A) is ToBim.Fx A by definition)
  toBim-atom : ∀ (A : AtomBim 𝒞 𝒟 ℰ) S T x y g →
               Functor≈.F (ToBim.Fx A S T x y) (atom (S ⊗S T) g) E.≈ AtomData.κ (AtomBim.κ A S T x y) g
  toBim-atom A = ToBim.Fx-atom A

  ----------------------------------------------------------------------
  -- Every bimorphism arises this way.

  fromBim : Bimorphism 𝒞 𝒟 ℰ → AtomBim 𝒞 𝒟 ℰ
  fromBim Φ = record { κ = κ′ ; κ-cong = cong′ ; κ-natL = natL′ ; κ-natR = natR′ }
    where
    module Φ = Bimorphism Φ
    κ′ : ∀ S T → CellOf S 𝒞 → CellOf T 𝒟 → AtomData (S ⊗S T) ℰ
    κ′ S T x y = restrict (S ⊗S T) ℰ (Φ.F S T x y)
    -- the extension of a restriction is the functor itself
    back : ∀ S T x y → _≃F_ {νS (S ⊗S T)} {ℰ} (extO (S ⊗S T) ℰ (κ′ S T x y)) (Φ.F S T x y)
    back S T x y = uniqueS (S ⊗S T) ℰ (extO (S ⊗S T) ℰ (κ′ S T x y)) (Φ.F S T x y)
                     (extO-atom (S ⊗S T) ℰ (κ′ S T x y))
    cong′ : ∀ {S T} {x x′ : CellOf S 𝒞} {y y′ : CellOf T 𝒟} → _≃F_ {νS S} {𝒞} x x′ → _≃F_ {νS T} {𝒟} y y′ →
            ∀ g → AtomData.κ (κ′ S T x y) g E.≈ AtomData.κ (κ′ S T x′ y′) g
    cong′ {S} {T} ex ey g = Φ.F-cong ex ey (atom (S ⊗S T) g)
    natL′ : ∀ {S S′ T} (θ : ShapeMap S S′) (x : CellOf S′ 𝒞) (y : CellOf T 𝒟) (g : Atom (S ⊗S T)) →
            AtomData.κ (κ′ S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y) g
            E.≈ Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S T} {S′ ⊗S T} (extO (S′ ⊗S T) ℰ (κ′ S′ T x y)) (_⊗M_ {S} {S′} {T} {T} θ (idM T)))
                           (atom (S ⊗S T) g)
    natL′ {S} {S′} {T} θ x y g =
      E.≈-trans (Φ.natL θ x y (atom (S ⊗S T) g))
        (E.≈-trans (E.≈-reflexive (⟨⟩-app {ℰ} {S ⊗S T} {S′ ⊗S T} (Φ.F S′ T x y) θ⊗ (atom (S ⊗S T) g)))
          (E.≈-trans (E.≈-sym (back S′ T x y (Functor≈.F (νM {S ⊗S T} {S′ ⊗S T} θ⊗) (atom (S ⊗S T) g))))
            (E.≈-reflexive (sym (⟨⟩-app {ℰ} {S ⊗S T} {S′ ⊗S T} (extO (S′ ⊗S T) ℰ (κ′ S′ T x y)) θ⊗ (atom (S ⊗S T) g))))))
      where θ⊗ = _⊗M_ {S} {S′} {T} {T} θ (idM T)
    natR′ : ∀ {S T T′} (φ : ShapeMap T T′) (x : CellOf S 𝒞) (y : CellOf T′ 𝒟) (g : Atom (S ⊗S T)) →
            AtomData.κ (κ′ S T x (_⟨_⟩ {𝒟} {T} {T′} y φ)) g
            E.≈ Functor≈.F (_⟨_⟩ {ℰ} {S ⊗S T} {S ⊗S T′} (extO (S ⊗S T′) ℰ (κ′ S T′ x y)) (_⊗M_ {S} {S} {T} {T′} (idM S) φ))
                           (atom (S ⊗S T) g)
    natR′ {S} {T} {T′} φ x y g =
      E.≈-trans (Φ.natR φ x y (atom (S ⊗S T) g))
        (E.≈-trans (E.≈-reflexive (⟨⟩-app {ℰ} {S ⊗S T} {S ⊗S T′} (Φ.F S T′ x y) ⊗φ (atom (S ⊗S T) g)))
          (E.≈-trans (E.≈-sym (back S T′ x y (Functor≈.F (νM {S ⊗S T} {S ⊗S T′} ⊗φ) (atom (S ⊗S T) g))))
            (E.≈-reflexive (sym (⟨⟩-app {ℰ} {S ⊗S T} {S ⊗S T′} (extO (S ⊗S T′) ℰ (κ′ S T′ x y)) ⊗φ (atom (S ⊗S T) g))))))
      where ⊗φ = _⊗M_ {S} {S} {T} {T′} (idM S) φ

  -- extending the restriction gives back the bimorphism
  fromBim-toBim : ∀ (Φ : Bimorphism 𝒞 𝒟 ℰ) S T x y →
                  _≃F_ {νS (S ⊗S T)} {ℰ} (ToBim.Fx (fromBim Φ) S T x y) (Bimorphism.F Φ S T x y)
  fromBim-toBim Φ S T x y =
    uniqueS (S ⊗S T) ℰ (ToBim.Fx (fromBim Φ) S T x y) (Bimorphism.F Φ S T x y)
      (toBim-atom (fromBim Φ) S T x y)
