------------------------------------------------------------------------
-- Ledger S58 (notes/dj-over-l.md §11.1, review F3): the families
-- defect of DJ-cocart_L, stated for the marked image.
--
-- DJ-cocart_L as first stated: "a cell τ into a ↓ C is cocartesian iff
-- its filler Θ_τ is invertible".  At points (global elements) this is
-- `DJCocartLaxSlice.filler-iso→cocart` / `cocart→filler-iso`.  For a
-- family indexed by a non-trivial W it is false for the *marked image*
-- (the families of cocartesian lifts that CF-1 produces): those are
-- the families that factor through the marked cotensor, i.e. whose
-- naturality cells are invertible (pseudo), with pointwise invertible
-- filler.  The repaired clause is "τ is in the marked image iff τ is
-- pseudo and Θ_τ is pointwise invertible"; pointwise invertibility of
-- Θ_τ alone does not suffice.
--
-- The witness (the researcher's example).  C = D², the walking 2-cell
-- α : f ⇒ g : 0 → 1 (φ ⇒ ψ in the code, since f, g name the slice
-- fields), as a locally posetal antisymmetric 2-category;
-- a = 0.  W = D¹, and the family is the restriction of the contraction
-- of 0 ↓ D² (components the 1-cells (h, refl) : (0, id) → (c, h)) along
-- the 1-cell k = (1, α) : (1, f) → (1, g).  Its components are
-- (f, refl) and (g, refl), whose fillers are identities, and its
-- naturality cell at the arrow of W is α itself, which is not
-- invertible.  So it is a lax family with pointwise invertible filler
-- that is not pseudo, hence not in the marked image.
--
-- In this locally posetal setting all 2-cell equations hold, so a lax
-- family over D¹ (a lax transformation from the constant functor at
-- (0, id) to the functor picking k) is exactly the data of `LaxFam`:
-- two components and a naturality 2-cell k ∘ τ₀ ⇒ τ₁ (orientation of
-- DJLaxCounterexamples' header, with the constant side an identity).
-- "Pseudo" is invertibility of that cell, which in an antisymmetric
-- 2-category is equality of first components (and then of 1-cells,
-- `SHom-≡`).
--
-- `MarkedImage` is defined as Pseudo × FillerInv, not computed from
-- ℓ^♮.  The refutation only uses "marked image ⊆ Pseudo", which holds
-- by construction of the marked cotensor (its 1-cells are pseudo
-- squares).  The proven content is FillerInv ∧ ¬ Pseudo.
--
-- Not encoded: the distinguished reading (review F2), under which this
-- family *is* cocartesian at the strict height because every 2-cell of
-- a ↓ C is cartesian for the hom projection; and the general direction
-- "pseudo + pointwise invertible filler ⟹ marked image".  Both are on
-- paper (note §11.1).  No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.DJCocartFamilies where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat; module LaxSlice)

data O : Set where
  o0 o1 : O

data H : O → O → Set where
  hid : ∀ {x} → H x x
  φ ψ : H o0 o1

_∘h_ : ∀ {x y z} → H y z → H x y → H x z
hid ∘h k = k
φ ∘h hid = φ
ψ ∘h hid = ψ

data L : ∀ {x y} → H x y → H x y → Set where
  lrefl : ∀ {x y} {k : H x y} → L k k
  α     : L φ ψ

D² : PosCat
D² = record
  { Ob = O ; Hom = H ; id = hid ; _∘_ = _∘h_
  ; idl = λ _ → refl ; idr = idr ; assoc = assoc
  ; le = L ; le-irr = irr ; le-refl = lrefl ; le-tr = tr ; le-anti = anti
  ; whiskˡ = wl ; whiskʳ = wr }
  where
  idr : ∀ {x y} (k : H x y) → k ∘h hid ≡ k
  idr hid = refl
  idr φ = refl
  idr ψ = refl
  assoc : ∀ {w x y z} (h : H y z) (k : H x y) (l : H w x)
        → (h ∘h k) ∘h l ≡ h ∘h (k ∘h l)
  assoc hid k l = refl
  assoc φ hid l = refl
  assoc ψ hid l = refl
  irr : ∀ {x y} {k k′ : H x y} (p q : L k k′) → p ≡ q
  irr lrefl lrefl = refl
  irr α α = refl
  tr : ∀ {x y} {k l m : H x y} → L k l → L l m → L k m
  tr lrefl q = q
  tr α lrefl = α
  anti : ∀ {x y} {k l : H x y} → L k l → L l k → k ≡ l
  anti lrefl _ = refl
  wl : ∀ {x y z} (h : H y z) {k l : H x y} → L k l → L (h ∘h k) (h ∘h l)
  wl h lrefl = lrefl
  wl hid α = α
  wr : ∀ {x y z} {k l : H y z} (h : H x y) → L k l → L (k ∘h h) (l ∘h h)
  wr h lrefl = lrefl
  wr hid α = α

open LaxSlice D² o0
open PosCat D² using () renaming (_∘_ to _∘C_)
open SOb
open SHom

ι : SOb
ι = o0 ,ₒ hid

-- A lax family over D¹ in 0 ↓ D², out of the constant family at ι.
record LaxFam : Set where
  field
    X₀ X₁ : SOb
    k     : SHom X₀ X₁
    τ₀    : SHom ι X₀
    τ₁    : SHom ι X₁
    nat   : L (g (k ∘s τ₀)) (g τ₁)
open LaxFam

-- Pointwise invertible filler: each component's filler is an identity.
FillerInv : LaxFam → Set
FillerInv F = (g (τ₀ F) ∘C f ι) ≡ f (X₀ F) × (g (τ₁ F) ∘C f ι) ≡ f (X₁ F)

-- Pseudo: the naturality cell is invertible (here: an identity).
Pseudo : LaxFam → Set
Pseudo F = g (k F ∘s τ₀ F) ≡ g (τ₁ F)

-- The marked image: pseudo with pointwise invertible filler.
MarkedImage : LaxFam → Set
MarkedImage F = Pseudo F × FillerInv F

-- The restriction of the contraction along (1, α) : (1, f) → (1, g).
restricted-contraction : LaxFam
restricted-contraction = record
  { X₀ = o1 ,ₒ φ
  ; X₁ = o1 ,ₒ ψ
  ; k  = hid ,ₕ α
  ; τ₀ = φ ,ₕ lrefl
  ; τ₁ = ψ ,ₕ lrefl
  ; nat = α }

families-defect : FillerInv restricted-contraction
                × ¬ MarkedImage restricted-contraction
families-defect = (refl , refl) , λ { (() , _) }
