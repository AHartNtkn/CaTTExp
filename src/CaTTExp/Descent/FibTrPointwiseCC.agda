------------------------------------------------------------------------
-- Ledger E25 (notes/kernel-soundness.md §43.5; spec §9.2 (FIB-tr);
-- notes/reviews/fib-tr-lift-form-check-2026-12-22.md §1.3, H1;
-- notes/reviews/semistrict-surface-heads-r7-rigid-reading-2026-12-22.md
-- §7): the pointwise premise of (tr-cc) is unsound, and the
-- distinguished premise repairs it, in the countermodel.
--
-- Setting of the countermodel.  X = B = ⊤, c = 1, so tr_c ≃ 1 and
-- λ_c is an identity.  E = F is the walking 2-cell D² of
-- `DJCocartFamilies` (θ := α : φ ⇒ ψ : 0 → 1, locally posetal and
-- antisymmetric).  W = D¹, s = φ, T = ψ.  A 2-cell s ⇒ T between maps
-- D¹ → F is a lax transformation: components at the two points of D¹
-- (endo-1-cells of 0 and of 1) and a naturality cell
-- c₁ ∘ φ ⇒ ψ ∘ c₀.  Since λ_c is an identity, the LIFT₀ filler of
-- (tr-lift) at such a cell is the cell itself (R_{s,T} is the identity
-- up to unit laws).
--
-- Over ⊤ every invertible arrow is cocartesian, and in D² the only
-- invertible arrows are identities.  So "components at points are
-- cocartesian" is `PointwiseCocart`.  "Naturality cells distinguished"
-- is, over ⊤, "each naturality cell is the lift of an identity cell",
-- that is, invertible: `Distinguished` asks for its reverse.
--
-- Proven content.
--   pointwise-unsound : the cell θ̂ with identity components and
--     naturality cell θ satisfies the pointwise premise, but is not
--     invertible.  So (tr-cc) with the pointwise premise fails here.
--   θ̂-not-distinguished : the repaired premise excludes θ̂.
--   distinguished-sound : every distinguished cell s ⇒ T is invertible
--     (it has an inverse lax transformation), so the repaired (tr-cc)
--     holds in this model.
-- `Inv` is existence of a cell T ⇒ s whose components compose with
-- C's to identities; in a locally posetal antisymmetric 2-category
-- the equations on naturality cells hold automatically.
--
-- Not encoded: (tr-lift) at higher cells, general X, B, c, and the
-- soundness of the distinguished (tr-cc) in general (paper: the check
-- §1.3).  No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.FibTrPointwiseCC where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartFamilies
  using (O; o0; o1; H; hid; φ; ψ; _∘h_; L; lrefl; α)

-- 2-cells s ⇒ T between the maps D¹ → D² classifying s and T.
record Cell (s T : H o0 o1) : Set where
  field
    c₀  : H o0 o0
    c₁  : H o1 o1
    nat : L (c₁ ∘h s) (T ∘h c₀)
open Cell

-- Endo-1-cells of an object of D² are identities.
endo-id : ∀ {x} (k : H x x) → k ≡ hid
endo-id hid = refl

PointwiseCocart : ∀ {s T} → Cell s T → Set
PointwiseCocart C = (c₀ C ≡ hid) × (c₁ C ≡ hid)

-- Every cell s ⇒ T meets the pointwise premise.
pointwise-always : ∀ {s T} (C : Cell s T) → PointwiseCocart C
pointwise-always C = endo-id (c₀ C) , endo-id (c₁ C)

Inv : ∀ {s T} → Cell s T → Set
Inv {s} {T} C = Σ (Cell T s) λ D →
  ((c₀ D ∘h c₀ C) ≡ hid) × ((c₁ D ∘h c₁ C) ≡ hid)

-- Distinguished over ⊤: the naturality cell is invertible.
Distinguished : ∀ {s T} → Cell s T → Set
Distinguished {s} {T} C = L (T ∘h c₀ C) (c₁ C ∘h s)

θ̂ : Cell φ ψ
θ̂ = record { c₀ = hid ; c₁ = hid ; nat = α }

-- No cell ψ ⇒ φ exists: its naturality cell would be L ψ φ.
no-ψ⇒φ : Cell ψ φ → ⊥
no-ψ⇒φ record { c₀ = hid ; c₁ = hid ; nat = () }

pointwise-unsound : PointwiseCocart θ̂ × ¬ Inv θ̂
pointwise-unsound = (refl , refl) , λ { (D , _) → no-ψ⇒φ D }

θ̂-not-distinguished : ¬ Distinguished θ̂
θ̂-not-distinguished ()

distinguished-sound : ∀ {s T} (C : Cell s T) → Distinguished C → Inv C
distinguished-sound {φ} {φ} record { c₀ = hid ; c₁ = hid } d =
  record { c₀ = hid ; c₁ = hid ; nat = d } , refl , refl
distinguished-sound {φ} {ψ} record { c₀ = hid ; c₁ = hid } ()
distinguished-sound {ψ} {φ} record { c₀ = hid ; c₁ = hid } d =
  record { c₀ = hid ; c₁ = hid ; nat = d } , refl , refl
distinguished-sound {ψ} {ψ} record { c₀ = hid ; c₁ = hid } d =
  record { c₀ = hid ; c₁ = hid ; nat = d } , refl , refl
