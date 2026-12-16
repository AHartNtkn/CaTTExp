------------------------------------------------------------------------
-- The strictly-invertible reading of mode inv (ledger C5b): what a
-- model of the biclosed kernel (Model.agda) must add so that "strictly
-- invertible cell" has a meaning, and the facts about invertibility
-- that Theorem S uses.  No postulates.
--
-- A model only has cells as operations with a globe ⟦Dⁿ⟧ in a time
-- slot (RowSem.CellAt), faces as restriction along δ^± and identities
-- as degen.  For each gap g and multimap type M, those cells should
-- form a strict ω-category (the hom ω-category of operations, obtained
-- by currying the gap, `free-objects-proofs.md` §5.4).  CellStr asks
-- for its compositions ∘_j (vc j g) and the strict ω-category laws
-- the proof needs, each stated for composable cells only:
--   * the globes are co-globular (so faces of faces agree);
--   * typing and faces of composites;
--   * the unit and associativity laws of the top composition;
--   * interchange of a lower composition with the top one, and that a
--     lower composite of identities is an identity;
--   * a choice of inverse invv for the cells that have one (inverses
--     are unique in a strict ω-category, so this is a choice function
--     for a unique object, not extra structure);
--   * the operations of the model act on cells by strict ω-functors as
--     far as invertibility goes: whiskering a cell by operations and
--     plugging it into an operation preserve strict invertibility, and
--     so do the row maps r and their inverses r⁻¹ (Lemma S1: r is an
--     isomorphism of hom ω-categories).
-- IsInv n g M x: the (suc n)-cell x at gap g of M has a two-sided
-- inverse for the top composition ∘_n.
--
-- On paper, all of this holds in the strict model 𝔖 (strict
-- ω-categories with the Gray tensor; its hom ω-categories of operations
-- are strict ω-categories and the multicategory operations act on them
-- by strict ω-functors).  No CellStr for 𝔖 is built in Agda yet, and
-- for Steiner/DayModel none exists for an arbitrary valuation of the
-- object variables (Inv/DayNoCells; ledger C5b′).  DiscModel /
-- Inv/DiscCells give a
-- concrete instance in which invertible 1-cells need not be identities.
-- vc composes in diagrammatic order: vc j g x y is x then y.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model

module CaTTExp.Gray.Biclosed.Inv.CellStr (𝔐 : Model) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.Rows using (H; B; rgap; leq)
open Model 𝔐
open import CaTTExp.Gray.Biclosed.ModelFacts 𝔐
open import CaTTExp.Gray.Biclosed.RowSem 𝔐

------------------------------------------------------------------------
-- Faces, iterated faces and iterated identities

-- the α-face of a (suc n)-cell at gap g
∂ : Bool → Nat → Nat → V → V
∂ α n g x = pc x g (δ α n)

-- from an (m + j)-cell down to its j-dimensional α-face
∂^ : Bool → Nat → Nat → Nat → V → V
∂^ α j zero    g x = x
∂^ α j (suc m) g x = ∂^ α j m g (∂ α (m + j) g x)

-- from a (suc j)-cell up to the iterated identity (suc (m + j))-cell
lift : Nat → Nat → Nat → V → V
lift j zero    g a = a
lift j (suc m) g a = degen (suc (m + j)) g (lift j m g a)

------------------------------------------------------------------------
-- Strict invertibility, for a given composition

record IsInv (vc : Nat → Nat → V → V → V) (n g : Nat) (M : MTy) (x : V) : Set where
  field
    iv  : V
    ivC : CellAt (suc n) g M iv
    ivS : ∂ false n g iv ≈ ∂ true n g x
    ivT : ∂ true n g iv ≈ ∂ false n g x
    ivL : vc n g x iv ≈ degen n g (∂ false n g x)
    ivR : vc n g iv x ≈ degen n g (∂ true n g x)
open IsInv public

------------------------------------------------------------------------
-- The structure

record CellStr : Set₁ where
  field
    vc   : Nat → Nat → V → V → V    -- vc j g x y = x ∘_j y, both cells at gap g
    invv : Nat → Nat → V → V        -- invv n g x : the inverse of an invertible (suc n)-cell

    vc-cong : ∀ j g {x x′ y y′} → x ≈ x′ → y ≈ y′ → vc j g x y ≈ vc j g x′ y′

    -- the globes are co-globular: δ^β ∘ δ^α = δ^α ∘ δ^α
    glob : ∀ α β n → pc (δ β (suc n)) 0 (δ α n) ≈ pc (δ α (suc n)) 0 (δ α n)

    -- typing and faces of composites
    T-vc : ∀ {j m g M x y} → CellAt (suc (m + j)) g M x → CellAt (suc (m + j)) g M y →
           ∂^ true j (suc m) g x ≈ ∂^ false j (suc m) g y →
           CellAt (suc (m + j)) g M (vc j g x y)
    vc-src : ∀ {j g M x y} → CellAt (suc j) g M x → CellAt (suc j) g M y →
             ∂ true j g x ≈ ∂ false j g y → ∂ false j g (vc j g x y) ≈ ∂ false j g x
    vc-tgt : ∀ {j g M x y} → CellAt (suc j) g M x → CellAt (suc j) g M y →
             ∂ true j g x ≈ ∂ false j g y → ∂ true j g (vc j g x y) ≈ ∂ true j g y
    vc-face : ∀ {j m g M x y} α → CellAt (suc (suc m + j)) g M x → CellAt (suc (suc m + j)) g M y →
              ∂^ true j (suc (suc m)) g x ≈ ∂^ false j (suc (suc m)) g y →
              ∂ α (suc m + j) g (vc j g x y) ≈ vc j g (∂ α (suc m + j) g x) (∂ α (suc m + j) g y)

    -- the top composition is a category with identities degen
    vc-unit-l : ∀ {j g M x} → CellAt (suc j) g M x → vc j g (degen j g (∂ false j g x)) x ≈ x
    vc-unit-r : ∀ {j g M x} → CellAt (suc j) g M x → vc j g x (degen j g (∂ true j g x)) ≈ x
    vc-assoc : ∀ {j g M x y z} → CellAt (suc j) g M x → CellAt (suc j) g M y → CellAt (suc j) g M z →
             ∂ true j g x ≈ ∂ false j g y → ∂ true j g y ≈ ∂ false j g z →
             vc j g (vc j g x y) z ≈ vc j g x (vc j g y z)

    -- a lower composition is a functor for the top one
    xch : ∀ {j m g M x x′ y y′} →
          CellAt (suc (suc m + j)) g M x → CellAt (suc (suc m + j)) g M x′ →
          CellAt (suc (suc m + j)) g M y → CellAt (suc (suc m + j)) g M y′ →
          ∂ true (suc m + j) g x ≈ ∂ false (suc m + j) g x′ →
          ∂ true (suc m + j) g y ≈ ∂ false (suc m + j) g y′ →
          ∂^ true j (suc (suc m)) g x ≈ ∂^ false j (suc (suc m)) g y →
          ∂^ true j (suc (suc m)) g x′ ≈ ∂^ false j (suc (suc m)) g y′ →
          vc j g (vc (suc m + j) g x x′) (vc (suc m + j) g y y′)
            ≈ vc (suc m + j) g (vc j g x y) (vc j g x′ y′)
    vc-degen : ∀ {j m g M a b} → CellAt (suc (m + j)) g M a → CellAt (suc (m + j)) g M b →
               ∂^ true j (suc m) g a ≈ ∂^ false j (suc m) g b →
               vc j g (degen (suc (m + j)) g a) (degen (suc (m + j)) g b)
                 ≈ degen (suc (m + j)) g (vc j g a b)

    -- the inverse, where there is one
    invv-≈ : ∀ {n g M x} → CellAt (suc n) g M x → (i : IsInv vc n g M x) → invv n g x ≈ iv i

    -- the operations preserve strict invertibility
    Inv-whS : ∀ {F d Ms₁ Ms₂ vs₁ vs₂ Z} →
              F ∶ ((map out Ms₁ ++ dsrc (suc d) ++ map out Ms₂) ▸ Z) → Args vs₁ Ms₁ → Args vs₂ Ms₂ →
              IsInv vc d (length (map out Ms₁)) ((map out Ms₁ ++ map out Ms₂) ▸ Z) F →
              IsInv vc d (sumIns Ms₁) ((concatIns Ms₁ ++ concatIns Ms₂) ▸ Z) (whS (suc d) F vs₁ vs₂)
    Inv-arg : ∀ {F Ms₁ Y Ms₂ Z vs₁ x vs₂ Pre Post d} →
              F ∶ ((map out Ms₁ ++ Y ∷ map out Ms₂) ▸ Z) → Args vs₁ Ms₁ →
              x ∶ ((Pre ++ D (suc d) ∷ Post) ▸ Y) → Args vs₂ Ms₂ →
              IsInv vc d (length Pre) ((Pre ++ Post) ▸ Y) x →
              IsInv vc d (sumIns Ms₁ + length Pre) ((concatIns Ms₁ ++ Pre ++ Post ++ concatIns Ms₂) ▸ Z)
                    (cmpFrom F 0 (vs₁ ++ x ∷ vs₂))
    Inv-r : ∀ ρ {n g x} → T (leq g (length (ins (H ρ)))) → CellAt (suc n) g (H ρ) x →
            IsInv vc n g (H ρ) x → IsInv vc n (rgap ρ g) (B ρ) (rS ρ g (suc n) x)
    Inv-rinv : ∀ ρ {n g y} → T (leq g (length (ins (H ρ)))) → CellAt (suc n) (rgap ρ g) (B ρ) y →
               IsInv vc n (rgap ρ g) (B ρ) y → IsInv vc n g (H ρ) (rinvS ρ g (suc n) y)
