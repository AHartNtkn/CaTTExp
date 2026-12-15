------------------------------------------------------------------------
-- The associator and unitors are isomorphisms of shapes (ledger E16,
-- increment 2b).
--
-- `InvFun θ g gf fg`: if a function g on chains is a two-sided inverse
-- of the action f_θ of a shape map θ, then g is additive (because f_θ
-- is), its matrix ψ = (g(e_i))_i has lin d ψ = g d, and Compose.invM
-- makes ψ a shape map (`invFunM`), inverse to θ on chains.
--
--   * `lunitInv T : ShapeMap (pointS ⊗S T) T`, from λ⁻¹(d) = the one row
--     of d read as a 1 × M matrix;
--   * `runitInv S : ShapeMap (S ⊗S pointS) S`, from ρ⁻¹(d) = the one
--     column of d;
--   * `assocInv S T U : ShapeMap (S ⊗S (T ⊗S U)) ((S ⊗S T) ⊗S U)`, from
--     the inverse rearrangement of the three-index array.
--
-- Each comes with both inverse laws on chains (`*-linv`, `*-rinv`:
-- f_{θ⁻¹} ∘ f_θ = id and f_θ ∘ f_{θ⁻¹} = id). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Inverses where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.BasisCheck using (mapV)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.Cylinder using (units; lin-units; lin-hom)
open import CaTTExp.Strict.GrayTensor.Layout
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc)
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Compose

private
  hd : ∀ {A : Set} → Vec A 1 → A
  hd (x ∷ []) = x

  e0 : Vec Nat 1
  e0 = unit 0

  ⊙e0 : ∀ a → a ⊙ e0 ≡ a ∷ []
  ⊙e0 zero    = refl
  ⊙e0 (suc a) = cong ((1 ∷ []) +c_) (⊙e0 a)

  1⊙ : ∀ {m} (v : Vec Nat m) → 1 ⊙ v ≡ v
  1⊙ v = trans (+c-comm v 0c) (+c-id v)

  map-inv : ∀ {A B : Set} (f : B → A) (g : A → B) → (∀ x → f (g x) ≡ x) →
            ∀ {m} (xs : Vec A m) → mapV f (mapV g xs) ≡ xs
  map-inv f g fg []       = refl
  map-inv f g fg (x ∷ xs) = cong₂ _∷_ (fg x) (map-inv f g fg xs)

------------------------------------------------------------------------
-- A two-sided inverse on chains gives an inverse shape map.

module InvFun {S T : Shape} (θ : ShapeMap S T) (g : Chn (Shape.N T) → Chn (Shape.N S))
              (gf : ∀ c → g (MapFacts.f θ c) ≡ c) (fg : ∀ d → MapFacts.f θ (g d) ≡ d) where
  private
    module Fθ = MapFacts θ

  g-+ : ∀ a b → g (a +c b) ≡ g a +c g b
  g-+ a b =
    trans (cong g (cong₂ _+c_ (sym (fg a)) (sym (fg b))))
      (trans (cong g (sym (Fθ.f-+ (g a) (g b)))) (gf (g a +c g b)))

  g-0 : g 0c ≡ 0c
  g-0 = trans (cong g (sym (lin-0 (ShapeMap.Q θ)))) (gf 0c)

  ψ : Vec (Chn (Shape.N S)) (Shape.N T)
  ψ = mapV g (units (Shape.N T))

  linψ : ∀ d → lin d ψ ≡ g d
  linψ d = trans (lin-hom g g-+ g-0 d (units _)) (cong g (lin-units d))

  inv : ShapeMap T S
  inv = invM θ ψ (λ c → trans (linψ (Fθ.f c)) (gf c)) (λ d → trans (cong Fθ.f (linψ d)) (fg d))

invFunM : ∀ {S T} (θ : ShapeMap S T) (g : Chn (Shape.N T) → Chn (Shape.N S)) →
          (∀ c → g (MapFacts.f θ c) ≡ c) → (∀ d → MapFacts.f θ (g d) ≡ d) → ShapeMap T S
invFunM θ g gf fg = InvFun.inv θ g gf fg

------------------------------------------------------------------------
-- Left unitor.

module LeftInv (T : Shape) where
  private
    M = Shape.N T
    gpt = Basis.gdeg (Shape.B pointS)
    open Left T

  lu⁻ : Chn (1 * M) → Chn M
  lu⁻ d = hd (unflat gpt d)

  lu⁻-lu : ∀ c → lu⁻ (lu c) ≡ c
  lu⁻-lu c = trans (cong hd (unflat-flat gpt (outer e0 c))) (1⊙ c)

  lu-lu⁻ : ∀ d → lu (lu⁻ d) ≡ d
  lu-lu⁻ d = trans (cong (flatA gpt) (row (unflat gpt d))) (flat-unflat gpt d)
    where
    row : (X : Mat 1 M) → outer e0 (hd X) ≡ X
    row (x ∷ []) = cong (_∷ []) (1⊙ x)

  linλ : ∀ c → MapFacts.f lunitM c ≡ lu c
  linλ c = trans (lin-hom lu lu-+ lu-0 c (units M)) (cong lu (lin-units c))

  gf : ∀ c → lu⁻ (MapFacts.f lunitM c) ≡ c
  gf c = trans (cong lu⁻ (linλ c)) (lu⁻-lu c)

  fg : ∀ d → MapFacts.f lunitM (lu⁻ d) ≡ d
  fg d = trans (linλ (lu⁻ d)) (lu-lu⁻ d)

  lunitInv : ShapeMap (pointS ⊗S T) T
  lunitInv = invFunM lunitM lu⁻ gf fg

  lunit-linv : ∀ c → MapFacts.f lunitInv (MapFacts.f lunitM c) ≡ c
  lunit-linv c = trans (InvFun.linψ lunitM lu⁻ gf fg (MapFacts.f lunitM c)) (trans (cong lu⁻ (linλ c)) (lu⁻-lu c))

  lunit-rinv : ∀ d → MapFacts.f lunitM (MapFacts.f lunitInv d) ≡ d
  lunit-rinv d = trans (cong (MapFacts.f lunitM) (InvFun.linψ lunitM lu⁻ gf fg d)) (trans (linλ (lu⁻ d)) (lu-lu⁻ d))

------------------------------------------------------------------------
-- Right unitor.

module RightInv (S : Shape) where
  private
    N = Shape.N S
    gB = Basis.gdeg (Shape.B S)
    open Right S

  ru⁻ : Chn (N * 1) → Chn N
  ru⁻ d = mapV hd (unflat gB d)

  ru⁻-ru : ∀ c → ru⁻ (ru c) ≡ c
  ru⁻-ru c = trans (cong (mapV hd) (unflat-flat gB (outer c e0))) (col c)
    where
    col : ∀ {m} (c : Vec Nat m) → mapV hd (outer c e0) ≡ c
    col []      = refl
    col (a ∷ c) = cong₂ _∷_ (cong hd (⊙e0 a)) (col c)

  ru-ru⁻ : ∀ d → ru (ru⁻ d) ≡ d
  ru-ru⁻ d = trans (cong (flatA gB) (col (unflat gB d))) (flat-unflat gB d)
    where
    col : ∀ {m} (X : Mat m 1) → outer (mapV hd X) e0 ≡ X
    col []             = refl
    col ((a ∷ []) ∷ X) = cong₂ _∷_ (⊙e0 a) (col X)

  linρ : ∀ c → MapFacts.f runitM c ≡ ru c
  linρ c = trans (lin-hom ru ru-+ ru-0 c (units N)) (cong ru (lin-units c))

  gf : ∀ c → ru⁻ (MapFacts.f runitM c) ≡ c
  gf c = trans (cong ru⁻ (linρ c)) (ru⁻-ru c)

  fg : ∀ d → MapFacts.f runitM (ru⁻ d) ≡ d
  fg d = trans (linρ (ru⁻ d)) (ru-ru⁻ d)

  runitInv : ShapeMap (S ⊗S pointS) S
  runitInv = invFunM runitM ru⁻ gf fg

  runit-linv : ∀ c → MapFacts.f runitInv (MapFacts.f runitM c) ≡ c
  runit-linv c = trans (InvFun.linψ runitM ru⁻ gf fg (MapFacts.f runitM c)) (trans (cong ru⁻ (linρ c)) (ru⁻-ru c))

  runit-rinv : ∀ d → MapFacts.f runitM (MapFacts.f runitInv d) ≡ d
  runit-rinv d = trans (cong (MapFacts.f runitM) (InvFun.linψ runitM ru⁻ gf fg d)) (trans (linρ (ru⁻ d)) (ru-ru⁻ d))

------------------------------------------------------------------------
-- Associator.

module AssocInv (S T U : Shape) where
  private
    N = Shape.N S
    M = Shape.N T
    P = Shape.N U
    gB = Basis.gdeg (Shape.B S)
    gC = Basis.gdeg (Shape.B T)
    gBC = TensorLay.gdeg⊗ (Shape.B S) (Shape.B T)
    open Assoc S T U

  α⁻ : Chn (N * (M * P)) → Chn ((N * M) * P)
  α⁻ d = flatA gBC (flatA gB (mapV (unflatA {M = P} gC) (unflat gB d)))

  α⁻-α : ∀ c → α⁻ (α c) ≡ c
  α⁻-α c =
    trans (cong (λ X → flatA gBC (flatA gB (mapV (unflatA {M = P} gC) X)))
                (unflat-flat gB (mapV (flatA gC) (unflatA gB (unflat gBC c)))))
      (trans (cong (λ X → flatA gBC (flatA gB X)) (map-inv (unflatA gC) (flatA gC) (unflatA-flatA gC) _))
        (trans (cong (flatA gBC) (flatA-unflatA gB (unflat gBC c))) (flat-unflat gBC c)))

  α-α⁻ : ∀ d → α (α⁻ d) ≡ d
  α-α⁻ d =
    trans (cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X)))
                (unflat-flat gBC (flatA gB (mapV (unflatA {M = P} gC) (unflat gB d)))))
      (trans (cong (λ X → flatA gB (mapV (flatA gC) X)) (unflatA-flatA gB (mapV (unflatA gC) (unflat gB d))))
        (trans (cong (flatA gB) (map-inv (flatA gC) (unflatA gC) (flatA-unflatA gC) (unflat gB d)))
               (flat-unflat gB d)))

  linα : ∀ c → MapFacts.f assocM c ≡ α c
  linα c = trans (lin-hom α α-+ α-0 c (units _)) (cong α (lin-units c))

  gf : ∀ c → α⁻ (MapFacts.f assocM c) ≡ c
  gf c = trans (cong α⁻ (linα c)) (α⁻-α c)

  fg : ∀ d → MapFacts.f assocM (α⁻ d) ≡ d
  fg d = trans (linα (α⁻ d)) (α-α⁻ d)

  assocInv : ShapeMap (S ⊗S (T ⊗S U)) ((S ⊗S T) ⊗S U)
  assocInv = invFunM assocM α⁻ gf fg

  assoc-linv : ∀ c → MapFacts.f assocInv (MapFacts.f assocM c) ≡ c
  assoc-linv c = trans (InvFun.linψ assocM α⁻ gf fg (MapFacts.f assocM c)) (trans (cong α⁻ (linα c)) (α⁻-α c))

  assoc-rinv : ∀ d → MapFacts.f assocM (MapFacts.f assocInv d) ≡ d
  assoc-rinv d = trans (cong (MapFacts.f assocM) (InvFun.linψ assocM α⁻ gf fg d)) (trans (linα (α⁻ d)) (α-α⁻ d))
