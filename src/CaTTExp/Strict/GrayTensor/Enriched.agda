------------------------------------------------------------------------
-- Lax Gray bimorphisms and Gray-enriched categories (ledger E16,
-- increment 3).
--
-- The Gray tensor C ⊗ D of strict ω-categories (Ara–Maltsiniotis
-- 1607.00668 App. A) is not built as a quotient. It is given by its
-- universal property: a functor C ⊗ D → E is a *bimorphism*, a family
--
--     F S T : CellOf S C → CellOf T D → CellOf (S ⊗S T) E
--
-- over all pairs of shapes (finite loop-free Steiner complexes closed
-- under ⊗, CaTTExp.Strict.GrayTensor.Shape), that respects ≃F and is
-- natural in each shape separately along maps of shapes:
--
--     F S T (x ∘ νθ) y  ≃  F S′ T x y ∘ ν(θ ⊗ id)     (θ : S → S′)
--     F S T x (y ∘ νφ)  ≃  F S T′ x y ∘ ν(id ⊗ φ)     (φ : T → T′).
--
-- Why this is the universal property of C ⊗ D: shapes contain Θ
-- (Shape: globS, and ⊗S), so every ω-category is the colimit of its
-- cells of shape in Θ (density, Berger 2002 / Weber 2007), and
-- ν(K) ⊗ ν(L) ≅ ν(K ⊗ L) for Steiner complexes (AM 1607.00668
-- Thm A.15, §A.16); C ⊗ D is the colimit of the ν(K ⊗ L) over pairs of
-- cells, and a cocone on that diagram is exactly a bimorphism. This
-- comparison with AM's tensor is cited, not formalized here; increment
-- 4 checks the definition on the cases where it can be compared
-- directly (cartesian enrichment; shapes). Naturality in each variable
-- separately should be equivalent to joint naturality because θ ⊗ φ
-- factors as (θ ⊗ id)(id ⊗ φ) and ν preserves composition; neither fact
-- is formalized yet (increment 2b). Functoriality of composition in each
-- variable is not a separate field: it is carried by naturality along
-- shape maps (composites are restrictions of pasting cells), relying on
-- the cited density and Steiner's full faithfulness (2004 Thm 5.11).
--
-- A Gray-enriched category has hom setoid ω-categories, composition
-- bimorphisms, identities as 0-cells (cells of shape D⁰), and
-- associativity and unit laws witnessed by the maps of shapes α, λ, ρ
-- (Assoc, Unitors): the two composites of x, y, z agree after
-- reindexing along α : (S ⊗ T) ⊗ U → S ⊗ (T ⊗ U), and composing with
-- an identity agrees with the original cell after reindexing along λ
-- or ρ. All laws are ≃F (cellwise ≈), so targets are setoid
-- ω-categories and carriers stay plain types (no quotient).
--
-- Reindexing x ⟨ θ ⟩ = x ∘ νθ is opaque (with `⟨⟩-app` for its action
-- on cells), and implicit shape arguments in the law types are given
-- explicitly: otherwise Agda unfolds ν of maps between tensor shapes
-- while checking, which does not finish in reasonable time. Neither
-- changes what is stated.
--
-- `terminal`: the one-object Gray-category whose hom is the terminal
-- setoid ω-category (sanity check that the record is inhabited).
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Enriched where

open import CaTTExp.Prelude
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc)
open import CaTTExp.Strict.GrayTensor.Unitors

------------------------------------------------------------------------
-- Reindexing a cell along a map of shapes: x ⟨ θ ⟩ = x ∘ νθ.

-- (opaque: normalizing ν of a map between tensor shapes is very
-- expensive, and Agda normalizes record field types; `⟨⟩-app` gives the
-- action on cells.)
opaque
  _⟨_⟩ : ∀ {𝒞 S S′} → CellOf S′ 𝒞 → ShapeMap S S′ → CellOf S 𝒞
  _⟨_⟩ {𝒞} {S} {S′} x θ = _∘F_ {νS S} {νS S′} {𝒞} x (νM θ)

  ⟨⟩-app : ∀ {𝒞 S S′} (x : CellOf S′ 𝒞) (θ : ShapeMap S S′) c →
           Functor≈.F (_⟨_⟩ {𝒞} {S} {S′} x θ) c ≡ Functor≈.F x (Functor≈.F (νM θ) c)
  ⟨⟩-app x θ c = refl

------------------------------------------------------------------------
-- Bimorphisms (functors out of the Gray tensor).

record Bimorphism (𝒞 𝒟 ℰ : ωCat≈) : Set where
  field
    F      : ∀ S T → CellOf S 𝒞 → CellOf T 𝒟 → CellOf (S ⊗S T) ℰ
    F-cong : ∀ {S T} {x x′ : CellOf S 𝒞} {y y′ : CellOf T 𝒟} →
             x ≃F x′ → y ≃F y′ → F S T x y ≃F F S T x′ y′
    natL   : ∀ {S S′ T} (θ : ShapeMap S S′) (x : CellOf S′ 𝒞) (y : CellOf T 𝒟) →
             _≃F_ {νS (S ⊗S T)} {ℰ} (F S T (_⟨_⟩ {𝒞} {S} {S′} x θ) y) (_⟨_⟩ {ℰ} {S ⊗S T} {S′ ⊗S T} (F S′ T x y) (_⊗M_ {S} {S′} {T} {T} θ (idM T)))
    natR   : ∀ {S T T′} (φ : ShapeMap T T′) (x : CellOf S 𝒞) (y : CellOf T′ 𝒟) →
             _≃F_ {νS (S ⊗S T)} {ℰ} (F S T x (_⟨_⟩ {𝒟} {T} {T′} y φ)) (_⟨_⟩ {ℰ} {S ⊗S T} {S ⊗S T′} (F S T′ x y) (_⊗M_ {S} {S} {T} {T′} (idM S) φ))

------------------------------------------------------------------------
-- Gray-enriched categories.

-- the associator, at the level of shape maps (named so that its source
-- and target appear in its type, not only after unfolding Assoc)
assocS : ∀ S T U → ShapeMap ((S ⊗S T) ⊗S U) (S ⊗S (T ⊗S U))
assocS S T U = Assoc.assocM S T U

lunitS : ∀ T → ShapeMap T (pointS ⊗S T)
lunitS T = Left.lunitM T

runitS : ∀ S → ShapeMap S (S ⊗S pointS)
runitS S = Right.runitM S

record GrayCat : Set₁ where
  field
    Ob   : Set
    Hom  : Ob → Ob → ωCat≈
    comp : ∀ {a b c} → Bimorphism (Hom a b) (Hom b c) (Hom a c)
    idc  : ∀ a → CellOf pointS (Hom a a)

  -- (implicit arguments are given explicitly below: CellOf is not
  -- injective in the shape, and leaving them to unification makes Agda
  -- unfold ν of tensor shapes.)
  field
    assoc  : ∀ {a b c d} S T U (x : CellOf S (Hom a b)) (y : CellOf T (Hom b c)) (z : CellOf U (Hom c d)) →
             _≃F_ {νS ((S ⊗S T) ⊗S U)} {Hom a d}
               (Bimorphism.F (comp {a} {c} {d}) (S ⊗S T) U (Bimorphism.F (comp {a} {b} {c}) S T x y) z)
               (_⟨_⟩ {Hom a d} {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} (Bimorphism.F (comp {a} {b} {d}) S (T ⊗S U) x (Bimorphism.F (comp {b} {c} {d}) T U y z)) (assocS S T U))
    unit-l : ∀ {a b} T (y : CellOf T (Hom a b)) →
             _≃F_ {νS T} {Hom a b} (_⟨_⟩ {Hom a b} {T} {pointS ⊗S T} (Bimorphism.F (comp {a} {a} {b}) pointS T (idc a) y) (lunitS T)) y
    unit-r : ∀ {a b} S (x : CellOf S (Hom a b)) →
             _≃F_ {νS S} {Hom a b} (_⟨_⟩ {Hom a b} {S} {S ⊗S pointS} (Bimorphism.F (comp {a} {b} {b}) S pointS x (idc b)) (runitS S)) x


------------------------------------------------------------------------
-- Sanity check: the terminal Gray-category.

private
  𝟙 : ωCat≈
  𝟙 = record
    { C = ⊤ ; _≈_ = λ _ _ → ⊤ ; ≈-refl = tt ; ≈-sym = λ _ → tt ; ≈-trans = λ _ _ → tt
    ; src = λ _ _ → tt ; tgt = λ _ _ → tt ; comp = λ _ _ _ _ → tt
    ; src-cong = λ _ _ → tt ; tgt-cong = λ _ _ → tt ; comp-cong = λ _ _ _ _ _ → tt
    ; src-src-< = λ _ _ → tt ; src-tgt-< = λ _ _ → tt ; tgt-src-< = λ _ _ → tt ; tgt-tgt-< = λ _ _ → tt
    ; src-src-≥ = λ _ _ → tt ; tgt-src-≥ = λ _ _ → tt ; src-tgt-≥ = λ _ _ → tt ; tgt-tgt-≥ = λ _ _ → tt
    ; src-comp = λ _ _ _ _ → tt ; tgt-comp = λ _ _ _ _ → tt
    ; src-comp-< = λ _ _ _ _ → tt ; tgt-comp-< = λ _ _ _ _ → tt
    ; src-comp-> = λ _ _ _ _ _ → tt ; tgt-comp-> = λ _ _ _ _ _ → tt
    ; unit-l = λ _ _ _ → tt ; unit-r = λ _ _ _ → tt
    ; assoc = λ _ _ _ _ _ _ _ _ → tt
    ; interchange = λ _ _ _ _ _ _ _ _ _ _ _ → tt
    }

  ! : ∀ {𝒜} → Functor≈ 𝒜 𝟙
  ! = record { F = λ _ → tt ; F-cong = λ _ → tt ; F-src = λ _ _ → tt ; F-tgt = λ _ _ → tt
             ; F-comp = λ _ _ _ _ _ → tt }


terminal : GrayCat
terminal = record
  { Ob = ⊤ ; Hom = λ _ _ → 𝟙
  ; comp = record { F = λ S T _ _ → ! {νS (S ⊗S T)} ; F-cong = λ _ _ _ → tt
                  ; natL = λ _ _ _ _ → tt ; natR = λ _ _ _ _ → tt }
  ; idc = λ _ → ! {νS pointS}
  ; assoc = λ _ _ _ _ _ _ _ → tt ; unit-l = λ _ _ _ → tt ; unit-r = λ _ _ _ → tt
  }
