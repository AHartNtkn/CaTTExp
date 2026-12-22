------------------------------------------------------------------------
-- FULL's two independent comparisons, and the repair (ledger S66(c),
-- notes/comparison-triangles.md; the heads r5 response, notes/
-- conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md
-- §§1, 3, 4).
--
-- What this module checks, at the level of hom-groupoids (one source W,
-- dimension 1, all higher cells identities):
--
--   * Old rules. FULL at a source W gives P : Map(W, Full) → Map(W, L)
--     (precomposition with ι), ⟨–⟩ : Map(W, L) → Map(W, Full) with its
--     action on cells (the old (higher): cells lift between maps ⟨h⟩),
--     ε : P⟨h⟩ ≅ h natural (this module's reading of the comparison
--     in the old (higher) clause; spec §6.8 does not state it as a
--     separate clause), and η : ⟨P f⟩ ≅ f natural, chosen
--     separately (spec §6.8 FULL-η, `Binder/Full`'s former kEta, removed by S83). Inverses and
--     inverse laws hold automatically in a groupoid. `OldFull`.
--   * The defect. On B(ℤ/2), with P and ⟨–⟩ the identity and ε trivial,
--     η may be any central automorphism of the identity, here the
--     non-trivial element: `twisted true` is a model of the old rules in
--     which the triangle P(η_f) = ε_{P f} fails (`twist-no-triangle`).
--     The response's loop δ = (ε_z⁻¹ ; E⁻¹) ; (H ; ε_z), with E = ε_m and
--     H = η_f ▹ ι, has value t in `twisted t` (`loop-value`). So two FULL
--     instances that the surface identifies (bodies c₀ ≈ c₁), read with
--     η twisted on one of them only, give the loops different values
--     (`loops-differ`): the surface identification δ₀ ≈ δ₁ is not
--     validated by this reading. This is the response's §4 calculation
--     in B(ℤ/2), J(δ₀) ≠ J(δ₁), for the FULL part alone.
--   * The repair. `NewFull`: P is fully faithful (lifts ⌈α⌉ of cells
--     α : P x → P x′ between arbitrary maps, with comparison P⌈α⌉ = α,
--     and P faithful), with ⟨–⟩ and ε; η is not a field. `derived-old`:
--     η_f := ⌈ε_{P f}⌉ is natural and satisfies the triangle, so every
--     model of the new rules is a model of the old rules with the
--     triangle. `eta-unique`: any η satisfying the triangle is that one.
--     `twist-excluded`: in every model of the new rules over the same
--     P, ⟨–⟩, ε as `twisted`, η is the trivial one, so the twisted
--     reading is not a model of the repaired rules.
--
-- Scope: this is the semantic twist in hom-groupoids. It does not
-- encode the raw syntax of the response's §§2–3 (the substitution
-- components, the second reading of raw derivations) or the limit U
-- that turns δ₀ ≠ δ₁ into a missing map; the kernel encoding is
-- `Binder/Full`. In a groupoid with identity 2-cells, the inv
-- comparison cells of the rules become equalities.
------------------------------------------------------------------------
module CaTTExp.FullTwist where

open import CaTTExp.Prelude

-- strict groupoids (hom-groupoids with identity higher cells)
record Grpd : Set₁ where
  infixl 5 _⨾_
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    idg  : ∀ {a} → Hom a a
    _⨾_  : ∀ {a b c} → Hom a b → Hom b c → Hom a c
    inv  : ∀ {a b} → Hom a b → Hom b a
    idl  : ∀ {a b} (f : Hom a b) → idg ⨾ f ≡ f
    idr  : ∀ {a b} (f : Hom a b) → f ⨾ idg ≡ f
    asc  : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d) → (f ⨾ g) ⨾ h ≡ f ⨾ (g ⨾ h)
    invl : ∀ {a b} (f : Hom a b) → f ⨾ inv f ≡ idg
    invr : ∀ {a b} (f : Hom a b) → inv f ⨾ f ≡ idg

record Functor (X Y : Grpd) : Set where
  private module X = Grpd X ; module Y = Grpd Y
  field
    F₀   : X.Ob → Y.Ob
    F₁   : ∀ {a b} → X.Hom a b → Y.Hom (F₀ a) (F₀ b)
    F-id : ∀ {a} → F₁ (X.idg {a}) ≡ Y.idg
    F-⨾  : ∀ {a b c} (f : X.Hom a b) (g : X.Hom b c) → F₁ (f X.⨾ g) ≡ F₁ f Y.⨾ F₁ g

-- The data both rule sets share: P (precomposition with ι), ⟨–⟩ with
-- its action on cells, and ε natural.
record Base (X Y : Grpd) : Set where
  private module X = Grpd X ; module Y = Grpd Y
  field
    P : Functor X Y
    J : Functor Y X
  open Functor P public renaming (F₀ to P₀; F₁ to P₁; F-id to P-id; F-⨾ to P-⨾)
  open Functor J public renaming (F₀ to J₀; F₁ to J₁; F-id to J-id; F-⨾ to J-⨾)
  field
    e     : ∀ h → Y.Hom (P₀ (J₀ h)) h
    e-nat : ∀ {h h′} (α : Y.Hom h h′) → P₁ (J₁ α) Y.⨾ e h′ ≡ e h Y.⨾ α

-- Old rules: η chosen, natural.
record OldFull {X Y : Grpd} (B : Base X Y) : Set where
  private module X = Grpd X
  open Base B
  field
    d     : ∀ f → X.Hom (J₀ (P₀ f)) f
    d-nat : ∀ {f f′} (κ : X.Hom f f′) → J₁ (P₁ κ) X.⨾ d f′ ≡ d f X.⨾ κ

-- The triangle η_f ▹ ι = ε_{f;ι}.
Triangle : ∀ {X Y} {B : Base X Y} → OldFull B → Set
Triangle {B = B} O = ∀ f → P₁ (d f) ≡ e (P₀ f)
  where open Base B ; open OldFull O

-- New rules: P fully faithful (lifts between arbitrary maps, with their
-- comparison, and faithfulness), no η.
record NewFull {X Y : Grpd} (B : Base X Y) : Set where
  private module X = Grpd X ; module Y = Grpd Y
  open Base B
  field
    lift     : ∀ {x x′} → Y.Hom (P₀ x) (P₀ x′) → X.Hom x x′
    lc       : ∀ {x x′} (α : Y.Hom (P₀ x) (P₀ x′)) → P₁ (lift α) ≡ α
    faithful : ∀ {x x′} (κ κ′ : X.Hom x x′) → P₁ κ ≡ P₁ κ′ → κ ≡ κ′

  -- the derived η
  η : ∀ f → X.Hom (J₀ (P₀ f)) f
  η f = lift (e (P₀ f))

------------------------------------------------------------------------
-- The repair: the derived η is natural, has the triangle, and is the
-- only η with the triangle.

module _ {X Y : Grpd} {B : Base X Y} (N : NewFull B) where
  private module X = Grpd X ; module Y = Grpd Y
  open Base B
  open NewFull N

  η-nat : ∀ {f f′} (κ : X.Hom f f′) → J₁ (P₁ κ) X.⨾ η f′ ≡ η f X.⨾ κ
  η-nat {f} {f′} κ = faithful _ _
    (trans (P-⨾ (J₁ (P₁ κ)) (η f′))
    (trans (cong (λ z → P₁ (J₁ (P₁ κ)) Y.⨾ z) (lc (e (P₀ f′))))
    (trans (e-nat (P₁ κ))
    (trans (cong (λ z → z Y.⨾ P₁ κ) (sym (lc (e (P₀ f)))))
           (sym (P-⨾ (η f) κ))))))

  derived-old : OldFull B
  derived-old = record { d = η ; d-nat = η-nat }

  derived-triangle : Triangle derived-old
  derived-triangle f = lc (e (P₀ f))

  -- an η with the triangle is the derived one
  eta-unique : (O : OldFull B) → Triangle O → ∀ f → OldFull.d O f ≡ η f
  eta-unique O tri f = faithful _ _ (trans (tri f) (sym (lc (e (P₀ f)))))

------------------------------------------------------------------------
-- B(ℤ/2): one object, cells ℤ/2 = Bool under xor.

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-comm : ∀ a b → xor a b ≡ xor b a
xor-comm false false = refl
xor-comm false true  = refl
xor-comm true  false = refl
xor-comm true  true  = refl

xor-asc : ∀ a b c → xor (xor a b) c ≡ xor a (xor b c)
xor-asc false b c = refl
xor-asc true false c = refl
xor-asc true true false = refl
xor-asc true true true = refl

xor-self : ∀ a → xor a a ≡ false
xor-self false = refl
xor-self true  = refl

xor-false : ∀ a → xor a false ≡ a
xor-false false = refl
xor-false true  = refl

BZ2 : Grpd
BZ2 = record
  { Ob = ⊤ ; Hom = λ _ _ → Bool ; idg = false ; _⨾_ = xor ; inv = λ b → b
  ; idl = λ _ → refl ; idr = xor-false ; asc = xor-asc
  ; invl = xor-self ; invr = xor-self }

idF : Functor BZ2 BZ2
idF = record { F₀ = λ x → x ; F₁ = λ b → b ; F-id = refl ; F-⨾ = λ _ _ → refl }

-- P = ⟨–⟩ = identity (the full sub-object is the whole object on this
-- component), ε trivial
base : Base BZ2 BZ2
base = record { P = idF ; J = idF ; e = λ _ → false ; e-nat = λ α → xor-false α }

-- the old rules with η := t, a central automorphism of the identity
twisted : Bool → OldFull base
twisted t = record { d = λ _ → t ; d-nat = λ κ → xor-comm κ t }

twist-no-triangle : ¬ Triangle (twisted true)
twist-no-triangle tri with tri tt
... | ()

untwisted-triangle : Triangle (twisted false)
untwisted-triangle _ = refl

-- the response's loop δ = (ε_z⁻¹ ; E⁻¹) ; (H ; ε_z) on a point z of L,
-- with f = ⟨z⟩, m = f ; ι, E = ε_m and H = η_f ▹ ι (boundaries checked)
loopG : ∀ {X Y} {B : Base X Y} → OldFull B → ∀ z → Grpd.Hom Y z z
loopG {X} {Y} {B} O z = (inv (e z) ⨾ inv (e m)) ⨾ (P₁ (d f) ⨾ e z)
  where
  open Base B ; open OldFull O ; open Grpd Y using (inv; _⨾_)
  f = J₀ z
  m = P₀ f

loop : OldFull base → Bool
loop O = loopG O tt

loop-value : ∀ t → loop (twisted t) ≡ t
loop-value false = refl
loop-value true  = refl

-- two instances read with η twisted on one only: the loops differ
loops-differ : ¬ (loop (twisted false) ≡ loop (twisted true))
loops-differ ()

------------------------------------------------------------------------
-- The repaired rules exclude the twist: over the same P, ⟨–⟩, ε, every
-- model of the new rules has η trivial, and its loop is trivial.

newFull : NewFull base
newFull = record { lift = λ α → α ; lc = λ _ → refl ; faithful = λ _ _ p → p }

twist-excluded : (N : NewFull base) → ∀ f → NewFull.η N f ≡ false
twist-excluded N f = NewFull.lc N false

derived-loop : (N : NewFull base) → loop (derived-old N) ≡ false
derived-loop N rewrite twist-excluded N tt = refl

-- in particular the twisted η is not the derived η of any new model
not-derived : (N : NewFull base) → ¬ (∀ f → OldFull.d (twisted true) f ≡ NewFull.η N f)
not-derived N p with trans (p tt) (twist-excluded N tt)
... | ()
