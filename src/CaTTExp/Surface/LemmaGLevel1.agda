------------------------------------------------------------------------
-- Lemma G at the first level (ledger S66(c); notes/r222-full-kernel.md
-- §3.4, the Gray form of FHM's whiskering theorem, arXiv 2406.13240 v3,
-- Lemma 3.2.7 / Theorem 3.2.14). The general form was written by the
-- honesty reviewer of the first version (PR 1284), which assumed every
-- 2-cell invertible.
--
-- Statement checked. The 2-cells of each hom form a category up to ~,
-- and NOT every 2-cell needs to be invertible. Let t : u → v be a 1-cell
-- with tˡ : v → u and invertible 2-cells η : 1 ⇒ t ; tˡ and
-- λ : tˡ ; t ⇒ 1. Then, on arbitrary 2-cells, right whiskering − ▷ t is
-- * injective up to ~ (`inj`, which uses only η): c ▷ t ~ c′ ▷ t gives c ~ c′;
-- * surjective up to ~ (`surj`): every d : f;t ⇒ g;t is ~ to `pre d` ▷ t.
-- No triangle identity relating η and λ is used.
--
-- Scope (what is assumed, not derived):
-- * The 2-cells over each hom form a category up to ~. Whiskering on
--   either side is functorial up to ~, and left whiskering preserves
--   identities (`◁-id`).
-- * The interchange law holds up to ~ when the second factor is
--   invertible (`Interchange`). In the Gray kernel that factor is an `inv`
--   cell, so the interchanger is `inv`.
-- * 1-cell composition is weak. The associator α and the unitor ρ are
--   invertible 2-cells, natural in the whiskered cell up to ~ (`nα`, `nρ`).
--   In the kernel these are equal-image coherences, and that they exist
--   is FULL/ELid, not proved here.
-- * Only the first level is checked: 2-cells up to ~, with ~ used
--   proof-irrelevantly. The levels above are not encoded. In particular
--   this does not show that the 3-cell produced by `inj` whiskers back
--   to the given one.
-- * The mirror statement (left whiskering t ◁ −) is not encoded.
------------------------------------------------------------------------
{-# OPTIONS --safe #-}
module CaTTExp.Surface.LemmaGLevel1 where
record Cat2 : Set₁ where
  infixl 6 _∙_
  infix  4 _~_
  infix  7 _▷_ _◁_
  field
    Ob   : Set
    F    : Ob → Ob → Set
    _⊙_  : ∀ {a b c} → F a b → F b c → F a c
    C    : ∀ {a b} → F a b → F a b → Set
    _~_  : ∀ {a b} {f g : F a b} → C f g → C f g → Set
    ~refl  : ∀ {a b} {f g : F a b} {x : C f g} → x ~ x
    ~sym   : ∀ {a b} {f g : F a b} {x y : C f g} → x ~ y → y ~ x
    ~trans : ∀ {a b} {f g : F a b} {x y z : C f g} → x ~ y → y ~ z → x ~ z
    idc  : ∀ {a b} {f : F a b} → C f f
    _∙_  : ∀ {a b} {f g h : F a b} → C f g → C g h → C f h
    ∙-cong : ∀ {a b} {f g h : F a b} {x x′ : C f g} {y y′ : C g h}
           → x ~ x′ → y ~ y′ → x ∙ y ~ x′ ∙ y′
    assoc : ∀ {a b} {f g h k : F a b} {x : C f g} {y : C g h} {z : C h k}
          → (x ∙ y) ∙ z ~ x ∙ (y ∙ z)
    idl  : ∀ {a b} {f g : F a b} {x : C f g} → idc ∙ x ~ x
    idr  : ∀ {a b} {f g : F a b} {x : C f g} → x ∙ idc ~ x
    -- right whiskering by a 1-cell, left whiskering by a 1-cell
    _▷_ : ∀ {a b c} {f g : F a b} → C f g → (t : F b c) → C (f ⊙ t) (g ⊙ t)
    _◁_ : ∀ {a b c} (f : F a b) {t t′ : F b c} → C t t′ → C (f ⊙ t) (f ⊙ t′)
    ▷-cong : ∀ {a b c} {f g : F a b} {x y : C f g} {t : F b c}
           → x ~ y → x ▷ t ~ y ▷ t
    ◁-cong : ∀ {a b c} {f : F a b} {t t′ : F b c} {x y : C t t′}
           → x ~ y → f ◁ x ~ f ◁ y
    ▷-∙ : ∀ {a b c} {f g h : F a b} {x : C f g} {y : C g h} {t : F b c}
        → (x ∙ y) ▷ t ~ x ▷ t ∙ y ▷ t
    ◁-∙ : ∀ {a b c} {f : F a b} {t t′ t″ : F b c} {x : C t t′} {y : C t′ t″}
        → f ◁ (x ∙ y) ~ f ◁ x ∙ f ◁ y
    ◁-id : ∀ {a b c} {f : F a b} {t : F b c} → f ◁ (idc {f = t}) ~ idc

module Def (H : Cat2) where
  open Cat2 H
  record Inv {a b} {f g : F a b} (x : C f g) : Set where
    field
      bar : C g f
      invr : x ∙ bar ~ idc
      invl : bar ∙ x ~ idc
  -- the interchanger, only when the second factor is invertible
  Interchange : Set
  Interchange = ∀ {a b c} {f g : F a b} {t t′ : F b c} {x : C f g} {e : C t t′}
              → Inv e → x ▷ t ∙ g ◁ e ~ f ◁ e ∙ x ▷ t′

module G (H : Cat2) (interchange : Def.Interchange H) where
  open Cat2 H
  open Def H
  open Inv
  infixr 2 _~⟨_⟩_
  infix 3 _∎
  _~⟨_⟩_ : ∀ {a b} {f g : F a b} (x : C f g) {y z : C f g} → x ~ y → y ~ z → x ~ z
  _ ~⟨ p ⟩ q = ~trans p q
  _∎ : ∀ {a b} {f g : F a b} (x : C f g) → x ~ x
  _ ∎ = ~refl

  cancelL : ∀ {a b} {f g h : F a b} {x : C f g} (i : Inv x) {y z : C g h} → x ∙ y ~ x ∙ z → y ~ z
  cancelL {x = x} i {y} {z} p =
    y ~⟨ ~sym idl ⟩ idc ∙ y ~⟨ ∙-cong (~sym (invl i)) ~refl ⟩ bar i ∙ x ∙ y ~⟨ assoc ⟩
    bar i ∙ (x ∙ y) ~⟨ ∙-cong ~refl p ⟩ bar i ∙ (x ∙ z) ~⟨ ~sym assoc ⟩
    bar i ∙ x ∙ z ~⟨ ∙-cong (invl i) ~refl ⟩ idc ∙ z ~⟨ idl ⟩ z ∎
  cancelR : ∀ {a b} {f g h : F a b} {x : C g h} (i : Inv x) {y z : C f g} → y ∙ x ~ z ∙ x → y ~ z
  cancelR {x = x} i {y} {z} p =
    y ~⟨ ~sym idr ⟩ y ∙ idc ~⟨ ∙-cong ~refl (~sym (invr i)) ⟩ y ∙ (x ∙ bar i) ~⟨ ~sym assoc ⟩
    y ∙ x ∙ bar i ~⟨ ∙-cong p ~refl ⟩ z ∙ x ∙ bar i ~⟨ assoc ⟩
    z ∙ (x ∙ bar i) ~⟨ ∙-cong ~refl (invr i) ⟩ z ∙ idc ~⟨ idr ⟩ z ∎
  push : ∀ {a b} {f g h : F a b} {x : C f g} (i : Inv x) {y : C f h} → x ∙ (bar i ∙ y) ~ y
  push i = ~trans (~sym assoc) (~trans (∙-cong (invr i) ~refl) idl)
  whInv : ∀ {a b c} {f : F a b} {t t′ : F b c} {e : C t t′} → Inv e → Inv (f ◁ e)
  whInv {f = f} i = record
    { bar = f ◁ bar i
    ; invr = ~trans (~sym ◁-∙) (~trans (◁-cong (invr i)) ◁-id)
    ; invl = ~trans (~sym ◁-∙) (~trans (◁-cong (invl i)) ◁-id) }
  opInv : ∀ {a b} {f g : F a b} {x : C f g} (i : Inv x) → Inv (bar i)
  opInv {x = x} i = record { bar = x ; invr = invl i ; invl = invr i }

  module W (one : ∀ {a} → F a a)
    (α : ∀ {a b c d} {f : F a b} {g : F b c} {h : F c d} → C ((f ⊙ g) ⊙ h) (f ⊙ (g ⊙ h)))
    (iα : ∀ {a b c d} {f : F a b} {g : F b c} {h : F c d} → Inv (α {f = f} {g} {h}))
    (ρ : ∀ {a b} {f : F a b} → C (f ⊙ one) f)
    (iρ : ∀ {a b} {f : F a b} → Inv (ρ {f = f}))
    (nα : ∀ {a b c d} {f f′ : F a b} {g : F b c} {h : F c d} {x : C f f′}
        → (x ▷ g) ▷ h ∙ α ~ α ∙ x ▷ (g ⊙ h))
    (nρ : ∀ {a b} {f f′ : F a b} {x : C f f′} → x ▷ one ∙ ρ ~ ρ ∙ x) where

    inj : ∀ {u v} (t : F u v) (tl : F v u) {η : C one (t ⊙ tl)} → Inv η
        → ∀ {a} {f g : F a u} {x y : C f g} → x ▷ t ~ y ▷ t → x ~ y
    inj t tl {η} i {f = f} {g} {x} {y} p =
      cancelL iρ (~trans (~sym nρ) (~trans (∙-cong ones ~refl) nρ))
      where
        two : x ▷ (t ⊙ tl) ~ y ▷ (t ⊙ tl)
        two = cancelL iα (~trans (~sym nα) (~trans (∙-cong (▷-cong p) ~refl) nα))
        ones : x ▷ one ~ y ▷ one
        ones = cancelR (whInv i) (~trans (interchange i)
                 (~trans (∙-cong ~refl two) (~sym (interchange i))))

    module _ {u v} (t : F u v) (tl : F v u) {η : C one (t ⊙ tl)} (iη : Inv η)
             {l : C (tl ⊙ t) one} (il : Inv l) {a} {f g : F a u} (d : C (f ⊙ t) (g ⊙ t)) where
      Q = whInv {f = g} iη
      Z = bar iα ∙ (d ▷ tl ∙ α)
      pre : C f g
      pre = bar iρ ∙ ((f ◁ η ∙ (Z ∙ bar Q)) ∙ ρ)
      surj : pre ▷ t ~ d
      surj = inj tl t (opInv il) (cancelR iα (
          ~trans nα (~trans (∙-cong ~refl big) (push iα))))
        where
          at1 : pre ▷ one ~ f ◁ η ∙ (Z ∙ bar Q)
          at1 = cancelR iρ (~trans nρ (push iρ))
          big : pre ▷ (t ⊙ tl) ~ Z
          big = cancelL (whInv iη) (~trans (~sym (interchange iη)) (~trans (∙-cong at1 ~refl)
                 (~trans assoc (∙-cong ~refl (~trans assoc (~trans (∙-cong ~refl (invl Q)) idr))))))
