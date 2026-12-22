------------------------------------------------------------------------
-- Lemma G at the first level (ledger S66(c); notes/r222-full-kernel.md
-- §3.4, the Gray form of FHM's whiskering theorem, arXiv 2406.13240 v3,
-- Lemma 3.2.7 / Theorem 3.2.14).
--
-- Statement checked. Let t : u → v be a 1-cell with tˡ : v → u and two
-- 2-cells  η : 1 ⇒ t ; tˡ  and  λ : tˡ ; t ⇒ 1  (in the kernel both are
-- `inv`; here every 2-cell has an inverse up to ~). Then right
-- whiskering − ▷ t, from 2-cells f ⇒ g to 2-cells f;t ⇒ g;t, is
-- * injective up to ~ (`inj`): c ▷ t ~ c′ ▷ t gives c ~ c′;
-- * surjective up to ~ (`surj`): every d : f;t ⇒ g;t is ~ to some c ▷ t.
-- No triangle identity relating η and λ is used.
--
-- Scope (what is assumed, not derived):
-- * Everything in `Hom2` (DESComposition): 2-cells form a groupoid up to
--   ~, whiskering is functorial, interchange holds, all up to ~.
-- * 1-cell composition is weak: an associator α and a unitor ρ, as
--   2-cells, with two whiskering laws up to ~:
--     (c ▷ g) ▷ h ~ α ∙ c ▷ (g ⊙ h) ∙ α⁻¹   and   c ▷ one ~ ρ ∙ c ∙ ρ⁻¹.
--   In the Gray kernel these are equal-image coherences (FULL/ELid);
--   that they exist is not proved here.
-- * Levels. This is the first level: 2-cells, with ~ standing for the
--   next level. Read ~ as the `inv` 3-cells: then `inj` is also the
--   surjective half one level up, because its proof turns a 3-cell
--   c ▷ t ~ c′ ▷ t into a 3-cell c ~ c′. Coherence of those 3-cells, and
--   the levels above, are not modelled: ~ is used proof-irrelevantly.
-- * The mirror statement (left whiskering t ◁ −) is not encoded.
------------------------------------------------------------------------
{-# OPTIONS --safe #-}
module CaTTExp.Surface.LemmaGLevel1 where

open import CaTTExp.Surface.DESComposition using (Hom2; module Groupoid)

module LemmaG (H : Hom2) where
  open Hom2 H
  open Groupoid H

  module Weak
    -- identity 1-cells, associator and right unitor
    (one : ∀ {a} → F a a)
    (α : ∀ {a b c d} {f : F a b} {g : F b c} {h : F c d}
       → C ((f ⊙ g) ⊙ h) (f ⊙ (g ⊙ h)))
    (ρ : ∀ {a b} {f : F a b} → C (f ⊙ one) f)
    (▷-assoc : ∀ {a b c d} {f f′ : F a b} {g : F b c} {h : F c d} {x : C f f′}
             → (x ▷ g) ▷ h ~ α ∙ x ▷ (g ⊙ h) ∙ α ⁻¹)
    (▷-one : ∀ {a b} {f f′ : F a b} {x : C f f′}
           → x ▷ one ~ ρ ∙ x ∙ ρ ⁻¹)
    where

    -- the core computation: whiskering by t ; tˡ is conjugation, given η
    module _ {u v : Ob} (t : F u v) (tl : F v u) (η : C one (t ⊙ tl)) where

      conj : ∀ {a} {f g : F a u} {x : C f g}
           → x ▷ (t ⊙ tl) ~ (f ◁ η) ⁻¹ ∙ (ρ ∙ x ∙ ρ ⁻¹) ∙ (g ◁ η)
      conj {f = f} {g} {x} =
        x ▷ (t ⊙ tl)                                  ~⟨ ~sym cancelˡ ⟩
        (f ◁ η) ⁻¹ ∙ ((f ◁ η) ∙ x ▷ (t ⊙ tl))         ~⟨ ∙-cong ~refl (~sym interchange) ⟩
        (f ◁ η) ⁻¹ ∙ (x ▷ one ∙ g ◁ η)                ~⟨ ~sym assoc ⟩
        (f ◁ η) ⁻¹ ∙ x ▷ one ∙ g ◁ η                  ~⟨ ∙-cong (∙-cong ~refl ▷-one) ~refl ⟩
        (f ◁ η) ⁻¹ ∙ (ρ ∙ x ∙ ρ ⁻¹) ∙ (g ◁ η) ∎

      -- injectivity of − ▷ t needs only η
      inj : ∀ {a} {f g : F a u} {x y : C f g} → x ▷ t ~ y ▷ t → x ~ y
      inj {f = f} {g} {x} {y} p = unconj (
        (f ◁ η) ⁻¹ ∙ (ρ ∙ x ∙ ρ ⁻¹) ∙ (g ◁ η) ~⟨ ~sym conj ⟩
        x ▷ (t ⊙ tl)                          ~⟨ ~sym (unα x) ⟩
        α ⁻¹ ∙ (x ▷ t) ▷ tl ∙ α               ~⟨ ∙-cong (∙-cong ~refl (▷-cong p)) ~refl ⟩
        α ⁻¹ ∙ (y ▷ t) ▷ tl ∙ α               ~⟨ unα y ⟩
        y ▷ (t ⊙ tl)                          ~⟨ conj ⟩
        (f ◁ η) ⁻¹ ∙ (ρ ∙ y ∙ ρ ⁻¹) ∙ (g ◁ η) ∎)
        where
          unα : ∀ (z : C f g) → α ⁻¹ ∙ (z ▷ t) ▷ tl ∙ α ~ z ▷ (t ⊙ tl)
          unα z =
            α ⁻¹ ∙ (z ▷ t) ▷ tl ∙ α                  ~⟨ ∙-cong (∙-cong ~refl ▷-assoc) ~refl ⟩
            α ⁻¹ ∙ (α ∙ z ▷ (t ⊙ tl) ∙ α ⁻¹) ∙ α     ~⟨ ∙-cong (∙-cong ~refl assoc) ~refl ⟩
            α ⁻¹ ∙ (α ∙ (z ▷ (t ⊙ tl) ∙ α ⁻¹)) ∙ α   ~⟨ ∙-cong cancelˡ ~refl ⟩
            z ▷ (t ⊙ tl) ∙ α ⁻¹ ∙ α                  ~⟨ assoc ⟩
            z ▷ (t ⊙ tl) ∙ (α ⁻¹ ∙ α)                ~⟨ ∙-cong ~refl invl ⟩
            z ▷ (t ⊙ tl) ∙ idc                       ~⟨ idr ⟩
            z ▷ (t ⊙ tl) ∎
          unconj : ∀ {z w : C f g}
                 → (f ◁ η) ⁻¹ ∙ (ρ ∙ z ∙ ρ ⁻¹) ∙ (g ◁ η)
                   ~ (f ◁ η) ⁻¹ ∙ (ρ ∙ w ∙ ρ ⁻¹) ∙ (g ◁ η) → z ~ w
          unconj q = ∙-injˡ (∙-injʳ (∙-injˡ (∙-injʳ q)))

    -- surjectivity of − ▷ t: the preimage is built with η, and checked by
    -- injectivity of − ▷ tˡ, which uses λ⁻¹ : 1 ⇒ tˡ ; t
    module _ {u v : Ob} (t : F u v) (tl : F v u)
             (η : C one (t ⊙ tl)) (λc : C (tl ⊙ t) one) where

      pre : ∀ {a} {f g : F a u} → C (f ⊙ t) (g ⊙ t) → C f g
      pre {f = f} {g} d = ρ ⁻¹ ∙ (f ◁ η) ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ (g ◁ η) ⁻¹ ∙ ρ

      surj : ∀ {a} {f g : F a u} (d : C (f ⊙ t) (g ⊙ t)) → pre d ▷ t ~ d
      surj {f = f} {g} d = inj tl t (λc ⁻¹) (
        (pre d ▷ t) ▷ tl                         ~⟨ ▷-assoc ⟩
        α ∙ pre d ▷ (t ⊙ tl) ∙ α ⁻¹              ~⟨ ∙-cong (∙-cong ~refl (conj t tl η)) ~refl ⟩
        α ∙ (P ⁻¹ ∙ (ρ ∙ pre d ∙ ρ ⁻¹) ∙ Q) ∙ α ⁻¹ ~⟨ ∙-cong (∙-cong ~refl (∙-cong (∙-cong ~refl inner) ~refl)) ~refl ⟩
        α ∙ (P ⁻¹ ∙ (P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹) ∙ Q) ∙ α ⁻¹
                                                 ~⟨ ∙-cong (∙-cong ~refl outer) ~refl ⟩
        α ∙ (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ α ⁻¹           ~⟨ strip ⟩
        d ▷ tl ∎)
        where
          P = f ◁ η
          Q = g ◁ η
          -- ρ ∙ (ρ⁻¹ ∙ X ∙ ρ) ∙ ρ⁻¹ ~ X, with pre d = ρ⁻¹ ∙ X ∙ ρ up to association
          X = P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹
          pre≈ : pre d ~ ρ ⁻¹ ∙ X ∙ ρ
          pre≈ = ∙-cong (lemma6) ~refl
            where
              lemma6 : ρ ⁻¹ ∙ P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹ ~ ρ ⁻¹ ∙ X
              lemma6 =
                ρ ⁻¹ ∙ P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹       ~⟨ ∙-cong (∙-cong (∙-cong assoc ~refl) ~refl) ~refl ⟩
                ρ ⁻¹ ∙ (P ∙ α ⁻¹) ∙ d ▷ tl ∙ α ∙ Q ⁻¹     ~⟨ ∙-cong (∙-cong assoc ~refl) ~refl ⟩
                ρ ⁻¹ ∙ (P ∙ α ⁻¹ ∙ d ▷ tl) ∙ α ∙ Q ⁻¹     ~⟨ ∙-cong assoc ~refl ⟩
                ρ ⁻¹ ∙ (P ∙ α ⁻¹ ∙ d ▷ tl ∙ α) ∙ Q ⁻¹     ~⟨ assoc ⟩
                ρ ⁻¹ ∙ X ∎
          inner : ρ ∙ pre d ∙ ρ ⁻¹ ~ X
          inner =
            ρ ∙ pre d ∙ ρ ⁻¹              ~⟨ ∙-cong (∙-cong ~refl pre≈) ~refl ⟩
            ρ ∙ (ρ ⁻¹ ∙ X ∙ ρ) ∙ ρ ⁻¹     ~⟨ ∙-cong (∙-cong ~refl assoc) ~refl ⟩
            ρ ∙ (ρ ⁻¹ ∙ (X ∙ ρ)) ∙ ρ ⁻¹   ~⟨ ∙-cong cancelˡ′ ~refl ⟩
            X ∙ ρ ∙ ρ ⁻¹                  ~⟨ assoc ⟩
            X ∙ (ρ ∙ ρ ⁻¹)                ~⟨ ∙-cong ~refl invr ⟩
            X ∙ idc                       ~⟨ idr ⟩
            X ∎
          outer : P ⁻¹ ∙ (P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹) ∙ Q ~ α ⁻¹ ∙ d ▷ tl ∙ α
          outer =
            P ⁻¹ ∙ (P ∙ α ⁻¹ ∙ d ▷ tl ∙ α ∙ Q ⁻¹) ∙ Q
              ~⟨ ∙-cong (∙-cong ~refl (~trans (∙-cong (~trans (∙-cong assoc ~refl) assoc) ~refl) assoc)) ~refl ⟩
            P ⁻¹ ∙ (P ∙ ((α ⁻¹ ∙ d ▷ tl ∙ α) ∙ Q ⁻¹)) ∙ Q
              ~⟨ ∙-cong cancelˡ ~refl ⟩
            (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ Q ⁻¹ ∙ Q
              ~⟨ assoc ⟩
            (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ (Q ⁻¹ ∙ Q)
              ~⟨ ∙-cong ~refl invl ⟩
            (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ idc
              ~⟨ idr ⟩
            α ⁻¹ ∙ d ▷ tl ∙ α ∎
          strip : α ∙ (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ α ⁻¹ ~ d ▷ tl
          strip =
            α ∙ (α ⁻¹ ∙ d ▷ tl ∙ α) ∙ α ⁻¹     ~⟨ ∙-cong (∙-cong ~refl assoc) ~refl ⟩
            α ∙ (α ⁻¹ ∙ (d ▷ tl ∙ α)) ∙ α ⁻¹   ~⟨ ∙-cong cancelˡ′ ~refl ⟩
            d ▷ tl ∙ α ∙ α ⁻¹                  ~⟨ assoc ⟩
            d ▷ tl ∙ (α ∙ α ⁻¹)                ~⟨ ∙-cong ~refl invr ⟩
            d ▷ tl ∙ idc                       ~⟨ idr ⟩
            d ▷ tl ∎
