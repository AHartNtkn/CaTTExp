------------------------------------------------------------------------
-- Exactness of P in degree 1, part 2: distinctness of paths through the
-- Gray model (FreeGray), which also discharges Exact1's sep0.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂; Dec; yes; no)
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import Agda.Builtin.String using (String)
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.FreeP
open import CaTTExp.Uniform.FreeP0 using (_≟Str_)
open import CaTTExp.Uniform.GrayTab using (Tab; lo; top; module Eval; cmAll; _≈T_)
open import CaTTExp.Uniform.SuppAlg using (_≈S_)
import CaTTExp.Uniform.FreeGray as FG
open FG using (genTab; lookupG; module ModelG; module GenCheck)
open import CaTTExp.Uniform.Exact1

module CaTTExp.Uniform.Exact1Gray where

open Gen

------------------------------------------------------------------------
-- Discharging sep0, and distinctness of paths, from the Gray model.
--
-- Hypotheses on the generator list: well formed (`wf?`), its faces
-- globular in the Gray reading (`GenCheck.okGen`, which FreeGray's
-- model needs), and each generator found by its own name (names are
-- unique, so the Gray table of a 1-generator starts at its source).

module Discharge (gens : List Gen) (wf : WF gens)
                 (gens-ok : T (all (GenCheck.okGen gens) gens))
                 (uniq : ∀ {g} → g ∈L gens → lookupG gens (gname g) ≡ just g) where
  open Free opsP eqsP gens using (_≐_; Typed; ≐-sym; ≐-trans)
  open ModelG opsP eqsP gens FG.opsP-ok FG.eqsP-ok gens-ok using (sound)

  evG : Tm → Tab String String
  evG = Eval.ev (genTab gens) cmAll

  sep0 : ∀ {a b} → v 0 a ≐ v 0 b → a ≡ b
  sep0 d = fst (snd (sound d))

  open OnGens gens wf sep0 public

  private
    lo-rNE : ∀ f fs → lo (evG (rNE f fs)) ≡ lo (evG (v 1 f))
    lo-rNE f []       = refl
    lo-rNE f (g ∷ gs) = refl

    lo-gen : ∀ {g} → g ∈L gens → lo (evG (v 1 (gname g))) ≡ gsrc g
    lo-gen {g} m rewrite uniq m = refl

    top-gen : ∀ f → top (evG (v 1 f)) ≡ (f ∷ []) ∷ []
    top-gen f with lookupG gens f
    ... | nothing = refl
    ... | just _  = refl

    top-rNE : ∀ f fs → top (evG (rNE f fs)) ≡ (f ∷ fs) ∷ []
    top-rNE f []       = top-gen f
    top-rNE f (g ∷ gs) rewrite top-gen f | top-rNE g gs = refl

    single : ∀ {A : Set} {x y : A} → x ∈L (y ∷ []) → x ≡ y
    single here      = refl
    single (there ())

  lo-reify : ∀ {a fs b} → VPath a fs b → lo (evG (reify a fs)) ≡ a
  lo-reify (vnil o)                = refl
  lo-reify (vcons {fs = fs} g m d p) = trans (lo-rNE (gname g) fs) (lo-gen m)

  top-reify : ∀ a fs → top (evG (reify a fs)) ≡ fs ∷ []
  top-reify a []       = refl
  top-reify a (f ∷ fs) = top-rNE f fs

  -- Distinct valid paths are distinct 1-cells.
  path-inj : ∀ {a fs b a′ fs′ b′} → VPath a fs b → VPath a′ fs′ b′ →
             reify a fs ≐ reify a′ fs′ → (a ≡ a′) × (fs ≡ fs′)
  path-inj {a} {fs} {b} {a′} {fs′} p q d =
    trans (sym (lo-reify p)) (trans (loEq e) (lo-reify q)) ,
    single (subst (λ S → fs ∈L S) (top-reify a′ fs′)
             (fst (topEq e) (subst (λ S → fs ∈L S) (sym (top-reify a fs)) here)))
    where
    e : evG (reify a fs) ≈T evG (reify a′ fs′)
    e = sound d
    loEq : ∀ {X Y : Tab String String} → X ≈T Y → lo X ≡ lo Y
    loEq (_ , l , _) = l
    topEq : ∀ {X Y : Tab String String} → X ≈T Y → top X ≈S top Y
    topEq (_ , _ , _ , _ , _ , t) = t

  private
    _≟LS_ : (xs ys : List String) → Dec (xs ≡ ys)
    [] ≟LS [] = yes refl
    [] ≟LS (_ ∷ _) = no λ ()
    (_ ∷ _) ≟LS [] = no λ ()
    (x ∷ xs) ≟LS (y ∷ ys) with x ≟Str y | xs ≟LS ys
    ... | yes refl | yes refl = yes refl
    ... | no ne    | _        = no λ { refl → ne refl }
    ... | yes _    | no ne    = no λ { refl → ne refl }

  -- The 1-cells of P are exactly the valid paths, and their equality
  -- is decidable.
  module Decide where
    Path1 : Tm → Set
    Path1 x = Σ String λ a → Σ (List String) λ fs → Σ String λ b → VPath a fs b × (x ≐ reify a fs)

    decide : ∀ {x y} → Path1 x → Path1 y → Dec (x ≐ y)
    decide (a , fs , b , p , ex) (a′ , fs′ , b′ , q , ey) = go (a ≟Str a′) (fs ≟LS fs′)
      where
      go : Dec (a ≡ a′) → Dec (fs ≡ fs′) → Dec (_ ≐ _)
      go (yes refl) (yes refl) = yes (≐-trans ex (≐-sym ey))
      go (no ne)    _          = no λ d → ne (fst (path-inj p q (≐-trans (≐-sym ex) (≐-trans d ey))))
      go (yes _)    (no ne)    = no λ d → ne (snd (path-inj p q (≐-trans (≐-sym ex) (≐-trans d ey))))

    dec1 : ∀ {x y} → Typed x → dim x ≡ 1 → Typed y → dim y ≡ 1 → Dec (x ≐ y)
    dec1 tx dx ty dy = decide (cell1 tx dx) (cell1 ty dy)

------------------------------------------------------------------------
-- Example: a --f, f′--> b --g--> c with α : f ⇒ f′. The hypotheses are
-- checked by computation. The composites f·g and f′·g are distinct
-- 1-cells, and every typed 1-cell (for instance the source of the
-- whiskering α ▷ g) is ≐ to one of the paths of the diagram.

module ExampleE1 where
  open import Agda.Builtin.String using (primStringEquality)

  gs : List Gen
  gs = gen "a" 0 "" "" ∷ gen "b" 0 "" "" ∷ gen "c" 0 "" "" ∷
       gen "f" 1 "a" "b" ∷ gen "f'" 1 "a" "b" ∷ gen "g" 1 "b" "c" ∷
       gen "alpha" 2 "f" "f'" ∷ []

  private
    uniq : ∀ {g} → g ∈L gs → lookupG gs (gname g) ≡ just g
    uniq here = refl
    uniq (there here) = refl
    uniq (there (there here)) = refl
    uniq (there (there (there here))) = refl
    uniq (there (there (there (there here)))) = refl
    uniq (there (there (there (there (there here))))) = refl
    uniq (there (there (there (there (there (there here)))))) = refl
    uniq (there (there (there (there (there (there (there ()))))))) 

  open Discharge gs (wf-sound gs tt) tt uniq
  open Free opsP eqsP gs using (_≐_)

  pf : VPath "a" ("f" ∷ "g" ∷ []) "c"
  pf  = vcons (gen "f" 1 "a" "b") (there (there (there here))) refl
          (vcons (gen "g" 1 "b" "c") (there (there (there (there (there here))))) refl
            (vnil (gen "c" 0 "" "" , there (there here) , refl , refl)))

  pg : VPath "a" ("f'" ∷ "g" ∷ []) "c"
  pg = vcons (gen "f'" 1 "a" "b") (there (there (there (there here)))) refl
         (vcons (gen "g" 1 "b" "c") (there (there (there (there (there here))))) refl
           (vnil (gen "c" 0 "" "" , there (there here) , refl , refl)))

  fg≠f′g : ¬ (comp 1 (v 1 "f") (v 1 "g") ≐ comp 1 (v 1 "f'") (v 1 "g"))
  fg≠f′g d with snd (path-inj pf pg d)
  ... | ()
