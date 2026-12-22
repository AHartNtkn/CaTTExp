------------------------------------------------------------------------
-- One split mark: `(C : ⋆)^split` (2026-12-14; ledger S48(a);
-- notes/archive/split-marks-review.md §7; spec §2.3, §3.6).
--
-- The two marks `lsplit`, `rsplit` were removed (S48). The verified
-- answer inner-split-family (2026-12-14) shows that V + Split, Split
-- the whole family of composite-crossing laws (left and right, every
-- inner cut and degree), is admissible and decidable, and that its
-- algebras are exactly those whose interchangers are functorial in each
-- variable at every cut. The kernel now has one mark `split` for it.
--
-- On the rule data of CaTTExp.Uniform.MarksRepaired and the law-set
-- machinery of CaTTExp.Uniform.SplitMarks, a split mark is the diagonal
-- smark b b: it carries both splits or neither. This module proves:
--   * the setting of every head is ∅ or both: the two old marks can no
--     longer be separated                               (diag-setting)
--   * the rules without split marks (CaTTExp.Uniform.NoSplitMarks)
--     are contained in the rules with any split marks   (invK-⊆-invS)
--   * stronger marks give more judgments                 (invS-mono)
--   * the mirror duality D_all (exchange left and right split) fixes
--     every setting the mark can produce                 (diag-self-dual)
--   * directed Eckmann–Hilton (spec §3.6 Example (a)): with C split,
--     either input invertible suffices; unmarked, neither does; the
--     mark of a₀ is ignored; the mark alone does not suffice
--                                   (ehS-a, ehS-b, ehS-none, ehS-src,
--                                    ehS-noinv)
-- Not mechanized: the decision procedure of the side condition in
-- V + Split(Δ) (the researcher answer §7–8, with the landing filter of
-- archive/design-decisions.md §1.9; on paper); that the laws of SplitMarks'
-- Degree4 are the degree-4 part of Split (by inspection).
------------------------------------------------------------------------
module CaTTExp.Uniform.SplitMark where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Gray.Marks ∅ using (ip)
open import CaTTExp.Uniform.Marks
  using (Setting; setting; innerLaw; rSplit; _≤S_; innerC)
open import CaTTExp.Uniform.MarksRepaired
  using (OMark; noM; iordM; ordM; Comp; comp; Head; head; invU; setting-mono′)
open import CaTTExp.Uniform.SplitMarks as SM
  using (SMark; smark; laws; meet; _∧S_; invM; headMarks; Pointwise; _≤M_;
         invM-mono; nthS; tailL)
open import CaTTExp.Uniform.NoSplitMarks using (invK; S∅-least)

-- A component's object marks: the split bit and iord/ord.
sp : Bool → OMark → SMark
sp b o = smark b b o

mapL : ∀ {A B : Set} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

-- The kernel's inv rule with split marks.
invS : List (Bool × OMark) → Head → List Comp → Bool
invS ms = invM (mapL (λ p → sp (fst p) (snd p)) ms)

------------------------------------------------------------------------
-- Diagonal settings.

Diag : Setting → Set
Diag S = innerLaw S ≡ rSplit S

private
  laws-diag : ∀ b o → Diag (laws (sp b o))
  laws-diag b noM   = refl
  laws-diag b iordM = refl
  laws-diag b ordM  = refl

  ∧S-diag : ∀ S S′ → Diag S → Diag S′ → Diag (S ∧S S′)
  ∧S-diag (setting l .l) (setting l′ .l′) refl refl = refl

data AllDiag : List SMark → Set where
  []  : AllDiag []
  _∷_ : ∀ {m ms} → Diag (laws m) → AllDiag ms → AllDiag (m ∷ ms)

meet-diag : ∀ ms → AllDiag ms → Diag (meet ms)
meet-diag []       []       = refl
meet-diag (m ∷ ms) (d ∷ ds) = ∧S-diag (laws m) (meet ms) d (meet-diag ms ds)

private
  all-sp : ∀ ms → AllDiag (mapL (λ p → sp (fst p) (snd p)) ms)
  all-sp []             = []
  all-sp ((b , o) ∷ ms) = laws-diag b o ∷ all-sp ms

  nth-diag : ∀ {ms} → AllDiag ms → ∀ i → Diag (laws (nthS i ms))
  nth-diag []       _       = refl
  nth-diag (d ∷ ds) zero    = d
  nth-diag (d ∷ ds) (suc i) = nth-diag ds i

  map-diag : ∀ {ms} → AllDiag ms → (is : List Nat) →
             AllDiag (SM.mapL (λ i → nthS i ms) is)
  map-diag ds []       = []
  map-diag ds (i ∷ is) = nth-diag ds i ∷ map-diag ds is

-- Every head's setting is ∅ or both.
diag-setting : ∀ ms h → Diag (meet (headMarks h (mapL (λ p → sp (fst p) (snd p)) ms)))
diag-setting ms h = meet-diag _ (map-diag (all-sp ms) (tailL (Head.objs h)))

------------------------------------------------------------------------
-- The rules without split marks are contained in the rules with them,
-- and stronger marks give more judgments.

invK-⊆-invS : ∀ ms h cs → T (invK h cs) → T (invS ms h cs)
invK-⊆-invS ms h cs = setting-mono′ (S∅-least _) h cs

invS-mono : ∀ {ms ms′} h →
  Pointwise _≤M_ (headMarks h (mapL (λ p → sp (fst p) (snd p)) ms))
                 (headMarks h (mapL (λ p → sp (fst p) (snd p)) ms′)) →
  ∀ cs → T (invS ms h cs) → T (invS ms′ h cs)
invS-mono {ms} {ms′} h le cs =
  invM-mono {mapL (λ p → sp (fst p) (snd p)) ms} {mapL (λ p → sp (fst p) (snd p)) ms′} h le cs

------------------------------------------------------------------------
-- D_all exchanges the left split and R (spec §2.7): on settings it is
-- `mirror`, and it fixes every diagonal setting.

mirror : Setting → Setting
mirror S = setting (rSplit S) (innerLaw S)

diag-self-dual : ∀ S → Diag S → mirror S ≡ S
diag-self-dual (setting l .l) refl = refl

------------------------------------------------------------------------
-- Directed Eckmann–Hilton. Components X, C, a, b; C is component 1,
-- the head's objects are X (a₀) and C (a₁); the elementary inner
-- interchanger has left input a (2) and right input b (3).

private
  ehHead : Head
  ehHead = head innerC [] [] false (just (2 , 3)) 1 (0 ∷ 1 ∷ [])

  unm inv : Comp
  unm = comp (ip false false false) noM
  inv = comp (ip true false false) noM

  csA csB : List Comp
  csA = unm ∷ unm ∷ inv ∷ unm ∷ []
  csB = unm ∷ unm ∷ unm ∷ inv ∷ []

  onC onX : List (Bool × OMark)
  onC = (false , noM) ∷ (true , noM) ∷ (false , noM) ∷ (false , noM) ∷ []
  onX = (true , noM) ∷ (false , noM) ∷ (false , noM) ∷ (false , noM) ∷ []

  none : List (Bool × OMark)
  none = (false , noM) ∷ (false , noM) ∷ (false , noM) ∷ (false , noM) ∷ []

ehS-a : invS onC ehHead csA ≡ true
ehS-a = refl

ehS-b : invS onC ehHead csB ≡ true
ehS-b = refl

ehS-none : invS none ehHead csA ≡ false
ehS-none = refl

ehS-src : invS onX ehHead csA ≡ false
ehS-src = refl

-- the mark alone is not enough: one input must be invertible
ehS-noinv : invS onC ehHead (unm ∷ unm ∷ unm ∷ unm ∷ []) ≡ false
ehS-noinv = refl
