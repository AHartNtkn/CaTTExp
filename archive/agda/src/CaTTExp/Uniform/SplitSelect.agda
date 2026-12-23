------------------------------------------------------------------------
-- Selections of Split schemas, as metatheory (ledger S55, S63; spec §2.3;
-- notes/no-go-reexamined.md §3, independent check §4.4;
-- notes/archive/split-kernel-form.md).
--
-- Since 2026-12-16 (S63) the kernel has the single mark `split`
-- (= split_top); the selections F are not kernel marks.  This module is
-- the metatheory of the selection family: the lattice, the mirror, and
-- the monotonicity of the mark rules in the selection (invF-mono), which
-- is the step behind the conservativity of the parametric extension
-- (notes/archive/split-kernel-form.md §3.3).
--
-- A selection F is a decidable set of Split schemas, each schema a
-- triple (side, inner cut k ≥ 1, degree d) with all its substitution
-- instances.  split = split_top.  Admissibility of V + F for every
-- selection and decidability for every decidable F are on paper (the
-- inner-split-family answer §10, extended and checked in §4.4 of the
-- note); this module does not prove them.
--
-- What is proved, on the rule data of CaTTExp.Uniform.SplitMarks (which
-- distinguish only the degree-4, cut-1 left and right splits):
--   * selections form a lattice (top, bot, ∪, ∩, ⊆ with the universal
--     properties), closed under the mirror D_all          (⊆-…, ∪-…, ∩-…)
--   * the top selection gives the existing mark `split`   (top-is-split)
--   * the side selections give the former lsplit / rsplit at degree 4
--                                                        (left-is-lsplit,
--                                                         right-is-rsplit)
--   * `ord` carries every selection's laws                (ord-all)
--   * the rule is monotone in the selections: F ⊆ G pointwise at the
--     head's objects gives more inv judgments            (invF-mono)
--   * the mirror of a selection reads mirrored laws       (at4-mirror)
-- Not represented: schemas above degree 4 or at cuts other than 1 (the
-- rule data have no such letters), the side-condition procedure, and
-- limit closure of ParObsSplit_F (paper, note §4.4).
------------------------------------------------------------------------
module CaTTExp.Uniform.SplitSelect where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.Marks using (Setting; setting; innerLaw; rSplit; _≤S_)
open import CaTTExp.Uniform.MarksRepaired using (OMark; noM; iordM; ordM; Head; Comp)
open import CaTTExp.Uniform.SplitMarks
  using (SMark; smark; laws; invM; headMarks; Pointwise; _≤M_; invM-mono; mapL; nthS; tailL)
  renaming ([] to pw[]; _∷_ to _pw∷_)
open import CaTTExp.Uniform.SplitMark using (sp; mirror)

data Side : Set where
  left right : Side

flip : Side → Side
flip left  = right
flip right = left

-- a selection: a decidable predicate on schemas (side, cut, degree)
Sel : Set
Sel = Side → Nat → Nat → Bool

top bot : Sel
top _ _ _ = true
bot _ _ _ = false

_∪_ _∩_ : Sel → Sel → Sel
(F ∪ G) s k d = F s k d ∨ G s k d
(F ∩ G) s k d = F s k d ∧ G s k d

_⊆_ : Sel → Sel → Set
F ⊆ G = ∀ s k d → T (F s k d) → T (G s k d)

mirrorSel : Sel → Sel
mirrorSel F s = F (flip s)

leftOnly rightOnly : Sel
leftOnly left  _ _ = true
leftOnly right _ _ = false
rightOnly left  _ _ = false
rightOnly right _ _ = true

------------------------------------------------------------------------
-- Boolean facts

private
  T-∨l : ∀ a b → T a → T (a ∨ b)
  T-∨l true  b _ = tt
  T-∨r : ∀ a b → T b → T (a ∨ b)
  T-∨r true  b _ = tt
  T-∨r false b t = t
  T-∨e : ∀ a b {C : Set} → (T a → C) → (T b → C) → T (a ∨ b) → C
  T-∨e true  b f g t = f tt
  T-∨e false b f g t = g t
  T-∧1 : ∀ a b → T (a ∧ b) → T a
  T-∧1 true b _ = tt
  T-∧2 : ∀ a b → T (a ∧ b) → T b
  T-∧2 true b t = t
  T-∧i : ∀ a b → T a → T b → T (a ∧ b)
  T-∧i true b _ t = t

------------------------------------------------------------------------
-- The lattice

⊆-refl : ∀ F → F ⊆ F
⊆-refl F _ _ _ t = t

⊆-trans : ∀ {F G H} → F ⊆ G → G ⊆ H → F ⊆ H
⊆-trans p q s k d t = q s k d (p s k d t)

⊆-top : ∀ F → F ⊆ top
⊆-top F _ _ _ _ = tt

bot-⊆ : ∀ F → bot ⊆ F
bot-⊆ F _ _ _ ()

∪-l : ∀ F G → F ⊆ (F ∪ G)
∪-l F G s k d = T-∨l (F s k d) (G s k d)

∪-r : ∀ F G → G ⊆ (F ∪ G)
∪-r F G s k d = T-∨r (F s k d) (G s k d)

∪-lub : ∀ {F G H} → F ⊆ H → G ⊆ H → (F ∪ G) ⊆ H
∪-lub {F} {G} p q s k d = T-∨e (F s k d) (G s k d) (p s k d) (q s k d)

∩-l : ∀ F G → (F ∩ G) ⊆ F
∩-l F G s k d = T-∧1 (F s k d) (G s k d)

∩-r : ∀ F G → (F ∩ G) ⊆ G
∩-r F G s k d = T-∧2 (F s k d) (G s k d)

∩-glb : ∀ {F G H} → H ⊆ F → H ⊆ G → H ⊆ (F ∩ G)
∩-glb {F} {G} p q s k d t = T-∧i (F s k d) (G s k d) (p s k d t) (q s k d t)

mirror-⊆ : ∀ {F G} → F ⊆ G → mirrorSel F ⊆ mirrorSel G
mirror-⊆ p s = p (flip s)

------------------------------------------------------------------------
-- The degree-4, cut-1 part that the rule data read

at4 : Sel → OMark → SMark
at4 F o = smark (F left 1 4) (F right 1 4) o

top-is-split : ∀ o → at4 top o ≡ sp true o
top-is-split o = refl

bot-is-none : ∀ o → at4 bot o ≡ sp false o
bot-is-none o = refl

left-is-lsplit : ∀ o → at4 leftOnly o ≡ smark true false o
left-is-lsplit o = refl

right-is-rsplit : ∀ o → at4 rightOnly o ≡ smark false true o
right-is-rsplit o = refl

-- `ord` carries every selection's laws: the selection is irrelevant there
ord-all : ∀ F → laws (at4 F ordM) ≡ setting true true
ord-all F = refl

-- the mirror selection reads the mirrored laws, at every object mark
at4-mirror : ∀ F o → laws (at4 (mirrorSel F) o) ≡ mirror (laws (at4 F o))
at4-mirror F noM   = refl
at4-mirror F iordM = refl
at4-mirror F ordM  = refl

-- restriction is monotone
at4-mono : ∀ {F G} o → F ⊆ G → at4 F o ≤M at4 G o
at4-mono {F} {G} noM   p = p left 1 4 , p right 1 4
at4-mono {F} {G} iordM p = p left 1 4 , p right 1 4
at4-mono {F} {G} ordM  p = (λ t → t) , (λ t → t)

------------------------------------------------------------------------
-- The rule with per-object selections, and its monotonicity

marksOf : List (Sel × OMark) → List SMark
marksOf = mapL (λ p → at4 (fst p) (snd p))

invF : List (Sel × OMark) → Head → List Comp → Bool
invF ms = invM (marksOf ms)

-- pointwise: same object marks, larger selections
data Wider : List (Sel × OMark) → List (Sel × OMark) → Set where
  []  : Wider [] []
  _∷_ : ∀ {F G o ms ns} → F ⊆ G → Wider ms ns → Wider ((F , o) ∷ ms) ((G , o) ∷ ns)

private
  ≤M-refl : ∀ m → m ≤M m
  ≤M-refl m = (λ t → t) , (λ t → t)

  nth-wider : ∀ {ms ns} → Wider ms ns → ∀ i → nthS i (marksOf ms) ≤M nthS i (marksOf ns)
  nth-wider []                          i       = ≤M-refl (smark false false noM)
  nth-wider (_∷_ {o = o} p w)            zero    = at4-mono o p
  nth-wider (_ ∷ w)                     (suc i) = nth-wider w i

  map-wider : ∀ {ms ns} → Wider ms ns → (is : List Nat) →
              Pointwise _≤M_ (mapL (λ i → nthS i (marksOf ms)) is)
                             (mapL (λ i → nthS i (marksOf ns)) is)
  map-wider w []       = pw[]
  map-wider w (i ∷ is) = nth-wider w i pw∷ map-wider w is

invF-mono : ∀ {ms ns} h → Wider ms ns → ∀ cs → T (invF ms h cs) → T (invF ns h cs)
invF-mono {ms} {ns} h w cs =
  invM-mono {marksOf ms} {marksOf ns} h (map-wider w (tailL (Head.objs h))) cs
