------------------------------------------------------------------------
-- The uniform mark rules for heads without split marks (2026-12-14;
-- notes/archive/split-marks-review.md; spec §2.3, §3.6).
--
-- (Later the same day one mark `split` was added back,
-- CaTTExp.Uniform.SplitMark; this module is its unmarked case.)
-- Until 2026-12-14 the kernel had two object marks `lsplit`, `rsplit`
-- (CaTTExp.Uniform.SplitMarks), and a head computed its rules in the
-- setting S(Γ) read from them. They are removed: no object carries a
-- split mark, so the setting of every head is ∅, and the only object
-- marks that reach the rules are `iord` and `ord` (the `om` field of a
-- component). The kernel's mark rules are therefore the rules of
-- CaTTExp.Uniform.MarksRepaired at the setting ∅. This module states
-- that rule and proves, by evaluation and from the existing
-- monotonicity theorem:
--   * (INN-fac_S) is never available                 (innFac-dead)
--   * a join letter h(A, B) propagates invertibility only with the
--     target `iord` (or `ord`)                       (join-needs-iord)
--   * the new rule accepts nothing the old one rejected, at any old
--     setting: removing the marks only removes judgments
--                                                    (invK-⊆, psK-⊆)
--   * directed Eckmann–Hilton (spec §3.6 Example (a)): with C unmarked,
--     an invertible input no longer suffices; with C `iord` or `ord`,
--     (ORD) makes it invertible; the mark of a₀ is ignored
--                                     (ehK-a-inv, ehK-both-inv, ehK-iord,
--                                      ehK-ord, ehK-src-ignored)
-- The mixed-`ord` decision device of spec §2.3 still imposes the split
-- laws on crossings landing in `ord` objects (they hold there because
-- `ord` kills inner letters); that is a property of the device, with
-- the landing function of CaTTExp.Uniform.SplitMarksPerObject taken to
-- be "lands in an `ord` object", and it is not part of the marks rules.
------------------------------------------------------------------------
module CaTTExp.Uniform.NoSplitMarks where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Gray.Marks ∅ using (ip; jinv)
open import CaTTExp.Uniform.Marks
  using (Setting; setting; innerLaw; rSplit; _≤S_; innerC; sndT; ∨-false; ∧-intro; isOp)
open import CaTTExp.Uniform.MarksRepaired

S∅ : Setting
S∅ = setting false false

-- The kernel's mark rules.
invK psK : Head → List Comp → Bool
invK = invU S∅
psK  = psU S∅

innFac-dead : ∀ m cs → innFac S∅ m cs ≡ false
innFac-dead nothing        cs = refl
innFac-dead (just (l , r)) cs = refl

join-needs-iord : ∀ h cs ℓ → kind ℓ ≡ joinL →
                  T (kindInv S∅ h cs ℓ) → T (iordTgt h cs)
join-needs-iord h cs ℓ e p with kind ℓ
join-needs-iord h cs ℓ () p | grayL
join-needs-iord h cs ℓ () p | cylL
join-needs-iord h cs ℓ e  p | joinL with leftSide ℓ
... | true  = ∨-false (iordTgt h cs) (sndT (jinv (jdg (nthC (mover ℓ) cs))) p)
... | false = ∨-false (iordTgt h cs) (sndT (jinv (jdg (nthC (mover ℓ) cs))) p)

S∅-least : ∀ S → S∅ ≤S S
S∅-least S = (λ ()) , (λ ())

invK-⊆ : ∀ S h cs → T (invK h cs) → T (invU S h cs)
invK-⊆ S = setting-mono′ (S∅-least S)

private
  ∧-mono : ∀ {a a′ b b′} → (T a → T a′) → (T b → T b′) → T (a ∧ b) → T (a′ ∧ b′)
  ∧-mono {true} {a′} f g p = ∧-intro {a′} (f tt) (g p)

  all-mono : ∀ {A : Set} (p q : A → Bool) → (∀ x → T (p x) → T (q x)) →
             ∀ xs → T (all p xs) → T (all q xs)
  all-mono p q f []       _ = tt
  all-mono p q f (x ∷ xs) t = ∧-mono {p x} (f x) (all-mono p q f xs) t

psK-⊆ : ∀ S h cs → T (psK h cs) → T (psU S h cs)
psK-⊆ S h cs p with allOrd h cs
... | true  = p
... | false =
  ∧-mono {isOp (case h)} (λ x → x)
    (∧-mono {all (letterInv S∅ h cs) (liftTops h)}
       (all-mono _ _ (λ ℓ → ∧-mono {pure ℓ} (λ x → x) (kindInv-mono (S∅-least S) h cs ℓ)) (liftTops h))
       (λ x → x))
    p

------------------------------------------------------------------------
-- Directed Eckmann–Hilton. Components: X, C, a, b; C is component 1,
-- the head's objects are X (a₀) and C (a₁), and the elementary inner
-- interchanger has left input a (2) and right input b (3). As in
-- CaTTExp.Uniform.SplitMarks.

private
  ehHead : Head
  ehHead = head innerC [] [] false (just (2 , 3)) 1 (0 ∷ 1 ∷ [])

  unm inv : Comp
  unm = comp (ip false false false) noM
  inv = comp (ip true false false) noM

  obj : OMark → Comp
  obj m = comp (ip false false false) m

ehK-a-inv : invK ehHead (unm ∷ unm ∷ inv ∷ unm ∷ []) ≡ false
ehK-a-inv = refl

ehK-both-inv : invK ehHead (unm ∷ unm ∷ inv ∷ inv ∷ []) ≡ false
ehK-both-inv = refl

ehK-iord : invK ehHead (unm ∷ obj iordM ∷ unm ∷ unm ∷ []) ≡ true
ehK-iord = refl

ehK-ord : invK ehHead (unm ∷ obj ordM ∷ unm ∷ unm ∷ []) ≡ true
ehK-ord = refl

-- an `ord` mark on a₀ alone does not help: (ORD) reads the target C,
-- and (COH-ord) needs a₁ … aₙ `ord` (a₀'s mark is irrelevant)
ehK-src-ignored : invK ehHead (obj ordM ∷ unm ∷ unm ∷ unm ∷ []) ≡ false
ehK-src-ignored = refl
