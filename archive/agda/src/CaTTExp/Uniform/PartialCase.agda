------------------------------------------------------------------------
-- Marks for the Gray partial case (ledger S11 (j); notes/uniform-marks.md
-- §9; spec §3.6).
--
-- Since generator support (S11 (g)), an accepted V + S head can have a
-- forced value c whose projection π(c) is neither τ_Γ nor an identity,
-- e.g. the binary join h(A, B) : BCA → ABC on ΣD² ∨ ΣD², with
-- π(h) = (A ⊗ β₁) whiskered. Before S11 (j) no rule gave such a head
-- `inv`. The rule adopted here reads the partial case as the operation
-- case with TopGray(Γ) replaced by the Gray generators of the path π(c):
--   * not all objects `ord`: (OP-inv_S′) on the top letters of c;
--   * all of a₁ … aₙ `ord`: the two-tier factor rules on the Gray
--     generators of π(c)                                   (PART-ord).
-- Because the rule is an instance (`asOp`), every theorem of
-- CaTTExp.Uniform.MarksRepaired about the operation case applies to it
-- unchanged: soundness relative to Sem′ (sound-part), the operation-case
-- soundness with Lemma 4.1 connected (sound-part-op), setting
-- monotonicity (setting-mono-part), and the all-`ord` reading
-- (part-ord). What the instance needs from the paper is that Lemma 4.1
-- and Theorem 8.1 do not use π(c) = τ_Γ, and that an all-`ord` model
-- sends c to the composite of the images of π(c)'s Gray generators
-- (uniform-marks.md §9).
-- Scope: spec (PART-ord) also allows (OBJ-k) at each generator's own
-- 0-target. PHead carries no such flag, so `part-ord` encodes the case
-- with no generator flags; the flagged form is checked by
-- PartialComplete.can-iff, which quantifies over every flag.
--
-- Examples on the join h(A, B) (components: 0, 1, 2 objects, 3 = A,
-- 4 = B, 5 = β₁), by evaluation:
--   * A inv with the matching split, or with an `iord` target: inv;
--     A inv in setting ∅, or with the other split: not;
--   * B inv: not, in every setting (r2: the join never propagates from B);
--   * all objects `ord`, β₁ inv: inv by (PART-ord), while the letter rule
--     alone does not give it (the gap S11 (j) asked about);
--   * the rule before S11 (j) gave no partial head `inv`.
------------------------------------------------------------------------
module CaTTExp.Uniform.PartialCase where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Gray.Marks ∅ using (ip; grayInv)
open import CaTTExp.Uniform.Marks using (Setting; setting; grayOpC; _≤S_)
open import CaTTExp.Uniform.MarksRepaired

-- A partial-case head, as reported by the side-condition procedure.
record PHead : Set where
  constructor phead
  field
    pPath    : List (List (Nat × Nat))  -- Gray generators of π(c), with factors (dᵢ, index)
    pLetters : List TopL                -- outer top letters of the forced value c
    pInner   : Bool                     -- c has an inner top letter
    pTgt     : Nat                      -- index of aₙ
    pObjs    : List Nat                 -- indices of a₀ … aₙ
open PHead public

-- The rule: the operation-case rules with TopGray(Γ) := the generators
-- of π(c).
asOp : PHead → Head
asOp h = head grayOpC (pPath h) (pLetters h) (pInner h) nothing (pTgt h) (pObjs h)

invP psP : Setting → PHead → List Comp → Bool
invP S h cs = invU S (asOp h) cs
psP  S h cs = psU  S (asOp h) cs

-- The rule before S11 (j): no partial head is judged inv.
invP₀ : Setting → PHead → List Comp → Bool
invP₀ S h cs = false

extends : ∀ S h cs → T (invP₀ S h cs) → T (invP S h cs)
extends S h cs ()

------------------------------------------------------------------------
-- The operation-case theorems, instantiated.

sound-part : ∀ S h cs (M : Sem′ S (asOp h) cs) → T (invP S h cs) → Sem′.Inv M
sound-part S h cs = sound′ S (asOp h) cs

sound-part-op : ∀ S h cs (M : OpModel S (asOp h) cs) → allOrd (asOp h) cs ≡ false →
                T (invP S h cs) → OpModel.IsIso M (OpModel.pcomp M (OpModel.p M))
sound-part-op S h cs M a = sound-op S (asOp h) cs M refl a

setting-mono-part : ∀ {S S′} → S ≤S S′ → ∀ h cs → T (invP S h cs) → T (invP S′ h cs)
setting-mono-part le h cs = setting-mono′ le (asOp h) cs

-- (PART-ord): with every object `ord`, the judgment is the two-tier
-- factor rules on the Gray generators of π(c).
part-ord : ∀ S h cs → allOrd (asOp h) cs ≡ true →
           invP S h cs ≡ all (λ g → grayInv (facs cs g)) (pPath h)
part-ord S h cs a = fst (coh-ord-two-tier S (asOp h) cs a)

-- Otherwise it is (OP-inv_S′) on the letters of c.
part-letters : ∀ S h cs → allOrd (asOp h) cs ≡ false →
               invP S h cs ≡ (all (letterInv S (asOp h) cs) (pLetters h) ∧ innerOK (asOp h) cs)
part-letters S h cs a rewrite a = refl

------------------------------------------------------------------------
-- The join h(A, B) : BCA → ABC on ΣD² ∨ ΣD² (archive/uniform-marks.md §4.6):
-- one top letter, the join with operand A (component 3); π(h) is the
-- whiskered Gray generator A ⊗ β₁ (A of hom-dimension 2, β₁ of 1). The
-- side of the A-cylinder in ῑ₋ is taken to be the left one.

hJoin : PHead
hJoin = phead (((2 , 3) ∷ (1 , 5) ∷ []) ∷ [])
              (topL joinL true (leaf 2 3) 3 true ∷ [])
              false 2 (0 ∷ 1 ∷ 2 ∷ [])

private
  o oI oO yes un : Comp
  o   = comp (ip false false false) noM
  oI  = comp (ip false false false) iordM
  oO  = comp (ip false false false) ordM
  yes = comp (ip true true true) noM
  un  = comp (ip false false false) noM

A-split   : invP (setting true false) hJoin (o ∷ o ∷ o ∷ yes ∷ un ∷ un ∷ []) ≡ true
A-split   = refl
A-none    : invP (setting false false) hJoin (o ∷ o ∷ o ∷ yes ∷ un ∷ un ∷ []) ≡ false
A-none    = refl
A-wrong   : invP (setting false true) hJoin (o ∷ o ∷ o ∷ yes ∷ un ∷ un ∷ []) ≡ false
A-wrong   = refl
A-iord    : invP (setting false false) hJoin (o ∷ o ∷ oI ∷ yes ∷ un ∷ un ∷ []) ≡ true
A-iord    = refl
B-never   : invP (setting true true) hJoin (o ∷ o ∷ oI ∷ un ∷ yes ∷ un ∷ []) ≡ false
B-never   = refl
ord-β₁    : invP (setting false false) hJoin (oO ∷ oO ∷ oO ∷ un ∷ un ∷ yes ∷ []) ≡ true
ord-β₁    = refl
letters-β₁ : invV (setting true true) (asOp hJoin) (oO ∷ oO ∷ oO ∷ un ∷ un ∷ yes ∷ []) ≡ false
letters-β₁ = refl
ord-B     : invP (setting true true) hJoin (oO ∷ oO ∷ oO ∷ un ∷ yes ∷ un ∷ []) ≡ false
ord-B     = refl
before    : invP₀ (setting true true) hJoin (o ∷ o ∷ o ∷ yes ∷ un ∷ un ∷ []) ≡ false
before    = refl
