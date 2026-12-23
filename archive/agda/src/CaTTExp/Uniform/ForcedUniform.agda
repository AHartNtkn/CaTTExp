------------------------------------------------------------------------
-- One side condition for every row: "a unique simple full-support
-- filler" (notes/archive/vestigial-review.md §7.4; ledger S49(h)).
--
-- spec §2.2 states the side condition of `coh` as SC (a full-support
-- witness exists) and, for the V row only, adds the forced-lift
-- condition (every simple witness has the same value). This module
-- shows that the forced condition is not an extra clause of one row:
-- on every layer where full-support witnesses with the same endpoints
-- have the same value (support determines cells, which is how the ν and
-- 𝔉 rows are described in spec §2.2), and cutting a cycle out of a
-- witness leaves a witness (CutFull), a head satisfies SC iff it is
-- forced, with value that of the simple witness obtained by loop removal
-- (equal, by SuppDet, to that of any witness).
--
--   sc⇒forced     SuppDet and CutFull: SC x z gives Forced x z c for
--                 the value c of a simple witness;
--   forced⇔sc     with ForcedLift.forced-sc, the converse.
--
-- So the rule "accept iff forced" is the side condition in every row:
-- it is the V row's rule, and on the ν and 𝔉 rows it coincides with
-- SC. The hypotheses SuppDet and CutFull for the ν and 𝔉 layers are
-- the support facts cited in spec §2.2 (support determines cells,
-- loop-free free objects), stated here as hypotheses, not re-proved.
-- Under SuppDet the uniqueness clause of Forced is automatic, so what is
-- checked here is that reduction; the content is in the hypotheses.
-- SuppDet follows from support-determines-cells when a layer's `Full p`
-- means that ⟦p⟧ has full Steiner support; no ν or 𝔉 Layer is built in
-- the repository yet. On a loop-free layer CutFull holds trivially (no
-- nonempty cycle exists) and every path is simple. SC here is the path
-- form of the side condition; matching the Var form of the coherence
-- clause to the empty path uses Var = closed support (Lemma 4.2 of
-- notes/lax-sc-completeness.md), not proved here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Uniform.Rule
open import CaTTExp.Uniform.ForcedLift

module CaTTExp.Uniform.ForcedUniform (L : Layer) (C : Cells L) where

open Layer L
open Cells C
open Forced L C

-- Support determines cells: two full-support witnesses with the same
-- endpoints have the same value.
SuppDet : Set
SuppDet = ∀ {x z} (p q : Path L x z) → Full p → Full q → ⟦ p ⟧ ≡ ⟦ q ⟧

-- The simple witness extracted from an SC witness by loop removal.
simpleOf : CutFull → ∀ {x z} → SC L x z → Path L x z
simpleOf cf (p , f) = fst (simple-witness cf p f)

sc⇒forced : SuppDet → (cf : CutFull) → ∀ {x z} (w : SC L x z) →
            Forced x z ⟦ simpleOf cf w ⟧
sc⇒forced sd cf (p , f) with simple-witness cf p f
... | q , fq , sq = record
  { path = q ; fullW = fq ; simple = sq ; named = refl
  ; unique = λ r fr _ → sd r q fr fq }

-- Hence, on such layers, a head is accepted by SC iff it is forced.
forced⇔sc : SuppDet → CutFull → ∀ {x z} →
            (SC L x z → Σ (Up x z) (Forced x z)) × (∀ {c} → Forced x z c → SC L x z)
forced⇔sc sd cf = (λ w → _ , sc⇒forced sd cf w) , forced-sc
