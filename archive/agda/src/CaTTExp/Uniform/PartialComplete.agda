------------------------------------------------------------------------
-- Completeness of (PART-ord) against two-tier L + `ord`, through the
-- canonical translation (ledger S11 (j′); notes/archive/uniform-marks.md §9.3).
--
-- With every object `ord`, a partial head H with forced value c is sent
-- by the translation T of lax-sc-completeness.md Theorem 6.4 to any
-- two-tier term with image π(c). We take the canonical one:
--
--   e_can = comp( conn, whisk(G(g₁)), …, whisk(G(g_m)), conn )
--
-- where g₁ … g_m are the whiskered Gray generators of the path π(c),
-- G(gᵢ) is the Gray operation head of gᵢ over its wedge of disks, `whisk`
-- whiskers it into the head's hom, `comp` is the ∗_{d−1} composition head
-- over a linear chain, and the two `conn` are coherence-case connectors
-- (EL) between the syntactic boundaries. Two-tier L's `inv` judgment is
-- syntax-directed; on these head shapes its clauses are (OBJ-k), (OP-inv)
-- with the TopGray of each head, and (COH-inv). `inv2` encodes exactly
-- those clauses. The theorem `can-iff` proves, for every path and every
-- marking, that two-tier L judges e_can inv iff the uniform rules judge H
-- inv by (OBJ-k) or (PART-ord). That is soundness and completeness of
-- (PART-ord) relative to e_can, in one equation.
--
-- Paper inputs (not checked here):
--   (a) the clauses of `inv2` are the two-tier rules on these shapes:
--       the TopGray of a whiskering head is the whiskered cell with
--       lower-dimensional whiskers, so (OP-inv) + (INV-fac) give "inv iff
--       the cell is inv"; the TopGray of a composition head over a linear
--       chain is its composed cells, each a single positive factor;
--   (b) e_can is a two-tier derivable term with image π(c) of the right
--       type: π(c) is a ∗_{d−1}-path of whiskered Gray generators (F1 in
--       𝔉), each realised by its operation head, and EL supplies the
--       connectors (lax-sc-completeness.md §6);
--   (c) the flag `k` of a term is whether (OBJ-k) applies at its 0-target.
--       A whiskered component and e_can land in the same hom as H, so they
--       share H's flag.
-- Not covered: two-tier terms with image π(c) other than e_can (two-tier
-- `inv` is a judgment on syntax, not on images); see §9.3.
------------------------------------------------------------------------
module CaTTExp.Uniform.PartialComplete where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Gray.Marks ∅ using (grayInv)
open import CaTTExp.Uniform.Marks using (Setting)
open import CaTTExp.Uniform.MarksRepaired using (Comp; facs; allOrd)
open import CaTTExp.Uniform.PartialCase using (PHead; pPath; asOp; invP; part-ord)

------------------------------------------------------------------------
-- Two-tier term shapes and their `inv` judgment.

data TT : Set where
  gray  : List (Nat × Nat) → Bool → TT   -- G(g)[γ]; flag: (OBJ-k) at its 0-target
  whisk : TT → Bool → TT                 -- whiskering into the head's hom
  comp  : List TT → Bool → TT            -- composition head over a linear chain
  conn  : TT                             -- coherence-case connector

mutual
  inv2 : List Comp → TT → Bool
  inv2 cs (gray fs k)  = k ∨ grayInv (facs cs fs)     -- (OBJ-k), (OP-inv) + factor rules
  inv2 cs (whisk t k)  = k ∨ inv2 cs t                -- (OBJ-k), (OP-inv) + (INV-fac)
  inv2 cs (comp ts k)  = k ∨ invAll cs ts             -- (OBJ-k), (OP-inv)
  inv2 cs conn         = true                         -- (COH-inv)

  invAll : List Comp → List TT → Bool
  invAll cs []       = true
  invAll cs (t ∷ ts) = inv2 cs t ∧ invAll cs ts

-- A generator of π(c): its factors, and whether (OBJ-k) applies at its
-- own 0-target.
Gen : Set
Gen = List (Nat × Nat) × Bool

comps : Bool → List Gen → List TT
comps k []             = conn ∷ []
comps k ((fs , kg) ∷ g) = whisk (gray fs kg) k ∷ comps k g

-- the canonical translation of a partial head
can : List Gen → Bool → TT
can path k = comp (conn ∷ comps k path) k

-- the uniform judgment on H: (OBJ-k), or (PART-ord) with premise
-- "g[γ] two-tier inv" for every generator
invH : List Comp → List Gen → Bool → Bool
invH cs path k = k ∨ all (λ g → snd g ∨ grayInv (facs cs (fst g))) path

------------------------------------------------------------------------
-- The equivalence.

private
  comps-false : ∀ cs path → invAll cs (comps false path) ≡
                all (λ g → snd g ∨ grayInv (facs cs (fst g))) path
  comps-false cs []               = refl
  comps-false cs ((fs , kg) ∷ g) =
    cong (λ x → (kg ∨ grayInv (facs cs fs)) ∧ x) (comps-false cs g)

can-iff : ∀ cs path k → inv2 cs (can path k) ≡ invH cs path k
can-iff cs path true  = refl
can-iff cs path false = comps-false cs path

------------------------------------------------------------------------
-- Link to the rule as encoded in PartialCase: with every object `ord`
-- and no (OBJ-k) flags, (PART-ord) there is `invH` here.

private
  noK : List (List (Nat × Nat)) → List Gen
  noK []       = []
  noK (g ∷ gs) = (g , false) ∷ noK gs

  noK-all : ∀ cs gs → all (λ g → grayInv (facs cs g)) gs ≡
                      all (λ g → snd g ∨ grayInv (facs cs (fst g))) (noK gs)
  noK-all cs []       = refl
  noK-all cs (g ∷ gs) = cong (λ x → grayInv (facs cs g) ∧ x) (noK-all cs gs)

part-ord-can : ∀ S h cs → allOrd (asOp h) cs ≡ true →
               invP S h cs ≡ inv2 cs (can (noK (pPath h)) false)
part-ord-can S h cs a =
  trans (part-ord S h cs a)
        (trans (noK-all cs (pPath h)) (sym (can-iff cs (noK (pPath h)) false)))

------------------------------------------------------------------------
-- The join h(A, B) (components 0–2 objects, 3 = A, 4 = B, 5 = β₁):
-- π(h) = A ⊗ β₁, one generator.

private
  open import CaTTExp.Gray.Marks ∅ using (ip)
  open import CaTTExp.Uniform.MarksRepaired using (comp; noM; ordM)

  oO yes un : Comp
  oO  = comp (ip false false false) ordM
  yes = comp (ip true true true) noM
  un  = comp (ip false false false) noM

  joinPath : List Gen
  joinPath = (((2 , 3) ∷ (1 , 5) ∷ []) , false) ∷ []

join-β₁ : inv2 (oO ∷ oO ∷ oO ∷ un ∷ un ∷ yes ∷ []) (can joinPath false) ≡ true
join-β₁ = refl
join-B  : inv2 (oO ∷ oO ∷ oO ∷ un ∷ yes ∷ un ∷ []) (can joinPath false) ≡ false
join-B  = refl
