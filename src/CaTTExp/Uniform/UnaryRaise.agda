------------------------------------------------------------------------
-- The unary recursion of the all-degree presentation (S50 (b), step 3,
-- first part; notes/archive/uniform-checker.md §1.10).
--
-- answered/directed-interchange-all-degree-presentation-2026-11-22.md
-- §1, second bullet: for a principal E(x) : L(x) → T(x) whose moving
-- input x has a single pure occurrence in L and T, and z : x⁻ → x⁺,
--   left variation   E′(z) : E(x⁻) · T[z]  →  L[z] · E(x⁺)
--   right variation  E′(z) : L[z] · E(x⁺)  →  E(x⁻) · T[z]
-- where L[z], T[z] insert z at the pure occurrence (fixed flanks lifted
-- by identities). The new faces again have one pure occurrence each, so
-- the step iterates. Starting at the square at each cut (χ at cut 0, ι
-- at cut 1, which are seeds here), this gives r, t, U_r, U_t, N_L, N_R.
-- Only the boundaries are compared; the heads of the new stages are
-- labels (opT urT, …), except that r's head enters U_r's boundary.
--
-- Here a stage is the triple (E, L, T) as functions of the moving input.
-- The functions place their argument at the pure occurrence, and every
-- face of the moving input they use is an absolute face (`face k b x`
-- with k fixed), so applying them to a higher cell z inserts z and reads
-- the flanks off z at the same rank. Lifting a flank by identities is
-- what SigP's `paste` does already (a lower-dimensional factor acts by
-- whiskering).
--
-- What is checked. The stages obtained by iterating `leftV`/`rightV`
-- from SigP's own χ and ι equal SigP's r, t (degree 4), U_r, U_t, N_L,
-- N_R (degree 5) term by term, modulo globularity of iterated faces
-- (`nf` rewrites s_n t_{n+1} x and t_n t_{n+1} x to s_n s_{n+1} x and
-- t_n s_{n+1} x; it changes nothing else). Each check is `refl`. The
-- seeds themselves are checked equal to SigP's χ and ι, and ι to the
-- top-cut square `sqSrcT 3`, `sqTgtT 3`.
------------------------------------------------------------------------
module CaTTExp.Uniform.UnaryRaise where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.SigP
open Block using (cell)

open Stage

------------------------------------------------------------------------
-- Globular normal form of iterated faces.

private
  step : Bool → Nat → Tm → Tm
  step b n y = (if b then tF else sF) n y

  -- one face step on an already normalized term: inner steps become s
  faceN : Bool → Nat → Tm → Tm
  faceN b n (sF m z) = step b n (sF m z)
  faceN b n (tF m z) = step b n (sF m z)
  faceN b n y        = step b n y

nf : Tm → Tm
nf (v d x)       = v d x
nf (sF n x)      = faceN false n (nf x)
nf (tF n x)      = faceN true n (nf x)
nf (idT n x)     = idT n (nf x)
nf (comp n x y)  = comp n (nf x) (nf y)
nf (lft k n x y) = lft k n (nf x) (nf y)
nf (rgt k n x y) = rgt k n (nf x) (nf y)
nf (cmp o x y)   = cmp o (nf x) (nf y)
nf (opT t x y)   = opT t (nf x) (nf y)

------------------------------------------------------------------------
-- Seeds: χ (cut 0) and ι (cut 1), each with the left or the right
-- input moving, the other fixed.

module Chi (fixed : Tm) where
  -- left input moving at position 0, fixed right input at position 1
  χL : Stage
  χL = stage 2 (λ x → cell (chiB (bvar x 0) (bvar fixed 1)))
               (λ x → cell (word (bvar fixed 1) (bvar x 0)))
               (λ x → cell (word (bvar x 0) (bvar fixed 1)))

  -- right input moving at position 1, fixed left input at position 0
  χR : Stage
  χR = stage 2 (λ y → cell (chiB (bvar fixed 0) (bvar y 1)))
               (λ y → cell (word (bvar y 1) (bvar fixed 0)))
               (λ y → cell (word (bvar fixed 0) (bvar y 1)))

module Iota (fixed : Tm) where
  ιL : Stage
  ιL = stage 3 (λ x → cmp iotaO x fixed)
               (λ x → paste (paste (face 2 false x) fixed) (paste x (tgt fixed)))
               (λ x → paste (paste x (src fixed)) (paste (face 2 true x) fixed))

  ιR : Stage
  ιR = stage 3 (λ y → cmp iotaO fixed y)
               (λ y → paste (paste (src fixed) y) (paste fixed (face 2 true y)))
               (λ y → paste (paste fixed (face 2 false y)) (paste (tgt fixed) y))

------------------------------------------------------------------------
-- Checks against SigP.

private
  nthO : Nat → List OpSpec → OpSpec
  nthO _       []       = squareOp 0
  nthO zero    (o ∷ _)  = o
  nthO (suc i) (_ ∷ os) = nthO i os

  nthS : Nat → List Schema → Schema
  nthS _       []       = schema "none" [] [] (v 0 "none") (v 0 "none")
  nthS zero    (e ∷ _)  = e
  nthS (suc i) (_ ∷ es) = nthS i es

  x2 y2 x3 y3 X Y F G b a : Tm
  x2 = v 2 "x0" ; y2 = v 2 "x1"
  x3 = v 3 "x0" ; y3 = v 3 "x1"
  X = v 4 "X" ; Y = v 4 "Y" ; F = v 3 "F" ; G = v 3 "G"
  b = v 2 "b" ; a = v 2 "a"

-- The seeds are SigP's χ and ι (compOps lists χ, r, t, ι, h).
chi-src : nf (Lf (Chi.χL y2) x2) ≡ nf (OpSpec.srcO (nthO 0 compOps))
chi-src = refl
chi-tgt : nf (Tf (Chi.χL y2) x2) ≡ nf (OpSpec.tgtO (nthO 0 compOps))
chi-tgt = refl
chiR-src : nf (Lf (Chi.χR x2) y2) ≡ nf (OpSpec.srcO (nthO 0 compOps))
chiR-src = refl
chiR-tgt : nf (Tf (Chi.χR x2) y2) ≡ nf (OpSpec.tgtO (nthO 0 compOps))
chiR-tgt = refl
iota-src : nf (Lf (Iota.ιL y3) x3) ≡ nf (OpSpec.srcO (nthO 3 compOps))
iota-src = refl
iota-tgt : nf (Tf (Iota.ιL y3) x3) ≡ nf (OpSpec.tgtO (nthO 3 compOps))
iota-tgt = refl
iotaR-src : nf (Lf (Iota.ιR x3) y3) ≡ nf (OpSpec.srcO (nthO 3 compOps))
iotaR-src = refl
iotaR-tgt : nf (Tf (Iota.ιR x3) y3) ≡ nf (OpSpec.tgtO (nthO 3 compOps))
iotaR-tgt = refl

-- ι is the top-cut square on 3-cells.
iota-sq-src : nf (Lf (Iota.ιL y3) x3) ≡ nf (sqSrcT 3 x3 y3)
iota-sq-src = refl
iota-sq-tgt : nf (Tf (Iota.ιL y3) x3) ≡ nf (sqTgtT 3 x3 y3)
iota-sq-tgt = refl

-- Degree 4: r is the left variation of χ, t the right one.
rStage tStage : Tm → Stage
rStage fixed = leftV  (λ x → cmp rO x fixed) (Chi.χL fixed)
tStage fixed = rightV (λ y → cmp tO fixed y) (Chi.χR fixed)

r-src : nf (Lf (rStage y2) x3) ≡ nf (OpSpec.srcO (nthO 1 compOps))
r-src = refl
r-tgt : nf (Tf (rStage y2) x3) ≡ nf (OpSpec.tgtO (nthO 1 compOps))
r-tgt = refl
t-src : nf (Lf (tStage x2) y3) ≡ nf (OpSpec.srcO (nthO 2 compOps))
t-src = refl
t-tgt : nf (Tf (tStage x2) y3) ≡ nf (OpSpec.tgtO (nthO 2 compOps))
t-tgt = refl

-- Degree 5: U_r, U_t raise r, t once more; N_L, N_R vary ι.
-- (rules lists W, δ, N_L, N_R, U_r, U_t.)
Ur Ut NL NR : Stage
Ur = leftV  (λ x → opT urT x b) (rStage b)
Ut = rightV (λ y → opT utT a y) (tStage a)
NL = leftV  (λ x → opT nLT x G) (Iota.ιL G)
NR = rightV (λ y → opT nRT F y) (Iota.ιR F)

Ur-src : nf (Lf Ur X) ≡ nf (Schema.lhs (nthS 4 rules))
Ur-src = refl
Ur-tgt : nf (Tf Ur X) ≡ nf (Schema.rhs (nthS 4 rules))
Ur-tgt = refl
Ut-src : nf (Lf Ut Y) ≡ nf (Schema.lhs (nthS 5 rules))
Ut-src = refl
Ut-tgt : nf (Tf Ut Y) ≡ nf (Schema.rhs (nthS 5 rules))
Ut-tgt = refl
NL-src : nf (Lf NL X) ≡ nf (Schema.lhs (nthS 2 rules))
NL-src = refl
NL-tgt : nf (Tf NL X) ≡ nf (Schema.rhs (nthS 2 rules))
NL-tgt = refl
NR-src : nf (Lf NR Y) ≡ nf (Schema.lhs (nthS 3 rules))
NR-src = refl
NR-tgt : nf (Tf NR Y) ≡ nf (Schema.rhs (nthS 3 rules))
NR-tgt = refl

------------------------------------------------------------------------
-- The family in SigP (varT, varOp): at cut 1 its first variations are
-- N_L and N_R (the fixed input is named G, resp. F, there as here), up
-- to the name of the cut-1 square: the family's head at every cut is
-- the square tag sqT (k+2), while SigP's rules use ι's comparison tag
-- (cmp iotaO; ι and squareOp 3 have the same boundary, iota-sq-*).

iotaAsSq : Tm → Tm
iotaAsSq (v d x)       = v d x
iotaAsSq (sF n x)      = sF n (iotaAsSq x)
iotaAsSq (tF n x)      = tF n (iotaAsSq x)
iotaAsSq (idT n x)     = idT n (iotaAsSq x)
iotaAsSq (comp n x y)  = comp n (iotaAsSq x) (iotaAsSq y)
iotaAsSq (lft k n x y) = lft k n (iotaAsSq x) (iotaAsSq y)
iotaAsSq (rgt k n x y) = rgt k n (iotaAsSq x) (iotaAsSq y)
iotaAsSq (cmp iotaO x y) = opT (sqT 3) (iotaAsSq x) (iotaAsSq y)
iotaAsSq (cmp o x y)   = cmp o (iotaAsSq x) (iotaAsSq y)
iotaAsSq (opT t x y)   = opT t (iotaAsSq x) (iotaAsSq y)

varL11-src : nf (OpSpec.srcO (varOp false 1 1)) ≡ nf (iotaAsSq (Schema.lhs (nthS 2 rules)))
varL11-src = refl
varL11-tgt : nf (OpSpec.tgtO (varOp false 1 1)) ≡ nf (iotaAsSq (Schema.rhs (nthS 2 rules)))
varL11-tgt = refl
varR11-src : nf (OpSpec.srcO (varOp true 1 1)) ≡ nf (iotaAsSq (Schema.lhs (nthS 3 rules)))
varR11-src = refl
varR11-tgt : nf (OpSpec.tgtO (varOp true 1 1)) ≡ nf (iotaAsSq (Schema.rhs (nthS 3 rules)))
varR11-tgt = refl
