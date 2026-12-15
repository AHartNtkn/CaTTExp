------------------------------------------------------------------------
-- V's comparison operations χ, r, t are atoms of the lax Gray tensor
-- (open-issues E15; Gray tensor thread, ledger E16).
--
-- CaTTExp.Strict.GrayTensor.Free.GlobeWords gives, for globular cells
-- φ, ψ of dimensions i, j ≤ 2, the boundary words of the atom φ ⊗ ψ of
-- λDⁱ ⊗ λDʲ, checked in ν (`words11`, `words21`, `words12`). Read in a
-- Gray-enriched category with diagrammatic composition, a hom-k-cell is
-- a (k+1)-cell, and an atom u ⊗ v of hom-degrees (p, q) is the
-- composition-of-homs image of the pair. This module translates the
-- words into SigP's raw terms (`tr`):
--   * the atom u ⊗ v, with u a cell of φ's globe and v of ψ's, goes to
--     SigP's whiskering or composite `paste` when one side is a hom-0-cell
--     (a 1-cell), and to the comparison operation χ (1,1), r (2,1),
--     t (1,2) on the two cells otherwise;
--   * a composite cmp k of two words goes to SigP's `paste`, which is
--     composition when the dimensions agree and whiskering otherwise;
-- and checks, by refl, that the translated source and target words of
-- the top atom φ ⊗ ψ are exactly the source and target SigP declares
-- for χ, r and t (`chi-atom`, `r-atom`, `t-atom`), orientation
-- included.
--
-- Scope, stated honestly: this is a comparison of boundaries, not a
-- functor. The (2,2) atom (a 5-cell) is not a single SigP operation; it
-- is compared with V's 5-cell W and the binary join factorization in
-- the last section, where the two differ exactly by inner letters (ι,
-- h). (atomTm's catch-all `paste` covers (0,0), the whiskerings, and the unreached
-- (2,2).) The translation `tr` is part of what is being checked (a
-- reviewer should read it), and `paste`'s choice of composition level
-- (top composition for equal dimensions) is what the words need here,
-- since every cmp k in the (1,1), (2,1), (1,2) words composes two cells
-- of hom dimension k+1 or whiskers along hom dimension k (checked by
-- inspection of these words).
------------------------------------------------------------------------
module CaTTExp.Uniform.GrayAtoms where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Expr using (Expr; gen; cmp; bsrc; btgt)
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺)
open import CaTTExp.Strict.GrayTensor.Free.GlobeWords
open import CaTTExp.Strict.GrayTensor.Shape using (_⊗S_)
open import CaTTExp.Strict.GrayTensor.Examples1 using (arrowS; globeS)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree using (WordSys; Atom)
open import CaTTExp.Strict.GrayTensor.Shape using (Shape)
open import CaTTExp.Strict.GrayTensor.Free.WordCheck using (module Check)
open import Agda.Builtin.String using (String; primStringEquality)
import CaTTExp.Uniform.SigP as S
open S using (Tm; OpSpec; v; chiO; rO; tO; src; tgt; paste)
  renaming (cmp to scmp)

private
  nth : ∀ {X : Set} → X → Nat → List X → X
  nth d _       []       = d
  nth d zero    (o ∷ _)  = o
  nth d (suc n) (_ ∷ os) = nth d n os

  dO : OpSpec
  dO = S.opSpec "" [] [] (v 0 "") (v 0 "") (v 0 "")

-- The cells of the two globes, as SigP terms. λD¹ = (x, f, y),
-- λD² = (a, f, α, g, b) (GlobeWords' layout).
cellsD1 : Tm → Nat → Tm
cellsD1 ψ 0 = src ψ
cellsD1 ψ 1 = ψ
cellsD1 ψ _ = tgt ψ

cellsD2 : Tm → Nat → Tm
cellsD2 A 0 = src (src A)
cellsD2 A 1 = src A
cellsD2 A 2 = A
cellsD2 A 3 = tgt A
cellsD2 A _ = tgt (tgt A)

-- The image of an atom u ⊗ v from its two cells and their globe
-- dimensions: a whiskering or composite if one is a point, else the
-- comparison operation of that bidegree.
atomTm : Nat → Nat → Tm → Tm → Tm
atomTm 1 1 x y = scmp chiO x y
atomTm 2 1 x y = scmp rO x y
atomTm 1 2 x y = scmp tO x y
atomTm _ _ x y = paste x y

module Tr (A B : GDesc) (cA cB : Nat → Tm) where
  open Words2 A B using (dec)

  tr : Expr Nat → Tm
  tr (gen i)     = let (u , w) = dec i in atomTm (GDesc.dim A u) (GDesc.dim B w) (cA u) (cB w)
  tr (cmp _ e f) = paste (tr e) (tr f)
  tr (bsrc _ e)  = src (tr e)
  tr (btgt _ e)  = tgt (tr e)

  -- The same on words over the atoms of a shape (atoms are indices with
  -- proofs; only the index is read).
  ixA : (Sh : Shape) → Atom Sh → Nat
  ixA Sh (i , _) = i

  trA : (Sh : Shape) → Expr (Atom Sh) → Tm
  trA Sh (gen g)     = tr (gen (ixA Sh g))
  trA Sh (cmp _ e f) = paste (trA Sh e) (trA Sh f)
  trA Sh (bsrc _ e)  = src (trA Sh e)
  trA Sh (btgt _ e)  = tgt (trA Sh e)

private
  φ ψ A B : Tm
  φ = v 2 "x0" ; ψ = v 2 "x1" ; A = v 3 "x0" ; B = v 3 "x1"

  chiOp rOp tOp : OpSpec
  chiOp = nth dO 0 S.compOps
  rOp   = nth dO 1 S.compOps
  tOp   = nth dO 2 S.compOps

-- The top atoms φ ⊗ ψ, found by index (the checked word systems'
-- `atomAt`; `from-just` fails to type-check if the index is out of
-- range).
g11 : Atom (arrowS ⊗S arrowS)
g11 = from-just (Check.atomAt (arrowS ⊗S arrowS) (Words2.idx arrowD arrowD 1 1))
g21 : Atom (globeS ⊗S arrowS)
g21 = from-just (Check.atomAt (globeS ⊗S arrowS) (Words2.idx globeD arrowD 2 1))
g12 : Atom (arrowS ⊗S globeS)
g12 = from-just (Check.atomAt (arrowS ⊗S globeS) (Words2.idx arrowD globeD 1 2))

-- χ: φ ⊗ ψ is atom index (1,1) of λD¹ ⊗ λD¹.
module T11 = Tr arrowD arrowD (cellsD1 φ) (cellsD1 ψ)
chi-atom : (T11.trA (arrowS ⊗S arrowS) (WordSys.W words11 σ⁻ g11) ≡ OpSpec.srcO chiOp)
         × (T11.trA (arrowS ⊗S arrowS) (WordSys.W words11 σ⁺ g11) ≡ OpSpec.tgtO chiOp)
chi-atom = refl , refl

-- r: A ⊗ ψ is atom index (2,1) of λD² ⊗ λD¹.
module T21 = Tr globeD arrowD (cellsD2 A) (cellsD1 ψ)
r-atom : (T21.trA (globeS ⊗S arrowS) (WordSys.W words21 σ⁻ g21) ≡ OpSpec.srcO rOp)
       × (T21.trA (globeS ⊗S arrowS) (WordSys.W words21 σ⁺ g21) ≡ OpSpec.tgtO rOp)
r-atom = refl , refl

-- t: φ ⊗ B is atom index (1,2) of λD¹ ⊗ λD².
module T12 = Tr arrowD globeD (cellsD1 φ) (cellsD2 B)
t-atom : (T12.trA (arrowS ⊗S globeS) (WordSys.W words12 σ⁻ g12) ≡ OpSpec.srcO tOp)
       × (T12.trA (arrowS ⊗S globeS) (WordSys.W words12 σ⁺ g12) ≡ OpSpec.tgtO tOp)
t-atom = refl , refl

------------------------------------------------------------------------
-- The (2,2) atom against V's 5-cell W, literally.
--
-- The (2,2) atom A ⊗ B of λD² ⊗ λD² is a hom-4-cell (a 5-cell). Its
-- translated boundary words are two-letter composites, and V's W and
-- the binary join factorization differ from them exactly by inner
-- letters:
--   Gray source  = T0 ·₄ R0      W source = (T0 ·₄ PL) ·₄ R0,
--                                 PL = χ(sA, sB) ◁ ι(…, …);
--   Gray target  = R1 ·₄ T1      W target = h(A, B) ·₄ T1,
--                                 and the join factorization reads
--                                 R1 = h(A, B) ·₄ MINUS,
--                                 MINUS = ι(…, …) ▷ χ(tA, tB).
-- All six pieces T0, R0, PL, R1, T1, MINUS are the explicit SigP terms
-- below, compared by refl with the translation of `words22`
-- and with SigP's own W and join factorization (W by its position in
-- `ruleOps`, the join factorization by name; both names checked).
-- So with ι trivialized, W's source differs from the Gray source by one whiskered identity, and W's target is the Gray
-- target once h(A, B) = R1, which the join factorization gives when its
-- inner letter MINUS is an identity (r4 Part A §1.4, h = r̄₁). That last
-- step (unit laws in a model) is not formalized here.
------------------------------------------------------------------------

private
  findS : String → List S.Schema → S.Schema
  findS _  []       = S.schema "none" [] [] (v 0 "") (v 0 "")
  findS nm (e ∷ es) = if primStringEquality (S.Schema.name e) nm then e else findS nm es

wOp : OpSpec
wOp = nth dO 0 S.ruleOps

joinFact : S.Schema
joinFact = findS "binary join factorization" S.outerEqs

g22 : Atom (globeS ⊗S globeS)
g22 = from-just (Check.atomAt (globeS ⊗S globeS) (Words2.idx globeD globeD 2 2))

module T22 = Tr globeD globeD (cellsD2 (v 3 "A")) (cellsD2 (v 3 "B"))

module W22 where
  open S using (sF; tF; comp; lft; rgt; iotaO; hO)
  Av Bv : Tm
  Av = v 3 "A" ; Bv = v 3 "B"

  T0 R0 PL R1 T1 MINUS : Tm
  T0 = rgt 3 4 (scmp tO (sF 3 Av) Bv)
         (rgt 2 3 (rgt 1 3 Av (sF 2 (sF 3 Bv))) (lft 1 2 (tF 2 (tF 3 Av)) (tF 3 Bv)))
  R0 = rgt 3 4 (scmp rO Av (sF 3 Bv))
         (lft 2 3 (rgt 1 2 (tF 3 Av) (sF 2 (sF 3 Bv))) (lft 1 3 (tF 2 (tF 3 Av)) Bv))
  PL = lft 3 4 (scmp chiO (sF 3 Av) (sF 3 Bv))
         (scmp iotaO (rgt 1 3 Av (sF 2 (sF 3 Bv))) (lft 1 3 (tF 2 (tF 3 Av)) Bv))
  R1 = lft 3 4 (rgt 2 3 (lft 1 3 (sF 2 (sF 3 Av)) Bv) (rgt 1 2 (sF 3 Av) (tF 2 (tF 3 Bv))))
         (scmp rO Av (tF 3 Bv))
  T1 = lft 3 4 (lft 2 3 (lft 1 2 (sF 2 (sF 3 Av)) (sF 3 Bv)) (rgt 1 3 Av (tF 2 (tF 3 Bv))))
         (scmp tO (tF 3 Av) Bv)
  MINUS = rgt 3 4 (scmp iotaO (lft 1 3 (sF 2 (sF 3 Av)) Bv) (rgt 1 3 Av (tF 2 (tF 3 Bv))))
            (scmp chiO (tF 3 Av) (tF 3 Bv))

  gray⁻ gray⁺ : Tm
  gray⁻ = T22.trA (globeS ⊗S globeS) (WordSys.W words22 σ⁻ g22)
  gray⁺ = T22.trA (globeS ⊗S globeS) (WordSys.W words22 σ⁺ g22)

  -- the right operation and equation were found
  names : (OpSpec.opName wOp ≡ "W") × (S.Schema.name joinFact ≡ "binary join factorization")
  names = refl , refl

  -- source: W's source is the Gray source with PL (χ ◁ ι) inserted
  w-src : (gray⁻ ≡ comp 4 T0 R0) × (OpSpec.srcO wOp ≡ comp 4 (comp 4 T0 PL) R0)
  w-src = refl , refl

  -- target: W's target is the Gray target with R1 replaced by h(A, B),
  -- and the join factorization is R1 = h(A, B) · MINUS (MINUS = ι ▷ χ)
  w-tgt : (gray⁺ ≡ comp 4 R1 T1) × (OpSpec.tgtO wOp ≡ comp 4 (S.cmp hO Av Bv) T1)
        × (S.Schema.lhs joinFact ≡ R1) × (S.Schema.rhs joinFact ≡ comp 4 (S.cmp hO Av Bv) MINUS)
  w-tgt = refl , refl , refl , refl
