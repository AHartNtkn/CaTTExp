{-# OPTIONS --erasure #-}
-- LiftPRSubExamples: `LiftSubExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftSubExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftSubExamples`'s.
------------------------------------------------------------------------
-- Closed SUB (ledger S79 (d), notes/catt-aesthetic-audit.md §3.6):
-- the CaTT + SUB signature of CaTTExp.Binder.SubOnly (as instantiated
-- in CaTTExp.Binder.SubOnlyExamples) made closed by `liftSigP`
-- (CaTTExp.Binder.Lift), checked by the certified checker of the closed
-- signature with SubOnly's coherence side condition and mark judgment
-- (MarksBG with SUB's former marks and term hook) read through
-- `unclose` (`sideᶜ`, `markᶜ`, CaTTExp.Binder.LiftClose). Every
-- statement is `refl`.
--
-- Each open example term t over Γ of SubOnlyExamples is closed over
-- the prefix of Γ it needs (`closeIn`, the context by `closeCtx`), and
-- for each: unclose returns t, and the closed term's type unclosed is
-- t's open type, or both are rejected (`agrees`). The positive cases
-- are also asserted accepted in closed form.
-- Covered: Core(L), ι; ⟨g⟩ (tail premise discharged by OBJ-1 and the
-- whisker clause) and ⟨h⟩ rejected; ε, ε⁻; a non-canonical premise
-- entry rejected; η, η⁻ for f : W → Core(L); θ ▹ ι for θ between maps
-- into Core(L) (contexts whose types contain SUB occurrences);
-- Loc(L) with ⟨g⟩ accepted, ⟨h⟩ rejected; ⟨f ; ι⟩; the level count
-- as selector; the inverse laws; the (higher) clause on cells
-- (⟨β⟩ into Core(L) with β inv accepted and with β unmarked rejected,
-- into Loc(L), into Sub(L; ; ∅), εC, ηC); level-2 components;
-- (SUB-cons) for an inv tail at k = 1 and at k = 2 (accepted iff β
-- inv; before 2026-12-22 the side condition rejected these).
--
-- What the side condition and the mark judgment are: SubOnly's, applied
-- to the unclosed syntax. So this checks that SUB's closed interface
-- (side condition through `reopen`, argument telescope and result type
-- through `lift`) accepts exactly the intended occurrences; a mark
-- judgment stated natively on closed syntax is not given.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV)
open import CaTTExp.Binder.Sub using (sEta; sEtaI; sEpsL; sEpsR; sEtaL; sEtaR; sIntroC; sEpsC; sEpsCI; sEpsCL; sEtaC; sEtaCI; sEtaCR)
import CaTTExp.Binder.SubOnlyExamples as SE

module CaTTExp.Binder.LiftPRSubExamples where

open import CaTTExp.Binder.SubOnly 𝕊₀ (λ _ → tt) (λ _ → true) ccV using (𝕊; sideD; mark; module SC)
open SC using (wh; comp; subOf; tag)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LiftP 𝕊 using (liftSigP; uTm; uTy; uTel)
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeCtx; markᶜ; sideᶜ)
import CaTTExp.Binder.LiftPD as LiftPD
open LiftPD.TowerWith 𝕊 (sideᶜ sideD) (markᶜ mark) using (liftSigD)

module O = Signature 𝕊

module C where
  open Signature liftSigD public
  open import CaTTExp.Binder.CheckWith liftSigD (sideᶜ sideD) (markᶜ mark) public using (infer)

  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

closedTy : O.Ctx → O.Tm → Maybe O.Ty
closedTy Γ t = C.tyOf (closeCtx Γ) (closeIn Γ t) >>= λ A → just (uTy A)

agrees : O.Ctx → O.Tm → Bool
agrees Γ t = (uTm (closeIn Γ t) O.==Tm t) ∧ eqM (closedTy Γ t) (SE.tyOf Γ t)
  where
  eqM : Maybe O.Ty → Maybe O.Ty → Bool
  eqM (just A) (just B) = A O.==Ty B
  eqM nothing  nothing  = true
  eqM _        _        = false

-- Agrees, and accepted in closed form.
acc : O.Ctx → O.Tm → Bool
acc Γ t = agrees Γ t ∧ is-just (closedTy Γ t)

-- Agrees, and rejected in closed form.
rej : O.Ctx → O.Tm → Bool
rej Γ t = agrees Γ t ∧ not (is-just (closedTy Γ t))

open SE using (Γ; L; G; W; g; h; one; TbC; CoreL; ιC; introAt; epsAt; epsIAt; introBad; Γf; f; etaTel;
               Γθ; θι; TbL; LocL; ιL; TbE; EmpL; ιE; ΓfL; introWeak; TbP; TbT; lawAt; introCAt; cellsCtx;
               Γθc; etaCTel; Γθl; etaCTelL; θιL; SubI; ιI; TbI; SubR; ιR; TbR; cells2Ctx; intro2; ΓθR; etaCTelR; TbX; SubX; ιX)

_ : uTel (closeCtx Γ) ∷ uTel (closeCtx Γθ) ∷ uTel (closeCtx Γθc) ∷ [] ≡ Γ ∷ Γθ ∷ Γθc ∷ []
_ = refl

-- Core(L), ι, ⟨g⟩, ⟨h⟩, ε, ε⁻, a bad premise entry, η, η⁻.
_ : closedTy Γ CoreL ∷ closedTy Γ ιC ∷ closedTy Γ (introAt 0 TbC G g) ∷ []
    ≡ just O.⋆ ∷ just (O.arr O.⋆ CoreL L) ∷ just (O.arr O.⋆ G CoreL) ∷ []
_ = refl

_ : acc Γ CoreL ∷ acc Γ ιC ∷ acc Γ (introAt 0 TbC G g) ∷ rej Γ (introAt 0 TbC W h)
  ∷ acc Γ (epsAt 0 TbC G g) ∷ acc Γ (epsIAt 0 TbC G g) ∷ rej Γ introBad
  ∷ acc Γf (O.bnd sEta 0 etaTel O.⟨⟩) ∷ acc Γf (O.bnd sEtaI 0 etaTel O.⟨⟩) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- θ ▹ ι; Loc(L); ⟨f ; ι⟩; a weak premise; the level count.
_ : acc Γθ θι ∷ acc Γ LocL ∷ acc Γ (introAt 1 TbL G g) ∷ rej Γ (introAt 1 TbL W h)
  ∷ acc Γf (introAt 0 TbC W (comp f (O.arr O.⋆ W CoreL) L ιC))
  ∷ acc ΓfL (introAt 1 TbL W (comp (O.var 5) (O.arr O.⋆ W LocL) L ιL))
  ∷ rej Γ introWeak ∷ rej Γ (subOf 1 TbP) ∷ acc Γ (subOf 1 TbT) ∷ rej Γ (subOf 0 TbT) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The inverse laws, and a law at the wrong telescope.
_ : acc Γ (lawAt sEpsL 0 TbC G g) ∷ acc Γ (lawAt sEpsR 0 TbC G g) ∷ acc Γ (lawAt sEpsL 1 TbL G g)
  ∷ acc Γf (O.bnd sEtaL 0 etaTel O.⟨⟩) ∷ acc Γf (O.bnd sEtaR 0 etaTel O.⟨⟩)
  ∷ rej Γ (O.bnd sEpsL 0 (TbC O.▸ tag O.⋆ G O.▸ tag (O.arr O.⋆ G L) g) O.⟨⟩) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The (higher) clause on cells.
_ : acc (cellsCtx CoreL ιC (O.minv ∷ [])) (introCAt sIntroC 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6) (O.var 7))
  ∷ rej (cellsCtx CoreL ιC []) (introCAt sIntroC 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cellsCtx LocL ιL (O.minv ∷ [])) (introCAt sIntroC 1 TbL W (O.arr O.⋆ W LocL) (O.var 5) (O.var 6) (O.var 7))
  ∷ rej (cellsCtx LocL ιL []) (introCAt sIntroC 1 TbL W (O.arr O.⋆ W LocL) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cellsCtx EmpL ιE []) (introCAt sIntroC 0 TbE W (O.arr O.⋆ W EmpL) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cellsCtx CoreL ιC (O.minv ∷ [])) (introCAt sEpsC 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cellsCtx CoreL ιC (O.minv ∷ [])) (introCAt sEpsCI 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cellsCtx CoreL ιC (O.minv ∷ [])) (introCAt sEpsCL 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6) (O.var 7))
  ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : acc Γθc (O.bnd sEtaC 0 etaCTel O.⟨⟩) ∷ acc Γθc (O.bnd sEtaCI 0 etaCTel O.⟨⟩) ∷ acc Γθc (O.bnd sEtaCR 0 etaCTel O.⟨⟩)
  ∷ acc Γθc (introCAt sIntroC 0 TbC W (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6)
               (wh (O.var 7) (O.arr (O.arr O.⋆ W CoreL) (O.var 5) (O.var 6)) L ιC))
  ∷ acc Γθl (O.bnd sEtaC 1 etaCTelL O.⟨⟩)
  ∷ acc Γθl (introCAt sIntroC 1 TbL W (O.arr O.⋆ W LocL) (O.var 5) (O.var 6) θιL) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Components at 1-cells, and the side condition's rejections.
_ : acc Γ SubI ∷ acc Γ SubR
  -- (SUB-cons): at Sub(L; [inv]; inv), k = 1, ⟨β⟩ with premise β inv
  -- is accepted (it was rejected before 2026-12-22, PR 1338)
  ∷ acc (cellsCtx SubI ιI (O.minv ∷ [])) (introCAt sIntroC 1 TbI W (O.arr O.⋆ W SubI) (O.var 5) (O.var 6) (O.var 7))
  ∷ rej (cellsCtx SubI ιI []) (introCAt sIntroC 1 TbI W (O.arr O.⋆ W SubI) (O.var 5) (O.var 6) (O.var 7))
  ∷ acc (cells2Ctx SubR ιR (O.minv ∷ [])) (intro2 2 TbR SubR)
  ∷ rej (cells2Ctx SubR ιR []) (intro2 2 TbR SubR)
  ∷ acc (cells2Ctx LocL ιL []) (intro2 1 TbL LocL)
  ∷ acc (cells2Ctx LocL ιL []) (introCAt sEpsC 1 TbL W (O.arr (O.arr O.⋆ W LocL) (O.var 5) (O.var 6)) (O.var 7) (O.var 8) (O.var 9))
  ∷ rej ΓθR (O.bnd sEtaC 2 etaCTelR O.⟨⟩) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- (SUB-cons) at k = 2: Sub(L; [], [inv]; inv), accepted iff β inv
_ : acc (cells2Ctx SubX ιX (O.minv ∷ [])) (intro2 2 TbX SubX)
  ∷ rej (cells2Ctx SubX ιX []) (intro2 2 TbX SubX) ∷ []
    ≡ true ∷ true ∷ []
_ = refl
