{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- J1 and J2 at 3-cells over corrected 2-cells (ledger S52 (b3)): the
-- telescope's last entry is d : c ⇛ c′ where c, c′ : a ⇒ b are 2-cells
-- whose source, target or both are composites of 1-cells. J1 there is
-- CaTTExp.Binder.BrepInit's J1C3 (`j1Cell3`), a composite of 3-cell
-- steps built with CaTTExp.Binder.PasteN (naturality squares that move
-- d through c′'s J1 chain, one per step, closed by a β step on the
-- 3-cell body). J2 (uni) over such a telescope uses that J1 inside its
-- cone rule.
--
-- `checks` lists, for each example, `agreeE`: INIT's checker types the
-- INIT term at A, and BrepCoh's certified checker types its translation
-- at exactly tr A. The certified checker here is
-- CaTTExp.Binder.CheckErased, CheckWith with its derivations marked
-- @0: Agda checks every derivation it returns, the compiled code drops
-- them (CheckWith keeps a term's whole derivation tree alive while it
-- checks, more than 11 GB on these terms; CheckErased needs up to
-- about 540 MB for J1 and about 4 GB for uni). The Bools are evaluated by the compiled run
-- tools/agda-run/BrepJ1CellRun.agda.
--
-- Examples: d : c ⇛ c and d : c ⇛ c′ over z ; s ⇒ z (composite
-- source, parameter source), and d : a ⇛ a over f ; g ⇒ f (composite
-- source), f ⇒ f ; g (composite target) and f ; g ⇒ g ; f (both),
-- over a sort source (J2 checked at the first three only, see
-- `checks`). Not covered: cells of dimension ≥ 4 (Δd4, Δt4),
-- where J1 needs the recursion described in BrepInit's J1C3 header.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY)
import CaTTExp.Binder.InitExamples as IE
open import CaTTExp.Binder.BrepInitCohExamples
open import CaTTExp.Binder.BrepInitCohComposite using (Δd; Δd2; Δe; Δg; Δt)

module CaTTExp.Binder.BrepInitJ1Cell where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
import CaTTExp.Binder.CheckErased 𝕊 cattSide varMark as CE
open IE using (NK; ⊤c)
import CaTTExp.Binder.Syntax NK Former as S

-- INIT's type, translated, equals the erased-derivation checker's type
-- of the translated term.
agreeE : S.Ctx → S.Tm → Bool
agreeE Γ t = eqM (IE.tyOf Γ t >>= λ A → just (trTy A)) (CE.tyE (trCtx Γ) (trTm t))

j1E j2E : S.Ctx → Nat → Bool
j1E Δ y = agreeE (S.openTel 0 Δ) (S.bnd recY y Δ (S.fresh 0 (S.len Δ)))
j2E Δ _ = agreeE (uniArgs Δ) (S.bnd uni 0 Δ (S.fresh 0 (S.len Δ + S.len Δ + S.len Δ)))

-- J1 at all five telescopes, J2 at the first three. J2 at the
-- composite-target and both-composite telescopes builds, but its check
-- exceeds the 15 GB machine: the live data is the terms and types
-- themselves (substitution copies them, so nothing is shared), not
-- derivations; it is `checksHeavy`, not run.
checks : List Bool
checks = j1E Δd 4 ∷ j2E Δd 0 ∷     -- d : c ⇛ c over z ; s ⇒ z
         j1E Δd2 5 ∷ j2E Δd2 0 ∷   -- d : c ⇛ c′ over z ; s ⇒ z
         j1E Δe 4 ∷ j2E Δe 0 ∷     -- d : a ⇛ a over f ; g ⇒ f
         j1E Δt 4 ∷                -- d : a ⇛ a over f ⇒ f ; g
         j1E Δg 4 ∷ []             -- d : a ⇛ a over f ; g ⇒ g ; f

checksHeavy : List Bool
checksHeavy = j2E Δt 0 ∷ j2E Δg 0 ∷ []
