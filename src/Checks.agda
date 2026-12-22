{-# OPTIONS --guardedness #-}
-- Spec-cited example modules that only evaluate checks (refl on certified
-- checkers) and take more than a minute each. Nothing in Core imports them.
module Checks where

import CaTTExp.ConesExamples
import CaTTExp.Lim.HornGenExamples
import CaTTExp.Binder.UniHornGenExamples
import CaTTExp.Binder.BrepInitExamples
-- B.1 over BREP with BrepCoh: composite boundaries (ledger S52 (b3)).
import CaTTExp.Binder.BrepInitCohExamples
import CaTTExp.Binder.BrepInitCohComposite
-- Spec-cited counterexample check (about 2 min); before 2026-12-16 no entry point imported it.
import CaTTExp.Fibration.PentagonCounterexample
-- The evidence layer on the kernel's judgment (ledger S72), cited by spec §3.7.
import CaTTExp.Gray.MarksGSatExamples
import CaTTExp.Gray.MarksGDesEvExamples
-- FULL under MarksBG (about 2 min) and ε/η on cells with the inverse
-- laws (about 20 min) (ledger S64 (c⁗)).
import CaTTExp.Binder.FullBGExamples
import CaTTExp.Binder.SubOnlyExamples
-- Limits over marked diagrams, the pseudo pullback (ledger S64 (c⁗)(vii) step 1).
import CaTTExp.Binder.LimHeadsMExamples
import CaTTExp.Binder.SubTailExamples
import CaTTExp.Binder.SubSideUnstable
import CaTTExp.Binder.FullCellsExamples
-- Spec-cited modules that no Core/Checks entry point reached (moved from
-- Archive.agda 2026-12-16; Gray.Collapse checks in about 3 min).
import CaTTExp.Gray.Collapse
import CaTTExp.Locality.TruncDefined
import CaTTExp.ConeRC
-- FULL and SUB inside the integrated kernel (ledger S77(f)).
import CaTTExp.KernelFullSubExamples
-- (LIFT-inv) for FULL ⟨α⟩ and SUB ⟨β⟩ in the integrated kernel.
import CaTTExp.KernelLiftExamples
import CaTTExp.KernelK8Examples
import CaTTExp.Binder.BrepPosNothing
