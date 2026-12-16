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
