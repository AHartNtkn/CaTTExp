{-# OPTIONS --guardedness #-}
-- Spec-cited example modules that only evaluate checks (refl on certified
-- checkers) and take more than a minute each. Nothing in Core imports them.
module Checks where

import CaTTExp.ConesExamples
import CaTTExp.Uniform.GridExamples
import CaTTExp.Lim.HornGenExamples
import CaTTExp.Binder.UniHornGenExamples
import CaTTExp.Binder.BrepInitExamples
-- B.1 over BREP with BrepCoh: composite boundaries (ledger S52 (b3)).
import CaTTExp.Binder.BrepInitCohExamples
import CaTTExp.Binder.BrepInitCohComposite
