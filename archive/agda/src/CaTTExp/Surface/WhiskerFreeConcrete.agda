------------------------------------------------------------------------
-- Surface.WhiskerFreeSat at the concrete presentation FreeAll.presP4ω
-- (sesquicategory structure in every degree plus SigP's comparison
-- layer through degree 4): a closed instance of Theorem B (EL ⇒ KC)
-- with no hypothesis left, for the side condition that accepts exactly
-- the whisker heads. (That the conclusion has content, i.e. that ≐ is
-- not degenerate for presP4ω, is open-issues S50(d).)
------------------------------------------------------------------------
module CaTTExp.Surface.WhiskerFreeConcrete where

open import CaTTExp.Uniform.FreeAll using (presP4ω; presP4ω-nv; presP4ω-sesqui)
open import CaTTExp.Surface.WhiskerFreeSat presP4ω presP4ω-nv presP4ω-sesqui public
  using (sideW; valW′; valSound; kc-from-el)
