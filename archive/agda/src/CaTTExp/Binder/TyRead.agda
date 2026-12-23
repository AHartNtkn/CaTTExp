------------------------------------------------------------------------
-- Reading a term's type off its head, without checking.
--
-- The typing rules have no conversion: each term former determines the
-- type of a typed term (a variable its entry, a coherence its type
-- under its substitution, a constant its declared type, a binder
-- occurrence its result type opened at its arguments). `tyRead` reads
-- that type syntactically; `tyRead-sound` says it is the type of any
-- typing derivation. Constructions that need a cell's boundaries (such
-- as uni_y's generic cell, CaTTExp.Binder.BrepUniYGen) can read them
-- this way instead of running the checker, so they are symbolic
-- functions of their inputs (ledger S52 (b4), uni_y item (iii)).
------------------------------------------------------------------------

open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.TyRead
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (mark : Signature.Ctx 𝕊 → BM.Mark → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.Binder.TypingWith 𝕊 side mark

tyRead : Ctx → Tm → Maybe Ty
tyRead Γ (var i)              = lookup Γ i
tyRead Γ (bvar _ _)           = nothing
tyRead Γ (coh _ ⋆ _)          = nothing
tyRead Γ (coh _ (arr A t u) σ) = just (arr A t u [ σ ]ty)
tyRead Γ (cst k)              = just (ty k)
tyRead Γ (bnd b y Θ ts)       = just (opTy 0 ts (bres b y Θ))

tyRead-sound : ∀ {Γ t A} → Γ ⊢tm t ∶ A → tyRead Γ t ≡ just A
tyRead-sound (var-wf _ eq)          = eq
tyRead-sound (coh-wf _ _ _ _ _)     = refl
tyRead-sound (cst-wf _ _)           = refl
tyRead-sound (bnd-wf _ _ _ _ _)     = refl
