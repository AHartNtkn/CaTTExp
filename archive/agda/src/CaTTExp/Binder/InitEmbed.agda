------------------------------------------------------------------------
-- INIT over any binder-free signature: the extension of a signature 𝕊₀
-- of CaTTExp.Signature by INIT's formers is, definitionally, INIT's
-- signature over the base 𝕊₀ (`same`), and CaTT with INIT is
-- conservative over CaTT with 𝕊₀ (CaTTExp.Binder.Embed.CaTT), given
-- that 𝕊₀'s constants have closed types (parameter `closed`, ledger S70).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
open import CaTTExp.Binder.Init
open import CaTTExp.Binder.Embed

module CaTTExp.Binder.InitEmbed
  (𝕊₀ : Old.Signature)
  -- Which constants of 𝕊₀ are the terminal object ⊤.
  (top? : Old.Signature.K 𝕊₀ → Bool)
  where

open import CaTTExp.Binder.Signature using (Signature)

open Old.Signature 𝕊₀

initBinders : Binders K
initBinders = record
  { B         = Former
  ; _==B_     = _==F_
  ; ==B-sound = ==F-sound
  ; bside     = Construction.side K Former (λ b → b) top?
  ; bargs     = Construction.args K Former (λ b → b) top?
  ; bres      = Construction.res K Former (λ b → b) top?
  }

initBase : Base
initBase = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; ty        = λ k → Emb.eTy K Former (ty k)
  ; Valid     = Valid
  ; valid?    = valid?
  ; top?      = top?
  }

same : initSig initBase ≡ extend 𝕊₀ initBinders
same = refl

-- Constants have closed types (spec §1.1; ledger S70).
module _ (closed : ∀ k → T (Signature.scTy? (extend 𝕊₀ initBinders) 0 (Signature.ty (extend 𝕊₀ initBinders) k))) where
  open CaTT 𝕊₀ initBinders closed public
