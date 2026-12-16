------------------------------------------------------------------------
-- Ledger S69: heads in coherence types. The defect and its repair,
-- machine-checked.
--
-- Before S69 the binder kernel's plain side condition was the variable
-- check alone (`varSide` in CaTTExp.Binder.Typing). It accepts, over
-- the 0-disc (x : ⋆), with X × X := lim_Two[x, x] and its legs π₁, π₂,
-- the "coherence"
--
--     coh_{(x : ⋆), π₁ → π₂}[x]  :  π₁ ⇒ π₂ : X × X → X
--
-- (`defect`: the certified checker infers that type, so a derivation
-- exists). In the reference model 𝒦 this is unsound: for X a
-- two-element set, X × X → X has no 2-cell between the projections
-- (homs of Set are discrete and π₁ ≠ π₂).
--
-- The repaired `cattSide` also asks the coherence's own context and
-- type to be head-free (spec §1.4). Then the same term has no
-- derivation in any context at any type (`repair`), and every typable coherence has a
-- head-free context and type (`coh-headFree`). On head-free data the
-- repaired side condition is the old one (`cattSide-hf`), so nothing
-- changes for coherences whose type mentions no head.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LimHeads
import CaTTExp.Binder.HeadSpec as HS
open import CaTTExp.Binder.LimHeadsExamples using (coneShape; Two)

module CaTTExp.Binder.CohHeadFree where

------------------------------------------------------------------------
-- For every signature.

module General (𝕊 : Signature) where
  open Signature 𝕊
  open import CaTTExp.Binder.Typing 𝕊

  -- On head-free data the repaired side condition is the variable check.
  cattSide-hf : ∀ Δ A t u → T (headFree Δ A t u) → cattSide Δ A t u ≡ varSide Δ A t u
  cattSide-hf Δ A t u h with headFree Δ A t u
  ... | true = refl

  -- Every typable coherence has a head-free context and type.
  coh-headFree : ∀ {Γ Δ A t u σ B} → Γ ⊢tm coh Δ (arr A t u) σ ∶ B → T (headFree Δ A t u)
  coh-headFree (coh-wf _ _ _ s _) = ∧-l s
    where
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt

------------------------------------------------------------------------
-- The counterexample, in the signature of the limit heads.

open HS.Laws P.∅ (limSpec P.K coneShape)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊
  using (varSide; cattSide; headFree; _⊢tm_∶_; coh-wf)
import CaTTExp.Binder.TypingWith 𝕊 varSide varMark as Old
import CaTTExp.Binder.CheckWith 𝕊 varSide varMark as OldC
import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark as NewC

-- The 0-disc, and the identity substitution on it.
D0 : Ctx
D0 = ε ▸ ⋆

x : Tm
x = var 0

-- X × X = lim_Two[x, x] and its two legs.
XX : Tm
XX = bnd (limF Two) 0 ε (⟨⟩ ,ₛ x ,ₛ x)

π : Nat → Tm
π j = bnd (legF Two) j ε (⟨⟩ ,ₛ x ,ₛ x)

-- The type π₁ ⇒ π₂ : X × X → X.
PiTy : Ty
PiTy = arr (arr ⋆ XX x) (π 0) (π 1)

bad : Tm
bad = coh D0 PiTy (⟨⟩ ,ₛ x)

-- Both legs really are maps X × X → X, and the variable check accepts
-- the type: π₁ and π₂ use the only variable of the 0-disc.
legs-ty : (OldC.infer D0 (π 0) >>= λ r → just (fst r)) ∷ (OldC.infer D0 (π 1) >>= λ r → just (fst r)) ∷ []
        ≡ just (arr ⋆ XX x) ∷ just (arr ⋆ XX x) ∷ []
legs-ty = refl

var-accepts : varSide D0 (arr ⋆ XX x) (π 0) (π 1) ≡ true
var-accepts = refl

-- The defect: under the variable check the certified checker infers
-- π₁ ⇒ π₂ for `bad` ...
old-infers : (OldC.infer D0 bad >>= λ r → just (fst r)) ≡ just PiTy
old-infers = refl

-- ... and since that checker is certified, this is a derivation.
fromJust : ∀ {a} {X : Set a} (m : Maybe X) → T (is-just m) → X
fromJust (just v) _ = v

defect : Old._⊢tm_∶_ D0 bad PiTy
defect = snd (fromJust (OldC.infer D0 bad) tt)

-- The repair: the head-free premise fails, so `bad` has no derivation
-- at any type, and the checker rejects it.
hf-fails : headFree D0 (arr ⋆ XX x) (π 0) (π 1) ≡ false
hf-fails = refl

repair : ∀ {Γ B} → ¬ (Γ ⊢tm bad ∶ B)
repair (coh-wf _ _ _ () _)

new-rejects : (NewC.infer D0 bad >>= λ r → just (fst r)) ≡ nothing
new-rejects = refl

