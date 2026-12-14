------------------------------------------------------------------------
-- The coherence rules of CaTTExp.Gray.Marks are clauses with positive
-- bodies (ledger S37(c); notes/unified-engine.md §2, spec §3.3).
--
-- U1 reads a coherence's marks from the marks of its arguments
-- through one judgment, (COH).  The kernel decides (COH) by a list of
-- clauses, each "when <head data>, if <positive formula over atoms
-- 'argument w has inv / ps*'>".  `CaTTExp.Binder.FreeModelMarkPos`
-- proves, for its own (binder-syntax) clause type, that such clause
-- lists inherit renaming, substitution and upward closure from
-- monotonicity alone.  This module proves the same shape (positive
-- body, hence monotone) for the two-tier encoding; it does not
-- translate these bodies into FreeModelMarkPos's `Pos`.
--
-- This module shows that the two coherence rules of the two-tier
-- encoding, `invC` (COH-inv ∨ OP-inv with INV-fac / INV-obj / PS-fac)
-- and `psC` (OP-ps), are exactly the evaluation of explicit positive
-- bodies `invBody`, `psBody` at the arguments' judged marks:
--
--   invC-clause : invC Θ A t u comps ≡ evalP (val comps) (invBody Θ A t u)
--   psC-clause  : psC  Θ A t u comps ≡ evalP (val comps) (psBody  Θ A t u)
--
-- The head data (cohCase, opCase, the top tuples, the factor
-- dimensions) enter only as Boolean constants of the body, never under
-- a negation of an atom; so both rules are monotone in the argument
-- marks (`invC-mono`, `psC-mono`).
--
-- Scope: the parts of `judge` that are not coherence clauses are not
-- covered here: the variable rule (mark), the object rule (OBJ-k)
-- (`objRule`, OR-ed into the coherence's inv), which reads the type's
-- endpoints, (INV⇒PS) (the `i ∧ hdAtLeast 1` disjunct of ps), and the
-- recursive ps* check on boundary terms (`star`).  In U1 these are the (VAR) rule, a (HEAD)-
-- style rule on the type, and a derived atom, respectively.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksClauses (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Gray.Support 𝕊
open import CaTTExp.Gray.Typing 𝕊
open import CaTTExp.Gray.Marks 𝕊

------------------------------------------------------------------------
-- Atoms "argument w has kind k", and the valuation given by the judged
-- marks of the arguments.

data Kind : Set where
  kinv kpss : Kind

open import CaTTExp.PosFormula (Nat × Kind) public

val : List IP → Nat × Kind → Bool
val comps (w , kinv) = jinv (nthIP w comps)
val comps (w , kpss) = jpss (nthIP w comps)

------------------------------------------------------------------------
-- The bodies.

invFacB objB psAnyB : List El → Tuple → Pos
invFacB cs g = anyP (λ w → gd (pos (dimOf cs w)) (atom (w , kinv))) g
objB    cs g = allP (λ w → gd (not (pos (dimOf cs w))) (atom (w , kinv))) g
psAnyB  cs g = anyP (λ w → gd (pos (dimOf cs w)) (atom (w , kpss))) g

psFacB : List El → Bool → Tuple → Pos
psFacB cs seen []       = no
psFacB cs seen (w ∷ ws) =
  gd (seen ∧ pos (dimOf cs w)) (atom (w , kpss)) ∨ᵖ psFacB cs (seen ∨ pos (dimOf cs w)) ws

grayInvB grayPsB : List El → Tuple → Pos
grayInvB cs g = invFacB cs g ∨ᵖ (objB cs g ∨ᵖ psFacB cs false g)
grayPsB  cs g = grayInvB cs g ∨ᵖ psAnyB cs g

invBody psBody : Ctx → Ty → Tm → Tm → Pos
invBody Θ A t u =
  gd (cohCase Θ A t u) yes
  ∨ᵖ (gd (opCase Θ A t u) yes ∧ᵖ allP (grayInvB (cells Θ)) (topT (homs Θ)))
psBody Θ A t u =
  gd (opCase Θ A t u) yes ∧ᵖ allP (grayPsB (cells Θ)) (topT (homs Θ))

------------------------------------------------------------------------
-- Evaluation agrees with the rules.

module _ (cs : List El) (comps : List IP) where
  private v = val comps

  invFac-eval : ∀ g →
    any (λ x → pos (fst x) ∧ jinv (snd x)) (facOf cs comps g) ≡ evalP v (invFacB cs g)
  invFac-eval []      = refl
  invFac-eval (w ∷ g) =
    cong₂ _∨_ (sym (gd-eval v (pos (dimOf cs w)) (atom (w , kinv)))) (invFac-eval g)

  obj-eval : ∀ g →
    all (λ x → not (pos (fst x)) ∧ jinv (snd x)) (facOf cs comps g) ≡ evalP v (objB cs g)
  obj-eval []      = refl
  obj-eval (w ∷ g) =
    cong₂ _∧_ (sym (gd-eval v (not (pos (dimOf cs w))) (atom (w , kinv)))) (obj-eval g)

  psFac-eval : ∀ seen g → psFac seen (facOf cs comps g) ≡ evalP v (psFacB cs seen g)
  psFac-eval seen []      = refl
  psFac-eval seen (w ∷ g) =
    cong₂ _∨_
      (trans (sym (∧-assoc seen (pos (dimOf cs w)) (jpss (nthIP w comps))))
             (sym (gd-eval v (seen ∧ pos (dimOf cs w)) (atom (w , kpss)))))
      (psFac-eval (seen ∨ pos (dimOf cs w)) g)

  psAny-eval : ∀ g →
    any (λ x → pos (fst x) ∧ jpss (snd x)) (facOf cs comps g) ≡ evalP v (psAnyB cs g)
  psAny-eval []      = refl
  psAny-eval (w ∷ g) =
    cong₂ _∨_ (sym (gd-eval v (pos (dimOf cs w)) (atom (w , kpss)))) (psAny-eval g)

  grayInv-eval : ∀ g → grayInv (facOf cs comps g) ≡ evalP v (grayInvB cs g)
  grayInv-eval g =
    cong₂ _∨_ (invFac-eval g) (cong₂ _∨_ (obj-eval g) (psFac-eval false g))

  grayPs-eval : ∀ g → grayPs (facOf cs comps g) ≡ evalP v (grayPsB cs g)
  grayPs-eval g = cong₂ _∨_ (grayInv-eval g) (psAny-eval g)

  allInv-eval : ∀ gs →
    all (λ g → grayInv (facOf cs comps g)) gs ≡ evalP v (allP (grayInvB cs) gs)
  allInv-eval []       = refl
  allInv-eval (g ∷ gs) = cong₂ _∧_ (grayInv-eval g) (allInv-eval gs)

  allPs-eval : ∀ gs →
    all (λ g → grayPs (facOf cs comps g)) gs ≡ evalP v (allP (grayPsB cs) gs)
  allPs-eval []       = refl
  allPs-eval (g ∷ gs) = cong₂ _∧_ (grayPs-eval g) (allPs-eval gs)

invC-clause : ∀ Θ A t u comps → invC Θ A t u comps ≡ evalP (val comps) (invBody Θ A t u)
invC-clause Θ A t u comps =
  cong₂ _∨_
    (sym (trans (gd-eval (val comps) (cohCase Θ A t u) yes) (∧-true (cohCase Θ A t u))))
    (cong₂ _∧_
      (sym (trans (gd-eval (val comps) (opCase Θ A t u) yes) (∧-true (opCase Θ A t u))))
      (allInv-eval (cells Θ) comps (topT (homs Θ))))

psC-clause : ∀ Θ A t u comps → psC Θ A t u comps ≡ evalP (val comps) (psBody Θ A t u)
psC-clause Θ A t u comps =
  cong₂ _∧_
    (sym (trans (gd-eval (val comps) (opCase Θ A t u) yes) (∧-true (opCase Θ A t u))))
    (allPs-eval (cells Θ) comps (topT (homs Θ)))

------------------------------------------------------------------------
-- Positive bodies are monotone, so the two rules are monotone in the
-- arguments' marks (the hypothesis of CaTTExp.Binder.FreeModelMark).

-- Comparison of valuations induced by two lists of judged marks.
Below : List IP → List IP → Set
Below c₁ c₂ = ∀ a → T (val c₁ a) → T (val c₂ a)

invC-mono : ∀ Θ A t u {c₁ c₂} → Below c₁ c₂ →
            T (invC Θ A t u c₁) → T (invC Θ A t u c₂)
invC-mono Θ A t u {c₁} {c₂} h x =
  subst T (sym (invC-clause Θ A t u c₂))
    (evalP-mono h (invBody Θ A t u) (subst T (invC-clause Θ A t u c₁) x))

psC-mono : ∀ Θ A t u {c₁ c₂} → Below c₁ c₂ →
           T (psC Θ A t u c₁) → T (psC Θ A t u c₂)
psC-mono Θ A t u {c₁} {c₂} h x =
  subst T (sym (psC-clause Θ A t u c₂))
    (evalP-mono h (psBody Θ A t u) (subst T (psC-clause Θ A t u c₁) x))
