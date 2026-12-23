------------------------------------------------------------------------
-- Destructors at evidence and conjugation evidence for inv (spec §3.7,
-- "Destructors at evidence"; spec §3.9 (S-conj), its Inv instance in the
-- parallel case), over the evidence layer Gray.MarksGSaturation.
--
-- New forms, on top of the evidence `Ev` of MarksGSaturation:
--   base e        an evidence of MarksGSaturation, checked there
--   dinvL t e     s inv, for s the left inverse named by inv-intro
--                 evidence e of t (inv₁, inv₂ or invN)
--   dinvR t e     the same for the right inverse s′
--   dλ t e        l inv, for the witness l : s ; t → 1 named by e
--   dρ t e        r inv, for the witness r : t ; s′ → 1 named by e
--   conj θ t eθ e t′ inv, from θ inv by eθ and t inv by e, where θ is a
--                 cell t ⇛ t′ or t′ ⇛ t (the parallel case of (S-conj))
-- The checker is structural: it reads the names from e and checks e
-- (and eθ) recursively, and it reads θ's type off syntactically.
-- `wt Γ θ` with `between` makes t and t′ well typed, as in
-- Gray.MarksGPsEvidence. In dinv/dλ/dρ, t's well-typedness follows from
-- `wt Γ l` in the intro, since l's type mentions t.
--
-- Examples over Γ₁ (Gray.MarksGSatExamples, Example 1: x : a → b,
-- y : b → a, l : y;x ⇛ 1, r : x;y ⇛ 1, with l and r marked inv):
--   * y inv by dinvL x (inv₁ y y l r jud jud), and also dinvR;
--   * l inv by dλ x (…);
--   * x ; y inv by conj r (idc a) (base jud) (base jud): the composite is conjugate
--     to the identity along r. It is not inv by the bare judgment;
--   * wrong components, swapped witnesses, a missing premise, or a θ that
--     does not join t and t′ are rejected; both directions of θ are used.
--
-- Scope (not hidden):
--   * the (DES) heads t⁻ˡ, λ_t of the binder kernel (Binder/Des) are
--     not terms of this term language, so dinv/dλ/dρ are encoded only
--     for inv-intro evidence (the spec's first case). The second case is
--     encoded only at e = `!`: the judgment's own (DES) heads t⁻ˡ, t⁻ʳ,
--     λ_t, ρ_t, in the binder kernel (Gray/MarksBGDes; full-support
--     reference Gray/MarksBDes). The heads linv(e), rinv(e), λ(e), ρ(e)
--     that carry evidence e = can, clock, rel, dinv, dλ or dρ (spec §3.7,
--     as corrected by notes/archive/reviews/marks-soundness-12-4-check-2026-12-22.md)
--     are encoded nowhere. Here the inv-intro case needs no new head, since
--     linv(e) := s is an existing term, and every form carries its e;
--   * nothing built on `clock` evidence is sound in C (marks-soundness §12);
--   * (S-conj) is encoded for Inv in the parallel case only, not for a
--     general cylinder or for user schemes;
--   * soundness is on paper (spec §3.7, §3.9). Substitution stability of
--     the new forms (the analogue of Gray.MarksGEvSubst) is not proved.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅; ⟪_⟫)

module CaTTExp.Gray.MarksGDesEvidence
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGSaturation cc
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG using (typeOf)

data Ev⁺ : Set where
  base  : Ev → Ev⁺
  dinvL dinvR dλ dρ : Tm → Ev → Ev⁺
  conj  : (θ t : Tm) → Ev⁺ → Ev⁺ → Ev⁺

-- The components named by inv-intro evidence.
data Part : Set where
  pL pR pλ pρ : Part

named : Part → Ev → Maybe Tm
named pL (inv₁ s s′ l r _ _) = just s
named pR (inv₁ s s′ l r _ _) = just s′
named pλ (inv₁ s s′ l r _ _) = just l
named pρ (inv₁ s s′ l r _ _) = just r
named pL (inv₂ s s′ l r _ _) = just s
named pR (inv₂ s s′ l r _ _) = just s′
named pλ (inv₂ s s′ l r _ _) = just l
named pρ (inv₂ s s′ l r _ _) = just r
named pL (invN s s′ l r _ _) = just s
named pR (invN s s′ l r _ _) = just s′
named pλ (invN s s′ l r _ _) = just l
named pρ (invN s s′ l r _ _) = just r
named _  _                   = nothing

eqM : Maybe Tm → Tm → Bool
eqM (just u) w = u ==Tm w
eqM nothing  w = false

-- θ is a cell between t and t′, in either direction.
between : Maybe Ty → Tm → Tm → Bool
between (just (arr A u w)) t t′ = ((u ==Tm t) ∧ (w ==Tm t′)) ∨ ((u ==Tm t′) ∧ (w ==Tm t))
between _ t t′ = false

part : Marks → Ctx → Part → Tm → Tm → Ev → Bool
part ms Γ p c t e = checkEv ms Γ t e ∧ eqM (named p e) c

check⁺ : Marks → Ctx → Tm → Ev⁺ → Bool
check⁺ ms Γ c (base e)    = checkEv ms Γ c e
check⁺ ms Γ c (dinvL t e) = part ms Γ pL c t e
check⁺ ms Γ c (dinvR t e) = part ms Γ pR c t e
check⁺ ms Γ c (dλ t e)    = part ms Γ pλ c t e
check⁺ ms Γ c (dρ t e)    = part ms Γ pρ c t e
check⁺ ms Γ c (conj θ t eθ e) =
  wt Γ θ ∧ between (typeOf Γ θ) t c ∧ check⁺ ms Γ θ eθ ∧ check⁺ ms Γ t e

-- base is conservative over MarksGSaturation's evidence.
base-conservative : ∀ ms Γ c e → check⁺ ms Γ c (base e) ≡ checkEv ms Γ c e
base-conservative ms Γ c e = refl
