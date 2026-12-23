------------------------------------------------------------------------
-- Automatic coherence insertion: the one-head step
-- (ledger S19; notes/surface-conservativity.md §5.5, spec §0.5, Q0.3).
--
-- The adopted surface has no definitional strictness.  When a term's
-- type matches the expected type only up to associativity, units or
-- other equal strict images, the elaborator closes the gap with
-- kernel terms.  This module formalizes the basic step for any
-- CaTT-style kernel (any Bool-valued side condition `side`, as in
-- `TypingWith`):
--
--   a *gap* is a pair of parallel terms u (have), u′ (want) of type C
--   over Γ; a *candidate* is a pasting context Δ, terms w, w′ of type
--   A over Δ and a substitution σ; the step emits the single head
--   coh_Δ(w →_A w′)[σ] when the kernel accepts it at type C, u → u′.
--
-- What is proved (no postulates, --safe):
--   * `insert` returns, for a gap and a list of candidates, either
--     nothing or a kernel term with a kernel derivation of exactly the
--     requested type arr C u u′ (`insert` carries the derivation;
--     `insert-sound` restates it), and that term is the head of one of
--     the candidates (`insert-one-head`).  Soundness does not depend
--     on how candidates are generated: acceptance is decided by the
--     certified checker CaTTExp.CheckWith, i.e. by the kernel's own
--     rules, side condition included;
--   * examples by evaluation:
--       - plain CaTT: the associator gap (f;g);h ⇝ f;(g;h) over the
--         3-chain is closed by one head (`assoc-gap`), and so is the
--         unit gap 1_x ; f ⇝ f (`unit-gap`);
--       - `bogus-refused`: a sanity check; an ill-typed gap
--         (f ; g ⇝ f at x → z, with f : x → y) is refused;
--       - two-tier L: the interchanger gap βα ⇝ αβ over ΣD¹ ∨ ΣD¹ is
--         closed (`ich-gap`, the allowed direction); the reverse gap
--         αβ ⇝ βα is refused with the self candidate (`rev-refused`)
--         and with every candidate list (`rev-refused-any`, from
--         `Strict.ReverseInterchanger.no-reverse-interchanger`).
--   The requirement u = w[σ], u′ = w′[σ] of §5.5 is not checked
--   separately; it is enforced by `castTy`, which compares
--   (arr A w w′)[σ] with arr C u u′ syntactically.
--
-- What is NOT proved here:
--   * a candidate generator (the anti-unifier of u and u′, §5.5) and
--     the claim that it is most general; `selfCand` (Δ = Γ, σ = id,
--     for Γ a pasting context) is the only generator given;
--   * the level-by-level transport of deeper type gaps (the Theorem B
--     recursion, `Surface/TheoremB.agda`, is the template);
--   * any completeness statement (e.g. that every ≈_{A,U} generator is
--     closed by one head in every kernel row); the examples are
--     instances, not a theorem.
--   * that a refused gap has no kernel inhabitant: `closes … ≡ false` is
--     relative to the candidates supplied (the exception is the reverse
--     interchanger, `rev-refused-any`);
--   * the error report of spec Q2.3 (strict images and obstruction);
--   * congruence and local conversions (§5.5 item 3) and the
--     filler-tactic fallbacks (item 5); only the bare one-head step is
--     formalized;
--   * the examples check acceptance (`closes ≡ true`) only, not which
--     term is emitted; by `insert-one-head` with a one-element list it
--     is the `selfCand` head.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Surface.Insertion
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.TypingWith 𝕊 side
open import CaTTExp.CheckWith 𝕊 side

record Candidate : Set where
  constructor cand
  field
    Δ    : Ctx
    A    : Ty
    w w′ : Tm
    σ    : Sub
open Candidate public

-- The single head a candidate proposes.
headOf : Candidate → Tm
headOf c = coh (Δ c) (arr (A c) (w c) (w′ c)) (σ c)

-- Try one candidate against the gap u ⇝ u′ : C, by the kernel checker.
tryCand : (Γ : Ctx) → Γ ⊢ctx → (C : Ty) (u u′ : Tm) (c : Candidate) →
          Maybe (Γ ⊢tm headOf c ∶ arr C u u′)
tryCand Γ wΓ C u u′ c =
  inferTm Γ wΓ (headOf c) >>= λ { (B , d) → castTy B (arr C u u′) d }

data _∈ᶜ_ (x : Candidate) : List Candidate → Set where
  here  : ∀ {ys} → x ∈ᶜ (x ∷ ys)
  there : ∀ {y ys} → x ∈ᶜ ys → x ∈ᶜ (y ∷ ys)

-- The one-head insertion step: the first accepted candidate.
insert : (Γ : Ctx) → Γ ⊢ctx → (C : Ty) (u u′ : Tm) (cs : List Candidate) →
         Maybe (Σ Tm λ e → (Γ ⊢tm e ∶ arr C u u′) ×
                           Σ Candidate λ c → (c ∈ᶜ cs) × (e ≡ headOf c))
insert Γ wΓ C u u′ []       = nothing
insert Γ wΓ C u u′ (c ∷ cs) with tryCand Γ wΓ C u u′ c
... | just d  = just (headOf c , d , c , here , refl)
... | nothing with insert Γ wΓ C u u′ cs
...   | nothing = nothing
...   | just (e , d , c′ , m , eq) = just (e , d , c′ , there m , eq)

-- Soundness: whatever is returned is a kernel term of the requested
-- type (the result carries its derivation) …
insert-sound : ∀ {Γ wΓ C u u′ cs} {r} →
  insert Γ wΓ C u u′ cs ≡ just r → Γ ⊢tm fst r ∶ arr C u u′
insert-sound {r = r} _ = fst (snd r)

-- … and it is a single head proposed by one of the candidates.
insert-one-head : ∀ {Γ wΓ C u u′ cs} {r} →
  insert Γ wΓ C u u′ cs ≡ just r →
  Σ Candidate λ c → (c ∈ᶜ cs) × (fst r ≡ headOf c)
insert-one-head {r = r} _ = snd (snd r)

-- The trivial generator: in a pasting context, compare u and u′ by one
-- coherence over the context itself.
selfCand : (Γ : Ctx) (C : Ty) (u u′ : Tm) → Candidate
selfCand Γ C u u′ = cand Γ C u u′ (idₛ Γ)

-- Convenience: does the step succeed?  `false` means only: Γ is not a
-- well-formed context, or no candidate in `cs` is accepted at
-- arr C u u′.  It says nothing about other candidates or other kernel
-- terms.
closes : (Γ : Ctx) (C : Ty) (u u′ : Tm) (cs : List Candidate) → Bool
closes Γ C u u′ cs with checkCtx Γ
... | nothing = false
... | just wΓ = is-just (insert Γ wΓ C u u′ cs)
