------------------------------------------------------------------------
-- Option B for `inv` over the uniform core (ledger S49(b); spec §3.6;
-- notes/archive/design-decisions.md §6.7): the clauses whose value is invertible
-- in the presented quotient are admissible from (COH-cert).
--
-- Over the abstract presentation of CohCert.Checker (raw words, a
-- composition, a unit, a one-step relation with a sound and complete
-- Boolean test), take any family of clauses, each given as a predicate
-- on words, and assume each clause is sound in the presented quotient:
-- an instance makes c invertible there (`Inv c`). Then:
--   clause⇒cert    every clause instance has a certificate that checks
--                  (so a search over certificates terminates on it);
--   union⇔cert     the union kernel (some clause, or a checked
--                  certificate) and the certificate-only kernel derive
--                  the same instances;
--   coh-inv-cert   when the value is literally the unit word (and e ∗ e
--                  is literally e) the empty certificate checks; in
--                  general (COH-inv) has a certificate by clause⇒cert.
-- Hypotheses, not encoded here: each clause's invertibility in the
-- presented quotient F(Δ, μ_γ), assumed per clause (the lemmas of
-- unified-engine.md §2.2; NOT inherited from soundness in every model:
-- the `ps`-reading clauses and the mixed-`ord` two-tier clauses fail it
-- or are unproved, and stay kernel rules), and that
-- the quotient of the presentation is F(Δ, μ_γ) (unified-engine.md
-- §2.1). The relation table of chapter 2 is not encoded as the instance
-- (as in CohCert.agda). No postulates.
------------------------------------------------------------------------
module CaTTExp.Uniform.OptionB where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.CohCert

module _
  (A : Set)
  (_∗_ : A → A → A) (e : A)
  (Step : A → A → Set)
  (step? : A → A → Bool)
  (step?-sound : ∀ x y → T (step? x y) → Step x y)
  (step?-complete : ∀ x y → Step x y → T (step? x y))
  (_==_ : A → A → Bool)
  (==-sound : ∀ x y → T (x == y) → x ≡ y)
  (==-refl : ∀ x → T (x == x))
  where

  open Checker A _∗_ e Step step? step?-sound step?-complete _==_ ==-sound ==-refl

  -- The certificate-only kernel judgment.
  Certified : A → Set
  Certified c = Σ (Cert c) (λ k → T (check c k))

  -- A clause list: an index set of clauses, each a predicate on words,
  -- each sound in the presented quotient.
  record Clauses : Set₁ where
    field
      Ix    : Set
      Cl    : Ix → A → Set
      sound : ∀ i c → Cl i c → Inv c

  module _ (𝒞 : Clauses) where
    open Clauses 𝒞

    -- The current kernel: some clause, or a checked certificate.
    Union : A → Set
    Union c = Σ Ix (λ i → Cl i c) ⊎′ Certified c

    clause⇒cert : ∀ i c → Cl i c → Certified c
    clause⇒cert i c p = check-complete c (sound i c p)

    union⇒cert : ∀ c → Union c → Certified c
    union⇒cert c (left (i , p)) = clause⇒cert i c p
    union⇒cert c (right k)      = k

    cert⇒union : ∀ c → Certified c → Union c
    cert⇒union c k = right k

    -- Both kernels are sound for invertibility in the quotient.
    union-sound : ∀ c → Union c → Inv c
    union-sound c u with union⇒cert c u
    ... | k , ok = check-sound c k ok

  -- (COH-inv): in the coherence case the value is the unit, which has
  -- the empty certificate when e ∗ e and e are literally the same word.
  coh-inv-cert : (e ∗ e) ≡ e → Certified e
  coh-inv-cert p = cert e [] [] , ok
    where
      ok : T (check e (cert e [] []))
      ok rewrite p = ∧-intro (==-refl e) (==-refl e)
        where
          ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
          ∧-intro {true} _ q = q
