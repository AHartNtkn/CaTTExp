------------------------------------------------------------------------
-- (T-hom) and (T-hom⁻) from the locality reading of trunc n
-- (notes/grpd-locality.md §5.1–5.2; ledger S51(b)(3)).
--
-- trunc n and grpd_k are read as locality for generator tables
-- (left-parametrized; the parameter Z is left implicit in `Local`):
--   G^{grpd}_k = { σ_m : m ≥ k }                      (σ_m : Dᵐ → Dᵐ⁻¹)
--   G^{tr}_n   = { bd m : m ≥ n + 2 } ∪ { σ_m : m ≥ n + 1, n ≥ 0 }
--                                       (bd m : ∂Dᵐ ↪ Dᵐ, so bd 0 is ∅ ↪ pt)
-- indexed here by t = n + 2 ∈ ℕ (n ≥ −2).  Suspension acts on
-- generators by Lemma 5.2: Σ σ_m = σ_{m+1}, Σ (bd m) = bd (m+1).
--
-- HYPOTHESES (fields of `Model`, not proved here; they are the
-- semantic steps of the note's sketch; sketch, independently checked):
--   hom-step : C local for Σ g  ⟹  Hom_C(a, b) local for g
--              (probe-pair row + end-collapse; note §5.2, (T-hom))
--   rel-step : the boundary map of C relatively local for g
--              ⟹  C local for Σ g     (pullback of map objects; (T-hom⁻))
-- `trunc` below is DEFINED as locality for the table (the definition
-- read as an iff).  The kernel has no such intro (spec §3.9: ∀-clauses
-- have no intro), so this does not make T-hom / T-hom⁻ derivable in
-- the kernel; it shows they are the uniform finitary intro rules of
-- the locality class, with exactly their stated side conditions.
-- What is PROVED here is the level bookkeeping: which generators are
-- suspensions of which, and hence
--   T-hom  : C trunc n ⟹ Hom_C(a,b) trunc (n − 1), every n ≥ −1;
--   T-hom⁻ : relatively trunc (n − 1) ⟹ C trunc n, for n = −1 and
--            n ≥ 1, and for n = 0 given also C grpd_1;
--   σ₁-not-susp : σ₁ is not Σg of any generator, so the bookkeeping
--            cannot reach it at n = 0; the premise's semantic necessity
--            is the [1] counterexample of spec §9.1.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.HomClauses where

open import CaTTExp.Prelude

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- generators: σ (suc m) is σ_{m+1} (σ_0 does not exist); bd m is ∂Dᵐ ↪ Dᵐ
data Gen : Set where
  σ  : Nat → Gen      -- σ m stands for σ_{m+1}
  bd : Nat → Gen

Σg : Gen → Gen
Σg (σ m)  = σ (suc m)
Σg (bd m) = bd (suc m)

-- σ_1 (= σ 0) is not a suspension
σ₁-not-susp : ∀ g → Σg g ≡ σ 0 → ⊥
σ₁-not-susp (σ m) ()
σ₁-not-susp (bd m) ()

-- the tables, indexed by t = n + 2
InTr : Nat → Gen → Set
InTr t (bd m) = t ≤ m                       -- m ≥ n + 2
InTr t (σ m)  = (2 ≤ t) × (t ≤ suc (suc m)) -- n ≥ 0 and m+1 ≥ n+1

InGrpd : Nat → Gen → Set                    -- k ≥ 1
InGrpd k (σ m)  = k ≤ suc m
InGrpd k (bd m) = ⊥

record Model : Set₁ where
  field
    Obj      : Set
    Local    : Obj → Gen → Set
    hom      : Obj → Obj                -- Hom_C(a, b), endpoints implicit
    RelLocal : Obj → Gen → Set          -- boundary map of C relatively local
    hom-step : ∀ {C g} → Local C (Σg g) → Local (hom C) g
    rel-step : ∀ {C g} → RelLocal C g → Local C (Σg g)

module _ (𝕄 : Model) where
  open Model 𝕄

  trunc : Obj → Nat → Set
  trunc C t = ∀ g → InTr t g → Local C g

  grpd : Obj → Nat → Set
  grpd C k = ∀ g → InGrpd k g → Local C g

  reltrunc : Obj → Nat → Set
  reltrunc C t = ∀ g → InTr t g → RelLocal C g

  -- Σ maps the level-t table into the level-(t+1) table
  Σ-in : ∀ t g → InTr t g → InTr (suc t) (Σg g)
  Σ-in t (bd m) p = s≤s p
  Σ-in t (σ m) (two , p) = ≤-step two , s≤s p

  -- T-hom: C trunc n ⟹ Hom_C(a,b) trunc (n−1), for every n ≥ −1
  -- (t + 1 = n + 2 with t ≥ 0)
  T-hom : ∀ {C} t → trunc C (suc t) → trunc (hom C) t
  T-hom t tc g p = hom-step (tc (Σg g) (Σ-in t g p))

  -- every generator of level t+1 ≠ 2 (n ≠ 0) is a suspension of one of level t
  desusp : ∀ t g → InTr (suc t) g → (t ≡ 1 → ⊥) →
           Σ Gen λ h → InTr t h × (Σg h ≡ g)
  desusp t (bd zero) () ne
  desusp t (bd (suc m)) (s≤s p) ne = bd m , p , refl
  desusp zero (σ m) (s≤s () , q) ne
  desusp (suc zero) (σ m) _ ne with ne refl
  ... | ()
  desusp (suc (suc t)) (σ zero) (_ , s≤s (s≤s ())) ne
  desusp (suc (suc t)) (σ (suc m)) (_ , s≤s q) ne = σ m , (s≤s (s≤s z≤n) , q) , refl

  -- T-hom⁻ at n = −1 and n ≥ 1 (t + 1 = n + 2, t ≠ 1)
  T-hom⁻ : ∀ {C} t → (t ≡ 1 → ⊥) → reltrunc C t → trunc C (suc t)
  T-hom⁻ {C} t ne rt g p with desusp t g p ne
  ... | h , q , refl = rel-step (rt h q)

  -- T-hom⁻ at n = 0 (t = 1), with the extra premise C grpd_1
  T-hom⁻₀ : ∀ {C} → reltrunc C 1 → grpd C 1 → trunc C 2
  T-hom⁻₀ rt gc (bd zero) ()
  T-hom⁻₀ rt gc (bd (suc zero)) (s≤s ())
  T-hom⁻₀ rt gc (bd (suc (suc m))) (s≤s q) = rel-step (rt (bd (suc m)) q)
  T-hom⁻₀ rt gc (σ m) _ = gc (σ m) (s≤s z≤n)

  -- the n = 0 premise is needed by the bookkeeping: σ₁ is in the level-2
  -- table and is the suspension of nothing (σ₁-not-susp)
  σ₁-in-tr0 : InTr 2 (σ 0)
  σ₁-in-tr0 = s≤s (s≤s z≤n) , s≤s (s≤s z≤n)
