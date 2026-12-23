------------------------------------------------------------------------
-- (T-lim) over a general finite diagram, and (TRUNC-intro) at n = −1,
-- over an interface with transfor entries.  (notes/grpd-locality.md
-- §9; ledger S51(d)(3); extends TruncIntro.agda)
--
-- A finite diagram is given by its list of generators, each with the
-- object it lands in (its target vertex) and its dimension d (vertices
-- have d = 0).  A cell of level m into the (marked, lax) limit has one
-- ENTRY per generator, a cell of level m + d into that generator's
-- vertex (notes/vestigial-review.md §8.2: a d-generator's entry has
-- degree m + d).  The transfor entry lemma is assumed (`lim-inv`,
-- `lim-fill`).  Rules assumed as in TruncIntro (HYPOTHESES: (OBJ-k),
-- (GRPD-intro), (T-fill), trunc n ⇒ grpd_{n+1}, (TRUNC-intro)), plus
-- the n = −1 instance of (TRUNC-intro): grpd_1 and fillers for
-- generic level-0 pairs give trunc (−1).
-- PROVED: (T-lim) for grpd_k and trunc n over every finite diagram,
-- each entry handled by the use rule at level k + d (n + 1 + d); and
-- (T-lim) for trunc (−1) the same way; (T-unit) for trunc (−1)
-- directly from ⊤-inv / ⊤-fill.
-- Scope: level bookkeeping only: cells are abstract, and boundaries,
-- composition and the diagram's maps are not modelled; a diagram is a
-- list of (target vertex, dimension), with well-formedness not
-- enforced (Lim and the entry lemma are assumed for every list; a
-- model may send ill-formed lists to an initial object, and [] acts
-- as terminal).  The pair entries are functions of the pair alone
-- (exact for the strict/kill reading; see TruncIntro).
-- Level-0 Inv / grpd / lim-inv are a harmless extra (unused).  Level-0
-- lim-fill / ⊤-fill ARE used by the n = −1 case; they are sound: a
-- filler of a level-0 pair is a hom-degree-1 cell, assembled by the
-- limit's universal property, and its invertibility follows from the
-- entry lemma at positive degree (grpd-locality §9.2).  No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.TruncIntroGen where

open import CaTTExp.Prelude

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n _ = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-+ : ∀ m d → m ≤ m + d
≤-+ zero d = z≤n
≤-+ (suc m) d = s≤s (≤-+ m d)

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

record Iface : Set₁ where
  field
    Ob   : Set
    Cell : Ob → Ob → Nat → Set
    Inv  : ∀ {X C m} → Cell X C m → Set
    Par  : Ob → Ob → Nat → Set
    Fill : ∀ {X C m} → Par X C m → Set
    ⊤o     : Ob
    ⊤-inv  : ∀ {X m} (c : Cell X ⊤o m) → Inv c
    ⊤-fill : ∀ {X m} (p : Par X ⊤o m) → Fill p
    -- the limit of a finite diagram, given by its generators (vertex, dimension)
    Lim      : List (Ob × Nat) → Ob
    entry    : ∀ {X gs m D d} → Cell X (Lim gs) m → (D , d) ∈ gs → Cell X D (m + d)
    lim-inv  : ∀ {X gs m} (c : Cell X (Lim gs) m) →
               (∀ {D d} (i : (D , d) ∈ gs) → Inv (entry c i)) → Inv c
    pentry   : ∀ {X gs m D d} → Par X (Lim gs) m → (D , d) ∈ gs → Par X D (m + d)
    lim-fill : ∀ {X gs m} (p : Par X (Lim gs) m) →
               (∀ {D d} (i : (D , d) ∈ gs) → Fill (pentry p i)) → Fill p

module Rules (𝕀 : Iface) where
  open Iface 𝕀

  record Marks : Set₁ where
    field
      grpd   : Ob → Nat → Set
      use    : ∀ {C k} → grpd C k → ∀ {X m} → k ≤ m → (c : Cell X C m) → Inv c
      intro  : ∀ {C k} → (∀ {X} (c : Cell X C k) → Inv c) → grpd C k
      trunc  : Ob → Nat → Set                 -- n ≥ 0
      tgrpd  : ∀ {C n} → trunc C n → grpd C (suc n)
      tuse   : ∀ {C n} → trunc C n → ∀ {X m} → suc n ≤ m → (p : Par X C m) → Fill p
      tintro : ∀ {C n} → grpd C (suc n) → (∀ {X} (p : Par X C (suc n)) → Fill p) → trunc C n
      -- n = −1 (propositions)
      prop     : Ob → Set
      pgrpd    : ∀ {C} → prop C → grpd C 1
      puse     : ∀ {C} → prop C → ∀ {X m} (p : Par X C m) → Fill p
      pintro   : ∀ {C} → grpd C 1 → (∀ {X} (p : Par X C 0) → Fill p) → prop C

  module Derived (M : Marks) where
    open Marks M

    T-lim-grpd : ∀ {gs k} → (∀ {D d} → (D , d) ∈ gs → grpd D k) → grpd (Lim gs) k
    T-lim-grpd {k = k} gv = intro λ c → lim-inv c λ {D} {d} i → use (gv i) (≤-+ k d) (entry c i)

    T-lim-trunc : ∀ {gs n} → (∀ {D d} → (D , d) ∈ gs → trunc D n) → trunc (Lim gs) n
    T-lim-trunc {n = n} tv =
      tintro (T-lim-grpd (λ i → tgrpd (tv i)))
             λ p → lim-fill p λ {D} {d} i → tuse (tv i) (≤-+ (suc n) d) (pentry p i)

    T-lim-prop : ∀ {gs} → (∀ {D d} → (D , d) ∈ gs → prop D) → prop (Lim gs)
    T-lim-prop pv =
      pintro (T-lim-grpd (λ i → pgrpd (pv i)))
             λ p → lim-fill p λ i → puse (pv i) (pentry p i)

    T-unit-prop : prop ⊤o
    T-unit-prop = pintro (intro ⊤-inv) ⊤-fill

------------------------------------------------------------------------
-- non-vacuity (consistency only): Ob = Nat, Inv/Fill at (C, m) are
-- C ≤ m, ⊤ = 0, and every limit is 0 (a degenerate interpretation of
-- Lim, so the entry lemma holds trivially).  It shows the hypotheses
-- are jointly satisfiable with a non-invertible cell; it does not
-- exercise the entry lemma.
module NonVacuous where
  model : Iface
  model = record
    { Ob = Nat ; Cell = λ _ _ _ → ⊤ ; Inv = λ {X} {C} {m} _ → C ≤ m
    ; Par = λ _ _ _ → ⊤ ; Fill = λ {X} {C} {m} _ → C ≤ m
    ; ⊤o = zero ; ⊤-inv = λ _ → z≤n ; ⊤-fill = λ _ → z≤n
    ; Lim = λ _ → zero ; entry = λ _ _ → tt ; lim-inv = λ _ _ → z≤n
    ; pentry = λ _ _ → tt ; lim-fill = λ _ _ → z≤n }

  open Rules model

  M : Marks
  M = record
    { grpd = λ C k → C ≤ k ; use = λ gc km _ → ≤-trans gc km ; intro = λ pr → pr {zero} tt
    ; trunc = λ C n → C ≤ suc n ; tgrpd = λ t → t ; tuse = λ t nm _ → ≤-trans t nm
    ; tintro = λ g _ → g
    ; prop = λ C → C ≤ zero ; pgrpd = λ { z≤n → z≤n } ; puse = λ { z≤n _ → z≤n }
    ; pintro = λ _ f → f {zero} tt }

  not-inv : ¬ (Iface.Inv model {zero} {suc zero} {zero} tt)
  not-inv ()
