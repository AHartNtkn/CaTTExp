------------------------------------------------------------------------
-- (COH-ord⁺): `ord` closed along inv-marked 1-generators
-- (notes/archive/ord-recovers-two-tier.md §7; ledger E15(a); free-model r4
-- answer, Part B).
--
-- The rule.  For a head over the pasting context Γ with object variables
-- a₀ … aₙ, let O be the set of aᵢ sent to `ord` objects and E the set of
-- 1-generators of Γ (between consecutive aᵢ) sent to `inv`-marked cells.
-- cl_E(O) is the union of the components of the undirected graph (aᵢ, E)
-- meeting O.  (COH-ord⁺) accepts the head on the two-tier side condition
-- SC_𝔉 when every a₁ … aₙ lies in cl_E(O).  (COH-ord) is the case E = ∅.
--
-- Part 1 (rule level, side conditions as data, as in Uniform.OrdCoh):
--   * the closure is computed by `cl k`, k rounds of adding neighbours;
--     every round only adds objects (cl-step, cl-base) and round 0 is O
--     (so (COH-ord⁺) accepts every head (COH-ord) accepts: ord⇒ord⁺);
--   * with no marked edges the closure is O at every round, so the rule
--     is exactly (COH-ord)                               (no-edges)
--   * it never accepts more than two-tier L        (within-two-tier⁺)
-- Part 2 (the semantic step, r4 Part B §1–2):
--   * fixed action by an invertible 1-cell reflects "is an identity"
--                                                       (reflect-id)
--   * hence an object property that is reflected along each marked edge
--     in both directions, and holds on O, holds on cl k O for every k
--                                                       (cl-sound)
--   so a strict model in which the `ord` objects kill every inner letter
--   (on every input) kills every inner letter landing in an object of
--   cl_E(O) as well, and the head factors through 𝔉 as for (COH-ord).
--
-- Not formalized: that k = n + 1 rounds reach the whole component (a
-- standard graph fact; soundness holds at every k, so the kernel may use
-- any k), and that "ℓ inner landing in a" implies "ℓ ▷ p inner landing in
-- b" (the Gray comparison preserves fixed actions and identities, r4
-- Part B §1), which enters Part 2 as the hypothesis `pad-inner`.
------------------------------------------------------------------------

module CaTTExp.Uniform.OrdClosure where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.OrdCoh using (Oracle; T-≡; ≡-T)

------------------------------------------------------------------------
-- Booleans

∨-inl : ∀ {a b} → T a → T (a ∨ b)
∨-inl {true} _ = tt

∨-inr : ∀ {a b} → T b → T (a ∨ b)
∨-inr {true}  _ = tt
∨-inr {false} p = p

∨-elim : ∀ {a b} {C : Set} → (T a → C) → (T b → C) → T (a ∨ b) → C
∨-elim {true}  f g p = f tt
∨-elim {false} f g p = g p

∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
∧-intro {true} {true} _ _ = tt

------------------------------------------------------------------------
-- Part 1. The closure and the rule.

Edge : Set
Edge = Nat × Nat

eqN : Nat → Nat → Bool
eqN zero    zero    = true
eqN (suc m) (suc n) = eqN m n
eqN _       _       = false

eqN-≡ : ∀ m n → T (eqN m n) → m ≡ n
eqN-≡ zero    zero    _ = refl
eqN-≡ (suc m) (suc n) p = cong suc (eqN-≡ m n p)

-- v has a neighbour in S along one of the edges (either direction).
nbr : (Nat → Bool) → List Edge → Nat → Bool
nbr S []             v = false
nbr S ((x , y) ∷ es) v =
  ((eqN v x ∧ S y) ∨ (eqN v y ∧ S x)) ∨ nbr S es v

step : List Edge → (Nat → Bool) → Nat → Bool
step es S v = S v ∨ nbr S es v

cl : Nat → List Edge → (Nat → Bool) → Nat → Bool
cl zero    es S = S
cl (suc k) es S = step es (cl k es S)

cl-step : ∀ k es S v → T (cl k es S v) → T (cl (suc k) es S v)
cl-step k es S v p = ∨-inl p

cl-base : ∀ k es S v → T (S v) → T (cl k es S v)
cl-base zero    es S v p = p
cl-base (suc k) es S v p = cl-step k es S v (cl-base k es S v p)

nbr-[] : ∀ S v → nbr S [] v ≡ false
nbr-[] S v = refl

no-edges : ∀ k S v → cl k [] S v ≡ S v
no-edges zero    S v = refl
no-edges (suc k) S v with cl k [] S v | no-edges k S v
... | true  | e = e
... | false | e = e

-- objects a₁ … aₙ are 1 … n
allIn : (Nat → Bool) → Nat → Bool
allIn P zero    = true
allIn P (suc n) = P (suc n) ∧ allIn P n

allIn-mono : ∀ (P Q : Nat → Bool) → (∀ v → T (P v) → T (Q v))
           → ∀ n → T (allIn P n) → T (allIn Q n)
allIn-mono P Q f zero    _ = tt
allIn-mono P Q f (suc n) p =
  ∧-intro (f (suc n) (∧-fst {P (suc n)} p)) (allIn-mono P Q f n (∧-snd {P (suc n)} p))

module Rules⁺ {H : Set} (O : Oracle H) where
  open Oracle O

  -- the data of a head relevant to the rule
  record Head : Set where
    field
      h     : H
      nObj  : Nat            -- objects a₀ … aₙ
      ord   : Nat → Bool     -- aᵢ sent to an `ord` object
      edges : List Edge      -- 1-generators sent to `inv`-marked cells

  open Head

  -- (COH-ord), as in Uniform.OrdCoh, with allOrd = every a₁ … aₙ ord
  accept : Head → Bool
  accept x = scU (h x) ∨ (allIn (ord x) (nObj x) ∧ scG (h x))

  -- (COH-ord⁺) at k rounds of closure
  accept⁺ : Nat → Head → Bool
  accept⁺ k x =
    scU (h x) ∨ (allIn (cl k (edges x) (ord x)) (nObj x) ∧ scG (h x))

  ord⇒ord⁺ : ∀ k x → T (accept x) → T (accept⁺ k x)
  ord⇒ord⁺ k x =
    ∨-elim ∨-inl
      (λ p → ∨-inr {scU (h x)}
        (∧-intro
          (allIn-mono (ord x) (cl k (edges x) (ord x))
             (cl-base k (edges x) (ord x)) (nObj x)
             (∧-fst {allIn (ord x) (nObj x)} p))
          (∧-snd {allIn (ord x) (nObj x)} p)))

  rounds-mono : ∀ k x → T (accept⁺ k x) → T (accept⁺ (suc k) x)
  rounds-mono k x =
    ∨-elim ∨-inl
      (λ p → ∨-inr {scU (h x)}
        (∧-intro
          (allIn-mono (cl k (edges x) (ord x)) (cl (suc k) (edges x) (ord x))
             (cl-step k (edges x) (ord x)) (nObj x)
             (∧-fst {allIn (cl k (edges x) (ord x)) (nObj x)} p))
          (∧-snd {allIn (cl k (edges x) (ord x)) (nObj x)} p)))

  no-edges-same : ∀ k x → edges x ≡ [] → accept⁺ k x ≡ accept x
  no-edges-same k x e =
    cong (λ b → scU (h x) ∨ (b ∧ scG (h x))) (allIn-ext (nObj x))
    where
      allIn-ext : ∀ n → allIn (cl k (edges x) (ord x)) n ≡ allIn (ord x) n
      allIn-ext zero    = refl
      allIn-ext (suc n) =
        cong₂ _∧_ (trans (cong (λ es → cl k es (ord x) (suc n)) e)
                         (no-edges k (ord x) (suc n)))
                  (allIn-ext n)

  within-two-tier⁺ : ∀ k x → T (accept⁺ k x) → T (scG (h x))
  within-two-tier⁺ k x =
    ∨-elim (incl (h x))
      (λ p → ∧-snd {allIn (cl k (edges x) (ord x)) (nObj x)} p)

------------------------------------------------------------------------
-- Part 2. The semantic step.

-- (r4 Part B §1.)  Right fixed action R by an invertible 1-cell p, with
-- R′ the action of p⁻.  Only R′ ∘ R = id and "R′ preserves identities"
-- are needed (the field R-id, and R ∘ R′ = id, which also hold, are not
-- used), so the record assumes less than r4 Part B §1 provides.  Then z
-- is an identity iff R z is.
record FixedAction (X Y : Set) (IdX : X → Set) (IdY : Y → Set) : Set where
  field
    R    : X → Y
    R′   : Y → X
    R′R  : ∀ z → R′ (R z) ≡ z
    R-id  : ∀ z → IdX z → IdY (R z)
    R′-id : ∀ w → IdY w → IdX (R′ w)

reflect-id : ∀ {X Y IdX IdY} (F : FixedAction X Y IdX IdY) z →
             IdY (FixedAction.R F z) → IdX z
reflect-id {IdX = IdX} F z p =
  subst IdX (FixedAction.R′R F z) (FixedAction.R′-id F _ p)

-- Membership of an edge in the list of marked edges.
data _∈E_ (e : Edge) : List Edge → Set where
  here  : ∀ {es} → e ∈E (e ∷ es)
  there : ∀ {e′ es} → e ∈E es → e ∈E (e′ ∷ es)

-- Letter-level strict model of a head: for each object aᵢ the inner
-- letters landing in (the image of) aᵢ, on every input, and the
-- property of being an identity.  For each marked edge (x , y) the model
-- has an invertible 1-cell p, and right fixed action by p (resp. p⁻)
-- sends inner letters at x to inner letters at y (resp. back); that is
-- the hypothesis pad-inner of the header, packaged with the cancellation
-- laws as two FixedAction records.
record Letters (es : List Edge) : Set₁ where
  field
    Let   : Nat → Set
    IsId  : ∀ {v} → Let v → Set
    padXY : ∀ {x y} → (x , y) ∈E es → FixedAction (Let x) (Let y) IsId IsId
    padYX : ∀ {x y} → (x , y) ∈E es → FixedAction (Let y) (Let x) IsId IsId

  -- the `ord` reading at an object: every inner letter landing there is
  -- an identity
  Kill : Nat → Set
  Kill v = ∀ (ℓ : Let v) → IsId ℓ

  kill-back : ∀ {x y} → (x , y) ∈E es → Kill y → Kill x
  kill-back m ky ℓ = reflect-id (padXY m) ℓ (ky _)

  kill-fwd : ∀ {x y} → (x , y) ∈E es → Kill x → Kill y
  kill-fwd m kx ℓ = reflect-id (padYX m) ℓ (kx _)

  nbr-sound : ∀ (S : Nat → Bool) → (∀ w → T (S w) → Kill w)
            → ∀ es′ → (∀ {e} → e ∈E es′ → e ∈E es)
            → ∀ v → T (nbr S es′ v) → Kill v
  nbr-sound S kS [] sub v ()
  nbr-sound S kS ((x , y) ∷ rest) sub v p =
    ∨-elim
      (∨-elim
        (λ q → subst Kill (sym (eqN-≡ v x (∧-fst {eqN v x} q)))
                 (kill-back (sub here) (kS y (∧-snd {eqN v x} q))))
        (λ q → subst Kill (sym (eqN-≡ v y (∧-fst {eqN v y} q)))
                 (kill-fwd (sub here) (kS x (∧-snd {eqN v y} q)))))
      (nbr-sound S kS rest (λ m → sub (there m)) v)
      p

  -- (COH-ord⁺)'s semantic step: Kill on O gives Kill on cl k O, every k.
  cl-sound : ∀ (S : Nat → Bool) → (∀ w → T (S w) → Kill w)
           → ∀ k v → T (cl k es S v) → Kill v
  cl-sound S kS zero    v p = kS v p
  cl-sound S kS (suc k) v p =
    ∨-elim (cl-sound S kS k v)
           (nbr-sound (cl k es S) (cl-sound S kS k) es (λ m → m) v)
           p

------------------------------------------------------------------------
-- Example.  Objects a₀ a₁ a₂, a₂ `ord`, the 1-generator a₁ → a₂ marked
-- `inv`.  (COH-ord) needs a₁ and a₂ ord; (COH-ord⁺) accepts after one
-- round, since a₁ is joined to a₂.

private
  ord₂ : Nat → Bool
  ord₂ v = eqN v 2

  ex-ord : allIn ord₂ 2 ≡ false
  ex-ord = refl

  ex-ord⁺ : allIn (cl 1 ((1 , 2) ∷ []) ord₂) 2 ≡ true
  ex-ord⁺ = refl
