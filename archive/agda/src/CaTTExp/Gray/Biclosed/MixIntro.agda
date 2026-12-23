------------------------------------------------------------------------
-- The witnessed introduction (MIX-intro) of the gap mark and the
-- derivations it gives (ledger S53; notes/no-go-reexamined.md §1.6),
-- over an abstract interface, in the style of Locality/GrpdIntro.agda.
--
-- Interface (`Iface`): objects; binary multimaps (A, W ▸ Z) (`MM`);
-- the generic data of the rule: lax 1-cells a : (X, ⟦D¹⟧ ▸ A)
-- (`CL X A`) and oplax 1-cells b : (⟦D¹⟧, Y ▸ W) (`CR Y W`), with
-- invertibility `Inv1`; 2-cells at a time slot (X, ⟦D²⟧, Y ▸ Z)
-- (`C2 X Y Z`) with invertibility `Inv2`; the generic square
-- sq m a b : C2 X Y Z (n = m ∘ (a, b) restricted along σ_□); the
-- (OBJ-k) reading at a time slot in any gap for grpd_1 (1-cells) and
-- grpd_2 (2-cells); the Gray functoriality fact used by the source
-- clause (an invertible a or b makes the square invertible); cuts into
-- each slot and into the output, with the fact that the square of a
-- cut is (the image of) the square at the composite datum.
--
-- The mark (`MixRule`): an abstract predicate `Mix m` with
--   intro : (∀ X Y a b → Inv2 (sq m a b)) → Mix m     ((MIX-intro))
--   use   : Mix m → ∀ X Y a b → Inv2 (sq m a b)       (exactness)
-- These are HYPOTHESES.  Their soundness in Cat_ω is the paper sketch of
-- §1.6: intro by two-sided Lemma L and the collapses q_{k,1}, q_{1,k};
-- use (exactness) by C1′.  Neither is proved here.
-- PROVED from them:
--   * target clause at p = q = 1 (Z grpd_2 ⟹ every m marked)  (target₁₁)
--   * source clause, either side (A or W grpd_1 ⟹ marked)     (sourceL, sourceR)
--   * closure under cuts into A, into W, and into the output   (cut-A, cut-W, cut-Z)
--   * the mark is equivalent to the generic premise           (mix⇔prem)
-- The graded target clause at higher (p, q) is NOT derived (note §1.6:
-- it uses linv_p through Theorem 1.3 and stays a clause).
-- sq-invL / sq-invR are FIELDS: "an invertible edge makes the square
-- invertible", for every m.  In Cat_ω this holds because an invertible
-- a factors through X ⊗ ! (completeness), so the square factors through
-- σ₂.  In the kernel it is the CONSEQUENCE of the generic square's
-- pasting and identity laws, which are needed as L coherences (check
-- §4.5, P4).  Neither the fields nor those laws are derived here.
-- (Wording corrected by the independent honesty review, 2026-12-15.)
-- Scope: binary multimaps with L, R curried away, single gaps (blocks
-- reduce to this by the pair row, not encoded), 1-truncated bookkeeping
-- (cells and invertibility predicates, no coherence).
-- `NonVacuous` gives a model with a multimap that is not marked.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.MixIntro where

open import CaTTExp.Prelude

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

record Iface : Set₁ where
  field
    Ob   : Set
    MM   : Ob → Ob → Ob → Set
    CL   : Ob → Ob → Set          -- a : (X, ⟦D¹⟧ ▸ A)
    CR   : Ob → Ob → Set          -- b : (⟦D¹⟧, Y ▸ W)
    C2   : Ob → Ob → Ob → Set     -- (X, ⟦D²⟧, Y ▸ Z)
    Inv1L : ∀ {X A} → CL X A → Set
    Inv1R : ∀ {Y W} → CR Y W → Set
    Inv2  : ∀ {X Y Z} → C2 X Y Z → Set
    sq    : ∀ {A W Z X Y} → MM A W Z → CL X A → CR Y W → C2 X Y Z
    -- h-levels and (OBJ-k) at a time slot in any gap
    Grpd1 : Ob → Set
    Grpd2 : Ob → Set
    objL  : ∀ {X A} → Grpd1 A → (a : CL X A) → Inv1L a
    objR  : ∀ {Y W} → Grpd1 W → (b : CR Y W) → Inv1R b
    obj2  : ∀ {X Y Z} → Grpd2 Z → (c : C2 X Y Z) → Inv2 c
    -- Gray functoriality: the square at an invertible edge is invertible
    sq-invL : ∀ {A W Z X Y} (m : MM A W Z) {a : CL X A} (b : CR Y W) →
              Inv1L a → Inv2 (sq m a b)
    sq-invR : ∀ {A W Z X Y} (m : MM A W Z) (a : CL X A) {b : CR Y W} →
              Inv1R b → Inv2 (sq m a b)
    -- maps, and cuts into each position
    Map   : Ob → Ob → Set
    _∘L_  : ∀ {X A′ A} → Map A′ A → CL X A′ → CL X A
    _∘R_  : ∀ {Y W′ W} → Map W′ W → CR Y W′ → CR Y W
    cutA  : ∀ {A′ A W Z} → MM A W Z → Map A′ A → MM A′ W Z
    cutW  : ∀ {A W′ W Z} → MM A W Z → Map W′ W → MM A W′ Z
    cutZ  : ∀ {A W Z Z′} → Map Z Z′ → MM A W Z → MM A W Z′
    -- the square of a cut is the square at the composite datum
    -- (cutA, cutW), or its image under a functor (cutZ); functors
    -- preserve invertible cells
    sq-cutA : ∀ {A′ A W Z X Y} (m : MM A W Z) (f : Map A′ A) (a : CL X A′) (b : CR Y W) →
              Inv2 (sq m (f ∘L a) b) → Inv2 (sq (cutA m f) a b)
    sq-cutW : ∀ {A W′ W Z X Y} (m : MM A W Z) (g : Map W′ W) (a : CL X A) (b : CR Y W′) →
              Inv2 (sq m a (g ∘R b)) → Inv2 (sq (cutW m g) a b)
    sq-cutZ : ∀ {A W Z Z′ X Y} (h : Map Z Z′) (m : MM A W Z) (a : CL X A) (b : CR Y W) →
              Inv2 (sq m a b) → Inv2 (sq (cutZ h m) a b)

module _ (𝕀 : Iface) where
  open Iface 𝕀

  -- the premise of (MIX-intro): inverse data for the generic square
  Prem : ∀ {A W Z} → MM A W Z → Set
  Prem {A} {W} m = ∀ {X Y} (a : CL X A) (b : CR Y W) → Inv2 (sq m a b)

  record MixRule : Set₁ where
    field
      Mix   : ∀ {A W Z} → MM A W Z → Set
      intro : ∀ {A W Z} {m : MM A W Z} → Prem m → Mix m
      use   : ∀ {A W Z} {m : MM A W Z} → Mix m → Prem m

  module Derived (ℝ : MixRule) where
    open MixRule ℝ

    mix⇔prem : ∀ {A W Z} (m : MM A W Z) → (Mix m → Prem m) × (Prem m → Mix m)
    mix⇔prem m = use , intro

    -- target clause at p = q = 1
    target₁₁ : ∀ {A W Z} → Grpd2 Z → (m : MM A W Z) → Mix m
    target₁₁ gz m = intro λ a b → obj2 gz (sq m a b)

    -- source clause, both sides
    sourceL : ∀ {A W Z} → Grpd1 A → (m : MM A W Z) → Mix m
    sourceL ga m = intro λ a b → sq-invL m b (objL ga a)

    sourceR : ∀ {A W Z} → Grpd1 W → (m : MM A W Z) → Mix m
    sourceR gw m = intro λ a b → sq-invR m a (objR gw b)

    -- closure under cuts, from exactness
    cut-A : ∀ {A′ A W Z} {m : MM A W Z} → Mix m → (f : Map A′ A) → Mix (cutA m f)
    cut-A {m = m} mm f = intro λ a b → sq-cutA m f a b (use mm (f ∘L a) b)

    cut-W : ∀ {A W′ W Z} {m : MM A W Z} → Mix m → (g : Map W′ W) → Mix (cutW m g)
    cut-W {m = m} mm g = intro λ a b → sq-cutW m g a b (use mm a (g ∘R b))

    cut-Z : ∀ {A W Z Z′} {m : MM A W Z} → Mix m → (h : Map Z Z′) → Mix (cutZ h m)
    cut-Z {m = m} mm h = intro λ a b → sq-cutZ h m a b (use mm a b)

------------------------------------------------------------------------
-- Non-vacuity.  Objects are h-levels n (n ≤ 1: grpd_1, n ≤ 2: grpd_2).
-- A cell carries a Bool "invertible", forced true when its target's
-- level makes it so.  A multimap carries a Bool "inverts the mixed
-- cells", forced true at grpd_2 targets.  The square is invertible iff
-- the multimap's tag or one of its edges is.  Mix m holds iff m's tag
-- is true or a source is grpd_1.  The model satisfies MixRule, and the
-- multimap with tag false between level-5 objects is not marked.
------------------------------------------------------------------------
module NonVacuous where
  _≤_ : Nat → Nat → Set
  zero  ≤ _     = ⊤
  suc m ≤ zero  = ⊥
  suc m ≤ suc n = m ≤ n

  ≤? : ∀ m n → (m ≤ n) ⊎ (¬ (m ≤ n))
  ≤? zero    n       = inl tt
  ≤? (suc m) zero    = inr λ ()
  ≤? (suc m) (suc n) = ≤? m n

  lvl : Nat → Nat → Bool
  lvl m n with ≤? m n
  ... | inl _ = true
  ... | inr _ = false

  lvl-T : ∀ {m n} → m ≤ n → T (lvl m n)
  lvl-T {m} {n} p with ≤? m n
  ... | inl _ = tt
  ... | inr q = ⊥-elim′ (q p)
    where
      ⊥-elim′ : ⊥ → T false
      ⊥-elim′ ()

  T-∨l : ∀ a b → T a → T (a ∨ b)
  T-∨l true  b _ = tt
  T-∨l false b ()

  T-∨r : ∀ a b → T b → T (a ∨ b)
  T-∨r true  b _ = tt
  T-∨r false b t = t

  T-∨ff : ∀ a → T (a ∨ (false ∨ false)) → T a
  T-∨ff true  _ = tt
  T-∨ff false ()

  T-∨l-mid : ∀ m d r → T (m ∨ r) → T ((m ∨ d) ∨ r)
  T-∨l-mid true  d r _ = tt
  T-∨l-mid false true  r _ = tt
  T-∨l-mid false false r t = t

  -- m ∨ ((a ∨ d) ∨ b)  ⟹  (m ∨ d) ∨ (a ∨ b)
  cutA-ok : ∀ m d a b → T (m ∨ ((a ∨ d) ∨ b)) → T ((m ∨ d) ∨ (a ∨ b))
  cutA-ok true  d a b _ = tt
  cutA-ok false true a b _ = tt
  cutA-ok false false true b _ = tt
  cutA-ok false false false b t = t

  -- m ∨ (a ∨ (b ∨ d))  ⟹  (m ∨ d) ∨ (a ∨ b)
  cutW-ok : ∀ m d a b → T (m ∨ (a ∨ (b ∨ d))) → T ((m ∨ d) ∨ (a ∨ b))
  cutW-ok true  d a b _ = tt
  cutW-ok false true a b _ = tt
  cutW-ok false false true b _ = tt
  cutW-ok false false false true _ = tt
  cutW-ok false false false false t = t

  -- a Bool forced true at level ≤ k, with phantom indices kept so that
  -- implicit arguments stay inferable
  record Tag (k : Nat) (ps : List Nat) (n : Nat) : Set where
    constructor tag
    field
      b : Bool
      f : n ≤ k → T b
  open Tag

  model : Iface
  model = record
    { Ob = Nat
    ; MM = λ A W Z → Tag 2 (A ∷ W ∷ []) Z
    ; CL = λ X A → Tag 1 (X ∷ []) A
    ; CR = λ Y W → Tag 1 (Y ∷ []) W
    ; C2 = λ X Y Z → Tag 2 (X ∷ Y ∷ []) Z
    ; Inv1L = λ a → T (b a)
    ; Inv1R = λ x → T (b x)
    ; Inv2 = λ c → T (b c)
    ; sq = λ m a x → tag (b m ∨ (b a ∨ b x)) λ z → T-∨l (b m) _ (f m z)
    ; Grpd1 = λ n → n ≤ 1
    ; Grpd2 = λ n → n ≤ 2
    ; objL = λ g a → f a g
    ; objR = λ g x → f x g
    ; obj2 = λ g c → f c g
    ; sq-invL = λ m {a} x t → T-∨r (b m) _ (T-∨l (b a) (b x) t)
    ; sq-invR = λ m a {x} t → T-∨r (b m) _ (T-∨r (b a) (b x) t)
    ; Map = λ _ _ → ⊤
    ; _∘L_ = λ {X} {A′} {A} _ a → tag (b a ∨ lvl A 1) λ g → T-∨r (b a) _ (lvl-T g)
    ; _∘R_ = λ {Y} {W′} {W} _ x → tag (b x ∨ lvl W 1) λ g → T-∨r (b x) _ (lvl-T g)
    ; cutA = λ {A′} {A} {W} {Z} m _ → tag (b m ∨ lvl A 1) λ z → T-∨l (b m) _ (f m z)
    ; cutW = λ {A} {W′} {W} {Z} m _ → tag (b m ∨ lvl W 1) λ z → T-∨l (b m) _ (f m z)
    ; cutZ = λ {A} {W} {Z} {Z′} _ m → tag (b m ∨ lvl Z′ 2) λ z → T-∨r (b m) _ (lvl-T z)
    ; sq-cutA = λ {A′} {A} m _ a x t → cutA-ok (b m) (lvl A 1) (b a) (b x) t
    ; sq-cutW = λ {A} {W′} {W} m _ a x t → cutW-ok (b m) (lvl W 1) (b a) (b x) t
    ; sq-cutZ = λ {A} {W} {Z} {Z′} _ m a x t → T-∨l-mid (b m) (lvl Z′ 2) (b a ∨ b x) t
    }

  open Iface model using (MM)

  -- the semantic mark: tag true, or a source is grpd_1
  Mixᴹ : ∀ {A W Z} → MM A W Z → Set
  Mixᴹ {A} {W} m = T (b m) ⊎ ((A ≤ 1) ⊎ (W ≤ 1))

  no : ∀ {n} → ¬ (n ≤ 1) → n ≤ 1 → T false
  no q p with q p
  ... | ()

  introᴹ : ∀ {A W Z} {m : MM A W Z} → Prem model m → Mixᴹ m
  introᴹ {A} {W} {Z} {m} pr with ≤? A 1 | ≤? W 1
  ... | inl p | _     = inr (inl p)
  ... | inr _ | inl q = inr (inr q)
  ... | inr p | inr q =
    inl (T-∨ff (b m) (pr {zero} {zero} (tag false (no {A} p)) (tag false (no {W} q))))

  useᴹ : ∀ {A W Z} {m : MM A W Z} → Mixᴹ m → Prem model m
  useᴹ {A} {W} {Z} {m} (inl t)       a x = T-∨l (b m) _ t
  useᴹ {A} {W} {Z} {m} (inr (inl p)) a x = T-∨r (b m) _ (T-∨l (b a) (b x) (f a p))
  useᴹ {A} {W} {Z} {m} (inr (inr q)) a x = T-∨r (b m) _ (T-∨r (b a) (b x) (f x q))

  rule : MixRule model
  rule = record { Mix = λ {A} {W} {Z} m → Mixᴹ {A} {W} {Z} m
                ; intro = λ {A} {W} {Z} {m} → introᴹ {A} {W} {Z} {m}
                ; use = λ {A} {W} {Z} {m} → useᴹ {A} {W} {Z} {m} }

  five : Nat
  five = suc (suc (suc (suc (suc zero))))

  -- a multimap between level-5 objects that is not marked
  m₀ : MM five five five
  m₀ = tag false λ ()

  not-marked : ¬ Mixᴹ {five} {five} {five} m₀
  not-marked (inl ())
  not-marked (inr (inl ()))
  not-marked (inr (inr ()))
