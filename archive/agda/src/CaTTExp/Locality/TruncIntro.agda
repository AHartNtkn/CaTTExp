------------------------------------------------------------------------
-- (TRUNC-intro) and (T-lim) with cone cells, over an interface with
-- transfor entries; plus the i = 1 instance of the free-to-based
-- null-homotopy step of the soundness argument for (TRUNC-intro).  (notes/grpd-locality.md §9; ledger
-- S51(d)(3))
--
-- Interface (`Iface`), extending GrpdIntro's (an abstract interface of
-- cells with entries, not built on LaxInvertible's Strict2: the entry
-- lemma is assumed, not derived from 2-categorical structure): cells of level m of
-- 𝒦(X, C), invertibility, parallel pairs of level m and "has an
-- invertible filler"; ⊤; and the lax limit L of one arrow g : D₀ → D₁
-- (the lax arrow object / lax comma, the basic lax limit with a cone
-- cell).  A cell c of level m into L has ENTRIES: vertex cells at
-- D₀, D₁ of level m and a cone-cell entry at D₁ of level m + 1 (a
-- 1-generator raises the level by one).  The transfor entry lemma
-- (notes/vestigial-review.md §8.2) is assumed as the fields
-- `lim-inv` / `lim-fill`: a cell (pair) into L whose entries are
-- invertible (filled) is invertible (filled).
-- Rules assumed (HYPOTHESES, the adopted rules of spec §3.9):
--   grpd: use (OBJ-k) and intro (GRPD-intro);
--   trunc: use (T-fill, every level ≥ n + 1), the entailment
--   tgrpd : trunc n ⇒ grpd_{n+1} (spec §3.2), and intro (TRUNC-intro:
--   grpd_{n+1} plus fillers at the single level n + 1, generic X).
-- Only n ≥ 0 is encoded; the spec's n = −1 case (first premise grpd_1,
-- fillers for level-0 pairs) is not.
-- lim-inv, lim-fill, ⊤-inv, ⊤-fill and grpd are also assumed at level 0;
-- the entry lemma covers positive hom degree only and spec grpd_k has
-- k ≥ 1 (a harmless extra, as in GrpdIntro).
-- pκ p is a function of p alone: exact for the strict (kill) reading;
-- in the filler reading the cone-entry pair depends on the chosen
-- vertex fillers.  The derivations are unaffected, since tuse fills
-- every pair at that level.
-- PROVED from them: (T-lim) at the lax arrow object for grpd_k and
-- for trunc n.  These use the use rules at level k + 1 (n + 2) for
-- the cone-cell entry, which is the higher-level part of (T-lim)
-- that GrpdIntro's binary products did not exercise.  Also (T-unit)
-- and cumulativity for trunc.
-- Soundness core (section "free vs based"): in a groupoid, a loop that
-- is freely homotopic to an identity loop is the identity.  This is
-- the i = 1 case of the free-vs-based step of §9.3′ Q2, at the
-- 1-truncated level; the higher-i case (π₁ acts trivially on the
-- trivial class) and the realization step are NOT formalized.
-- `NonVacuous` gives a model with a non-invertible cell.  No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.TruncIntro where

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

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

record Iface : Set₁ where
  field
    Ob   : Set
    Cell : Ob → Ob → Nat → Set
    Inv  : ∀ {X C m} → Cell X C m → Set
    Par  : Ob → Ob → Nat → Set              -- parallel pairs of level m
    Fill : ∀ {X C m} → Par X C m → Set      -- has an invertible filler
    -- terminal object (from ⊤'s uni)
    ⊤o     : Ob
    ⊤-inv  : ∀ {X m} (c : Cell X ⊤o m) → Inv c
    ⊤-fill : ∀ {X m} (p : Par X ⊤o m) → Fill p
    -- the lax arrow object of g : D₀ → D₁, with entries
    L      : Ob → Ob → Ob                    -- L D₀ D₁ (g implicit)
    e₀     : ∀ {X D₀ D₁ m} → Cell X (L D₀ D₁) m → Cell X D₀ m
    e₁     : ∀ {X D₀ D₁ m} → Cell X (L D₀ D₁) m → Cell X D₁ m
    eκ     : ∀ {X D₀ D₁ m} → Cell X (L D₀ D₁) m → Cell X D₁ (suc m)
    lim-inv : ∀ {X D₀ D₁ m} (c : Cell X (L D₀ D₁) m) →
              Inv (e₀ c) → Inv (e₁ c) → Inv (eκ c) → Inv c
    p₀     : ∀ {X D₀ D₁ m} → Par X (L D₀ D₁) m → Par X D₀ m
    p₁     : ∀ {X D₀ D₁ m} → Par X (L D₀ D₁) m → Par X D₁ m
    pκ     : ∀ {X D₀ D₁ m} → Par X (L D₀ D₁) m → Par X D₁ (suc m)
    lim-fill : ∀ {X D₀ D₁ m} (p : Par X (L D₀ D₁) m) →
               Fill (p₀ p) → Fill (p₁ p) → Fill (pκ p) → Fill p

module Rules (𝕀 : Iface) where
  open Iface 𝕀

  record GrpdRule : Set₁ where
    field
      grpd  : Ob → Nat → Set
      use   : ∀ {C k} → grpd C k → ∀ {X m} → k ≤ m → (c : Cell X C m) → Inv c
      intro : ∀ {C k} → (∀ {X} (c : Cell X C k) → Inv c) → grpd C k

  record TruncRule (G : GrpdRule) : Set₁ where
    open GrpdRule G
    field
      trunc  : Ob → Nat → Set                  -- trunc C n stands for n (n ≥ 0)
      tgrpd  : ∀ {C n} → trunc C n → grpd C (suc n)
      tuse   : ∀ {C n} → trunc C n → ∀ {X m} → suc n ≤ m → (p : Par X C m) → Fill p
      tintro : ∀ {C n} → grpd C (suc n) → (∀ {X} (p : Par X C (suc n)) → Fill p) → trunc C n

  module Derived (G : GrpdRule) (T : TruncRule G) where
    open GrpdRule G
    open TruncRule T

    -- (T-lim) at the lax arrow object, grpd_k: the cone-cell entry is a
    -- level k+1 cell, handled by (OBJ-k) at level k+1
    T-lim-grpd : ∀ {D₀ D₁ k} → grpd D₀ k → grpd D₁ k → grpd (L D₀ D₁) k
    T-lim-grpd g0 g1 = intro λ c →
      lim-inv c (use g0 ≤-refl (e₀ c)) (use g1 ≤-refl (e₁ c)) (use g1 (≤-step ≤-refl) (eκ c))

    -- (T-lim) at the lax arrow object, trunc n
    T-lim-trunc : ∀ {D₀ D₁ n} → trunc D₀ n → trunc D₁ n → trunc (L D₀ D₁) n
    T-lim-trunc t0 t1 =
      tintro (T-lim-grpd (tgrpd t0) (tgrpd t1))
             λ p → lim-fill p (tuse t0 ≤-refl (p₀ p)) (tuse t1 ≤-refl (p₁ p))
                              (tuse t1 (≤-step ≤-refl) (pκ p))

    -- (T-unit) for trunc
    T-unit-trunc : ∀ n → trunc ⊤o n
    T-unit-trunc n = tintro (intro ⊤-inv) ⊤-fill

    -- cumulativity trunc n ⇒ trunc n′
    cum-grpd : ∀ {C k k′} → k ≤ k′ → grpd C k → grpd C k′
    cum-grpd p gc = intro λ c → use gc p c

    cum-trunc : ∀ {C n n′} → n ≤ n′ → trunc C n → trunc C n′
    cum-trunc p tc = tintro (cum-grpd (s≤s p) (tgrpd tc)) λ q → tuse tc (s≤s p) q

------------------------------------------------------------------------
-- free vs based, at the groupoid level (i = 1 case of §9.3′ Q2)

record Groupoid : Set₁ where
  infixr 9 _∘_
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    id   : ∀ {x} → Hom x x
    _∘_  : ∀ {x y z} → Hom y z → Hom x y → Hom x z
    inv  : ∀ {x y} → Hom x y → Hom y x
    idl  : ∀ {x y} (f : Hom x y) → id ∘ f ≡ f
    idr  : ∀ {x y} (f : Hom x y) → f ∘ id ≡ f
    ass  : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x) → h ∘ (g ∘ f) ≡ (h ∘ g) ∘ f
    invl : ∀ {x y} (f : Hom x y) → inv f ∘ f ≡ id

module FreeBased (𝔾 : Groupoid) where
  open Groupoid 𝔾

  -- a free homotopy from the loop γ at x to the identity loop at y is a
  -- path δ : x → y with δ ∘ γ = id ∘ δ (the naturality square)
  freely-null⇒null : ∀ {x y} (γ : Hom x x) (δ : Hom x y) → δ ∘ γ ≡ id ∘ δ → γ ≡ id
  freely-null⇒null γ δ sq =
    trans (sym (idl γ))
    (trans (cong (_∘ γ) (sym (invl δ)))
    (trans (sym (ass (inv δ) δ γ))
    (trans (cong (inv δ ∘_) (trans sq (idl δ)))
           (invl δ))))

------------------------------------------------------------------------
-- non-vacuity: a model of Iface with GrpdRule and TruncRule and a
-- non-invertible cell (Ob = Nat, one cell/pair per level, Inv and Fill
-- at (C, m) are C ≤ m, ⊤ = 0, L = max; grpd C k := C ≤ k,
-- trunc C n := C ≤ suc n)
module NonVacuous where
  mx : Nat → Nat → Nat
  mx zero n = n
  mx (suc m) zero = suc m
  mx (suc m) (suc n) = suc (mx m n)

  mx-lub : ∀ {a b c} → a ≤ c → b ≤ c → mx a b ≤ c
  mx-lub {zero} p q = q
  mx-lub {suc a} {zero} p q = p
  mx-lub {suc a} {suc b} (s≤s p) (s≤s q) = s≤s (mx-lub p q)

  model : Iface
  model = record
    { Ob = Nat ; Cell = λ _ _ _ → ⊤ ; Inv = λ {X} {C} {m} _ → C ≤ m
    ; Par = λ _ _ _ → ⊤ ; Fill = λ {X} {C} {m} _ → C ≤ m
    ; ⊤o = zero ; ⊤-inv = λ _ → z≤n ; ⊤-fill = λ _ → z≤n
    ; L = mx ; e₀ = λ _ → tt ; e₁ = λ _ → tt ; eκ = λ _ → tt
    ; lim-inv = λ _ p q _ → mx-lub p q
    ; p₀ = λ _ → tt ; p₁ = λ _ → tt ; pκ = λ _ → tt
    ; lim-fill = λ _ p q _ → mx-lub p q }

  open Rules model

  G : GrpdRule
  G = record { grpd = λ C k → C ≤ k ; use = λ gc km _ → ≤-trans gc km
             ; intro = λ pr → pr {zero} tt }

  TR : TruncRule G
  TR = record { trunc = λ C n → C ≤ suc n ; tgrpd = λ t → t
             ; tuse = λ t nm _ → ≤-trans t nm ; tintro = λ g _ → g }

  not-inv : ¬ (Iface.Inv model {zero} {suc zero} {zero} tt)
  not-inv ()
