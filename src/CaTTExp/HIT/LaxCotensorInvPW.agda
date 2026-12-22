------------------------------------------------------------------------
-- Condition (PW) of spec §9.3, the `inv` case: the counterexample of
-- notes/reviews/spec-collapse-audit-2026-12-22.md §2 (D2), at the level
-- of the strict Gray tensor BN ⊗ D¹.
--
-- Δ = (X, p : ⊤ → X, r : const_p ⇒ const_p : X/K → X, inv), K = BN,
-- where maps W → X/K are maps W ⊗ K → X. Model A = (K ⊗ D¹) ⊔ BZ with
-- p in BZ. An `inv` cell r is a function from the components of A/K to
-- Aut(p) = ℤ. The counterexample needs the two ends i₀, i₁ : K → K ⊗ D¹
-- to lie in different components of A/K; a pointwise r′ at the point
-- K ⊗ D¹ → A of (A/D¹)/K would force r(i₀) = r(i₁).
--
-- K ⊗ D¹ as a 2-category: objects 0, 1; generating arrows the loops
-- a = l₀ : 0 → 0, b = l₁ : 1 → 1 and h : 0 → 1; one generating 2-cell
-- h ; b ⇒ a ; h (Steiner's sign rule: ∂⁻(e ⊗ e) = o₀ ⊗ e + e ⊗ o₁,
-- read with K first). Paths 0 → 0 are aʲ, 1 → 1 are bⁱ, 0 → 1 are
-- aʲ h bⁱ, and none go 1 → 0. 2-cells of the free 2-category are
-- composites of whiskered generators, so a 2-cell u ⇒ v exists only if
-- v is reachable from u by rewriting h b ↦ a h in context (`Star`).
--
-- Objects of A/K in the K ⊗ D¹ component are pairs (object, loop). An
-- arrow (x, w) → (x′, w′) is a map D¹ ⊗ K → A: an arrow f : x → x′
-- and a 2-cell w ; f ⇒ f ; w′ (same sign rule, D¹ first).
--
-- Checked here (the "two components" step of D2):
--   * `count-mono`: rewriting never lowers the number of a's.
--   * `no-out-to-1`: no arrow from i₀ = (0, a) to any (1, bᵐ); in
--     particular none to i₁ = (1, b).
--   * `out-to-0`, `in-from-0`: an arrow from i₀ to (0, aᵐ), or into i₀
--     from (0, aᵐ), has m = 1, i.e. its other end is i₀ itself.
-- No path goes 1 → 0, so there are no arrows into i₀ from objects at 1,
-- and none between the K ⊗ D¹ and BZ components of the coproduct.
-- Hence (paper step, from the four lemmas and the cited facts below;
-- no single Agda term states it) the component of i₀ is {i₀},
-- separate from i₁.
--
-- Scope and honesty notes.
--   * Cited, not formalized: the presentation of BN ⊗ D¹ (generators
--     and the single 2-cell) and of D¹ ⊗ BN; the normal forms of its
--     paths (aʲ, bⁱ, aʲ h bⁱ, none 1 → 0); that a strict functor
--     D¹ ⊗ K → A is f, w, w′ and one 2-cell w ; f ⇒ f ; w′; that 2-cells
--     of a free 2-category are rewrite chains; and that the coproduct's
--     summands are not connected. Only the combinatorics is checked.
--   * The orientation is load-bearing. With arrows of A/K read as maps
--     K ⊗ D¹ → A, the cell would be f ; w′ ⇒ w ; f, and f = h with the
--     generator h ; b ⇒ a ; h would give an arrow i₀ → i₁. The audit's
--     definition (maps W → X/K are W ⊗ K → X, so W = D¹ comes first)
--     fixes the orientation used here.
--   * Strict models only; arrows of A/K are read at the 2-category
--     level (no higher cells are needed: the claim is about existence
--     of an arrow, which needs a 2-cell).
--   * The rest of the argument (r on components, the pointwise model's
--     ends being the model-morphism faces) is the audit's paper
--     argument. No kernel rule is affected: (PW) is a side condition
--     of derived clauses only.
------------------------------------------------------------------------
module CaTTExp.HIT.LaxCotensorInvPW where

open import CaTTExp.Prelude

data G : Set where
  a h b : G

Word : Set
Word = List G

pow : G → Nat → Word
pow g zero    = []
pow g (suc n) = g ∷ pow g n

-- One rewrite h b ↦ a h, in any context.
data Step : Word → Word → Set where
  here : ∀ {w} → Step (h ∷ b ∷ w) (a ∷ h ∷ w)
  there : ∀ {g u v} → Step u v → Step (g ∷ u) (g ∷ v)

data Star : Word → Word → Set where
  done : ∀ {u} → Star u u
  step : ∀ {u v w} → Step u v → Star v w → Star u w

countA : Word → Nat
countA []      = zero
countA (a ∷ w) = suc (countA w)
countA (_ ∷ w) = countA w

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n       _         = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

suc-≰ : ∀ n → ¬ (suc n ≤ n)
suc-≰ zero    ()
suc-≰ (suc n) (s≤s p) = suc-≰ n p

step-mono : ∀ {u v} → Step u v → countA u ≤ countA v
step-mono {_ ∷ b ∷ w} here = ≤-step (≤-refl (countA w))
step-mono (there {a} s) = s≤s (step-mono s)
step-mono (there {h} s) = step-mono s
step-mono (there {b} s) = step-mono s

count-mono : ∀ {u v} → Star u v → countA u ≤ countA v
count-mono done       = ≤-refl _
count-mono (step s r) = ≤-trans (step-mono s) (count-mono r)

-- Words without h admit no rewrite.
noH : Word → Set
noH []      = ⊤
noH (h ∷ _) = ⊥
noH (_ ∷ w) = noH w

step-noH : ∀ {u v} → noH u → ¬ Step u v
step-noH () here
step-noH {a ∷ _} nh (there s) = step-noH nh s
step-noH {h ∷ _} () (there s)
step-noH {b ∷ _} nh (there s) = step-noH nh s

star-noH : ∀ {u v} → noH u → Star u v → u ≡ v
star-noH nh done         = refl
star-noH nh (step s _)   = ⊥-elim (step-noH nh s)

countA-pow-a : ∀ n → countA (pow a n) ≡ n
countA-pow-a zero    = refl
countA-pow-a (suc n) = cong suc (countA-pow-a n)

countA-pow-b : ∀ n → countA (pow b n) ≡ zero
countA-pow-b zero    = refl
countA-pow-b (suc n) = countA-pow-b n

countA-++ : ∀ u v → countA (u ++ v) ≡ countA u + countA v
countA-++ []      v = refl
countA-++ (a ∷ u) v = cong suc (countA-++ u v)
countA-++ (h ∷ u) v = countA-++ u v
countA-++ (b ∷ u) v = countA-++ u v

noH-pow-a : ∀ n → noH (pow a n)
noH-pow-a zero    = tt
noH-pow-a (suc n) = noH-pow-a n

noH-++ : ∀ u v → noH u → noH v → noH (u ++ v)
noH-++ []      v _  nv = nv
noH-++ (a ∷ u) v nu nv = noH-++ u v nu nv
noH-++ (h ∷ u) v () nv
noH-++ (b ∷ u) v nu nv = noH-++ u v nu nv

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

-- countA (aʲ h bⁱ) = j.
countA-ahb : ∀ j i → countA (pow a j ++ h ∷ pow b i) ≡ j
countA-ahb j i =
  trans (countA-++ (pow a j) (h ∷ pow b i))
        (trans (cong (λ x → x + countA (pow b i)) (countA-pow-a j))
               (trans (cong (j +_) (countA-pow-b i)) (+-zero j)))

-- No arrow i₀ = (0, a) → (1, bᵐ): its 2-cell would be
-- a ; aʲ h bⁱ ⇒ aʲ h bⁱ ; bᵐ, lowering the count of a's.
no-out-to-1 : ∀ j i m →
  ¬ Star (a ∷ (pow a j ++ h ∷ pow b i)) ((pow a j ++ h ∷ pow b i) ++ pow b m)
no-out-to-1 j i m r = suc-≰ j bound
  where
    lhs : countA (a ∷ (pow a j ++ h ∷ pow b i)) ≡ suc j
    lhs = cong suc (countA-ahb j i)
    rhs : countA ((pow a j ++ h ∷ pow b i) ++ pow b m) ≡ j
    rhs = trans (countA-++ (pow a j ++ h ∷ pow b i) (pow b m))
                (trans (cong (λ x → x + countA (pow b m)) (countA-ahb j i))
                       (trans (cong (j +_) (countA-pow-b m)) (+-zero j)))
    bound : suc j ≤ j
    bound = subst₂ _≤_ lhs rhs (count-mono r)
      where
        subst₂ : ∀ {A : Set} (R : A → A → Set) {x x′ y y′} →
                 x ≡ x′ → y ≡ y′ → R x y → R x′ y′
        subst₂ R refl refl p = p

-- In particular there is no arrow i₀ → i₁ = (1, b).
no-i₀→i₁ : ∀ j i →
  ¬ Star (a ∷ (pow a j ++ h ∷ pow b i)) ((pow a j ++ h ∷ pow b i) ++ pow b 1)
no-i₀→i₁ j i = no-out-to-1 j i 1

len : Word → Nat
len []      = zero
len (_ ∷ w) = suc (len w)

len-++ : ∀ u v → len (u ++ v) ≡ len u + len v
len-++ []      v = refl
len-++ (_ ∷ u) v = cong suc (len-++ u v)

len-pow : ∀ g n → len (pow g n) ≡ n
len-pow g zero    = refl
len-pow g (suc n) = cong suc (len-pow g n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-cancelˡ : ∀ j m n → j + m ≡ j + n → m ≡ n
+-cancelˡ zero    m n p = p
+-cancelˡ (suc j) m n p = +-cancelˡ j m n (suc-inj p)
  where
    suc-inj : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
    suc-inj refl = refl

-- An arrow i₀ = (0, a) → (0, aᵐ) is f = aʲ with a cell
-- a ; aʲ ⇒ aʲ ; aᵐ. Words without h do not rewrite, so m = 1.
out-to-0 : ∀ j m → Star (a ∷ pow a j) (pow a j ++ pow a m) → m ≡ 1
out-to-0 j m r = +-cancelˡ j m 1 (sym (trans j1 (trans l (trans (len-++ (pow a j) (pow a m)) (cong₂ _+_ (len-pow a j) (len-pow a m))))))
  where
    eq : a ∷ pow a j ≡ pow a j ++ pow a m
    eq = star-noH (noH-pow-a (suc j)) r
    -- j + 1 ≡ len (a ∷ aʲ)
    j1 : j + 1 ≡ len (a ∷ pow a j)
    j1 = trans (+-suc j zero) (cong suc (trans (+-zero j) (sym (len-pow a j))))
    l : len (a ∷ pow a j) ≡ len (pow a j ++ pow a m)
    l = cong len eq

-- An arrow (0, aᵐ) → i₀ = (0, a) is f = aʲ with a cell
-- aᵐ ; aʲ ⇒ aʲ ; a, so again m = 1.
in-from-0 : ∀ j m → Star (pow a m ++ pow a j) (pow a j ++ pow a 1) → m ≡ 1
in-from-0 j m r = +-cancelˡ j m 1 (trans (comm m j) (trans lenEq refl))
  where
    eq : pow a m ++ pow a j ≡ pow a j ++ pow a 1
    eq = star-noH (noH-++ (pow a m) (pow a j) (noH-pow-a m) (noH-pow-a j)) r
    lenEq : m + j ≡ j + 1
    lenEq = trans (sym (trans (len-++ (pow a m) (pow a j)) (cong₂ _+_ (len-pow a m) (len-pow a j))))
                  (trans (cong len eq)
                         (trans (len-++ (pow a j) (pow a 1)) (cong₂ _+_ (len-pow a j) (len-pow a 1))))
    comm : ∀ x y → y + x ≡ x + y
    comm zero    y = +-zero y
    comm (suc x) y = trans (+-suc y x) (cong suc (comm x y))
