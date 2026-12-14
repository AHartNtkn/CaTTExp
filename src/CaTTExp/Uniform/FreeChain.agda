------------------------------------------------------------------------
-- A chain-table model of the sesquicategory presentation in every
-- degree, and non-degeneracy of FreeAll's ≐ (open-issues S50(d)).
--
-- A cell is read as its table of chains: for each level i and sign b,
-- a chain (multiplicities of generators, Nat → Nat), as in Steiner's
-- ν: an n-cell x has x_i^- , x_i^+ for i < n and its top chain x_n
-- (stored under both signs), and nothing above n. Composition along k
-- copies the levels below k, takes the source of the first and the
-- target of the second at level k, and adds the chains above k
-- (`along`); whiskering is composition with the lower cell read as an
-- identity (`cut`, the table cut off above its dimension); faces cut
-- the table and keep one sign at the new top (`trunc`). Every value is
-- cut at its own dimension, so values are determined by their entries
-- up to their dimension, and the model's equality is pointwise
-- equality of tables.
--
-- `chainModel` is a FreeAll model of `presS` (SigP's sesquicategory
-- operations and equations in every degree, no comparison layer) on
-- the generators of any variable context (all types built from
-- variables), each generator read as its type's boundary table plus
-- itself at the top. By FreeAll.Soundness:
--
--   * gen-distinct: distinct generators of a variable context are not
--     ≐ in F_presS(Γ);
--   * gen-not-id: no generator is ≐ an identity idT k c.
--
-- So ≐ is not degenerate for presS, and Unit is not trivially
-- satisfied at generators. This does not cover presP4ω's comparison
-- layer (the strict reading of the comparison operations would be
-- needed, degree ≤ 4 only).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import Agda.Builtin.String using (String)
import CaTTExp.Uniform.SigP as S
open import CaTTExp.Uniform.FreeAll

module CaTTExp.Uniform.FreeChain where

------------------------------------------------------------------------
-- Booleans and comparisons.

==-refl : ∀ n → (n ==ℕ n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

<-irr : ∀ n → (n <ℕ n) ≡ false
<-irr zero    = refl
<-irr (suc n) = <-irr n

T→≡ : ∀ {b} → T b → b ≡ true
T→≡ {true} _ = refl

data Ord3 (i m : Nat) : Set where
  LT : T (i <ℕ m) → Ord3 i m
  EQ : i ≡ m → Ord3 i m
  GT : T (m <ℕ i) → Ord3 i m

ord3 : ∀ i m → Ord3 i m
ord3 zero    zero    = EQ refl
ord3 zero    (suc m) = LT tt
ord3 (suc i) zero    = GT tt
ord3 (suc i) (suc m) with ord3 i m
... | LT p = LT p
... | EQ e = EQ (cong suc e)
... | GT p = GT p

lt-ne : ∀ i m → T (i <ℕ m) → (i ==ℕ m) ≡ false
lt-ne zero    (suc m) _ = refl
lt-ne (suc i) (suc m) p = lt-ne i m p

gt-nlt : ∀ i m → T (m <ℕ i) → (i <ℕ m) ≡ false
gt-nlt (suc i) zero    _ = refl
gt-nlt (suc i) (suc m) p = gt-nlt i m p

gt-ne : ∀ i m → T (m <ℕ i) → (i ==ℕ m) ≡ false
gt-ne (suc i) zero    _ = refl
gt-ne (suc i) (suc m) p = gt-ne i m p

------------------------------------------------------------------------
-- Tables.

Tab : Set
Tab = Nat → Bool → Nat → Nat

_≗_ : Tab → Tab → Set
A ≗ B = ∀ i b c → A i b c ≡ B i b c

-- cut a table at level m, keeping sign s at the top
trunc : Nat → Bool → Tab → Tab
trunc m s A i b c = if i <ℕ m then A i b c else (if i ==ℕ m then A m s c else 0)

-- cut at level m, the top read from the source sign
cut : Nat → Tab → Tab
cut m = trunc m false

-- composite along k
along : Nat → Tab → Tab → Tab
along k X Y i b c =
  if i <ℕ k then X i b c else (if i ==ℕ k then (if b then Y i b c else X i b c) else (X i b c + Y i b c))

-- evaluation of the three cases at a point
tr-lt : ∀ m s A i b c → T (i <ℕ m) → trunc m s A i b c ≡ A i b c
tr-lt m s A i b c p rewrite T→≡ p = refl
tr-gt : ∀ m s A i b c → T (m <ℕ i) → trunc m s A i b c ≡ 0
tr-gt m s A i b c p rewrite gt-nlt i m p | gt-ne i m p = refl
tr-eq : ∀ m s A b c → trunc m s A m b c ≡ A m s c
tr-eq m s A b c rewrite <-irr m | ==-refl m = refl

al-lt : ∀ k X Y i b c → T (i <ℕ k) → along k X Y i b c ≡ X i b c
al-lt k X Y i b c p rewrite T→≡ p = refl
al-gt : ∀ k X Y i b c → T (k <ℕ i) → along k X Y i b c ≡ X i b c + Y i b c
al-gt k X Y i b c p rewrite gt-nlt i k p | gt-ne i k p = refl
al-eq : ∀ k X Y b c → along k X Y k b c ≡ (if b then Y k b c else X k b c)
al-eq k X Y b c rewrite <-irr k | ==-refl k = refl

-- the operations respect pointwise equality
trunc-≗ : ∀ m s {A B} → A ≗ B → trunc m s A ≗ trunc m s B
trunc-≗ m s {A} {B} e i b c with ord3 i m
... | LT p = trans (tr-lt m s A i b c p) (trans (e i b c) (sym (tr-lt m s B i b c p)))
... | EQ refl = trans (tr-eq m s A b c) (trans (e m s c) (sym (tr-eq m s B b c)))
... | GT p = trans (tr-gt m s A i b c p) (sym (tr-gt m s B i b c p))

along-≗ : ∀ k {X X′ Y Y′} → X ≗ X′ → Y ≗ Y′ → along k X Y ≗ along k X′ Y′
along-≗ k {X} {X′} {Y} {Y′} ex ey i b c with ord3 i k
... | LT p = trans (al-lt k X Y i b c p) (trans (ex i b c) (sym (al-lt k X′ Y′ i b c p)))
... | EQ refl = trans (al-eq k X Y b c) (trans (sel b) (sym (al-eq k X′ Y′ b c)))
  where sel : ∀ b → (if b then Y k b c else X k b c) ≡ (if b then Y′ k b c else X′ k b c)
        sel true  = ey k true c
        sel false = ex k false c
... | GT p = trans (al-gt k X Y i b c p) (trans (cong₂ _+_ (ex i b c) (ey i b c)) (sym (al-gt k X′ Y′ i b c p)))

≗-refl : ∀ {A} → A ≗ A
≗-refl i b c = refl
≗-sym : ∀ {A B} → A ≗ B → B ≗ A
≗-sym e i b c = sym (e i b c)
≗-trans : ∀ {A B C} → A ≗ B → B ≗ C → A ≗ C
≗-trans e f i b c = trans (e i b c) (f i b c)

-- A table is a d-cell table if it is its own cut at d.
record Cell (d : Nat) (A : Tab) : Set where
  constructor cell
  field un : A ≗ cut d A
open Cell public

------------------------------------------------------------------------
-- Interpretation of FreeAll terms, given tables for the generators.

module Eval (genTab : Nat → Nat → Tab) where

  ev : FTm → Tab
  ev (gen d i)       = cut d (genTab d i)
  ev (sF n x)        = trunc (n ∸ 1) false (ev x)
  ev (tF n x)        = trunc (n ∸ 1) true (ev x)
  ev (idT n x)       = cut n (ev x)
  ev (comp n x y)    = cut n (along (n ∸ 1) (ev x) (ev y))
  ev (lft k n x y)   = cut n (along (k ∸ 1) (cut k (ev x)) (ev y))
  ev (rgt k n x y)   = cut n (along (k ∸ 1) (ev x) (cut k (ev y)))
  ev (cmp o x y)     = λ _ _ _ → 0

  -- schema terms, under a valuation of their variables
  evS : (String → Tab) → S.Tm → Tab
  evS ρ (S.v _ x)        = ρ x
  evS ρ (S.sF n x)       = trunc (n ∸ 1) false (evS ρ x)
  evS ρ (S.tF n x)       = trunc (n ∸ 1) true (evS ρ x)
  evS ρ (S.idT n x)      = cut n (evS ρ x)
  evS ρ (S.comp n x y)   = cut n (along (n ∸ 1) (evS ρ x) (evS ρ y))
  evS ρ (S.lft k n x y)  = cut n (along (k ∸ 1) (cut k (evS ρ x)) (evS ρ y))
  evS ρ (S.rgt k n x y)  = cut n (along (k ∸ 1) (evS ρ x) (cut k (evS ρ y)))
  evS ρ (S.cmp o x y)    = λ _ _ _ → 0

  ev-sub : ∀ σ s → ev (sub σ s) ≡ evS (λ x → ev (σ x)) s
  ev-sub σ (S.v _ x)       = refl
  ev-sub σ (S.sF n x)      = cong (trunc (n ∸ 1) false) (ev-sub σ x)
  ev-sub σ (S.tF n x)      = cong (trunc (n ∸ 1) true) (ev-sub σ x)
  ev-sub σ (S.idT n x)     = cong (cut n) (ev-sub σ x)
  ev-sub σ (S.comp n x y)  = cong₂ (λ A B → cut n (along (n ∸ 1) A B)) (ev-sub σ x) (ev-sub σ y)
  ev-sub σ (S.lft k n x y) = cong₂ (λ A B → cut n (along (k ∸ 1) (cut k A) B)) (ev-sub σ x) (ev-sub σ y)
  ev-sub σ (S.rgt k n x y) = cong₂ (λ A B → cut n (along (k ∸ 1) A (cut k B))) (ev-sub σ x) (ev-sub σ y)
  ev-sub σ (S.cmp o x y)   = refl

------------------------------------------------------------------------
-- Arithmetic on comparisons.

<-trans′ : ∀ a b c → T (a <ℕ b) → T (b <ℕ c) → T (a <ℕ c)
<-trans′ zero    (suc b) (suc c) _ _ = tt
<-trans′ (suc a) (suc b) (suc c) p q = <-trans′ a b c p q

<-asym : ∀ a b → T (a <ℕ b) → T (b <ℕ a) → ⊥
<-asym zero    (suc b) _ ()
<-asym (suc a) (suc b) p q = <-asym a b p q

<-irrT : ∀ a → T (a <ℕ a) → ⊥
<-irrT zero    ()
<-irrT (suc a) p = <-irrT a p

-- a ≤ m, written a < suc m
≤-<-trans : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
≤-<-trans zero    b       (suc c) _ _ = tt
≤-<-trans (suc a) (suc b) (suc c) p q = ≤-<-trans a b c p q

<-≤-trans : ∀ a b c → T (a <ℕ b) → T (b <ℕ suc c) → T (a <ℕ c)
<-≤-trans zero    (suc b) (suc c) _ _ = tt
<-≤-trans (suc a) (suc b) (suc c) p q = <-≤-trans a b c p q

------------------------------------------------------------------------
-- Cells: zero above the dimension, one top chain.

Cell-above : ∀ {d A} → Cell d A → ∀ i b c → T (d <ℕ i) → A i b c ≡ 0
Cell-above {d} {A} e i b c p = trans (un e i b c) (tr-gt d false A i b c p)

Cell-flat : ∀ {d A} → Cell d A → ∀ b c → A d b c ≡ A d false c
Cell-flat {d} {A} e b c = trans (un e d b c) (tr-eq d false A b c)

-- a d-cell table is an m-cell table for d ≤ m
Cell-up : ∀ {d m A} → Cell d A → T (d <ℕ suc m) → Cell m A
Cell-up {d} {m} {A} e p = cell (go)
  where
  go : A ≗ cut m A
  go i b c with ord3 i m
  ... | LT q = sym (tr-lt m false A i b c q)
  ... | EQ refl with ord3 d i
  ...   | LT r = trans (Cell-above e i b c r) (trans (sym (Cell-above e i false c r)) (sym (tr-eq i false A b c)))
  ...   | EQ refl = trans (Cell-flat e b c) (sym (tr-eq i false A b c))
  ...   | GT r = ⊥-elim (<-irrT d (≤-<-trans d i d p r))
  go i b c | GT q = trans (Cell-above e i b c (≤-<-trans d m i p q)) (sym (tr-gt m false A i b c q))

Cell-trunc : ∀ m s A → Cell m (trunc m s A)
Cell-trunc m s A = cell go
  where
  go : trunc m s A ≗ cut m (trunc m s A)
  go i b c with ord3 i m
  ... | LT q = sym (tr-lt m false (trunc m s A) i b c q)
  ... | EQ refl = trans (tr-eq i s A b c) (sym (trans (tr-eq i false (trunc i s A) b c) (tr-eq i s A false c)))
  ... | GT q = trans (tr-gt m s A i b c q) (sym (tr-gt m false (trunc m s A) i b c q))

Cell-cut : ∀ m A → Cell m (cut m A)
Cell-cut m A = Cell-trunc m false A

Cell-cut-suc : ∀ m A → Cell (suc m) (cut m A)
Cell-cut-suc m A = Cell-up (Cell-cut m A) (n<sn′ m)
  where n<sn′ : ∀ m → T (m <ℕ suc (suc m))
        n<sn′ zero    = tt
        n<sn′ (suc m) = n<sn′ m

Cell-zero : ∀ d → Cell d (λ _ _ _ → 0)
Cell-zero d = cell go
  where
  go : (λ _ _ _ → 0) ≗ cut d (λ _ _ _ → 0)
  go i b c with ord3 i d
  ... | LT q = sym (tr-lt d false _ i b c q)
  ... | EQ refl = sym (tr-eq i false _ b c)
  ... | GT q = sym (tr-gt d false _ i b c q)

-- cutting a cell at or above its dimension changes nothing
cut-cell : ∀ {d} m {A} → Cell d A → T (d <ℕ suc m) → cut m A ≗ A
cut-cell m e p = ≗-sym (un (Cell-up e p))

-- a composite of cells of dimension ≤ m along κ < m is an m-cell table
Cell-along : ∀ {p q m κ A B} → Cell p A → Cell q B → T (p <ℕ suc m) → T (q <ℕ suc m) → T (κ <ℕ m) →
             Cell m (along κ A B)
Cell-along {p} {q} {m} {κ} {A} {B} eA eB pm qm κm = cell go
  where
  go : along κ A B ≗ cut m (along κ A B)
  go i b c with ord3 i m
  ... | LT r = sym (tr-lt m false (along κ A B) i b c r)
  ... | EQ refl =
    trans (al-gt κ A B i b c κm)
   (trans (cong₂ _+_ (Cell-flat (Cell-up eA pm) b c) (Cell-flat (Cell-up eB qm) b c))
   (trans (sym (al-gt κ A B i false c κm)) (sym (tr-eq i false (along κ A B) b c))))
  ... | GT r =
    trans (al-gt κ A B i b c (<-trans′ κ m i κm r))
   (trans (cong₂ _+_ (Cell-above (Cell-up eA pm) i b c r) (Cell-above (Cell-up eB qm) i b c r))
          (sym (tr-gt m false (along κ A B) i b c r)))

------------------------------------------------------------------------
-- The laws.

-- associativity of composites along the same level
along-assoc : ∀ κ A B C → along κ (along κ A B) C ≗ along κ A (along κ B C)
along-assoc κ A B C i b c with ord3 i κ
... | LT p rewrite al-lt κ (along κ A B) C i b c p | al-lt κ A B i b c p | al-lt κ A (along κ B C) i b c p = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ with b
...   | true  = refl
...   | false = refl
along-assoc κ A B C i b c | GT p
  rewrite al-gt κ (along κ A B) C i b c p | al-gt κ A B i b c p | al-gt κ A (along κ B C) i b c p
        | al-gt κ B C i b c p = +-assoc (A i b c) (B i b c) (C i b c)
  where
  +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
  +-assoc zero    y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)

private
  +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
  +-assoc zero    y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)

  +-comm : ∀ x y → x + y ≡ y + x
  +-comm zero    zero    = refl
  +-comm zero    (suc y) = cong suc (+-comm zero y)
  +-comm (suc x) y       = trans (cong suc (+-comm x y)) (sym (+-sucʳ y x))
    where +-sucʳ : ∀ a b → a + suc b ≡ suc (a + b)
          +-sucʳ zero    b = refl
          +-sucʳ (suc a) b = cong suc (+-sucʳ a b)

  -- 0 + (y + z) = (0 + y) + (0 + z), the shape needed above λ
  z-split : ∀ a y z → a ≡ 0 → a + (y + z) ≡ (a + y) + (a + z)
  z-split .0 y z refl = refl

  z-splitʳ : ∀ a x y → a ≡ 0 → (x + y) + a ≡ (x + a) + (y + a)
  z-splitʳ .0 x y refl = trans (+0 (x + y)) (cong₂ _+_ (sym (+0 x)) (sym (+0 y)))
    where +0 : ∀ x → x + 0 ≡ x
          +0 zero    = refl
          +0 (suc x) = cong suc (+0 x)

  -- swap the middle of (x + y) + (u + v) ... not needed

Above : Nat → Tab → Set
Above m A = ∀ i b c → T (m <ℕ i) → A i b c ≡ 0

Cell-Above : ∀ {d} m {A} → Cell d A → T (d <ℕ suc m) → Above m A
Cell-Above m e p i b c q = Cell-above (Cell-up e p) i b c q

-- a lower cell distributes over a higher composite, on the left
distL : ∀ κ ℓ A B C → T (κ <ℕ ℓ) → Above ℓ A →
        along κ A (along ℓ B C) ≗ along ℓ (along κ A B) (along κ A C)
distL κ ℓ A B C κl zA i b c with ord3 i κ
... | LT p rewrite T→≡ p | T→≡ (<-trans′ i κ ℓ p κl) = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ | T→≡ κl with b
...   | true  = refl
...   | false = refl
distL κ ℓ A B C κl zA i b c | GT p with ord3 i ℓ
... | LT q rewrite gt-nlt i κ p | gt-ne i κ p | T→≡ q = refl
... | EQ e rewrite e | gt-nlt ℓ κ κl | gt-ne ℓ κ κl | <-irr ℓ | ==-refl ℓ with b
...   | true  = refl
...   | false = refl
distL κ ℓ A B C κl zA i b c | GT p | GT q
  rewrite gt-nlt i κ p | gt-ne i κ p | gt-nlt i ℓ q | gt-ne i ℓ q = z-split (A i b c) (B i b c) (C i b c) (zA i b c q)

-- and on the right
distR : ∀ κ ℓ A B C → T (κ <ℕ ℓ) → Above ℓ C →
        along κ (along ℓ A B) C ≗ along ℓ (along κ A C) (along κ B C)
distR κ ℓ A B C κl zC i b c with ord3 i κ
... | LT p rewrite T→≡ p | T→≡ (<-trans′ i κ ℓ p κl) = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ | T→≡ κl with b
...   | true  = refl
...   | false = refl
distR κ ℓ A B C κl zC i b c | GT p with ord3 i ℓ
... | LT q rewrite gt-nlt i κ p | gt-ne i κ p | T→≡ q = refl
... | EQ e rewrite e | gt-nlt ℓ κ κl | gt-ne ℓ κ κl | <-irr ℓ | ==-refl ℓ with b
...   | true  = refl
...   | false = refl
distR κ ℓ A B C κl zC i b c | GT p | GT q
  rewrite gt-nlt i κ p | gt-ne i κ p | gt-nlt i ℓ q | gt-ne i ℓ q = z-splitʳ (C i b c) (A i b c) (B i b c) (zC i b c q)

-- units
unitL : ∀ κ F → along κ (trunc κ false F) F ≗ F
unitL κ F i b c with ord3 i κ
... | LT p rewrite T→≡ p = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ with b
...   | true  = refl
...   | false = refl
unitL κ F i b c | GT p rewrite gt-nlt i κ p | gt-ne i κ p = refl

unitR : ∀ κ F → along κ F (trunc κ true F) ≗ F
unitR κ F i b c with ord3 i κ
... | LT p rewrite T→≡ p = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ with b
...   | true  = refl
...   | false = refl
unitR κ F i b c | GT p rewrite gt-nlt i κ p | gt-ne i κ p = +0 (F i b c)
  where +0 : ∀ x → x + 0 ≡ x
        +0 zero    = refl
        +0 (suc x) = cong suc (+0 x)

-- faces
trunc-trunc : ∀ m m′ s s′ A → T (m <ℕ m′) → trunc m s (trunc m′ s′ A) ≗ trunc m s A
trunc-trunc m m′ s s′ A mm i b c with ord3 i m
... | LT p rewrite T→≡ p | T→≡ (<-trans′ i m m′ p mm) = refl
... | EQ e rewrite e | <-irr m | ==-refl m | T→≡ mm = refl
... | GT p rewrite gt-nlt i m p | gt-ne i m p = refl

trunc-cut-same : ∀ m s A → trunc m s (cut m A) ≗ cut m A
trunc-cut-same m s A i b c with ord3 i m
... | LT p rewrite T→≡ p = refl
... | EQ e rewrite e | <-irr m | ==-refl m = refl
... | GT p rewrite gt-nlt i m p | gt-ne i m p = refl

trunc-along-src : ∀ κ X Y → trunc κ false (along κ X Y) ≗ trunc κ false X
trunc-along-src κ X Y i b c with ord3 i κ
... | LT p rewrite T→≡ p = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ = refl
... | GT p rewrite gt-nlt i κ p | gt-ne i κ p = refl

trunc-along-tgt : ∀ κ X Y → (∀ i b c → T (i <ℕ κ) → X i b c ≡ Y i b c) →
                  trunc κ true (along κ X Y) ≗ trunc κ true Y
trunc-along-tgt κ X Y e i b c with ord3 i κ
... | LT p rewrite T→≡ p = e i b c p
... | EQ e′ rewrite e′ | <-irr κ | ==-refl κ = refl
... | GT p rewrite gt-nlt i κ p | gt-ne i κ p = refl

-- a face of a whisker by a lower cell is the whisker of the face
trunc-alongL : ∀ m κ s A B → T (κ <ℕ m) → Above m A → (∀ b c → A m b c ≡ A m s c) →
               trunc m s (along κ A B) ≗ along κ A (trunc m s B)
trunc-alongL m κ s A B κm zA fA i b c with ord3 i κ
... | LT p rewrite T→≡ p | T→≡ (<-trans′ i κ m p κm) = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ | T→≡ κm = refl
trunc-alongL m κ s A B κm zA fA i b c | GT p with ord3 i m
... | LT q rewrite gt-nlt i κ p | gt-ne i κ p | T→≡ q = refl
... | EQ e rewrite e | gt-nlt m κ κm | gt-ne m κ κm | <-irr m | ==-refl m = cong (_+ B m s c) (sym (fA b c))
... | GT q rewrite gt-nlt i κ p | gt-ne i κ p | gt-nlt i m q | gt-ne i m q = sym (trans (+0′ (A i b c)) (zA i b c q))
  where +0′ : ∀ x → x + 0 ≡ x
        +0′ zero    = refl
        +0′ (suc x) = cong suc (+0′ x)

trunc-alongR : ∀ m κ s A B → T (κ <ℕ m) → Above m B → (∀ b c → B m b c ≡ B m s c) →
               trunc m s (along κ A B) ≗ along κ (trunc m s A) B
trunc-alongR m κ s A B κm zB fB i b c with ord3 i κ
... | LT p rewrite T→≡ p | T→≡ (<-trans′ i κ m p κm) = refl
... | EQ e rewrite e | <-irr κ | ==-refl κ | T→≡ κm = refl
trunc-alongR m κ s A B κm zB fB i b c | GT p with ord3 i m
... | LT q rewrite gt-nlt i κ p | gt-ne i κ p | T→≡ q = refl
... | EQ e rewrite e | gt-nlt m κ κm | gt-ne m κ κm | <-irr m | ==-refl m = cong (A m s c +_) (sym (fB b c))
... | GT q rewrite gt-nlt i κ p | gt-ne i κ p | gt-nlt i m q | gt-ne i m q = sym (zB i b c q)

------------------------------------------------------------------------
-- More cell facts.

Cell-≗ : ∀ {d A B} → A ≗ B → Cell d B → Cell d A
Cell-≗ {d} {A} {B} e cB = cell λ i b c → trans (e i b c) (trans (un cB i b c) (trunc-≗ d false (≗-sym e) i b c))

-- a cell of dimension ≤ m has a flat entry at m
Cell-flat-up : ∀ {d} m {A} → Cell d A → T (d <ℕ suc m) → ∀ s b c → A m b c ≡ A m s c
Cell-flat-up m e p s b c = trans (Cell-flat (Cell-up e p) b c) (sym (Cell-flat (Cell-up e p) s c))

n<sn : ∀ n → T (n <ℕ suc n)
n<sn zero    = tt
n<sn (suc n) = n<sn n

<-suc : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
<-suc zero    b       _ = tt
<-suc (suc a) (suc b) p = <-suc a b p

-- cutting a composite of cells
cut-along : ∀ {p q m κ A B} → Cell p A → Cell q B → T (p <ℕ suc m) → T (q <ℕ suc m) → T (κ <ℕ m) →
            cut m (along κ A B) ≗ along κ A B
cut-along {p} {q} {m} {κ} {A} {B} eA eB pm qm κm = cut-cell m {along κ A B} (Cell-along eA eB pm qm κm) (n<sn m)

------------------------------------------------------------------------
-- Schema terms: pastes, faces and units of cells.

module Terms (genTab : Nat → Nat → Tab) where
  open Eval genTab

  private
    ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
    ==→≡ a b p = ==ℕ-sound a b (subst T (sym p) tt)

    ≤≢→< : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → (a <ℕ b) ≡ true
    ≤≢→< zero    zero    _ ()
    ≤≢→< zero    (suc b) _ _ = refl
    ≤≢→< (suc a) zero    p _ = ⊥-elim (z a p)
      where z : ∀ a → T (suc a <ℕ 1) → ⊥
            z zero    ()
            z (suc a) ()
    ≤≢→< (suc a) (suc b) p q = ≤≢→< a b p q

    ≥→≮ : ∀ a b → T (b <ℕ suc a) → (a <ℕ b) ≡ false
    ≥→≮ zero    zero    _ = refl
    ≥→≮ zero    (suc b) ()
    ≥→≮ (suc a) zero    _ = refl
    ≥→≮ (suc a) (suc b) p = ≥→≮ a b p

  -- paste of a p-cell and a q-cell with p ≤ q: a composite along p - 1, a q-cell
  paste-le : ∀ ρ a b p q → S.dim a ≡ p → S.dim b ≡ q → T (p <ℕ suc q) →
             Cell p (evS ρ a) → Cell q (evS ρ b) →
             (S.dim (S.paste a b) ≡ q) × (evS ρ (S.paste a b) ≗ cut q (along (p ∸ 1) (evS ρ a) (evS ρ b)))
  paste-le ρ a b p q ea eb pq ca cb rewrite ea | eb with p ==ℕ q in e
  ... | true  rewrite ==→≡ p q e = refl , ≗-refl
  ... | false rewrite ≤≢→< p q pq e =
    refl , trunc-≗ q false (along-≗ (p ∸ 1) (cut-cell p ca (n<sn p)) ≗-refl)

  -- p ≥ q: a composite along q - 1, a p-cell
  paste-ge : ∀ ρ a b p q → S.dim a ≡ p → S.dim b ≡ q → T (q <ℕ suc p) →
             Cell p (evS ρ a) → Cell q (evS ρ b) →
             (S.dim (S.paste a b) ≡ p) × (evS ρ (S.paste a b) ≗ cut p (along (q ∸ 1) (evS ρ a) (evS ρ b)))
  paste-ge ρ a b p q ea eb qp ca cb rewrite ea | eb with p ==ℕ q in e
  ... | true  rewrite ==→≡ p q e = refl , ≗-refl
  ... | false rewrite ≥→≮ p q qp =
    refl , trunc-≗ p false (along-≗ (q ∸ 1) ≗-refl (cut-cell q cb (n<sn q)))

  private
    ∸1∸ : ∀ a e → (a ∸ 1) ∸ e ≡ a ∸ suc e
    ∸1∸ zero    zero    = refl
    ∸1∸ zero    (suc e) = refl
    ∸1∸ (suc a) e       = refl

    ∸-mono : ∀ a e → T (suc e <ℕ a) → T ((a ∸ suc (suc e)) <ℕ (a ∸ suc e))
    ∸-mono (suc a) zero    p = lem a p
      where lem : ∀ a → T (zero <ℕ a) → T ((a ∸ 1) <ℕ a)
            lem (suc a) _ = n<sn a
    ∸-mono (suc a) (suc e) p = ∸-mono a e p

    dim-step : ∀ b t → S.dim (S.faceStep b t) ≡ S.dim t ∸ 1
    dim-step true  t = refl
    dim-step false t = refl

    ev-step : ∀ ρ b t → evS ρ (S.faceStep b t) ≗ trunc (S.dim t ∸ 1) b (evS ρ t)
    ev-step ρ true  t = ≗-refl
    ev-step ρ false t = ≗-refl

  -- iterated faces of one sign are one face
  iter-face : ∀ ρ b e t → T (e <ℕ S.dim t) →
              (S.dim (S.iterS (suc e) (S.faceStep b) t) ≡ S.dim t ∸ suc e) ×
              (evS ρ (S.iterS (suc e) (S.faceStep b) t) ≗ trunc (S.dim t ∸ suc e) b (evS ρ t))
  iter-face ρ b zero    t _ = dim-step b t , ev-step ρ b t
  iter-face ρ b (suc e) t p =
    let ih = iter-face ρ b e (S.faceStep b t)
               (subst (λ m → T (e <ℕ m)) (sym (dim-step b t)) (lt∸ e (S.dim t) p))
        m′ = S.dim (S.faceStep b t)
    in trans (fst ih) (trans (cong (_∸ suc e) (dim-step b t)) (∸1∸ (S.dim t) (suc e))) ,
       ≗-trans (snd ih)
      (≗-trans (trunc-≗ (m′ ∸ suc e) b (ev-step ρ b t))
      (subst (λ m → trunc m b (trunc (S.dim t ∸ 1) b (evS ρ t)) ≗ trunc (S.dim t ∸ suc (suc e)) b (evS ρ t))
             (sym (trans (cong (_∸ suc e) (dim-step b t)) (∸1∸ (S.dim t) (suc e))))
             (trunc-trunc (S.dim t ∸ suc (suc e)) (S.dim t ∸ 1) b b (evS ρ t)
                (subst (λ m → T ((S.dim t ∸ suc (suc e)) <ℕ m)) (∸1∸ (S.dim t) 0) (≤-<-trans′ (S.dim t) e p)))))
    where
    lt∸ : ∀ e a → T (suc e <ℕ a) → T (e <ℕ a ∸ 1)
    lt∸ e (suc a) p = p
    ≤-<-trans′ : ∀ a e → T (suc e <ℕ a) → T ((a ∸ suc (suc e)) <ℕ (a ∸ 1))
    ≤-<-trans′ a zero    p = ∸-mono a zero p
    ≤-<-trans′ (suc a) (suc e) p = <-≤-trans (a ∸ suc (suc e)) (a ∸ suc e) a (∸-mono a e p) (le∸ a (suc e))
      where le∸ : ∀ a e → T ((a ∸ e) <ℕ suc a)
            le∸ zero    zero    = tt
            le∸ zero    (suc e) = tt
            le∸ (suc a) zero    = n<sn (suc a)
            le∸ (suc a) (suc e) = <-suc (a ∸ e) (suc a) (le∸ a e)

  private
    split< : ∀ d N → T (d <ℕ N) → Σ Nat λ e → N ≡ suc (e + d)
    split< zero    (suc N) _ = N , cong suc (sym (+0 N))
      where +0 : ∀ n → n + 0 ≡ n
            +0 zero    = refl
            +0 (suc n) = cong suc (+0 n)
    split< (suc d) (suc N) p with split< d N p
    ... | e , refl = e , cong suc (sym (+-suc e d))
      where +-suc : ∀ a b → a + suc b ≡ suc (a + b)
            +-suc zero    b = refl
            +-suc (suc a) b = cong suc (+-suc a b)

    sub∸ : ∀ e d → suc (e + d) ∸ d ≡ suc e
    sub∸ e zero    = cong suc (+0 e)
      where +0 : ∀ n → n + 0 ≡ n
            +0 zero    = refl
            +0 (suc n) = cong suc (+0 n)
    sub∸ e (suc d) = trans (cong (_∸ d) (+-suc e d)) (sub∸ e d)
      where +-suc : ∀ a b → a + suc b ≡ suc (a + b)
            +-suc zero    b = refl
            +-suc (suc a) b = cong suc (+-suc a b)

    ∸∸ : ∀ N e → T (e <ℕ N) → N ∸ (N ∸ e) ≡ e
    ∸∸ N zero    _ = n∸n N
      where n∸n : ∀ n → n ∸ n ≡ 0
            n∸n zero    = refl
            n∸n (suc n) = n∸n n
    ∸∸ (suc N) (suc e) p = trans (suc∸ N (N ∸ e) (le∸ N e)) (cong suc (∸∸ N e p))
      where
      le∸ : ∀ a e → T ((a ∸ e) <ℕ suc a)
      le∸ zero    zero    = tt
      le∸ zero    (suc e) = tt
      le∸ (suc a) zero    = n<sn (suc a)
      le∸ (suc a) (suc e) = <-suc (a ∸ e) (suc a) (le∸ a e)
      suc∸ : ∀ a b → T (b <ℕ suc a) → suc a ∸ b ≡ suc (a ∸ b)
      suc∸ a       zero    _ = refl
      suc∸ (suc a) (suc b) p = suc∸ a b p
      suc∸ zero    (suc zero) ()
      suc∸ zero    (suc (suc b)) ()

  -- the d-face of an N-cell variable, d < N
  face-var : ∀ ρ d b N x → T (d <ℕ N) →
             (S.dim (S.face d b (S.v N x)) ≡ d) × (evS ρ (S.face d b (S.v N x)) ≗ trunc d b (ρ x))
  face-var ρ d b N x p with split< d N p
  ... | e , refl rewrite sub∸ e d =
    let r = iter-face ρ b e (S.v (suc (e + d)) x) (lt-e e d)
        q = trans (cong (suc (e + d) ∸_) (sym (sub∸ e d))) (∸∸ (suc (e + d)) d p)
    in trans (fst r) q , subst (λ m → evS ρ (S.iterS (suc e) (S.faceStep b) (S.v (suc (e + d)) x)) ≗ trunc m b (ρ x)) q (snd r)
    where
    lt-e : ∀ e d → T (e <ℕ suc (e + d))
    lt-e zero    d = tt
    lt-e (suc e) d = lt-e e d

  -- src/tgt of an N-cell variable, N = suc n
  src-var : ∀ ρ n x → (S.dim (S.src (S.v (suc n) x)) ≡ n) × (evS ρ (S.src (S.v (suc n) x)) ≗ trunc n false (ρ x))
  src-var ρ n x = face-var ρ n false (suc n) x (n<sn n)

  tgt-var : ∀ ρ n x → (S.dim (S.tgt (S.v (suc n) x)) ≡ n) × (evS ρ (S.tgt (S.v (suc n) x)) ≗ trunc n true (ρ x))
  tgt-var ρ n x = face-var ρ n true (suc n) x (n<sn n)

------------------------------------------------------------------------
-- The sesquicategory presentation, all degrees, no comparison layer.

presS : Pres
presS = record
  { Op = λ o → Σ Nat λ n → o ∈L S.sesquiOps (suc n)
  ; Eq = λ e → Σ Nat λ n → e ∈L S.sesqui (suc n)
  }

presS-sesqui : HasSesqui presS
presS-sesqui = (λ n m → n , m) , (λ n m → n , m)

presS-nv : OpsNV presS
presS-nv (n , here)                         = tt
presS-nv (n , there here)                   = tt
presS-nv (n , there (there here))           = tt
presS-nv (n , there (there (there here)))   = tt
presS-nv (n , there (there (there (there m)))) with ∈-concatMap⁻ (S.sesquiActOps (suc n)) (S.upFrom n 1) m
... | k , _ , here       = tt
... | k , _ , there here = tt

∈-upFrom⁻ : ∀ m i {k} → k ∈L S.upFrom m i → Σ Nat λ j → T (j <ℕ m) × (k ≡ j + i)
∈-upFrom⁻ (suc m) i here      = zero , tt , refl
∈-upFrom⁻ (suc m) i (there p) with ∈-upFrom⁻ m (suc i) p
... | j , jm , e = suc j , jm , trans e (+-suc j i)
  where
  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

------------------------------------------------------------------------
-- The model.

module Chain (GS : GenSet) (genTab : Nat → Nat → Tab)
  (gsrc-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (sF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gs GS i))
  (gtgt-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (tF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gt GS i))
  where
  open Eval genTab
  open Terms genTab
  open Models presS GS

  Cell-ev : ∀ X → Cell (dimF X) (ev X)
  Cell-ev (gen d i)     = Cell-cut d _
  Cell-ev (sF n x)      = Cell-trunc (n ∸ 1) false _
  Cell-ev (tF n x)      = Cell-trunc (n ∸ 1) true _
  Cell-ev (idT n x)     = Cell-cut-suc n _
  Cell-ev (comp n x y)  = Cell-cut n _
  Cell-ev (lft k n x y) = Cell-cut n _
  Cell-ev (rgt k n x y) = Cell-cut n _
  Cell-ev (cmp o x y)   = Cell-zero _

  evM : FTm → Maybe Tab
  evM X = just (ev X)

  -- the valuation of schema variables and its cells
  ρ[_] : Sub → String → Tab
  ρ[ σ ] x = ev (σ x)

  cellV : ∀ (σ : Sub) x {d} → dimF (σ x) ≡ d → Cell d (ev (σ x))
  cellV σ x {d} e = subst (λ d → Cell d (ev (σ x))) e (Cell-ev (σ x))

  viaS : ∀ σ s {A} → evS ρ[ σ ] s ≗ A → ev (sub σ s) ≗ A
  viaS σ s {A} e rewrite ev-sub σ s = e

  -- evaluating instances through schema terms
  toS : ∀ σ s t → evS ρ[ σ ] s ≗ evS ρ[ σ ] t → ev (sub σ s) ≗ ev (sub σ t)
  toS σ s t e rewrite ev-sub σ s | ev-sub σ t = e

  private
    k<N : ∀ n {k} → k ∈L S.upFrom n 1 → Σ Nat λ k′ → (k ≡ suc k′) × T (k′ <ℕ n)
    k<N n m with ∈-upFrom⁻ n 1 m
    ... | j , jn , e = j , trans e (+1 j) , jn
      where +1 : ∀ j → j + 1 ≡ suc j
            +1 zero    = refl
            +1 (suc j) = cong suc (+1 j)

  ArgsC : Sub → List S.Tm → Set
  ArgsC σ as = ∀ {a} → a ∈L as → ⊤ × (dimF (σ (varName a)) ≡ S.dim a)

  GuardsC : Sub → List S.Guard → Set
  GuardsC σ gs′ = ∀ {g} → g ∈L gs′ → ev (sub σ (fst g)) ≗ ev (sub σ (snd g))

  cong-op′ : ∀ {o σ τ} → Pres.Op presS o →
             (∀ {a} → a ∈L S.OpSpec.args o → ev (σ (varName a)) ≗ ev (τ (varName a))) →
             ev (sub σ (S.OpSpec.applied o)) ≗ ev (sub τ (S.OpSpec.applied o))
  cong-op′ (n , here) h = trunc-≗ n false (h here)
  cong-op′ (n , there here) h = trunc-≗ n true (h here)
  cong-op′ (n , there (there here)) h = trunc-≗ n false (h here)
  cong-op′ (n , there (there (there here))) h = trunc-≗ (suc n) false (along-≗ n (h here) (h (there here)))
  cong-op′ (n , there (there (there (there m)))) h with ∈-concatMap⁻ (S.sesquiActOps (suc n)) (S.upFrom n 1) m
  ... | k , _ , here =
    trunc-≗ (suc n) false (along-≗ (k ∸ 1) (trunc-≗ k false (h here)) (h (there here)))
  ... | k , _ , there here =
    trunc-≗ (suc n) false (along-≗ (k ∸ 1) (h here) (trunc-≗ k false (h (there here))))

  -- operation boundaries
  private
    srcS : ∀ (σ : Sub) n x → evS ρ[ σ ] (S.src (S.v (suc n) x)) ≗ trunc n false (ρ[ σ ] x)
    srcS σ n x = snd (src-var ρ[ σ ] n x)
    tgtS : ∀ (σ : Sub) n x → evS ρ[ σ ] (S.tgt (S.v (suc n) x)) ≗ trunc n true (ρ[ σ ] x)
    tgtS σ n x = snd (tgt-var ρ[ σ ] n x)

  sat-src′ : ∀ {o σ} → Pres.Op presS o → isSelector o ≡ false →
             ArgsC σ (S.OpSpec.args o) → GuardsC σ (S.OpSpec.guardsO o) →
             ev (sF (S.dim (S.OpSpec.applied o)) (sub σ (S.OpSpec.applied o))) ≗ ev (sub σ (S.OpSpec.srcO o))
  sat-src′ (n , here) () _ _
  sat-src′ (n , there here) () _ _
  sat-src′ {σ = σ} (n , there (there here)) _ ha _ =
    ≗-trans (trunc-cut-same n false _) (cut-cell n (cellV σ "x0" (snd (ha here))) (n<sn n))
  sat-src′ {σ = σ} (n , there (there (there here))) _ ha _ =
    ≗-trans (trunc-trunc n (suc n) false false _ (n<sn n))
   (≗-trans (trunc-along-src n _ _) (≗-sym (toS′ (srcS σ n "x0"))))
    where toS′ : ∀ {A} → evS ρ[ σ ] (S.src (S.v (suc n) "x0")) ≗ A → ev (sub σ (S.src (S.v (suc n) "x0"))) ≗ A
          toS′ {A} e rewrite ev-sub σ (S.src (S.v (suc n) "x0")) = e
  sat-src′ {σ = σ} (n , there (there (there (there m)))) ns ha hg with ∈-concatMap⁻ (S.sesquiActOps (suc n)) (S.upFrom n 1) m
  ... | k , km , here with k<N n km
  ...   | k′ , refl , kn =
    ≗-trans (trunc-trunc n (suc n) false false _ (n<sn n))
   (≗-trans (trunc-≗ n false (along-≗ k′ (cut-cell (suc k′) cU (n<sn (suc k′))) ≗-refl))
   (≗-trans (trunc-alongL n k′ false U F kn (Cell-Above n cU kn) (Cell-flat-up n cU kn false))
            (≗-sym (viaS σ (S.paste (S.v (suc k′) "x0") (S.src (S.v (suc n) "x1")))
               (≗-trans (snd (paste-le ρ[ σ ] (S.v (suc k′) "x0") (S.src (S.v (suc n) "x1")) (suc k′) n refl
                                 (fst (src-var ρ[ σ ] n "x1")) kn cU cS))
               (≗-trans (trunc-≗ n false (along-≗ k′ ≗-refl (srcS σ n "x1")))
                        (cut-along cU (Cell-trunc n false F) kn (n<sn n) kn)))))))
    where
    U = ρ[ σ ] "x0"
    F = ρ[ σ ] "x1"
    cU : Cell (suc k′) U
    cU = cellV σ "x0" (snd (ns′ here))
      where ns′ = ha
    cS : Cell n (evS ρ[ σ ] (S.src (S.v (suc n) "x1")))
    cS = Cell-≗ (srcS σ n "x1") (Cell-trunc n false F)
  sat-src′ {σ = σ} (n , there (there (there (there m)))) ns ha hg | k , km , there here with k<N n km
  ...   | k′ , refl , kn =
    ≗-trans (trunc-trunc n (suc n) false false _ (n<sn n))
   (≗-trans (trunc-≗ n false (along-≗ k′ ≗-refl (cut-cell (suc k′) cU (n<sn (suc k′)))))
   (≗-trans (trunc-alongR n k′ false F U kn (Cell-Above n cU kn) (Cell-flat-up n cU kn false))
            (≗-sym (viaS σ (S.paste (S.src (S.v (suc n) "x0")) (S.v (suc k′) "x1"))
               (≗-trans (snd (paste-ge ρ[ σ ] (S.src (S.v (suc n) "x0")) (S.v (suc k′) "x1") n (suc k′)
                                 (fst (src-var ρ[ σ ] n "x0")) refl kn cS cU))
               (≗-trans (trunc-≗ n false (along-≗ k′ (srcS σ n "x0") ≗-refl))
                        (cut-along (Cell-trunc n false F) cU (n<sn n) kn kn)))))))
    where
    F = ρ[ σ ] "x0"
    U = ρ[ σ ] "x1"
    cU : Cell (suc k′) U
    cU = cellV σ "x1" (snd (ha (there here)))
    cS : Cell n (evS ρ[ σ ] (S.src (S.v (suc n) "x0")))
    cS = Cell-≗ (srcS σ n "x0") (Cell-trunc n false F)

  sat-tgt′ : ∀ {o σ} → Pres.Op presS o → isSelector o ≡ false →
             ArgsC σ (S.OpSpec.args o) → GuardsC σ (S.OpSpec.guardsO o) →
             ev (tF (S.dim (S.OpSpec.applied o)) (sub σ (S.OpSpec.applied o))) ≗ ev (sub σ (S.OpSpec.tgtO o))
  sat-tgt′ (n , here) () _ _
  sat-tgt′ (n , there here) () _ _
  sat-tgt′ {σ = σ} (n , there (there here)) _ ha _ =
    ≗-trans (trunc-cut-same n true _) (cut-cell n (cellV σ "x0" (snd (ha here))) (n<sn n))
  sat-tgt′ {σ = σ} (n , there (there (there here))) _ ha hg =
    ≗-trans (trunc-trunc n (suc n) true false _ (n<sn n))
   (≗-trans (trunc-along-tgt n X Y agree) (≗-sym (viaS σ (S.tgt (S.v (suc n) "x1")) (tgtS σ n "x1"))))
    where
    X = ρ[ σ ] "x0"
    Y = ρ[ σ ] "x1"
    g : trunc n true X ≗ trunc n false Y
    g = ≗-trans (≗-sym (viaS σ (S.face n true (S.v (suc n) "x0")) (snd (face-var ρ[ σ ] n true (suc n) "x0" (n<sn n)))))
       (≗-trans (hg here) (viaS σ (S.face n false (S.v (suc n) "x1")) (snd (face-var ρ[ σ ] n false (suc n) "x1" (n<sn n)))))
    agree : ∀ i b c → T (i <ℕ n) → X i b c ≡ Y i b c
    agree i b c p = trans (sym (tr-lt n true X i b c p)) (trans (g i b c) (tr-lt n false Y i b c p))
  sat-tgt′ {σ = σ} (n , there (there (there (there m)))) ns ha hg with ∈-concatMap⁻ (S.sesquiActOps (suc n)) (S.upFrom n 1) m
  ... | k , km , here with k<N n km
  ...   | k′ , refl , kn =
    ≗-trans (trunc-trunc n (suc n) true false _ (n<sn n))
   (≗-trans (trunc-≗ n true (along-≗ k′ (cut-cell (suc k′) cU (n<sn (suc k′))) ≗-refl))
   (≗-trans (trunc-alongL n k′ true U F kn (Cell-Above n cU kn) (Cell-flat-up n cU kn true))
            (≗-sym (viaS σ (S.paste (S.v (suc k′) "x0") (S.tgt (S.v (suc n) "x1")))
               (≗-trans (snd (paste-le ρ[ σ ] (S.v (suc k′) "x0") (S.tgt (S.v (suc n) "x1")) (suc k′) n refl
                                 (fst (tgt-var ρ[ σ ] n "x1")) kn cU cS))
               (≗-trans (trunc-≗ n false (along-≗ k′ ≗-refl (tgtS σ n "x1")))
                        (cut-along cU (Cell-trunc n true F) kn (n<sn n) kn)))))))
    where
    U = ρ[ σ ] "x0"
    F = ρ[ σ ] "x1"
    cU : Cell (suc k′) U
    cU = cellV σ "x0" (snd (ns′ here))
      where ns′ = ha
    cS : Cell n (evS ρ[ σ ] (S.tgt (S.v (suc n) "x1")))
    cS = Cell-≗ (tgtS σ n "x1") (Cell-trunc n true F)
  sat-tgt′ {σ = σ} (n , there (there (there (there m)))) ns ha hg | k , km , there here with k<N n km
  ...   | k′ , refl , kn =
    ≗-trans (trunc-trunc n (suc n) true false _ (n<sn n))
   (≗-trans (trunc-≗ n true (along-≗ k′ ≗-refl (cut-cell (suc k′) cU (n<sn (suc k′)))))
   (≗-trans (trunc-alongR n k′ true F U kn (Cell-Above n cU kn) (Cell-flat-up n cU kn true))
            (≗-sym (viaS σ (S.paste (S.tgt (S.v (suc n) "x0")) (S.v (suc k′) "x1"))
               (≗-trans (snd (paste-ge ρ[ σ ] (S.tgt (S.v (suc n) "x0")) (S.v (suc k′) "x1") n (suc k′)
                                 (fst (tgt-var ρ[ σ ] n "x0")) refl kn cS cU))
               (≗-trans (trunc-≗ n false (along-≗ k′ (tgtS σ n "x0") ≗-refl))
                        (cut-along (Cell-trunc n true F) cU (n<sn n) kn kn)))))))
    where
    F = ρ[ σ ] "x0"
    U = ρ[ σ ] "x1"
    cU : Cell (suc k′) U
    cU = cellV σ "x1" (snd (ha (there here)))
    cS : Cell n (evS ρ[ σ ] (S.tgt (S.v (suc n) "x0")))
    cS = Cell-≗ (tgtS σ n "x0") (Cell-trunc n true F)
