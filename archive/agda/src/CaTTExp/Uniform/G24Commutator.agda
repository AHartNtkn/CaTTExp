------------------------------------------------------------------------
-- The Γ₂,₄ commutator obstruction (open-issues S37; researcher answer
-- notes/archive/conjectures/answered/free-model-invertibility-r4-2026-12-14.md, Part G §1 and Part N §2).
--
-- Γ₂,₄ = Σ[2] ∨ Σ[4], M = ∅, O_inv = {2}, O_triv = ∅. Part N §2 of the
-- answer describes the localized degree-four groupoid between the two
-- extreme 2-cells as a finite presentation:
--
--   * 3-cells: schedules, i.e. sequences of events (r , c), r ∈ {0,1},
--     from the state (4,4) to (0,0), where (0,x) takes (x,y) to (x−1,y)
--     and (1,y) takes (x,y) to (x,y−1) when x < y (`step`, `run`);
--     modulo the (K15) congruence, which swaps one binary rectangular
--     expansion of a square block for another, in any context (`block`,
--     `nb`);
--   * generators: contextual tiles (P,F,G,Q) : PGFQ → PFGQ, where both
--     words are schedules, F is a nonempty run of row-0 events, G a
--     nonempty run of row-1 events on columns disjoint from F's
--     (`tileOK`), and the pads P, Q count up to (K15);
--   * relations: the two split equations
--       (P, F₁F₂, G, Q)  = (P, F₁, G, F₂Q) · (PF₁, F₂, G, Q),
--       (P, F, G₁G₂, Q)  = (PG₁, F, G₂, Q) · (P, F, G₁, G₂Q).
--
-- `_≈_` below is the congruence these generate on words in the tiles
-- and their formal inverses, with free cancellation, ignoring the
-- objects (so it presents the universal group of the groupoid; an
-- equality in the groupoid gives one here). The two records of Part G
--
--   X = ((0,4), (0,3), (1,4), (1,3)(0,2)(0,1)(1,2)(1,1))
--   Y = ((0,4)(0,3)(1,4)(1,3)(0,2), (0,1), (1,2), (1,1))
--
-- are tiles (`X`, `Y`), and their commutator is not 1:
--
--   commutator≠1 : ¬ (X Y X⁻ Y⁻ ≈ [])
--
-- Proof: a homomorphism to S₃ sending X, Y to two different
-- transpositions and every other tile to 1. That it respects the pad
-- congruence and both splits is checked by computation over all tiles
-- (`pads-ok`, `splits-ok`); the tile list is complete (`tile-complete`,
-- from `sched-complete`). (The Python reproduction,
-- scripts/e6/g24_commutator_check.py, also finds that X and Y occur in
-- no split relation, as the whole or as a factor, up to (K15) on the
-- pads; that statement is not itself proved here, only the consequence
-- that the homomorphism above exists.)
--
-- Part N §2 lists, besides the splits, "lower-label equality and the
-- structural identifications". On this interval there is no inversion
-- through degree three, so we read these as the identification of
-- tiles whose pads are (K15)-equal (`pad-P`, `pad-Q`) and free
-- cancellation; if they meant more, `_≈_` would lack those relations.
--
-- Scope, stated honestly: that this finite presentation is the exact
-- localized degree-four groupoid of V on Γ₂,₄ (the answer's Part N §2,
-- from r10 Response 6) is not formalized here; this module proves the
-- obstruction inside the presentation as the answer states it. The
-- independent Python reproduction (7 vertices, 34 tiles up to (K15),
-- 18 split equations, free vertex group of rank 12 with X, Y free
-- generators) is in notes, not here.
------------------------------------------------------------------------
module CaTTExp.Uniform.G24Commutator where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Uniform.ListKit
  using (mapK; concatK; ∈-++ˡ; ∈-++ʳ; ∈-map⁺; ∈-concat⁺)

------------------------------------------------------------------------
-- Small facts.

private
  eqN-sound : ∀ a b → T (a ==ℕ b) → a ≡ b
  eqN-sound zero    zero    _ = refl
  eqN-sound (suc a) (suc b) e = cong suc (eqN-sound a b e)

  eqN-refl : ∀ a → T (a ==ℕ a)
  eqN-refl zero    = tt
  eqN-refl (suc a) = eqN-refl a

  T≡ : ∀ {b} → T b → b ≡ true
  T≡ {true} _ = refl

  ≡T : ∀ {b} → b ≡ true → T b
  ≡T refl = tt

  ∧-l : ∀ a b → T (a ∧ b) → T a
  ∧-l true  b t = tt
  ∧-l false b ()

  ∧-r : ∀ a b → T (a ∧ b) → T b
  ∧-r true  b t = t
  ∧-r false b ()

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  suc-inj : ∀ {a b} → _≡_ {A = Nat} (suc a) (suc b) → a ≡ b
  suc-inj refl = refl

  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  all-∈ : ∀ {A : Set} (p : A → Bool) {x} xs → T (all p xs) → x ∈L xs → T (p x)
  all-∈ p (y ∷ ys) h here      = ∧-l (p y) (all p ys) h
  all-∈ p (y ∷ ys) h (there m) = all-∈ p ys (∧-r (p y) (all p ys) h) m

  ∈-filter : ∀ {A : Set} (p : A → Bool) {x} xs → x ∈L xs → T (p x) → x ∈L filter p xs
  ∈-filter p (y ∷ ys) here h with p y
  ... | true  = here
  ... | false = ⊥-elim h
  ∈-filter p (y ∷ ys) (there m) h with p y
  ... | true  = there (∈-filter p ys m h)
  ... | false = ∈-filter p ys m h

  concatMapK : ∀ {A B : Set} → (A → List B) → List A → List B
  concatMapK f xs = concatK (mapK f xs)

  ∈-concatMap : ∀ {A B : Set} (f : A → List B) {x y} xs → x ∈L xs → y ∈L f x →
                y ∈L concatMapK f xs
  ∈-concatMap f xs m n = ∈-concat⁺ (mapK f xs) n (∈-map⁺ f m)

------------------------------------------------------------------------
-- Events, states, schedules.

record Ev : Set where
  constructor ev
  field
    row : Bool      -- false: row 0, true: row 1
    col : Nat
open Ev

Word : Set
Word = List Ev

State : Set
State = Nat × Nat

eqB : Bool → Bool → Bool
eqB true  b = b
eqB false b = not b

eqEv : Ev → Ev → Bool
eqEv (ev r c) (ev r′ c′) = eqB r r′ ∧ (c ==ℕ c′)

eqW : Word → Word → Bool
eqW []      []        = true
eqW (e ∷ w) (e′ ∷ w′) = eqEv e e′ ∧ eqW w w′
eqW _       _         = false

eqSt : State → State → Bool
eqSt (x , y) (x′ , y′) = (x ==ℕ x′) ∧ (y ==ℕ y′)

private
  eqB-sound : ∀ a b → T (eqB a b) → a ≡ b
  eqB-sound true  true  _ = refl
  eqB-sound false false _ = refl

  eqEv-sound : ∀ e e′ → T (eqEv e e′) → e ≡ e′
  eqEv-sound (ev r c) (ev r′ c′) h
    rewrite eqB-sound r r′ (∧-l (eqB r r′) _ h) | eqN-sound c c′ (∧-r (eqB r r′) (c ==ℕ c′) h) = refl

  eqW-sound : ∀ w w′ → T (eqW w w′) → w ≡ w′
  eqW-sound []      []        _ = refl
  eqW-sound (e ∷ w) (e′ ∷ w′) h
    rewrite eqEv-sound e e′ (∧-l (eqEv e e′) _ h) | eqW-sound w w′ (∧-r (eqEv e e′) (eqW w w′) h) = refl

  eqSt-sound : ∀ s s′ → T (eqSt s s′) → s ≡ s′
  eqSt-sound (x , y) (x′ , y′) h
    rewrite eqN-sound x x′ (∧-l (x ==ℕ x′) _ h) | eqN-sound y y′ (∧-r (x ==ℕ x′) (y ==ℕ y′) h) = refl

  eqSt-refl : ∀ s → T (eqSt s s)
  eqSt-refl (x , y) rewrite T≡ (eqN-refl x) = eqN-refl y

-- One event.
step0 : State → Nat → Maybe State
step0 (zero  , y) c = nothing
step0 (suc x , y) c = if c ==ℕ suc x then just (x , y) else nothing

step1 : State → Nat → Maybe State
step1 (x , zero)  c = nothing
step1 (x , suc y) c = if (c ==ℕ suc y) ∧ (x <ℕ suc y) then just (x , y) else nothing

step : State → Ev → Maybe State
step s (ev false c) = step0 s c
step s (ev true  c) = step1 s c

run : State → Word → Maybe State
run s []      = just s
run s (e ∷ w) = step s e >>= λ s′ → run s′ w

S E : State
S = 4 , 4
E = 0 , 0

------------------------------------------------------------------------
-- All valid words, and completeness of the enumeration.

next0 : Nat → Nat → List (Ev × State)
next0 zero     y = []
next0 (suc x′) y = (ev false (suc x′) , (x′ , y)) ∷ []

next1 : Nat → Nat → List (Ev × State)
next1 x zero     = []
next1 x (suc y′) = if x <ℕ suc y′ then (ev true (suc y′) , (x , y′)) ∷ [] else []

nexts : State → List (Ev × State)
nexts (x , y) = next0 x y ++ next1 x y

-- Valid words of length ≤ f from s, with their end states.
words : Nat → State → List (Word × State)
words zero    s = ([] , s) ∷ []
words (suc f) s = ([] , s) ∷ concatMapK (λ es → ext (fst es) (words f (snd es))) (nexts s)
  where
  ext : Ev → List (Word × State) → List (Word × State)
  ext e = mapK (λ wt → (e ∷ fst wt , snd wt))

sched : State → State → List Word
sched s t = mapK fst (filter (λ wt → eqSt (snd wt) t) (words (fst s + snd s) s))

private
  step-next : ∀ s e {s′} → step s e ≡ just s′ →
              ((e , s′) ∈L nexts s) × (fst s + snd s ≡ suc (fst s′ + snd s′))
  step-next (zero , y) (ev false c) ()
  step-next (suc x , y) (ev false c) h with c ==ℕ suc x in hc
  ... | true with h
  ...   | refl rewrite eqN-sound c (suc x) (≡T hc) = here , refl
  step-next (suc x , y) (ev false c) () | false
  step-next (x , zero) (ev true c) ()
  step-next (x , suc y) (ev true c) h with (c ==ℕ suc y) in hc | x <ℕ suc y in hl
  ... | true | true with h
  ...   | refl rewrite eqN-sound c (suc y) (≡T hc) =
          ∈-++ʳ (next0 x (suc y)) here , +-suc x y
  step-next (x , suc y) (ev true c) () | true | false
  step-next (x , suc y) (ev true c) () | false | _

  bind-just : ∀ {A B : Set} (m : Maybe A) (k : A → Maybe B) {b} → (m >>= k) ≡ just b →
              Σ A λ a → (m ≡ just a) × (k a ≡ just b)
  bind-just (just a) k h = a , refl , h

  words-complete : ∀ f s w t → run s w ≡ just t → fst s + snd s ≡ f → (w , t) ∈L words f s
  words-complete zero    s [] t h e rewrite just-inj h = here
  words-complete (suc f) s [] t h e rewrite just-inj h = here
  words-complete f s (x ∷ w) t h e with bind-just (step s x) (λ s′ → run s′ w) h
  ... | s′ , hs , hr with step-next s x hs
  ... | m , sm with f
  ...   | zero    = ⊥-elim (zs (trans (sym e) sm))
    where
    zs : ∀ {n} → zero ≡ suc n → ⊥
    zs ()
  ...   | suc f′ = there (∈-concatMap _ (nexts s) m
                     (∈-map⁺ (λ wt → (x ∷ fst wt , snd wt))
                       (words-complete f′ s′ w t hr (suc-inj (trans (sym sm) e)))))

sched-complete : ∀ s t w → run s w ≡ just t → w ∈L sched s t
sched-complete s t w h =
  ∈-map⁺ fst (∈-filter (λ wt → eqSt (snd wt) t) _ (words-complete _ s w t h refl) (eqSt-refl t))

------------------------------------------------------------------------
-- Splittings of a list.

splits : ∀ {A : Set} → List A → List (List A × List A)
splits []       = ([] , []) ∷ []
splits (x ∷ xs) = ([] , x ∷ xs) ∷ mapK (λ p → (x ∷ fst p , snd p)) (splits xs)

splits-complete : ∀ {A : Set} (xs ys : List A) → (xs , ys) ∈L splits (xs ++ ys)
splits-complete []       []       = here
splits-complete []       (y ∷ ys) = here
splits-complete (x ∷ xs) ys       = there (∈-map⁺ (λ p → (x ∷ fst p , snd p)) (splits-complete xs ys))

------------------------------------------------------------------------
-- (K15): binary rectangular expansions of a square block, in context.

range : Nat → Nat → List Nat          -- range a n = a, a+1, …, a+n−1
range a zero    = []
range a (suc n) = a ∷ range (suc a) n

-- (r , hi), (r , hi−1), …, (r , lo+1)
down : Bool → Nat → Nat → List Ev
down r lo zero     = []
down r lo (suc hi) = if lo <ℕ suc hi then ev r (suc hi) ∷ down r lo hi else []

-- The expansions of the block from (hi,hi) to (lo,lo): all row-0 events
-- then all row-1 events, or an expansion of (sp,hi) followed by one of
-- (lo,sp) for lo < sp < hi. The fuel bounds the recursion depth.
blk : Nat → Nat → Nat → List Word
blk zero    lo hi = (down false lo hi ++ down true lo hi) ∷ []
blk (suc f) lo hi =
  (down false lo hi ++ down true lo hi) ∷
  concatMapK (λ sp → concatMapK (λ p → mapK (p ++_) (blk f lo sp)) (blk f sp hi))
             (range (suc lo) ((hi ∸ lo) ∸ 1))

block : Nat → Nat → List Word
block lo hi = blk hi lo hi

memW : Word → List Word → Bool
memW w []        = false
memW w (u ∷ us)  = eqW w u ∨ memW w us

diag : Maybe State → Maybe Nat
diag (just (x , y)) = if x ==ℕ y then just x else nothing
diag nothing        = nothing

-- All words one (K15) step from w, read from state s.
nb : Maybe State → Word → List Word
nb s w = concatMapK at (splits w)
  where
  at : Word × Word → List Word
  at (u , r) with diag (s >>= λ s′ → run s′ u)
  ... | nothing = []
  ... | just x  = concatMapK (λ mv → concatMapK (here′ u x mv) (range 0 (x ∸ 1))) (splits r)
    where
    here′ : Word → Nat → Word × Word → Nat → List Word
    here′ u x (m , v) lo =
      if memW m (block lo x) then mapK (λ part → u ++ part ++ v) (block lo x) else []

------------------------------------------------------------------------
-- Tiles.

record Raw : Set where
  constructor tile
  field
    P F G Q : Word
open Raw

isRow0 isRow1 : Ev → Bool
isRow0 e = not (row e)
isRow1 e = row e

nonempty : Word → Bool
nonempty []      = false
nonempty (_ ∷ _) = true

cols : Word → List Nat
cols = mapK col

disjoint : List Nat → List Nat → Bool
disjoint xs ys = all (λ x → not (elem x ys)) xs

isE : Maybe State → Bool
isE (just s) = eqSt s E
isE nothing  = false

tileOK : Raw → Bool
tileOK (tile P F G Q) =
  isE (run S (P ++ G ++ F ++ Q)) ∧ isE (run S (P ++ F ++ G ++ Q)) ∧
  nonempty F ∧ nonempty G ∧ all isRow0 F ∧ all isRow1 G ∧ disjoint (cols F) (cols G)

record Tile : Set where
  constructor _∣_
  field
    raw : Raw
    ok  : T (tileOK raw)
open Tile

-- Every candidate (P , G , F , Q) cut out of a schedule.
quads : Word → List Raw
quads w = concatMapK (λ a → concatMapK (λ b → mapK (λ c → tile (fst a) (fst c) (fst b) (snd c))
                                                   (splits (snd b)))
                                       (splits (snd a)))
                     (splits w)

tiles : List Raw
tiles = filter tileOK (concatMapK quads (sched S E))

private
  isE-sound : ∀ m → T (isE m) → m ≡ just E
  isE-sound (just s) h rewrite eqSt-sound s E h = refl

tile-complete : ∀ (t : Tile) → raw t ∈L tiles
tile-complete (tile P F G Q ∣ h) =
  ∈-filter tileOK _
    (∈-concatMap quads (sched S E)
      (sched-complete S E (P ++ G ++ F ++ Q) (isE-sound _ (∧-l (isE (run S (P ++ G ++ F ++ Q))) _ h)))
      (∈-concatMap _ (splits (P ++ G ++ F ++ Q)) (splits-complete P (G ++ F ++ Q))
        (∈-concatMap _ (splits (G ++ F ++ Q)) (splits-complete G (F ++ Q))
          (∈-map⁺ (λ c → tile P (fst c) G (snd c)) (splits-complete F Q)))))
    h

------------------------------------------------------------------------
-- The congruence.

data Sg : Set where
  pos neg : Tile → Sg

GW : Set
GW = List Sg

after : Word → Maybe State
after u = run S u

infix 4 _≈_
data _≈_ : GW → GW → Set where
  ≈-refl  : ∀ {u} → u ≈ u
  ≈-sym   : ∀ {u v} → u ≈ v → v ≈ u
  ≈-trans : ∀ {u v w} → u ≈ v → v ≈ w → u ≈ w
  ≈-ctx   : ∀ l r {u v} → u ≈ v → l ++ u ++ r ≈ l ++ v ++ r
  cancel₁ : ∀ t → pos t ∷ neg t ∷ [] ≈ []
  cancel₂ : ∀ t → neg t ∷ pos t ∷ [] ≈ []
  -- (K15) on the pads: the same generator.
  pad-P   : ∀ (t t′ : Tile) →
            P (raw t′) ∈L nb (just S) (P (raw t)) →
            F (raw t′) ≡ F (raw t) → G (raw t′) ≡ G (raw t) → Q (raw t′) ≡ Q (raw t) →
            pos t ∷ [] ≈ pos t′ ∷ []
  pad-Q   : ∀ (t t′ : Tile) →
            Q (raw t′) ∈L nb (after (P (raw t) ++ G (raw t) ++ F (raw t))) (Q (raw t)) →
            P (raw t′) ≡ P (raw t) → F (raw t′) ≡ F (raw t) → G (raw t′) ≡ G (raw t) →
            pos t ∷ [] ≈ pos t′ ∷ []
  -- The two splits.
  split-F : ∀ (a b c : Tile) F₁ F₂ → F (raw c) ≡ F₁ ++ F₂ →
            raw a ≡ tile (P (raw c)) F₁ (G (raw c)) (F₂ ++ Q (raw c)) →
            raw b ≡ tile (P (raw c) ++ F₁) F₂ (G (raw c)) (Q (raw c)) →
            pos a ∷ pos b ∷ [] ≈ pos c ∷ []
  split-G : ∀ (a b c : Tile) G₁ G₂ → G (raw c) ≡ G₁ ++ G₂ →
            raw a ≡ tile (P (raw c) ++ G₁) (F (raw c)) G₂ (Q (raw c)) →
            raw b ≡ tile (P (raw c)) (F (raw c)) G₁ (G₂ ++ Q (raw c)) →
            pos a ∷ pos b ∷ [] ≈ pos c ∷ []

------------------------------------------------------------------------
-- The two tiles of Part G.

X Y : Tile
X = tile (ev false 4 ∷ []) (ev false 3 ∷ []) (ev true 4 ∷ [])
         (ev true 3 ∷ ev false 2 ∷ ev false 1 ∷ ev true 2 ∷ ev true 1 ∷ []) ∣ tt
Y = tile (ev false 4 ∷ ev false 3 ∷ ev true 4 ∷ ev true 3 ∷ ev false 2 ∷ [])
         (ev false 1 ∷ []) (ev true 2 ∷ []) (ev true 1 ∷ []) ∣ tt

commutator : GW
commutator = pos X ∷ pos Y ∷ neg X ∷ neg Y ∷ []

------------------------------------------------------------------------
-- S₃, with sa = (0 1) and sb = (1 2); products are diagrammatic.

data S3 : Set where
  e sa sb sab sba saba : S3

infixl 7 _·_
_·_ : S3 → S3 → S3
e · y = y
sa · e = sa
sa · sa = e
sa · sb = sab
sa · sab = sb
sa · sba = saba
sa · saba = sba
sb · e = sb
sb · sa = sba
sb · sb = e
sb · sab = saba
sb · sba = sa
sb · saba = sab
sab · e = sab
sab · sa = saba
sab · sb = sa
sab · sab = sba
sab · sba = e
sab · saba = sb
sba · e = sba
sba · sa = sb
sba · sb = saba
sba · sab = e
sba · sba = sab
sba · saba = sa
saba · e = saba
saba · sa = sab
saba · sb = sba
saba · sab = sa
saba · sba = sb
saba · saba = e

inv : S3 → S3
inv e = e
inv sa = sa
inv sb = sb
inv sab = sba
inv sba = sab
inv saba = saba

eqS3 : S3 → S3 → Bool
eqS3 e e = true
eqS3 sa sa = true
eqS3 sb sb = true
eqS3 sab sab = true
eqS3 sba sba = true
eqS3 saba saba = true
eqS3 _ _ = false

allS3 : List S3
allS3 = e ∷ sa ∷ sb ∷ sab ∷ sba ∷ saba ∷ []

private
  eqS3-sound : ∀ x y → T (eqS3 x y) → x ≡ y
  eqS3-sound e e _ = refl
  eqS3-sound sa sa _ = refl
  eqS3-sound sb sb _ = refl
  eqS3-sound sab sab _ = refl
  eqS3-sound sba sba _ = refl
  eqS3-sound saba saba _ = refl

  in-all : ∀ x → x ∈L allS3
  in-all e = here
  in-all sa = there here
  in-all sb = there (there here)
  in-all sab = there (there (there here))
  in-all sba = there (there (there (there here)))
  in-all saba = there (there (there (there (there here))))

  assocB : S3 → S3 → S3 → Bool
  assocB x y z = eqS3 ((x · y) · z) (x · (y · z))

  assoc-all : T (all (λ x → all (λ y → all (λ z → assocB x y z) allS3) allS3) allS3)
  assoc-all = tt

  assoc : ∀ x y z → (x · y) · z ≡ x · (y · z)
  assoc x y z = eqS3-sound _ _
    (all-∈ (assocB x y) allS3
      (all-∈ (λ y → all (assocB x y) allS3) allS3
        (all-∈ (λ x → all (λ y → all (assocB x y) allS3) allS3) allS3 assoc-all (in-all x))
        (in-all y))
      (in-all z))

  unit-r : ∀ x → x · e ≡ x
  unit-r e = refl
  unit-r sa = refl
  unit-r sb = refl
  unit-r sab = refl
  unit-r sba = refl
  unit-r saba = refl

  inv-r : ∀ x → x · inv x ≡ e
  inv-r e = refl
  inv-r sa = refl
  inv-r sb = refl
  inv-r sab = refl
  inv-r sba = refl
  inv-r saba = refl

  inv-l : ∀ x → inv x · x ≡ e
  inv-l e = refl
  inv-l sa = refl
  inv-l sb = refl
  inv-l sab = refl
  inv-l sba = refl
  inv-l saba = refl

------------------------------------------------------------------------
-- The homomorphism: X ↦ sa, Y ↦ sb, every other tile ↦ e.
-- A tile is read as X when it sits at the state (3,4) with F = (0,3),
-- G = (1,4) and Q starting with (1,3); as Y when it sits at (1,2) with
-- F = (0,1), G = (1,2) and P ending with (0,2). (These are invariants
-- of the pads' (K15) classes; the checks below confirm what is needed.)

lastIs : Ev → Word → Bool
lastIs x []          = false
lastIs x (y ∷ [])    = eqEv x y
lastIs x (y ∷ z ∷ w) = lastIs x (z ∷ w)

firstIs : Ev → Word → Bool
firstIs x []      = false
firstIs x (y ∷ _) = eqEv x y

atState : Word → State → Bool
atState u s with run S u
... | just s′ = eqSt s′ s
... | nothing = false

isX isY : Raw → Bool
isX (tile P F G Q) = atState P (3 , 4) ∧ eqW F (ev false 3 ∷ []) ∧ eqW G (ev true 4 ∷ []) ∧
                     firstIs (ev true 3) Q
isY (tile P F G Q) = atState P (1 , 2) ∧ eqW F (ev false 1 ∷ []) ∧ eqW G (ev true 2 ∷ []) ∧
                     lastIs (ev false 2) P

φ : Raw → S3
φ t = if isX t then sa else if isY t then sb else e

⟦_⟧ : GW → S3
⟦ [] ⟧        = e
⟦ pos t ∷ w ⟧ = φ (raw t) · ⟦ w ⟧
⟦ neg t ∷ w ⟧ = inv (φ (raw t)) · ⟦ w ⟧

------------------------------------------------------------------------
-- The finite checks.

padOK : Raw → Bool
padOK (tile P F G Q) =
  all (λ P′ → eqS3 (φ (tile P′ F G Q)) (φ (tile P F G Q))) (nb (just S) P) ∧
  all (λ Q′ → eqS3 (φ (tile P F G Q′)) (φ (tile P F G Q))) (nb (after (P ++ G ++ F)) Q)

splitOK : Raw → Bool
splitOK (tile P F G Q) =
  all (λ fs → eqS3 (φ (tile P (fst fs) G (snd fs ++ Q)) · φ (tile (P ++ fst fs) (snd fs) G Q))
                   (φ (tile P F G Q))) (splits F) ∧
  all (λ gs → eqS3 (φ (tile (P ++ fst gs) F (snd gs) Q) · φ (tile P F (fst gs) (snd gs ++ Q)))
                   (φ (tile P F G Q))) (splits G)

pads-ok : T (all padOK tiles)
pads-ok = tt

splits-ok : T (all splitOK tiles)
splits-ok = tt

-- Sanity: 14 schedules, and X, Y are read as sa, sb.
length′ : List Word → Nat
length′ []       = 0
length′ (_ ∷ xs) = suc (length′ xs)

sched-count : length′ (sched S E) ≡ 14
sched-count = refl

------------------------------------------------------------------------
-- Soundness of the reading.

private
  ⟦++⟧ : ∀ u v → ⟦ u ++ v ⟧ ≡ ⟦ u ⟧ · ⟦ v ⟧
  ⟦++⟧ []            v = refl
  ⟦++⟧ (pos t ∷ u) v rewrite ⟦++⟧ u v = sym (assoc (φ (raw t)) ⟦ u ⟧ ⟦ v ⟧)
  ⟦++⟧ (neg t ∷ u) v rewrite ⟦++⟧ u v = sym (assoc (inv (φ (raw t))) ⟦ u ⟧ ⟦ v ⟧)

  padOK-of : ∀ t → padOK (raw t) ≡ true
  padOK-of t = T≡ (all-∈ padOK tiles pads-ok (tile-complete t))

  splitOK-of : ∀ t → splitOK (raw t) ≡ true
  splitOK-of t = T≡ (all-∈ splitOK tiles splits-ok (tile-complete t))

  pad-P-sound : ∀ (t t′ : Tile) → P (raw t′) ∈L nb (just S) (P (raw t)) →
                F (raw t′) ≡ F (raw t) → G (raw t′) ≡ G (raw t) → Q (raw t′) ≡ Q (raw t) →
                φ (raw t) ≡ φ (raw t′)
  pad-P-sound (tile P F G Q ∣ h) (tile P′ F′ G′ Q′ ∣ h′) m refl refl refl =
    sym (eqS3-sound _ _ (all-∈ (λ P″ → eqS3 (φ (tile P″ F G Q)) (φ (tile P F G Q))) _
      (∧-l (all (λ P″ → eqS3 (φ (tile P″ F G Q)) (φ (tile P F G Q))) (nb (just S) P)) _
        (≡T (padOK-of (tile P F G Q ∣ h)))) m))

  pad-Q-sound : ∀ (t t′ : Tile) →
                Q (raw t′) ∈L nb (after (P (raw t) ++ G (raw t) ++ F (raw t))) (Q (raw t)) →
                P (raw t′) ≡ P (raw t) → F (raw t′) ≡ F (raw t) → G (raw t′) ≡ G (raw t) →
                φ (raw t) ≡ φ (raw t′)
  pad-Q-sound (tile P F G Q ∣ h) (tile P′ F′ G′ Q′ ∣ h′) m refl refl refl =
    sym (eqS3-sound _ _ (all-∈ (λ Q″ → eqS3 (φ (tile P F G Q″)) (φ (tile P F G Q))) _
      (∧-r (all (λ P″ → eqS3 (φ (tile P″ F G Q)) (φ (tile P F G Q))) (nb (just S) P)) _
        (≡T (padOK-of (tile P F G Q ∣ h)))) m))

  split-F-sound : ∀ (a b c : Tile) F₁ F₂ → F (raw c) ≡ F₁ ++ F₂ →
                  raw a ≡ tile (P (raw c)) F₁ (G (raw c)) (F₂ ++ Q (raw c)) →
                  raw b ≡ tile (P (raw c) ++ F₁) F₂ (G (raw c)) (Q (raw c)) →
                  φ (raw a) · φ (raw b) ≡ φ (raw c)
  split-F-sound (ra ∣ _) (rb ∣ _) (tile P F G Q ∣ h) F₁ F₂ refl refl refl =
    eqS3-sound _ _ (all-∈ _ (splits (F₁ ++ F₂))
      (∧-l (all _ (splits (F₁ ++ F₂))) _ (≡T (splitOK-of (tile P (F₁ ++ F₂) G Q ∣ h))))
      (splits-complete F₁ F₂))

  split-G-sound : ∀ (a b c : Tile) G₁ G₂ → G (raw c) ≡ G₁ ++ G₂ →
                  raw a ≡ tile (P (raw c) ++ G₁) (F (raw c)) G₂ (Q (raw c)) →
                  raw b ≡ tile (P (raw c)) (F (raw c)) G₁ (G₂ ++ Q (raw c)) →
                  φ (raw a) · φ (raw b) ≡ φ (raw c)
  split-G-sound (ra ∣ _) (rb ∣ _) (tile P F G Q ∣ h) G₁ G₂ refl refl refl =
    eqS3-sound _ _ (all-∈ _ (splits (G₁ ++ G₂))
      (∧-r (all _ (splits F)) (all _ (splits (G₁ ++ G₂))) (≡T (splitOK-of (tile P F (G₁ ++ G₂) Q ∣ h))))
      (splits-complete G₁ G₂))

sound : ∀ {u v} → u ≈ v → ⟦ u ⟧ ≡ ⟦ v ⟧
sound ≈-refl = refl
sound (≈-sym d) = sym (sound d)
sound (≈-trans d d′) = trans (sound d) (sound d′)
sound (≈-ctx l r {u} {v} d)
  rewrite ⟦++⟧ l (u ++ r) | ⟦++⟧ l (v ++ r) | ⟦++⟧ u r | ⟦++⟧ v r | sound d = refl
sound (cancel₁ t) rewrite unit-r (inv (φ (raw t))) = inv-r (φ (raw t))
sound (cancel₂ t) rewrite unit-r (φ (raw t)) = inv-l (φ (raw t))
sound (pad-P t t′ m eF eG eQ)
  rewrite unit-r (φ (raw t)) | unit-r (φ (raw t′)) = pad-P-sound t t′ m eF eG eQ
sound (pad-Q t t′ m eP eF eG)
  rewrite unit-r (φ (raw t)) | unit-r (φ (raw t′)) = pad-Q-sound t t′ m eP eF eG
sound (split-F a b c F₁ F₂ e₁ e₂ e₃)
  rewrite unit-r (φ (raw b)) | unit-r (φ (raw c)) = split-F-sound a b c F₁ F₂ e₁ e₂ e₃
sound (split-G a b c G₁ G₂ e₁ e₂ e₃)
  rewrite unit-r (φ (raw b)) | unit-r (φ (raw c)) = split-G-sound a b c G₁ G₂ e₁ e₂ e₃

------------------------------------------------------------------------
-- The obstruction.

commutator-value : ⟦ commutator ⟧ ≡ sba
commutator-value = refl

commutator≠1 : ¬ (commutator ≈ [])
commutator≠1 d with trans (sym commutator-value) (sound d)
... | ()

-- Equivalently, X and Y do not commute.
XY≉YX : ¬ (pos X ∷ pos Y ∷ [] ≈ pos Y ∷ pos X ∷ [])
XY≉YX d with sound d
... | ()
