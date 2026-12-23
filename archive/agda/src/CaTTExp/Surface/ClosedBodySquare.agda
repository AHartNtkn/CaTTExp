------------------------------------------------------------------------
-- The square of closed bodies (ledger S66(c); researcher answer
-- notes/conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md,
-- independent check notes/archive/reviews/semistrict-surface-heads-r2-2026-12-22.md).
--
-- A binder B on closed bodies over one bound point has, as its body
-- action, a free comparison P s t : B s → B t for every pair of bodies.
-- With a₀ = 1ₓ, a₁ = 1ₓ ; 1ₓ (raw-parallel, equal by U) and the corners
-- b_ij = a_i ; a_j, the surface joins L₀(a₀) to R₀(a₀) by conversion and
-- three marked 2-cells d, but no closed 2-term has that type.
--
-- What is checked here.
-- 1. The weight of every arrow term (§2 of the answer), in 𝔽₂², with the
--    comparison weights p fixed by the row and column rules (2).
-- 2. Every action square (for all pairs of bodies, rows and columns), and
--    the three d's, have equiweight faces: `sqL-eq`, `sqR-eq`, `d-eq`.
-- 3. Separation, `separation`: in the syntax Tm2 of closed 2-terms below,
--    every term has equiweight faces, so the query L₀(a₀) ⇒ R₀(a₀), of
--    defect 11, has no term: `no-query`.
--    Tm2 has the action squares, the d's, any 2-generator whose faces have
--    equal weight (this covers equal-image coherences, the destructor
--    cells λ, ρ of arrows, and the marked heads (4) of the answer, all of
--    which have equiweight faces by the answer's §3), the unmarked heads
--    (5) (which need a triangle term with nonzero defect), whiskering by
--    arbitrary arrows, vertical composition, and inverses.
-- 4. The two composite transports around the square, U and W, have
--    different weights, so one cell U ⇒ W breaks the invariant: `U≢W`.
-- 5. The surface chain: a list of steps, each either a body conversion
--    a₀ ↔ a₁ inside one L or R, or one of the d's, from L₀(a₀) to R₀(a₀):
--    `surface-chain`.
--
-- Scope (paper steps, not encoded):
-- * that Tm2 contains every closed 2-term of the answer's theory T (the
--   case list of the answer's §4, re-checked in the review §3);
-- * `eqw` ASSUMES equal weights for the generators it admits (equal-image
--   coherences, λ and ρ of arrows, the marked heads (4)); for heads (4)
--   that is the induction step over their marked arguments (answer §4),
--   which is a paper step here;
-- * the surface chain's conversion steps are constructors: a₀ ≈ a₁
--   (1ₓ ≈ 1ₓ ; 1ₓ by U, congruence in bodies) and the typing of each step
--   in T_≈ are not derived;
-- * heads of dimension ≥ 3 and the action obligations (C1), (C2′) beyond
--   the L and R squares are not encoded: the module shows the query is
--   empty, not that the signature meets the hypotheses of the question;
-- * that a cell U ⇒ W repairs the example is not encoded (only U≢W).
-- Arrow terms are untyped and marks are ignored, so the invariant is
-- proved for a superset of the well-typed terms.
------------------------------------------------------------------------
module CaTTExp.Surface.ClosedBodySquare where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- 𝔽₂² weights

record W2 : Set where
  constructor w
  field
    c1 c2 : Bool

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

_+w_ : W2 → W2 → W2
w a b +w w c d = w (xor a c) (xor b d)

infixl 6 _+w_

0w e q : W2
0w = w false false
e  = w true true
q  = w true false

------------------------------------------------------------------------
-- Bodies: raw loops on the bound point x, built from 1ₓ and composition.

data Bd : Set where
  idx : Bd
  cmp : Bd → Bd → Bd
  oth : Nat → Bd           -- every other raw loop (inverses of marked loops,
                           -- other line coherences), by name

data Bit : Set where
  i0 i1 : Bit

a : Bit → Bd
a i0 = idx
a i1 = cmp idx idx

b : Bit → Bit → Bd
b i j = cmp (a i) (a j)

-- Recognize a₀, a₁.
isA : Bd → Maybe Bit
isA idx = just i0
isA (cmp idx idx) = just i1
isA _ = nothing

isA-a : ∀ j → isA (a j) ≡ just j
isA-a i0 = refl
isA-a i1 = refl

_==b_ : Bit → Bit → Bool
i0 ==b i0 = true
i1 ==b i1 = true
_  ==b _  = false

==b-refl : ∀ j → (j ==b j) ≡ true
==b-refl i0 = refl
==b-refl i1 = refl

_==B_ : Bd → Bd → Bool
idx ==B idx = true
cmp s t ==B cmp s′ t′ = (s ==B s′) ∧ (t ==B t′)
_ ==B _ = false

------------------------------------------------------------------------
-- Weights of L, R (§2 of the answer).

l : Bit → Bd → W2
l i0 s = 0w
l i1 s = if s ==B idx then e else 0w

r : Bit → Bd → W2
r i0 s = e
r i1 s = 0w

fromMaybe : W2 → Maybe W2 → W2
fromMaybe d nothing = d
fromMaybe d (just x) = x

-- Column rule on P(s₁;s₂, t₁;t₂): s₂ = t₂ = a_j.
colW : Maybe Bit → Maybe Bit → Bd → Bd → Maybe W2
colW (just j) (just j′) s₁ t₁ = if j ==b j′ then just (l j t₁ +w l j s₁) else nothing
colW _ _ _ _ = nothing

-- Row rule: s₁ = t₁ = a_i.
rowW : Maybe Bit → Maybe Bit → Bd → Bd → Maybe W2
rowW (just i) (just i′) s₂ t₂ = if i ==b i′ then just (r i t₂ +w r i s₂) else nothing
rowW _ _ _ _ = nothing

-- The one off-pattern choice: D = P_{b00,b11} and its reverse have weight q.
off : Bd → Bd → W2
off s t = if ((s ==B b i0 i0) ∧ (t ==B b i1 i1)) ∨ ((s ==B b i1 i1) ∧ (t ==B b i0 i0))
          then q else 0w

p : Bd → Bd → W2
p (cmp s₁ s₂) (cmp t₁ t₂) =
  fromMaybe (fromMaybe (off (cmp s₁ s₂) (cmp t₁ t₂)) (rowW (isA s₁) (isA t₁) s₂ t₂))
            (colW (isA s₂) (isA t₂) s₁ t₁)
p _ _ = 0w

------------------------------------------------------------------------
-- Closed arrow terms (untyped) and their weights.

data Ob : Set where
  C  : Ob
  Bo : Bd → Ob

data Ar : Set where
  L R  : Bit → Bd → Ar        -- L j s : C → B(s ; a_j),  R i s : C → B(a_i ; s)
  P    : Bd → Bd → Ar         -- P s t : B s → B t
  idA  : Ob → Ar
  _⨾_  : Ar → Ar → Ar
  inv  : Ar → Ar              -- either inverse of a marked arrow
  lin  : List Ar → Ar         -- any other arrow coherence over a line

infixl 7 _⨾_

wt : Ar → W2
wts : List Ar → W2
wt (L j s) = l j s
wt (R i s) = r i s
wt (P s t) = p s t
wt (idA o) = 0w
wt (f ⨾ g) = wt f +w wt g
wt (inv f) = wt f            -- negation is the identity in 𝔽₂²
wt (lin fs) = wts fs
wts [] = 0w
wts (f ∷ fs) = wt f +w wts fs

------------------------------------------------------------------------
-- Algebra of 𝔽₂².

private
  xor-ff : ∀ x → xor x x ≡ false
  xor-ff false = refl
  xor-ff true = refl

  xor-assoc : ∀ x y z → xor (xor x y) z ≡ xor x (xor y z)
  xor-assoc false y z = refl
  xor-assoc true false z = refl
  xor-assoc true true false = refl
  xor-assoc true true true = refl

  xor-comm : ∀ x y → xor x y ≡ xor y x
  xor-comm false false = refl
  xor-comm false true = refl
  xor-comm true false = refl
  xor-comm true true = refl

uu : ∀ u → u +w u ≡ 0w
uu (w x y) = cong₂ w (xor-ff x) (xor-ff y)

-- u + (v + u) = v: the cancellation the squares need.
cancel : ∀ u v → u +w (v +w u) ≡ v
cancel (w x₁ x₂) (w y₁ y₂) = cong₂ w (k x₁ y₁) (k x₂ y₂)
  where
    k : ∀ x y → xor x (xor y x) ≡ y
    k x y = trans (cong (xor x) (xor-comm y x))
            (trans (sym (xor-assoc x x y)) (cong (λ z → xor z y) (xor-ff x)))

0+ : ∀ u → 0w +w u ≡ u
0+ (w x y) = refl

------------------------------------------------------------------------
-- 2. The row and column rules hold for every pair of bodies.

p-col : ∀ j s t → p (cmp s (a j)) (cmp t (a j)) ≡ l j t +w l j s
p-col i0 s t = refl
p-col i1 s t = refl

r-const : ∀ i s t → r i s ≡ r i t
r-const i0 s t = refl
r-const i1 s t = refl

-- Where the column rule also fires on a row pair, it gives 0, as does the row rule.
row-col : ∀ i s t m m′ → fromMaybe (r i t +w r i s) (colW m m′ (a i) (a i)) ≡ r i t +w r i s
row-col i s t (just j) (just j′) with j ==b j′
... | true  = trans (uu (l j (a i))) (sym (trans (cong (λ z → z +w r i s) (r-const i t s)) (uu (r i s))))
... | false = refl
row-col i s t (just j) nothing = refl
row-col i s t nothing m′ = refl

p-row : ∀ i s t → p (cmp (a i) s) (cmp (a i) t) ≡ r i t +w r i s
p-row i0 s t = row-col i0 s t (isA s) (isA t)
p-row i1 s t = row-col i1 s t (isA s) (isA t)

------------------------------------------------------------------------
-- The two composite transports around the square, and the diagonal.

U W D : Ar
U = P (b i0 i0) (b i1 i0) ⨾ P (b i1 i0) (b i1 i1)
W = P (b i0 i0) (b i0 i1) ⨾ P (b i0 i1) (b i1 i1)
D = P (b i0 i0) (b i1 i1)

wt-U : wt U ≡ 0w
wt-U = refl
wt-W : wt W ≡ e
wt-W = refl
wt-D : wt D ≡ q
wt-D = refl

-- 4. U and W have different weights.
U≢W : ¬ (wt U ≡ wt W)
U≢W ()

------------------------------------------------------------------------
-- 3. Closed 2-terms and separation.

data Tm2 : Set
src tgt : Tm2 → Ar

data Tm2 where
  -- the body-action squares of L and R, for every change of body
  sqL : Bit → Bd → Bd → Tm2
  sqR : Bit → Bd → Bd → Tm2
  -- the three marked corner 2-cells
  d10 d11 d01 : Tm2
  -- any 2-generator with equiweight faces: equal-image coherences,
  -- λ and ρ of arrows, the marked heads (4)
  eqw : (f g : Ar) → wt f ≡ wt g → Tm2
  -- the unmarked heads (5): they need a triangle term z : U ⇒ D or W ⇒ D
  h5U : (z : Tm2) → src z ≡ U → tgt z ≡ D → Ar → Ar → Tm2
  h5W : (z : Tm2) → src z ≡ W → tgt z ≡ D → Ar → Ar → Tm2
  -- whiskering by arrows, vertical composition, inverses
  wl  : Ar → Tm2 → Tm2
  wr  : Tm2 → Ar → Tm2
  vc  : (t u : Tm2) → tgt t ≡ src u → Tm2
  i2  : Tm2 → Tm2

src (sqL j s t) = L j s ⨾ P (cmp s (a j)) (cmp t (a j))
src (sqR i s t) = R i s ⨾ P (cmp (a i) s) (cmp (a i) t)
src d10 = L i0 (a i1)
src d11 = R i1 (a i1)
src d01 = L i1 (a i0)
src (eqw f g _) = f
src (h5U _ _ _ f g) = f
src (h5W _ _ _ f g) = f
src (wl f t) = f ⨾ src t
src (wr t f) = src t ⨾ f
src (vc t u _) = src t
src (i2 t) = tgt t

tgt (sqL j s t) = idA C ⨾ L j t
tgt (sqR i s t) = idA C ⨾ R i t
tgt d10 = R i1 (a i0)
tgt d11 = L i1 (a i1)
tgt d01 = R i0 (a i1)
tgt (eqw f g _) = g
tgt (h5U _ _ _ f g) = g
tgt (h5W _ _ _ f g) = g
tgt (wl f t) = f ⨾ tgt t
tgt (wr t f) = tgt t ⨾ f
tgt (vc t u _) = tgt u
tgt (i2 t) = src t

sqL-eq : ∀ j s t → wt (src (sqL j s t)) ≡ wt (tgt (sqL j s t))
sqL-eq j s t = trans (cong (λ z → l j s +w z) (p-col j s t))
                     (trans (cancel (l j s) (l j t)) (sym (0+ (l j t))))

sqR-eq : ∀ i s t → wt (src (sqR i s t)) ≡ wt (tgt (sqR i s t))
sqR-eq i s t = trans (cong (λ z → r i s +w z) (p-row i s t))
                     (trans (cancel (r i s) (r i t)) (sym (0+ (r i t))))

d-eq : (wt (src d10) ≡ wt (tgt d10)) × (wt (src d11) ≡ wt (tgt d11)) × (wt (src d01) ≡ wt (tgt d01))
d-eq = refl , refl , refl

private
  0≢q : ¬ (0w ≡ q)
  0≢q ()
  e≢q : ¬ (e ≡ q)
  e≢q ()
  0≢e : ¬ (0w ≡ e)
  0≢e ()

-- Separation: every closed 2-term has equiweight faces.
separation : ∀ t → wt (src t) ≡ wt (tgt t)
separation (sqL j s t) = sqL-eq j s t
separation (sqR i s t) = sqR-eq i s t
separation d10 = refl
separation d11 = refl
separation d01 = refl
separation (eqw f g x) = x
separation (h5U z eU eD f g) =
  ⊥-elim (0≢q (trans (sym (cong wt eU)) (trans (separation z) (cong wt eD))))
separation (h5W z eW eD f g) =
  ⊥-elim (e≢q (trans (sym (cong wt eW)) (trans (separation z) (cong wt eD))))
separation (wl f t) = cong (λ z → wt f +w z) (separation t)
separation (wr t f) = cong (λ z → z +w wt f) (separation t)
separation (vc t u x) = trans (separation t) (trans (cong wt x) (separation u))
separation (i2 t) = sym (separation t)

-- The query L₀(a₀) ⇒ R₀(a₀) has no closed 2-term.
no-query : ∀ t → src t ≡ L i0 (a i0) → tgt t ≡ R i0 (a i0) → ⊥
no-query t es et = 0≢e (trans (sym (cong wt es)) (trans (separation t) (cong wt et)))

------------------------------------------------------------------------
-- 5. The surface chain: body conversions a₀ ↔ a₁ inside L and R
-- (raw-parallel, 1ₓ ≈ 1ₓ ; 1ₓ by U, congruence in bodies) and the d's.

data Step : Ar → Ar → Set where
  convL : ∀ j i i′ → Step (L j (a i)) (L j (a i′))
  convR : ∀ j i i′ → Step (R j (a i)) (R j (a i′))
  cell  : (t : Tm2) → Step (src t) (tgt t)

data Path : Ar → Ar → Set where
  done : ∀ {f} → Path f f
  _∷ₚ_ : ∀ {f g h} → Step f g → Path g h → Path f h

infixr 5 _∷ₚ_

surface-chain : Path (L i0 (a i0)) (R i0 (a i0))
surface-chain =
  convL i0 i0 i1 ∷ₚ cell d10 ∷ₚ convR i1 i0 i1 ∷ₚ cell d11 ∷ₚ
  convL i1 i1 i0 ∷ₚ cell d01 ∷ₚ convR i0 i1 i0 ∷ₚ done
