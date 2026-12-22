------------------------------------------------------------------------
-- The equation missing from step (a) of notes/raw-inner-interchange-gray.md
-- (ledger S65; independent check notes/reviews/raw-inner-interchange-gray-2026-12-22.md §2).
--
-- Rank-2 words in one hom (x, z) over the row a : p ⇒ q, b : q ⇒ r,
-- with cut-0 whiskering by an arrow word g, which is either the
-- identity 1ₓ or a generic non-identity arrow f.
--
--   lhs = 1ₓ ▷ (a ; b)       rhs = (1ₓ ▷ a) ; (1ₓ ▷ b)
--
-- 1. lhs and rhs have literally the same type (raw-parallel): `lhs-rhs-src`, `lhs-rhs-tgt`.
-- 2. They are equal in the free {A, U}-algebra: `AU-eq`. That algebra is modelled
--    by an interpretation sound for every generating law of {A, U} on
--    these words, including the cut-0 unit law 1ₓ ▷ c = c (`⟦_⟧AU`, `soundAU`).
--    So the pair is an instance of clause (i).
-- 3. They are NOT equal in the theory D^G of the note as first written
--    (temporal laws, whisker identity law, congruence): `DG-misses`.
-- 4. They ARE equal in the repaired theory D̃^G, which adds distribution
--    under identity whiskers: `DGt-has`.
-- 5. D̃^G still does not impose distribution under the non-identity
--    whisker f, which would be an instance of I₀: `DGt-no-dist-f`.
--
-- Scope: this checks the defect and the repair on the one row used by the
-- review's counterexample. It does not formalize Proposition 2.2′ (that
-- D̃^G suffices in general); that is the review's paper proof and its
-- finite word test (tools/researcher-checks/raw-inner-interchange-2026-12-22).
------------------------------------------------------------------------
module CaTTExp.Surface.IdWhiskerDist where

open import CaTTExp.Prelude

-- Arrow words used as cut-0 whiskers.
data Arr : Set where
  idx : Arr   -- the identity 1ₓ
  f   : Arr   -- a generic non-identity arrow

-- 1-cell words in the hom (the literal boundaries of 2-cell words).
data One : Set where
  p q r : One
  cmp   : Arr → One → One    -- g ; s

-- Rank-2 words.
data W : Set where
  va vb : W
  one   : One → W            -- temporal identity on a 1-cell word
  _⨾_   : W → W → W          -- temporal composite
  wh    : Arr → W → W        -- cut-0 whisker g ▷ w

infixl 6 _⨾_

-- Literal source and target (the raw type of a word).
src tgt : W → One
src va = p
src vb = q
src (one s) = s
src (w ⨾ v) = src w
src (wh g w) = cmp g (src w)
tgt va = q
tgt vb = r
tgt (one s) = s
tgt (w ⨾ v) = tgt v
tgt (wh g w) = cmp g (tgt w)

lhs rhs : W
lhs = wh idx (va ⨾ vb)
rhs = wh idx va ⨾ wh idx vb

-- 1. Raw-parallel: literally the same type.
lhs-rhs-src : src lhs ≡ src rhs
lhs-rhs-src = refl

lhs-rhs-tgt : tgt lhs ≡ tgt rhs
lhs-rhs-tgt = refl

------------------------------------------------------------------------
-- Congruence closure of a set of generating equations.

module Theory (Gen : W → W → Set) where
  infix 4 _≈_
  data _≈_ : W → W → Set where
    gen   : ∀ {w v} → Gen w v → w ≈ v
    rfl   : ∀ {w} → w ≈ w
    sy    : ∀ {w v} → w ≈ v → v ≈ w
    tr    : ∀ {w v u} → w ≈ v → v ≈ u → w ≈ u
    cong⨾ : ∀ {w w′ v v′} → w ≈ w′ → v ≈ v′ → (w ⨾ v) ≈ (w′ ⨾ v′)
    congw : ∀ {g w w′} → w ≈ w′ → wh g w ≈ wh g w′

-- Interpretations into a monoid of token lists, and soundness of a theory
-- whenever every generator is sound.
module Sound (⟦_⟧ : W → List Nat) (hom : ∀ w v → ⟦ w ⨾ v ⟧ ≡ ⟦ w ⟧ ++ ⟦ v ⟧)
             (whc : ∀ g {w w′} → ⟦ w ⟧ ≡ ⟦ w′ ⟧ → ⟦ wh g w ⟧ ≡ ⟦ wh g w′ ⟧)
             (Gen : W → W → Set) (gs : ∀ {w v} → Gen w v → ⟦ w ⟧ ≡ ⟦ v ⟧) where
  open Theory Gen
  sound : ∀ {w v} → w ≈ v → ⟦ w ⟧ ≡ ⟦ v ⟧
  sound (gen x) = gs x
  sound rfl = refl
  sound (sy d) = sym (sound d)
  sound (tr d e) = trans (sound d) (sound e)
  sound (cong⨾ {w} {w′} {v} {v′} d e) =
    trans (hom w v) (trans (cong₂ _++_ (sound d) (sound e)) (sym (hom w′ v′)))
  sound (congw {g} d) = whc g (sound d)

++-assoc : (xs ys zs : List Nat) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : (xs : List Nat) → xs ++ [] ≡ xs
++-[] [] = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

------------------------------------------------------------------------
-- 2. The free {A, U}-algebra, restricted to these words.
--
-- Generating laws: temporal associativity and units, cut-0 associativity
-- is vacuous here (whiskers are by single arrow words), the cut-0 unit
-- law 1ₓ ▷ w = w (U at cut 0; raw-parallel or not, it holds in the free
-- algebra), and the whisker identity law g ▷ 1_s = 1_{g;s}.
-- Model: a word is the list of its cells, with f ▷ − tagging each cell
-- with f (token 10 + n), and 1ₓ ▷ − the identity. Tokens: a = 0, b = 1.

tagf : List Nat → List Nat
tagf [] = []
tagf (n ∷ ns) = (10 + n) ∷ tagf ns

tagf-++ : (xs ys : List Nat) → tagf (xs ++ ys) ≡ tagf xs ++ tagf ys
tagf-++ [] ys = refl
tagf-++ (x ∷ xs) ys = cong ((10 + x) ∷_) (tagf-++ xs ys)

⟦_⟧AU : W → List Nat
⟦ va ⟧AU = 0 ∷ []
⟦ vb ⟧AU = 1 ∷ []
⟦ one s ⟧AU = []
⟦ w ⨾ v ⟧AU = ⟦ w ⟧AU ++ ⟦ v ⟧AU
⟦ wh idx w ⟧AU = ⟦ w ⟧AU
⟦ wh f w ⟧AU = tagf ⟦ w ⟧AU

data GenAU : W → W → Set where
  assoc : ∀ w v u → GenAU ((w ⨾ v) ⨾ u) (w ⨾ (v ⨾ u))
  lunit : ∀ s w → GenAU (one s ⨾ w) w
  runit : ∀ s w → GenAU (w ⨾ one s) w
  wunit : ∀ w → GenAU (wh idx w) w                     -- 1ₓ ▷ w = w
  wid   : ∀ g s → GenAU (wh g (one s)) (one (cmp g s))  -- g ▷ 1_s = 1_{g;s}

soundAU-gen : ∀ {w v} → GenAU w v → ⟦ w ⟧AU ≡ ⟦ v ⟧AU
soundAU-gen (assoc w v u) = ++-assoc ⟦ w ⟧AU ⟦ v ⟧AU ⟦ u ⟧AU
soundAU-gen (lunit s w) = refl
soundAU-gen (runit s w) = ++-[] ⟦ w ⟧AU
soundAU-gen (wunit w) = refl
soundAU-gen (wid idx s) = refl
soundAU-gen (wid f s) = refl

module TAU = Theory GenAU
open TAU using () renaming (_≈_ to _≈AU_)

-- lhs and rhs are equal in the free {A, U}-algebra: a derivation.
AU-eq : lhs ≈AU rhs
AU-eq = TAU.tr (TAU.gen (wunit (va ⨾ vb)))
               (TAU.sy (TAU.cong⨾ (TAU.gen (wunit va)) (TAU.gen (wunit vb))))

-- The model is sound for {A, U}, so it is a faithful-enough witness that
-- the AU interpretation respects the theory (and AU-eq is consistent with it).
soundAU : ∀ {w v} → w ≈AU v → ⟦ w ⟧AU ≡ ⟦ v ⟧AU
soundAU = Sound.sound ⟦_⟧AU (λ w v → refl) whc GenAU soundAU-gen
  where
    whc : ∀ g {w w′} → ⟦ w ⟧AU ≡ ⟦ w′ ⟧AU → ⟦ wh g w ⟧AU ≡ ⟦ wh g w′ ⟧AU
    whc idx e = e
    whc f e = cong tagf e

------------------------------------------------------------------------
-- 3. D^G as first written: temporal laws and the whisker identity law,
-- with every whisker an opaque identity-preserving operation.
-- Model: a whisker of a nonempty list is one boxed token, so it never
-- distributes. Only the length of an interpretation is used below.

data GenDG : W → W → Set where
  assoc : ∀ w v u → GenDG ((w ⨾ v) ⨾ u) (w ⨾ (v ⨾ u))
  lunit : ∀ s w → GenDG (one s ⨾ w) w
  runit : ∀ s w → GenDG (w ⨾ one s) w
  wid   : ∀ g s → GenDG (wh g (one s)) (one (cmp g s))

box : Arr → List Nat → List Nat
box g [] = []
box idx (n ∷ ns) = 100 ∷ []
box f (n ∷ ns) = 200 ∷ []

⟦_⟧DG : W → List Nat
⟦ va ⟧DG = 0 ∷ []
⟦ vb ⟧DG = 1 ∷ []
⟦ one s ⟧DG = []
⟦ w ⨾ v ⟧DG = ⟦ w ⟧DG ++ ⟦ v ⟧DG
⟦ wh g w ⟧DG = box g ⟦ w ⟧DG

soundDG-gen : ∀ {w v} → GenDG w v → ⟦ w ⟧DG ≡ ⟦ v ⟧DG
soundDG-gen (assoc w v u) = ++-assoc ⟦ w ⟧DG ⟦ v ⟧DG ⟦ u ⟧DG
soundDG-gen (lunit s w) = refl
soundDG-gen (runit s w) = ++-[] ⟦ w ⟧DG
soundDG-gen (wid g s) = refl

module TDG = Theory GenDG
open TDG using () renaming (_≈_ to _≈DG_)

soundDG : ∀ {w v} → w ≈DG v → ⟦ w ⟧DG ≡ ⟦ v ⟧DG
soundDG = Sound.sound ⟦_⟧DG (λ w v → refl) (λ g e → cong (box g) e) GenDG soundDG-gen

-- The two interpretations differ: one boxed token versus two.
private
  len : List Nat → Nat
  len [] = 0
  len (_ ∷ xs) = suc (len xs)

  1≢2 : ¬ (1 ≡ 2)
  1≢2 ()

DG-misses : ¬ (lhs ≈DG rhs)
DG-misses d = 1≢2 (cong len (soundDG d))

------------------------------------------------------------------------
-- 4. D̃^G: D^G plus distribution under identity whiskers (both sides of
-- each new equation have the same literal type).

data GenDGt : W → W → Set where
  old  : ∀ {w v} → GenDG w v → GenDGt w v
  dist : ∀ w v → GenDGt (wh idx (w ⨾ v)) (wh idx w ⨾ wh idx v)

module TDGt = Theory GenDGt
open TDGt using () renaming (_≈_ to _≈DGt_)

DGt-has : lhs ≈DGt rhs
DGt-has = TDGt.gen (dist va vb)

-- The new equations are raw-parallel at every instance.
dist-raw-parallel : ∀ w v → tgt w ≡ src v →
  (src (wh idx (w ⨾ v)) ≡ src (wh idx w ⨾ wh idx v)) ×
  (tgt (wh idx (w ⨾ v)) ≡ tgt (wh idx w ⨾ wh idx v))
dist-raw-parallel w v _ = refl , refl

------------------------------------------------------------------------
-- 5. D̃^G does not impose distribution under the non-identity whisker f.
-- Model: identity whiskers are the identity, f-whiskers box.

⟦_⟧t : W → List Nat
⟦ va ⟧t = 0 ∷ []
⟦ vb ⟧t = 1 ∷ []
⟦ one s ⟧t = []
⟦ w ⨾ v ⟧t = ⟦ w ⟧t ++ ⟦ v ⟧t
⟦ wh idx w ⟧t = ⟦ w ⟧t
⟦ wh f w ⟧t = box f ⟦ w ⟧t

soundt-gen : ∀ {w v} → GenDGt w v → ⟦ w ⟧t ≡ ⟦ v ⟧t
soundt-gen (old (assoc w v u)) = ++-assoc ⟦ w ⟧t ⟦ v ⟧t ⟦ u ⟧t
soundt-gen (old (lunit s w)) = refl
soundt-gen (old (runit s w)) = ++-[] ⟦ w ⟧t
soundt-gen (old (wid idx s)) = refl
soundt-gen (old (wid f s)) = refl
soundt-gen (dist w v) = refl

soundt : ∀ {w v} → w ≈DGt v → ⟦ w ⟧t ≡ ⟦ v ⟧t
soundt = Sound.sound ⟦_⟧t (λ w v → refl) whc GenDGt soundt-gen
  where
    whc : ∀ g {w w′} → ⟦ w ⟧t ≡ ⟦ w′ ⟧t → ⟦ wh g w ⟧t ≡ ⟦ wh g w′ ⟧t
    whc idx e = e
    whc f e = cong (box f) e

DGt-no-dist-f : ¬ (wh f (va ⨾ vb) ≈DGt (wh f va ⨾ wh f vb))
DGt-no-dist-f d = 1≢2 (cong len (soundt d))
