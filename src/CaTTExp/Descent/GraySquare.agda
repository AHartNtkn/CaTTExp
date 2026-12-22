------------------------------------------------------------------------
-- Ledger S59 (notes/dj-over-l.md §11.4, §11.6): the Gray-square
-- defect.  DESC₁ at a lax marking, for all maps with Gray comparison
-- cells, is false; and "the lax colimit is the total space" (Theorem G
-- of spec §9.4) is false for non-groupoid fibres.
--
-- The situation.  Over the lax colimit ⟦D¹⟧ of the point (one edge),
-- the edge diagram 1_I : I → I (I the walking arrow 0 → 1) glues, by
-- DESC₀, to the cocartesian fibration I × D¹ → D¹: the commuting
-- square `Sq` below.  Its universal *Gray* cocone lands in the Gray
-- square I ⊗ I, the free 2-category on a square whose two composites
-- a = u₁ ∘ d₀ and b = d₁ ∘ u₀ are distinct, with one non-invertible
-- 2-cell α : a ⇒ b (`GS`, a locally posetal antisymmetric 2-category
-- in the `PosCat` format of DJCocartLaxSlice).  Here d_j are the fibre
-- arrows and u_i the arrows over the base edge.
--
-- Proved (no postulates):
--   * gs-α-noninv : the 2-cell α : a ⇒ b of GS is not invertible: the
--     hom from p00 to p11 is the walking arrow {a ≤ b}, not a
--     groupoid.  (This is the researcher's computation of the hom of
--     I ⊗ I from (0,0) to (1,1) as [1].)
--   * gs-not-opfib : the projection of I ⊗ I to the base D¹ has no
--     cocartesian lift of the base edge at p00 (classical notion,
--     `CocartLemmas.Over.HasLift`).  So I ⊗ I is not a cocartesian
--     fibration over D¹, hence not the glued fibration.  The 1-cells
--     over the edge out of p00 are u₀, a and b, and each fails: u₀ does
--     not factor a, and a and b do not factor each other.  In an
--     antisymmetric locally posetal 2-category an invertible 2-cell is
--     an identity, so the same argument rules out factorisations up to
--     invertible 2-cells.  The proof uses only a ≠ b, which in the
--     antisymmetric GS is the same as α not being invertible.  The
--     bridge from this 1-categorical statement to the 2-categorical
--     cocartesian condition (an equivalence, hence an isomorphism, of
--     hom posets implies the 1-categorical condition on U, since GS's
--     only invertible 1-cells are identities and D¹ has no non-identity
--     2-cells) is on paper, not encoded.
--   * sq-u0-cocart : by contrast, in the commuting square I × D¹ the
--     lift u₀ is cocartesian.
--   * no-restriction : there is no functor Sq → I ⊗ I that is the
--     identity on objects and sends the generators d₀, d₁, u₀, u₁ to
--     themselves.  This is the DESC₁ failure: the universal Gray
--     cocone is a map of descent data (pieces I, I; transport 1; Gray
--     comparison α), and it is the restriction of no map out of the
--     glued total space, since such a map must send the commuting
--     square to a commuting square, i.e. its comparison is invertible.
--
-- Not encoded: the general statement for an arbitrary non-groupoid
-- fibre (the same square appears for any non-invertible arrow of a
-- fibre), and the (∞,2) reading of the hom; both are on paper (note
-- §11.4).  The orientation of α is immaterial: every proof below goes
-- through for α : b ⇒ a by swapping a and b.
------------------------------------------------------------------------
module CaTTExp.Descent.GraySquare where

open import CaTTExp.Prelude
open import CaTTExp.Descent.CocartLemmas using (Cat; Functor; module Over)
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)

------------------------------------------------------------------------
-- Objects: p(i)(j), i the fibre coordinate, j the base coordinate.

data Pt : Set where
  p00 p10 p01 p11 : Pt

data Two : Set where
  z o : Two

base : Pt → Two
base p00 = z
base p10 = z
base p01 = o
base p11 = o

------------------------------------------------------------------------
-- The base D¹.

data DH : Two → Two → Set where
  did : ∀ {x} → DH x x
  up  : DH z o

_∘D_ : ∀ {x y w} → DH y w → DH x y → DH x w
did ∘D f = f
up  ∘D did = up

D1 : Cat
D1 = record
  { Ob = Two ; Hom = DH ; id = did ; _∘_ = _∘D_
  ; idl = λ f → refl
  ; idr = λ { did → refl ; up → refl }
  ; assoc = λ { did g f → refl ; up did f → refl } }

------------------------------------------------------------------------
-- The Gray square I ⊗ I: the free 2-category on a square, with the
-- composites a = u₁ ∘ d₀ and b = d₁ ∘ u₀ distinct and α : a ⇒ b.

data GH : Pt → Pt → Set where
  idg : ∀ {x} → GH x x
  d0  : GH p00 p10
  d1  : GH p01 p11
  u0  : GH p00 p01
  u1  : GH p10 p11
  a b : GH p00 p11

infixr 9 _∘g_
_∘g_ : ∀ {x y w} → GH y w → GH x y → GH x w
idg ∘g f   = f
d0  ∘g idg = d0
d1  ∘g idg = d1
u0  ∘g idg = u0
u1  ∘g idg = u1
a   ∘g idg = a
b   ∘g idg = b
u1  ∘g d0  = a
d1  ∘g u0  = b

g-idr : ∀ {x y} (f : GH x y) → f ∘g idg ≡ f
g-idr idg = refl
g-idr d0 = refl
g-idr d1 = refl
g-idr u0 = refl
g-idr u1 = refl
g-idr a = refl
g-idr b = refl

g-assoc : ∀ {w x y v} (h : GH y v) (g : GH x y) (f : GH w x)
        → (h ∘g g) ∘g f ≡ h ∘g (g ∘g f)
g-assoc idg g f = refl
g-assoc h idg f = cong (_∘g f) (g-idr h)
g-assoc h g idg = trans (g-idr (h ∘g g)) (cong (h ∘g_) (sym (g-idr g)))

-- 2-cells.
data Le : ∀ {x y} → GH x y → GH x y → Set where
  lrefl : ∀ {x y} {f : GH x y} → Le f f
  α     : Le a b

GS : PosCat
GS = record
  { Ob = Pt ; Hom = GH ; id = idg ; _∘_ = _∘g_
  ; idl = λ f → refl ; idr = g-idr ; assoc = g-assoc
  ; le = Le
  ; le-irr = irr
  ; le-refl = lrefl
  ; le-tr = tr
  ; le-anti = anti
  ; whiskˡ = wl
  ; whiskʳ = wr }
  where
  irr : ∀ {x y} {f g : GH x y} (p q : Le f g) → p ≡ q
  irr lrefl lrefl = refl
  irr α α = refl
  tr : ∀ {x y} {f g h : GH x y} → Le f g → Le g h → Le f h
  tr lrefl q = q
  tr α lrefl = α
  anti : ∀ {x y} {f g : GH x y} → Le f g → Le g f → f ≡ g
  anti lrefl _ = refl
  wl : ∀ {x y w} (h : GH y w) {f g : GH x y} → Le f g → Le (h ∘g f) (h ∘g g)
  wl h lrefl = lrefl
  wl idg α = α
  wr : ∀ {x y w} {f g : GH y w} (h : GH x y) → Le f g → Le (f ∘g h) (g ∘g h)
  wr h lrefl = lrefl
  wr idg α = α

a≢b : ¬ (a ≡ b)
a≢b ()

-- The hom p00 → p11 is the walking arrow a ≤ b: α is not invertible.
gs-α-noninv : Le a b × ¬ Le b a
gs-α-noninv = α , λ ()

------------------------------------------------------------------------
-- The underlying 1-category of I ⊗ I and its projection to D¹.

U : Cat
U = record
  { Ob = Pt ; Hom = GH ; id = idg ; _∘_ = _∘g_
  ; idl = λ f → refl ; idr = g-idr ; assoc = g-assoc }

pG₁ : ∀ {x y} → GH x y → DH (base x) (base y)
pG₁ idg = did
pG₁ d0 = did
pG₁ d1 = did
pG₁ u0 = up
pG₁ u1 = up
pG₁ a = up
pG₁ b = up

pG-∘ : ∀ {x y w} (g : GH y w) (f : GH x y) → pG₁ (g ∘g f) ≡ pG₁ g ∘D pG₁ f
pG-∘ idg f = refl
pG-∘ d0 idg = refl
pG-∘ d1 idg = refl
pG-∘ u0 idg = refl
pG-∘ u1 idg = refl
pG-∘ a idg = refl
pG-∘ b idg = refl
pG-∘ u1 d0 = refl
pG-∘ d1 u0 = refl

pG : Functor U D1
pG = record { F₀ = base ; F₁ = pG₁ ; F-id = refl ; F-∘ = pG-∘ }

module GOver = Over U D1 pG

-- No cocartesian lift of the base edge at p00.
gs-not-opfib : ¬ GOver.HasLift p00 up
gs-not-opfib l = go (HasLift.tgt l) (HasLift.χ l) (HasLift.cocart l)
                    (HasLift.θ l) (HasLift.θ-iso l)
  where
  open GOver
  open Cat.IsIso
  noinv : DH o z → ⊥
  noinv ()
  go : ∀ t (χ : GH p00 t) → IsCocart χ
     → (θ : DH (base t) o) → Cat.IsIso D1 θ → ⊥
  go p00 idg c θ i = noinv (inv i)
  go p10 d0 c θ i = noinv (inv i)
  go p01 u0 c θ i with IsCocart.fact c a did refl | IsCocart.fact-∘ c a did refl
  ... | d1  | e = a≢b (sym e)
  go p11 a c θ i with IsCocart.fact c b did refl | IsCocart.fact-∘ c b did refl
  ... | idg | e = a≢b e
  go p11 b c θ i with IsCocart.fact c a did refl | IsCocart.fact-∘ c a did refl
  ... | idg | e = a≢b (sym e)

------------------------------------------------------------------------
-- The commuting square I × D¹ (the glued fibration).

data SH : Pt → Pt → Set where
  ids : ∀ {x} → SH x x
  e0  : SH p00 p10
  e1  : SH p01 p11
  v0  : SH p00 p01
  v1  : SH p10 p11
  c   : SH p00 p11

infixr 9 _∘s_
_∘s_ : ∀ {x y w} → SH y w → SH x y → SH x w
ids ∘s f   = f
e0  ∘s ids = e0
e1  ∘s ids = e1
v0  ∘s ids = v0
v1  ∘s ids = v1
c   ∘s ids = c
v1  ∘s e0  = c
e1  ∘s v0  = c

s-idr : ∀ {x y} (f : SH x y) → f ∘s ids ≡ f
s-idr ids = refl
s-idr e0 = refl
s-idr e1 = refl
s-idr v0 = refl
s-idr v1 = refl
s-idr c = refl

s-assoc : ∀ {w x y v} (h : SH y v) (g : SH x y) (f : SH w x)
        → (h ∘s g) ∘s f ≡ h ∘s (g ∘s f)
s-assoc ids g f = refl
s-assoc h ids f = cong (_∘s f) (s-idr h)
s-assoc h g ids = trans (s-idr (h ∘s g)) (cong (h ∘s_) (sym (s-idr g)))

Sq : Cat
Sq = record
  { Ob = Pt ; Hom = SH ; id = ids ; _∘_ = _∘s_
  ; idl = λ f → refl ; idr = s-idr ; assoc = s-assoc }

pS₁ : ∀ {x y} → SH x y → DH (base x) (base y)
pS₁ ids = did
pS₁ e0 = did
pS₁ e1 = did
pS₁ v0 = up
pS₁ v1 = up
pS₁ c = up

pS-∘ : ∀ {x y w} (g : SH y w) (f : SH x y) → pS₁ (g ∘s f) ≡ pS₁ g ∘D pS₁ f
pS-∘ ids f = refl
pS-∘ e0 ids = refl
pS-∘ e1 ids = refl
pS-∘ v0 ids = refl
pS-∘ v1 ids = refl
pS-∘ c ids = refl
pS-∘ v1 e0 = refl
pS-∘ e1 v0 = refl

pS : Functor Sq D1
pS = record { F₀ = base ; F₁ = pS₁ ; F-id = refl ; F-∘ = pS-∘ }

module SOver = Over Sq D1 pS

-- In I × D¹ the lift v₀ of the edge at p00 is cocartesian.
sq-u0-cocart : SOver.IsCocart v0
sq-u0-cocart = record { fact = fact ; fact-P = factP ; fact-∘ = fact∘ ; uniq = uniq }
  where
  fact : ∀ {x} (τ : SH p00 x) (γ : DH o (base x)) → pS₁ τ ≡ γ ∘D up → SH p01 x
  fact v0 γ p = ids
  fact c  γ p = e1
  fact ids () p
  fact e0  () p
  factP : ∀ {x} (τ : SH p00 x) (γ : DH o (base x)) (p : pS₁ τ ≡ γ ∘D up)
        → pS₁ (fact τ γ p) ≡ γ
  factP v0 did p = refl
  factP c did p = refl
  factP ids () p
  factP e0 () p
  fact∘ : ∀ {x} (τ : SH p00 x) (γ : DH o (base x)) (p : pS₁ τ ≡ γ ∘D up)
        → fact τ γ p ∘s v0 ≡ τ
  fact∘ v0 γ p = refl
  fact∘ c γ p = refl
  fact∘ ids () p
  fact∘ e0 () p
  uniq : ∀ {x} (g g' : SH p01 x) → pS₁ g ≡ pS₁ g' → g ∘s v0 ≡ g' ∘s v0 → g ≡ g'
  uniq ids ids _ _ = refl
  uniq e1 e1 _ _ = refl

------------------------------------------------------------------------
-- No map out of the glued total space restricts to the Gray cocone.

record OnGenerators : Set where
  field
    F₁   : ∀ {x y} → SH x y → GH x y
    F-∘  : ∀ {x y w} (g : SH y w) (f : SH x y) → F₁ (g ∘s f) ≡ F₁ g ∘g F₁ f
    F-d0 : F₁ e0 ≡ d0
    F-d1 : F₁ e1 ≡ d1
    F-u0 : F₁ v0 ≡ u0
    F-u1 : F₁ v1 ≡ u1

no-restriction : ¬ OnGenerators
no-restriction F = a≢b
  (trans (sym (cong₂ _∘g_ F-u1 F-d0))
  (trans (sym (F-∘ v1 e0))
  (trans (F-∘ e1 v0)
         (cong₂ _∘g_ F-d1 F-u0))))
  where open OnGenerators F
