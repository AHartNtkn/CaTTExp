------------------------------------------------------------------------
-- `ord` closure under the Gray tensor fails in every model with one
-- directed inner interchanger (notes/archive/uniform-l-ord-closure.md §2;
-- ledger S61, closed as moot for the two-tier kernel; this is
-- mathematics about uniform L, notes/archive/uniform-l-alternative.md).
--
-- Statement checked here, in two parts.
--
-- Part 1 (combinatorics, by evaluation).  Write [2] for the walking pair
-- of composable arrows, ⟦D¹ ∨ D¹⟧, and Θ for the pasting context
-- D² ∨₀ D²: 2-cells α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z.  A
-- bimorphism ([2], [2] ▸ C) is, by the left row and LIFT for ⟦[2]⟧, a
-- 3 × 3 grid of objects of C with 12 edges and one lax square
-- a_i ⊗ b_j : (a_i ⊗ (j−1)) ; (i ⊗ b_j) ⇒ ((i−1) ⊗ b_j) ; (a_i ⊗ j)
-- for each pair of arrows.  We give
--   * r : a grid in the free object on Θ (vertices, edges as paths,
--     squares as α, β or identities) and check that every edge path is
--     composable and every square's boundary is the boundary of its
--     value                                          (r-edges, r-squares)
--   * i : a Θ-diagram in the grid (α ↦ a₁ ⊗ b₁, β ↦ a₂ ⊗ b₂), with
--     boundaries matching                            (i-edges, i-cells)
--   * the two squares are composable along the vertex (1, 1)  (i-horiz)
--   * r ∘ i is the identity on the generators of Θ  (ri-edges, ri-cells)
-- Units are strict (the empty path), as in every admissible theory.
--
-- Part 2 (the transfer, over an abstract strict interface).  An object
-- is `ord` when every contextual inner letter landing in it is an
-- identity.  Post-composition with a map sends a contextual letter to a
-- contextual letter (the contextual reading, archive/object-marks.md §9.2) and
-- identities to identities, and is functorial.  Then
--   * a retract of an `ord` object is `ord`                 (retract-ord)
--   * if the free object on Θ is `ord`, every elementary inner
--     interchanger ι(α′, β′) in every object is an identity, given that
--     a map out of the free object sends the generic interchanger to the
--     interchanger of the images (the transport law (PW) for ι, which
--     holds in the base B, archive/object-marks.md §9.1) and strict LIFT₀
--                                                          (free-ord⇒ι)
--   * so a clause "A, B ord ⇒ A ⊗ B ord", with [2] ord (O-pd at n = 1)
--     and the retraction of Part 1, makes ι an identity everywhere
--                                                          (tensor⇒ι)
--
-- Not formalized: that bimorphisms out of [2] ⊗ [2] are exactly the
-- grids of Part 1 (the left row plus chapter 7's LIFT, read in a strict
-- model); that the composite r ∘ i is determined by its values on
-- generators (LIFT₁ uniqueness, strict); and that the letters of the
-- free object really are the contextual letters of the interface.  These
-- enter Part 2 as the fields of `Strict` (in particular `post-inner`,
-- the contextual reading) and `Free` (LIFT₀, (PW) for ι, `ι-inner`), and
-- as the hypotheses of `tensor⇒ι`, which does not mention Part 1: the
-- link between the two parts is on paper.
------------------------------------------------------------------------

module CaTTExp.Uniform.OrdClosureFormers where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- Part 1.  The grid [2] ⊗ [2] and the context Θ = D² ∨₀ D².

data I3 : Set where
  i0 i1 i2 : I3

data I12 : Set where
  one two : I12

emb pre : I12 → I3
emb one = i1
emb two = i2
pre one = i0
pre two = i1

-- Grid vertices (i, j), edges a_i ⊗ j (horizontal) and i ⊗ b_j (vertical),
-- squares a_i ⊗ b_j.
record GV : Set where
  constructor _,,_
  field gi gj : I3

data GE : Set where
  H : I12 → I3 → GE      -- a_i ⊗ j : (i−1, j) → (i, j)
  W : I3 → I12 → GE      -- i ⊗ b_j : (i, j−1) → (i, j)

data GS : Set where
  S : I12 → I12 → GS     -- a_i ⊗ b_j

gsrc gtgt : GE → GV
gsrc (H i j) = pre i ,, j
gsrc (W i j) = i ,, pre j
gtgt (H i j) = emb i ,, j
gtgt (W i j) = i ,, emb j

-- The lax square: (a_i ⊗ (j−1)) ; (i ⊗ b_j) ⇒ ((i−1) ⊗ b_j) ; (a_i ⊗ j).
ssrc stgt : GS → List GE
ssrc (S i j) = H i (pre j) ∷ W (emb i) j ∷ []
stgt (S i j) = W (pre i) j ∷ H i (emb j) ∷ []

-- 0-source and 0-target of a square.
s0 t0 : GS → GV
s0 (S i j) = pre i ,, pre j
t0 (S i j) = emb i ,, emb j

-- Θ: x, y, z; f, f′ : x → y; g, g′ : y → z; α : f ⇒ f′; β : g ⇒ g′.
data TV : Set where
  x y z : TV

data TE : Set where
  f f′ g g′ : TE

tsrc ttgt : TE → TV
tsrc f  = x
tsrc f′ = x
tsrc g  = y
tsrc g′ = y
ttgt f  = y
ttgt f′ = y
ttgt g  = z
ttgt g′ = z

data TC : Set where
  α β : TC

csrc ctgt : TC → List TE
csrc α = f ∷ []
csrc β = g ∷ []
ctgt α = f′ ∷ []
ctgt β = g′ ∷ []

-- 2-cell values in the free object on Θ that r uses: a generator or the
-- identity on a path.
data Val : Set where
  gen : TC → Val
  idp : List TE → Val

vsrc vtgt : Val → List TE
vsrc (gen c) = csrc c
vsrc (idp p) = p
vtgt (gen c) = ctgt c
vtgt (idp p) = p

-- Decidable equality on the finite types, as Booleans.
eqTV : TV → TV → Bool
eqTV x x = true
eqTV y y = true
eqTV z z = true
eqTV _ _ = false

eqI3 : I3 → I3 → Bool
eqI3 i0 i0 = true
eqI3 i1 i1 = true
eqI3 i2 i2 = true
eqI3 _  _  = false

eqGV : GV → GV → Bool
eqGV (a ,, b) (c ,, d) = eqI3 a c ∧ eqI3 b d

-- A path of Θ-edges from u to v (the empty path needs u = v).
tpath : TV → List TE → TV → Bool
tpath u []       v = eqTV u v
tpath u (e ∷ es) v = eqTV u (tsrc e) ∧ tpath (ttgt e) es v

-- A path of grid edges from u to v.
gpath : GV → List GE → GV → Bool
gpath u []       v = eqGV u v
gpath u (e ∷ es) v = eqGV u (gsrc e) ∧ gpath (gtgt e) es v

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap h []       = []
concatMap h (a ∷ as) = h a ++ concatMap h as

------------------------------------------------------------------------
-- r : the grid in the free object on Θ.

rV : GV → TV
rV (i0 ,, i0) = x
rV (i0 ,, i1) = x
rV (i0 ,, i2) = x
rV (i1 ,, i0) = y
rV (i1 ,, i1) = y
rV (i1 ,, i2) = z
rV (i2 ,, i0) = y
rV (i2 ,, i1) = y
rV (i2 ,, i2) = z

rE : GE → List TE
rE (H one i0) = f ∷ []
rE (H one i1) = f′ ∷ []
rE (H one i2) = f′ ∷ g′ ∷ []
rE (H two _)  = []
rE (W _ one)  = []
rE (W i0 two) = []
rE (W i1 two) = g′ ∷ []
rE (W i2 two) = g ∷ []

rS : GS → Val
rS (S one one) = gen α
rS (S two one) = idp []
rS (S one two) = idp (f′ ∷ g′ ∷ [])
rS (S two two) = gen β

allGE : List GE
allGE = H one i0 ∷ H one i1 ∷ H one i2 ∷ H two i0 ∷ H two i1 ∷ H two i2 ∷
        W i0 one ∷ W i1 one ∷ W i2 one ∷ W i0 two ∷ W i1 two ∷ W i2 two ∷ []

allGS : List GS
allGS = S one one ∷ S two one ∷ S one two ∷ S two two ∷ []


eqTE : TE → TE → Bool
eqTE f  f  = true
eqTE f′ f′ = true
eqTE g  g  = true
eqTE g′ g′ = true
eqTE _  _  = false

eqPath : List TE → List TE → Bool
eqPath []       []       = true
eqPath (a ∷ as) (b ∷ bs) = eqTE a b ∧ eqPath as bs
eqPath _        _        = false

-- Every edge goes to a composable path between the images of its ends.
r-edges : all (λ e → tpath (rV (gsrc e)) (rE e) (rV (gtgt e))) allGE ≡ true
r-edges = refl

-- Every square's boundary paths go to the boundary of its value.
r-squares : all (λ s → eqPath (concatMap rE (ssrc s)) (vsrc (rS s)) ∧
                       eqPath (concatMap rE (stgt s)) (vtgt (rS s))) allGS ≡ true
r-squares = refl

------------------------------------------------------------------------
-- i : the Θ-diagram in the grid.

iV : TV → GV
iV x = i0 ,, i0
iV y = i1 ,, i1
iV z = i2 ,, i2

iE : TE → List GE
iE f  = ssrc (S one one)
iE f′ = stgt (S one one)
iE g  = ssrc (S two two)
iE g′ = stgt (S two two)

iC : TC → GS
iC α = S one one
iC β = S two two

eqGE : GE → GE → Bool
eqGE (H a b) (H c d) = (eqI12 a c) ∧ eqI3 b d
  where
  eqI12 : I12 → I12 → Bool
  eqI12 one one = true
  eqI12 two two = true
  eqI12 _   _   = false
eqGE (W a b) (W c d) = eqI3 a c ∧ eqI12 b d
  where
  eqI12 : I12 → I12 → Bool
  eqI12 one one = true
  eqI12 two two = true
  eqI12 _   _   = false
eqGE _ _ = false

eqGPath : List GE → List GE → Bool
eqGPath []       []       = true
eqGPath (a ∷ as) (b ∷ bs) = eqGE a b ∧ eqGPath as bs
eqGPath _        _        = false

allTE : List TE
allTE = f ∷ f′ ∷ g ∷ g′ ∷ []

allTC : List TC
allTC = α ∷ β ∷ []

headE : List TE → TE
headE []      = f
headE (e ∷ _) = e

-- Every edge of Θ goes to a composable grid path between the images of
-- its ends.
i-edges : all (λ e → gpath (iV (tsrc e)) (iE e) (iV (ttgt e))) allTE ≡ true
i-edges = refl

-- Every 2-cell of Θ goes to a square whose boundary is the image of its
-- boundary, with matching 0-ends.
i-cells : all (λ c → eqGPath (concatMap iE (csrc c)) (ssrc (iC c)) ∧
                     eqGPath (concatMap iE (ctgt c)) (stgt (iC c)) ∧
                     eqGV (s0 (iC c)) (iV (tsrc (headE (csrc c)))) ∧
                     eqGV (t0 (iC c)) (iV (ttgt (headE (csrc c))))) allTC ≡ true
i-cells = refl

-- The two squares are composable along a vertex (horizontally).
i-horiz : t0 (iC α) ≡ s0 (iC β)
i-horiz = refl

-- r ∘ i is the identity on generators.
ri-vertices : all (λ v → eqTV (rV (iV v)) v) (x ∷ y ∷ z ∷ []) ≡ true
ri-vertices = refl

ri-edges : all (λ e → eqPath (concatMap rE (iE e)) (e ∷ [])) allTE ≡ true
ri-edges = refl

ri-α : rS (iC α) ≡ gen α
ri-α = refl

ri-β : rS (iC β) ≡ gen β
ri-β = refl

------------------------------------------------------------------------
-- Part 2.  The transfer over an abstract strict interface.

record Strict : Set₁ where
  field
    Obj    : Set
    Map    : Obj → Obj → Set
    idm    : ∀ {A} → Map A A
    _⨾_    : ∀ {A B C} → Map A B → Map B C → Map A C
    -- cells of the homs into an object, in any context (contextual reading)
    Cell   : Obj → Set
    post   : ∀ {A B} → Map A B → Cell A → Cell B
    post-id   : ∀ {A} (c : Cell A) → post idm c ≡ c
    post-comp : ∀ {A B C} (F : Map A B) (G : Map B C) (c : Cell A) →
                post (F ⨾ G) c ≡ post G (post F c)
    -- "c is a contextual inner letter" and "c is an identity"
    Inner  : ∀ {A} → Cell A → Set
    IsId   : ∀ {A} → Cell A → Set
    post-inner : ∀ {A B} (F : Map A B) (c : Cell A) → Inner c → Inner (post F c)
    post-isid  : ∀ {A B} (F : Map A B) (c : Cell A) → IsId c → IsId (post F c)

module Transfer (M : Strict) where
  open Strict M

  Ord : Obj → Set
  Ord C = ∀ (c : Cell C) → Inner c → IsId c

  subst-IsId : ∀ {A} {c d : Cell A} → c ≡ d → IsId c → IsId d
  subst-IsId refl h = h

  -- A retract of an `ord` object is `ord`.
  retract-ord : ∀ {A T} (i : Map A T) (r : Map T A) → (∀ c → post (i ⨾ r) c ≡ c) →
                Ord T → Ord A
  retract-ord i r ir oT c inn =
    subst-IsId (trans′ (sym′ (post-comp i r c)) (ir c))
      (post-isid r (post i c) (oT (post i c) (post-inner i c inn)))
    where
    sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
    sym′ refl = refl
    trans′ : ∀ {A : Set} {a b d : A} → a ≡ b → b ≡ d → a ≡ d
    trans′ refl q = q

  -- The free object on Θ and the elementary inner interchanger.
  record Free : Set₁ where
    field
      FΘ     : Obj
      -- a Θ-diagram in C: two 2-cells composable along a point
      Diag   : Obj → Set
      ι      : ∀ {C} → Diag C → Cell C          -- ι(α′, β′)
      ι-inner : ∀ {C} (d : Diag C) → Inner (ι d)
      η      : Diag FΘ                           -- the generic diagram
      lift   : ∀ {C} → Diag C → Map FΘ C         -- LIFT₀, strict
      -- (PW) for ι along the lift, with strict β: the image of the generic
      -- interchanger is the interchanger of the diagram.
      ι-pw   : ∀ {C} (d : Diag C) → post (lift d) (ι η) ≡ ι d

  module _ (Fr : Free) where
    open Free Fr

    free-ord⇒ι : Ord FΘ → ∀ {C} (d : Diag C) → IsId (ι d)
    free-ord⇒ι o d = subst-IsId (ι-pw d) (post-isid (lift d) (ι η) (o (ι η) (ι-inner η)))

    -- Theorem B, the chain: [2] ord, the clause "A, B ord ⇒ A ⊗ B ord",
    -- and a retraction of [2] ⊗ [2] onto the free object on Θ (Part 1)
    -- make every elementary inner interchanger an identity.
    tensor⇒ι : (P : Obj) (_⊗_ : Obj → Obj → Obj) →
               Ord P →
               (∀ A B → Ord A → Ord B → Ord (A ⊗ B)) →
               (i : Map FΘ (P ⊗ P)) (r : Map (P ⊗ P) FΘ) → (∀ c → post (i ⨾ r) c ≡ c) →
               ∀ {C} (d : Diag C) → IsId (ι d)
    tensor⇒ι P _⊗_ oP clause i r ir =
      free-ord⇒ι (retract-ord i r ir (clause P P oP oP))
