------------------------------------------------------------------------
-- DESC₀ over an unmarked (lax) index 2-cell (spec §9.2, ledger S59 (E);
-- notes/desc-by-construction.md; found in the researchers' r4 answer,
-- notes/archive/conjectures/answered/invertibility-cores-definability-r4-analysis-2026-12-22.md;
-- checked in notes/archive/reviews/desc-lax-index-cell-check-2026-12-22.md).
--
-- The shape before 2026-12-22 (after PR 1605) let the datum E_v over an
-- unmarked index cell v of dimension ≥ 2 be any cell over γ(v) in the
-- kernel's directed hom, i.e. a lax (Gray) cell. The restatement by
-- construction takes E_v to be a map out of the pullback
-- (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x. Over a point that is a map Dᵈ⁻¹ × E_x → E_y.
--
-- The finite shadow: the index is Γ = (x, y, f, g : x → y, v : f ⇒ g),
-- with nothing marked, and γ is constant at ⊤, so S = D². E_x = I (the
-- walking arrow) and E_y = D², the strict 2-category with objects 0, 1,
-- parallel arrows r, s : 0 → 1 and one 2-cell β : r ⇒ s. A functor
-- I → D² is an arrow of D². So a datum consists of
--   * the two maps E_f, E_g : I → D², the bottom and top of a square,
--   * E_v's components at the two ends of I, its left and right sides,
--   * E_v's naturality cell at the arrow of I, which fills the square.
-- In the convention bottom ∘ left ⇒ right ∘ top:
-- Here top = E_g and bottom = E_f, and the sides run from top to bottom.
-- With the opposite labelling (top = E_f) the same square is the datum
-- E_f = s, E_g = r. No result depends on the choice: the counts are over
-- all squares, and the bad square has identity sides.
--   * the old clause (any lax cell) accepts every square with a filler.
--     These are the maps I ⊗ I → D².
--   * the new clause (a map D¹ × I → D²) accepts exactly the squares whose
--     filler is invertible. These are the maps I × I → D², and they are
--     the commuting squares, because D² has no non-identity invertible
--     2-cell.
-- The component over v of any restriction of a fibration over D² is the
-- transport along the base 2-cell. Transport is a functor in the fibre,
-- so its square at the arrow of I is invertible, and in D² that means it
-- commutes. This is taken as given: `Restr` is a square together with a
-- proof that it commutes. With the poles framed, isomorphic data are
-- equal, because D² has no non-identity invertible arrows (inv-arrow-id)
-- or 2-cells (inv-fill). That step is argued, not formalized: no-glue is
-- stated with equality, and no-glue-ends with the ends E_f, E_g only.
--
-- Proved:
--   * count-lax : there are 14 lax squares, i.e. maps I ⊗ I → D²;
--   * count-pseudo : there are 10 pseudo squares, i.e. maps I × I → D².
--     These are the two presentations' answers for F(I, D²) (analysis
--     §1, (1) and (2)). (Not formalized here: the second presentation
--     gives the pseudo squares, so only the new clause makes the two
--     presentations agree.) count-all with complete: 256 squares, all
--     enumerated, no duplicates;
--   * pseudo-is-commuting : a square is pseudo iff it commutes;
--   * bad-old : the square (top s, bottom r, sides identities) with filler
--     β has the old clause;
--   * bad-not-new : it fails the new clause;
--   * restr-new : every restriction, modelled as a commuting square,
--     meets the new clause;
--   * inv-arrow-id : the invertible arrows of D² are identities;
--   * no-glue : no restriction equals the bad datum (equality, not
--     isomorphism; see above); no-glue-ends : no restriction even has
--     E_g = s and E_f = r. So the old DESC₀
--     is false here, and the restated shape excludes the counterexample.
--
-- Scope (not hidden): this is a shadow of the rule, not the rule. It
-- models one index at γ = ⊤ in a finite strict fibre. The restriction is
-- computed by hand. The general Fib(S) ≃ Desc^μ and the invariance under
-- presentation are argued in notes/desc-by-construction.md and are not
-- formalized here.
------------------------------------------------------------------------
module CaTTExp.Descent.DescLaxIndexCell where

open import CaTTExp.Prelude

data Ob : Set where
  o0 o1 : Ob

-- Arrows of D²: the two identities i, j and the parallel arrows r, s.
data Arr : Set where
  i j r s : Arr

src tgt : Arr → Ob
src i = o0
src j = o1
src r = o0
src s = o0
tgt i = o0
tgt j = o1
tgt r = o1
tgt s = o1

eqO : Ob → Ob → Bool
eqO o0 o0 = true
eqO o1 o1 = true
eqO _  _  = false

eqA : Arr → Arr → Bool
eqA i i = true
eqA j j = true
eqA r r = true
eqA s s = true
eqA _ _ = false

-- Composition after ∘ before, for composable arrows: an identity is a unit,
-- and no two non-identity arrows are composable.
comp : Arr → Arr → Arr
comp a i = a
comp a j = a
comp i b = b
comp j b = b
comp a b = a

-- 2-cells x ⇒ y between parallel arrows: identities, and β : r ⇒ s.
fill : Arr → Arr → Bool
fill i i = true
fill j j = true
fill r r = true
fill s s = true
fill r s = true
fill _ _ = false

-- A 2-cell is invertible iff it has one in the other direction (D² is
-- locally posetal).
inv-fill : ∀ x y → (fill x y ∧ fill y x) ≡ eqA x y
inv-fill i i = refl
inv-fill i j = refl
inv-fill i r = refl
inv-fill i s = refl
inv-fill j i = refl
inv-fill j j = refl
inv-fill j r = refl
inv-fill j s = refl
inv-fill r i = refl
inv-fill r j = refl
inv-fill r r = refl
inv-fill r s = refl
inv-fill s i = refl
inv-fill s j = refl
inv-fill s r = refl
inv-fill s s = refl

-- A square: top, bottom, left, right.
record Sq : Set where
  constructor sq
  field top bottom left right : Arr
open Sq

ends : Sq → Bool
ends q = eqO (src (left q)) (src (top q)) ∧ eqO (tgt (left q)) (src (bottom q))
       ∧ eqO (src (right q)) (tgt (top q)) ∧ eqO (tgt (right q)) (tgt (bottom q))

srcCell tgtCell : Sq → Arr
srcCell q = comp (bottom q) (left q)
tgtCell q = comp (right q) (top q)

-- Old clause: any lax cell (a filler in the given direction).
lax : Sq → Bool
lax q = ends q ∧ fill (srcCell q) (tgtCell q)

-- New clause: a map D¹ × I → D², i.e. an invertible filler.
pseudo : Sq → Bool
pseudo q = ends q ∧ (fill (srcCell q) (tgtCell q) ∧ fill (tgtCell q) (srcCell q))

commutes : Sq → Bool
commutes q = ends q ∧ eqA (srcCell q) (tgtCell q)

pseudo-is-commuting : ∀ q → pseudo q ≡ commutes q
pseudo-is-commuting q = cong (λ b → ends q ∧ b) (inv-fill (srcCell q) (tgtCell q))

-- Enumeration of all squares.
arrs : List Arr
arrs = i ∷ j ∷ r ∷ s ∷ []

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

allSq : List Sq
allSq = concatMap (λ t → concatMap (λ b → concatMap (λ l →
          map (λ ρ → sq t b l ρ) arrs) arrs) arrs) arrs

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- Every square occurs in the enumeration (so the counts are of all squares).
memSq : Sq → List Sq → Bool
memSq q []       = false
memSq q (q′ ∷ qs) = (eqA (top q) (top q′) ∧ eqA (bottom q) (bottom q′)
                     ∧ eqA (left q) (left q′) ∧ eqA (right q) (right q′)) ∨ memSq q qs

complete : ∀ t b l ρ → memSq (sq t b l ρ) allSq ≡ true
complete i i i i = refl
complete i i i j = refl
complete i i i r = refl
complete i i i s = refl
complete i i j i = refl
complete i i j j = refl
complete i i j r = refl
complete i i j s = refl
complete i i r i = refl
complete i i r j = refl
complete i i r r = refl
complete i i r s = refl
complete i i s i = refl
complete i i s j = refl
complete i i s r = refl
complete i i s s = refl
complete i j i i = refl
complete i j i j = refl
complete i j i r = refl
complete i j i s = refl
complete i j j i = refl
complete i j j j = refl
complete i j j r = refl
complete i j j s = refl
complete i j r i = refl
complete i j r j = refl
complete i j r r = refl
complete i j r s = refl
complete i j s i = refl
complete i j s j = refl
complete i j s r = refl
complete i j s s = refl
complete i r i i = refl
complete i r i j = refl
complete i r i r = refl
complete i r i s = refl
complete i r j i = refl
complete i r j j = refl
complete i r j r = refl
complete i r j s = refl
complete i r r i = refl
complete i r r j = refl
complete i r r r = refl
complete i r r s = refl
complete i r s i = refl
complete i r s j = refl
complete i r s r = refl
complete i r s s = refl
complete i s i i = refl
complete i s i j = refl
complete i s i r = refl
complete i s i s = refl
complete i s j i = refl
complete i s j j = refl
complete i s j r = refl
complete i s j s = refl
complete i s r i = refl
complete i s r j = refl
complete i s r r = refl
complete i s r s = refl
complete i s s i = refl
complete i s s j = refl
complete i s s r = refl
complete i s s s = refl
complete j i i i = refl
complete j i i j = refl
complete j i i r = refl
complete j i i s = refl
complete j i j i = refl
complete j i j j = refl
complete j i j r = refl
complete j i j s = refl
complete j i r i = refl
complete j i r j = refl
complete j i r r = refl
complete j i r s = refl
complete j i s i = refl
complete j i s j = refl
complete j i s r = refl
complete j i s s = refl
complete j j i i = refl
complete j j i j = refl
complete j j i r = refl
complete j j i s = refl
complete j j j i = refl
complete j j j j = refl
complete j j j r = refl
complete j j j s = refl
complete j j r i = refl
complete j j r j = refl
complete j j r r = refl
complete j j r s = refl
complete j j s i = refl
complete j j s j = refl
complete j j s r = refl
complete j j s s = refl
complete j r i i = refl
complete j r i j = refl
complete j r i r = refl
complete j r i s = refl
complete j r j i = refl
complete j r j j = refl
complete j r j r = refl
complete j r j s = refl
complete j r r i = refl
complete j r r j = refl
complete j r r r = refl
complete j r r s = refl
complete j r s i = refl
complete j r s j = refl
complete j r s r = refl
complete j r s s = refl
complete j s i i = refl
complete j s i j = refl
complete j s i r = refl
complete j s i s = refl
complete j s j i = refl
complete j s j j = refl
complete j s j r = refl
complete j s j s = refl
complete j s r i = refl
complete j s r j = refl
complete j s r r = refl
complete j s r s = refl
complete j s s i = refl
complete j s s j = refl
complete j s s r = refl
complete j s s s = refl
complete r i i i = refl
complete r i i j = refl
complete r i i r = refl
complete r i i s = refl
complete r i j i = refl
complete r i j j = refl
complete r i j r = refl
complete r i j s = refl
complete r i r i = refl
complete r i r j = refl
complete r i r r = refl
complete r i r s = refl
complete r i s i = refl
complete r i s j = refl
complete r i s r = refl
complete r i s s = refl
complete r j i i = refl
complete r j i j = refl
complete r j i r = refl
complete r j i s = refl
complete r j j i = refl
complete r j j j = refl
complete r j j r = refl
complete r j j s = refl
complete r j r i = refl
complete r j r j = refl
complete r j r r = refl
complete r j r s = refl
complete r j s i = refl
complete r j s j = refl
complete r j s r = refl
complete r j s s = refl
complete r r i i = refl
complete r r i j = refl
complete r r i r = refl
complete r r i s = refl
complete r r j i = refl
complete r r j j = refl
complete r r j r = refl
complete r r j s = refl
complete r r r i = refl
complete r r r j = refl
complete r r r r = refl
complete r r r s = refl
complete r r s i = refl
complete r r s j = refl
complete r r s r = refl
complete r r s s = refl
complete r s i i = refl
complete r s i j = refl
complete r s i r = refl
complete r s i s = refl
complete r s j i = refl
complete r s j j = refl
complete r s j r = refl
complete r s j s = refl
complete r s r i = refl
complete r s r j = refl
complete r s r r = refl
complete r s r s = refl
complete r s s i = refl
complete r s s j = refl
complete r s s r = refl
complete r s s s = refl
complete s i i i = refl
complete s i i j = refl
complete s i i r = refl
complete s i i s = refl
complete s i j i = refl
complete s i j j = refl
complete s i j r = refl
complete s i j s = refl
complete s i r i = refl
complete s i r j = refl
complete s i r r = refl
complete s i r s = refl
complete s i s i = refl
complete s i s j = refl
complete s i s r = refl
complete s i s s = refl
complete s j i i = refl
complete s j i j = refl
complete s j i r = refl
complete s j i s = refl
complete s j j i = refl
complete s j j j = refl
complete s j j r = refl
complete s j j s = refl
complete s j r i = refl
complete s j r j = refl
complete s j r r = refl
complete s j r s = refl
complete s j s i = refl
complete s j s j = refl
complete s j s r = refl
complete s j s s = refl
complete s r i i = refl
complete s r i j = refl
complete s r i r = refl
complete s r i s = refl
complete s r j i = refl
complete s r j j = refl
complete s r j r = refl
complete s r j s = refl
complete s r r i = refl
complete s r r j = refl
complete s r r r = refl
complete s r r s = refl
complete s r s i = refl
complete s r s j = refl
complete s r s r = refl
complete s r s s = refl
complete s s i i = refl
complete s s i j = refl
complete s s i r = refl
complete s s i s = refl
complete s s j i = refl
complete s s j j = refl
complete s s j r = refl
complete s s j s = refl
complete s s r i = refl
complete s s r j = refl
complete s s r r = refl
complete s s r s = refl
complete s s s i = refl
complete s s s j = refl
complete s s s r = refl
complete s s s s = refl

count-lax : length (filter lax allSq) ≡ 14
count-lax = refl

count-all : length allSq ≡ 256
count-all = refl

count-pseudo : length (filter pseudo allSq) ≡ 10
count-pseudo = refl

-- The bad datum: E_g = top = s, E_f = bottom = r, identity sides, filler β.
bad : Sq
bad = sq s r i j

bad-old : lax bad ≡ true
bad-old = refl

bad-not-new : pseudo bad ≡ false
bad-not-new = refl

-- A restriction: E_v is the transport along the base 2-cell, a functor
-- in the fibre, so its square at the arrow of I is a natural square:
-- invertible filler (here: commuting).
record Restr : Set where
  field square : Sq
        natural : commutes square ≡ true
open Restr

restr-new : ∀ (t : Restr) → pseudo (square t) ≡ true
restr-new t = trans (pseudo-is-commuting (square t)) (natural t)

-- Invertible arrows of D² are identities, so with framed poles an
-- isomorphism of data is an identity, and isomorphic data are equal.
invArr : Arr → Set
invArr a = Σ Arr (λ b → (eqA (comp b a) (if eqO (src a) o0 then i else j) ≡ true)
                      × (eqA (comp a b) (if eqO (tgt a) o0 then i else j) ≡ true)
                      × (eqO (tgt a) (src b) ≡ true) × (eqO (tgt b) (src a) ≡ true))

isId : Arr → Bool
isId i = true
isId j = true
isId _ = false

inv-arrow-id : ∀ a → invArr a → isId a ≡ true
inv-arrow-id i _ = refl
inv-arrow-id j _ = refl
inv-arrow-id r (i , _ , _ , () , _)
inv-arrow-id r (j , () , _ , _ , _)
inv-arrow-id r (r , _ , _ , () , _)
inv-arrow-id r (s , _ , _ , () , _)
inv-arrow-id s (i , _ , _ , () , _)
inv-arrow-id s (j , () , _ , _ , _)
inv-arrow-id s (r , _ , _ , () , _)
inv-arrow-id s (s , _ , _ , () , _)

no-glue : ∀ (t : Restr) → ¬ (square t ≡ bad)
no-glue t e with trans (sym (restr-new t)) (cong pseudo e)
... | ()

no-glue-ends : ∀ (t : Restr) → ¬ ((top (square t) ≡ s) × (bottom (square t) ≡ r))
no-glue-ends record { square = sq s r i i ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r i j ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r i r ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r i s ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r j l ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r r l ; natural = () } (refl , refl)
no-glue-ends record { square = sq s r s l ; natural = () } (refl , refl)
