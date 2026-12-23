------------------------------------------------------------------------
-- The (3,3) seed of the all-degree presentation in the Gray tensor
-- model, checked by computation (ledger S50 (b), step 3; the answered
-- presentation file
-- notes/archive/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md
-- §1, the double-variation table with routes P, P′, L, R′, D).
--
-- `Uniform/RaiseSteiner.agda` proves the raising step in every
-- bidegree. The raise starts from the seeds, and this module checks
-- the (3,3) seed at its generic arity, λD₃ ⊗ λD₃, with the same reading
-- (Steiner tables of basis pairs, tensor-of-tables atoms, Leibniz
-- boundary, all taken from RaiseSteiner), as a decision procedure run
-- by `refl`:
--   * each move of the table (a_y, b_y, c_y, s, W, f_x, h_x, …, K, J)
--     is a one-step table whose basis pair has boundary after − before
--     on the chains of the words (`step`), and the steps compose;
--   * the 4-paths P and D are the 4-source and 4-target of the atom
--     ⟨x ⊗ y⟩ of E₃₃ (x, y the two moving 3-cells);
--   * the two 5-routes P → P′ → L → D (exchange s/W, then the placed
--     E₂₃, then the placed E₃₂) and P → R′ → D (placed E₃₂, then a
--     placed E₂₃) compose and are the 5-source and 5-target of ⟨x⊗y⟩.
-- This is a transcription of `check_shell` in
-- scripts/e6/interchange_double_variation.py (word chains, move table,
-- basis pairs), with the words, the moves and the expected tables
-- written out again here; the swap guard of the Python is checked too.
-- P′ and R′ are the Python's "swapped" and "R". The window-cut and
-- unit checks of the Python (`check_windows`, `check_units`, and the
-- window loop of `check_mixed_disks`) are not transcribed.
-- The (3,2) and (2,3) seeds are checked the same way at the level of
-- their routes' basis events (`mixed-ok`, a transcription of
-- `check_mixed_disks` in scripts/e6/interchange_cylinders.py). The unit
-- branches and the (2,2) seed's own route words are not covered here.
------------------------------------------------------------------------
module CaTTExp.Uniform.SeedSteiner where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Uniform.RaiseSteiner
  using (Sd; mi; pl; tp; G; g; dg; E; _⊗_; eqE; dE; atomG; _xor_; odd)

------------------------------------------------------------------------
-- Lists, bags.

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

replicate : ∀ {A : Set} → Nat → A → List A
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

upto : Nat → List Nat
upto zero    = []
upto (suc n) = upto n ++ (n ∷ [])

Bag : Set
Bag = List E

count : E → Bag → Nat
count e []       = 0
count e (x ∷ xs) = (if eqE x e then 1 else 0) + count e xs

bagEq : Bag → Bag → Bool
bagEq xs ys = all (λ e → count e xs ==ℕ count e ys) (xs ++ ys)

Row : Set
Row = Bag × Bag

Table : Set
Table = List Row

rowEq : Row → Row → Bool
rowEq (a , b) (c , d) = bagEq a c ∧ bagEq b d

tabEq : Table → Table → Bool
tabEq []       []       = true
tabEq (r ∷ rs) (s ∷ ss) = rowEq r s ∧ tabEq rs ss
tabEq _        _        = false

take : ∀ {A : Set} → Nat → List A → List A
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : ∀ {A : Set} → Nat → List A → List A
drop zero    xs       = xs
drop (suc n) []       = []
drop (suc n) (x ∷ xs) = drop n xs

nth : ∀ {A : Set} → Nat → List A → Maybe A
nth n       []       = nothing
nth zero    (x ∷ xs) = just x
nth (suc n) (x ∷ xs) = nth n xs

------------------------------------------------------------------------
-- Steiner tables as lists of rows (row k = (minus, plus)).

-- Drop the top dimension: the top-but-one row on side ε, doubled.
face : Table → Bool → Maybe Table
face t ε with nth (length t ∸ 2) t
... | nothing      = nothing
... | just (m , p) = just (take (length t ∸ 2) t ++ ((if ε then p else m) , (if ε then p else m)) ∷ [])

pad : Nat → Table → Table
pad n t = t ++ replicate (n ∸ length t) ([] , [])

-- Strict composition along `cut`, padding by identities; nothing if the
-- operands do not compose.
compose : Table → Table → Nat → Maybe Table
compose l r cut with nth cut l | nth cut r
... | just (lm , lp) | just (rm , rp) =
  guard (tabEq (take cut l) (take cut r) ∧ bagEq lp rm) λ _ →
  just (take cut l ++ (lm , rp) ∷ zipU (drop (suc cut) (pad h l)) (drop (suc cut) (pad h r)))
  where
  h = max (length l) (length r)
  zipU : Table → Table → Table
  zipU ((a , b) ∷ xs) ((c , d) ∷ ys) = (a ++ c , b ++ d) ∷ zipU xs ys
  zipU _ _ = []
... | _ | _ = nothing

-- A one-step table: the prefix, top row (before, after), and the basis
-- pair on top, whose boundary must be after − before. With no basis
-- pair, before and after must agree.
step : Table → Bag → Bag → Maybe E → Maybe Table
step pre bf af nothing =
  guard (bagEq bf af) λ _ → just (pre ++ (bf , af) ∷ ([] , []) ∷ [])
step pre bf af (just β) =
  guard (all (λ e → count e (bf ++ dE true β) ==ℕ count e (af ++ dE false β))
             (bf ++ af ++ dE true β ++ dE false β)) λ _ →
  just (pre ++ (bf , af) ∷ (β ∷ [] , β ∷ []) ∷ [])

-- Globe elements and the atom of a pair of globe tops (tensor of tables).
elems : Nat → List G
elems n = concatMap (λ k → g k mi ∷ g k pl ∷ []) (upto n) ++ g n tp ∷ []

atom : Nat → Nat → Table
atom n m = map row (upto (suc (n + m)))
  where
  map : ∀ {A B : Set} → (A → B) → List A → List B
  map f []       = []
  map f (x ∷ xs) = f x ∷ map f xs
  side : Bool → Nat → Bag
  side b k = concatMap (λ a → concatMap (λ c →
               if (dg a + dg c) ==ℕ k
               then replicate (atomG n tp b a * atomG m tp (b xor odd (dg a)) c) (a ⊗ c)
               else []) (elems m)) (elems n)
  row : Nat → Row
  row k = side false k , side true k

------------------------------------------------------------------------
-- Words of the double-variation table.

data L : Set where
  a b c h f x y : L

eqL : L → L → Bool
eqL a a = true
eqL b b = true
eqL c c = true
eqL h h = true
eqL f f = true
eqL x x = true
eqL y y = true
eqL _ _ = false

Word : Set
Word = List L

eqW : Word → Word → Bool
eqW []       []       = true
eqW (u ∷ us) (v ∷ vs) = eqL u v ∧ eqW us vs
eqW _        _        = false

isPrefix : Word → Word → Bool
isPrefix []       _        = true
isPrefix (u ∷ us) []       = false
isPrefix (u ∷ us) (v ∷ vs) = eqL u v ∧ isPrefix us vs

occurrences : Word → Word → Nat
occurrences pat []       = if isPrefix pat [] then 1 else 0
occurrences pat (v ∷ vs) = (if isPrefix pat (v ∷ vs) then 1 else 0) + occurrences pat vs

-- The part before the first occurrence, and the rest after it.
splitAt : Word → Word → Maybe (Word × Word)
splitAt pat [] = if isPrefix pat [] then just ([] , []) else nothing
splitAt pat (v ∷ vs) with isPrefix pat (v ∷ vs)
... | true  = just ([] , drop (length pat) (v ∷ vs))
... | false with splitAt pat vs
...   | nothing        = nothing
...   | just (pre , r) = just (v ∷ pre , r)

-- Replace the unique occurrence of `before` by `after`.
rewrite′ : Word → Word → Word → Maybe (Word × Word)
rewrite′ before after w with occurrences before w ==ℕ 1 | splitAt before w
... | true | just (pre , r) = just (pre , pre ++ after ++ r)
... | _    | _              = nothing

elem′ : L → Word → Bool
elem′ u []       = false
elem′ u (v ∷ vs) = eqL u v ∨ elem′ u vs

-- The five states of a binary join and its five edges.
data St : Set where
  stS stV0 stV1 stT stU0 : St

eqSt : St → St → Bool
eqSt stS stS = true
eqSt stV0 stV0 = true
eqSt stV1 stV1 = true
eqSt stT stT = true
eqSt stU0 stU0 = true
eqSt _ _ = false

-- Histories S = BCA, V0 = CBA, V1 = CAB, T = ACB, U0 = ABC.
-- xbit: A before C; ybit: B after C.
xbit ybit : St → Sd
xbit stS = mi
xbit stV0 = mi
xbit stV1 = mi
xbit stT = pl
xbit stU0 = pl
ybit stS = mi
ybit stV0 = pl
ybit stV1 = pl
ybit stT = pl
ybit stU0 = mi

bit : Bool → Sd
bit false = mi
bit true  = pl

edge : L → Maybe (St × St)
edge a = just (stS , stV0)
edge b = just (stV0 , stV1)
edge c = just (stV1 , stT)
edge h = just (stS , stU0)
edge f = just (stU0 , stT)
edge _ = nothing

-- The chain of a word: one basis pair per letter, read on the current
-- layer of both variables.
chainW : Word → Maybe Bag
chainW w = go w stS false false
  where
  go : Word → St → Bool → Bool → Maybe Bag
  go []       st xf yf = guard (eqSt st stT ∧ xf ∧ yf) λ _ → just []
  go (x ∷ us) st false yf = go us st true yf >>= λ r → just ((g 3 tp ⊗ g 0 (xbit st)) ∷ r)
  go (x ∷ us) st true  yf = nothing
  go (y ∷ us) st xf false = go us st xf true >>= λ r → just ((g 0 (ybit st) ⊗ g 3 tp) ∷ r)
  go (y ∷ us) st xf true  = nothing
  go (u ∷ us) st xf yf with edge u
  ... | nothing = nothing
  ... | just (s0 , s1) = guard (eqSt st s0) λ _ → go us s1 xf yf >>= λ r → just (here u ++ r)
    where
    here : L → Bag
    here a = (g 1 mi ⊗ g 2 (bit yf)) ∷ []
    here f = (g 1 pl ⊗ g 2 (bit yf)) ∷ []
    here c = (g 2 (bit xf) ⊗ g 1 mi) ∷ []
    here h = (g 2 (bit xf) ⊗ g 1 pl) ∷ []
    here _ = []

------------------------------------------------------------------------
-- The moves and their basis pairs.

data Mv : Set where
  ay by cy hy fy swap cx bx fx hx W K J : Mv

move : Mv → Word × Word
move ay   = (y ∷ a ∷ []) , (a ∷ y ∷ [])
move by   = (y ∷ b ∷ []) , (b ∷ y ∷ [])
move cy   = (y ∷ c ∷ []) , (c ∷ y ∷ [])
move hy   = (y ∷ h ∷ []) , (h ∷ y ∷ [])
move fy   = (y ∷ f ∷ []) , (f ∷ y ∷ [])
move swap = (y ∷ x ∷ []) , (x ∷ y ∷ [])
move cx   = (c ∷ x ∷ []) , (x ∷ c ∷ [])
move bx   = (b ∷ x ∷ []) , (x ∷ b ∷ [])
move fx   = (f ∷ x ∷ []) , (x ∷ f ∷ [])
move hx   = (h ∷ x ∷ []) , (x ∷ h ∷ [])
move W    = (a ∷ b ∷ c ∷ []) , (h ∷ f ∷ [])
move K    = (a ∷ x ∷ b ∷ c ∷ []) , (x ∷ h ∷ f ∷ [])
move J    = (y ∷ a ∷ x ∷ b ∷ c ∷ []) , (x ∷ h ∷ y ∷ f ∷ [])

-- Basis pair of a move, given the prefix before it; nothing for the
-- positional moves (by, cy, hy, bx, fx, swap), which change no chain.
basis : Mv → Word → Maybe E
basis W  pre = just (g 2 (bit (elem′ x pre)) ⊗ g 2 (bit (elem′ y pre)))
basis K  pre = just (g 2 pl ⊗ g 2 (bit (elem′ y pre)))
basis J  pre = just (g 2 pl ⊗ g 2 pl)
basis ay pre = just (g 1 mi ⊗ g 3 tp)
basis fy pre = just (g 1 pl ⊗ g 3 tp)
basis cx pre = just (g 3 tp ⊗ g 1 mi)
basis hx pre = just (g 3 tp ⊗ g 1 pl)
basis _  pre = nothing

-- The Python's guard on the exchange s: x and y meet at T.
swapOk : Mv → Word → Bool
swapOk swap pre = (elem′ a pre ∧ elem′ b pre ∧ elem′ c pre) ∨ (elem′ h pre ∧ elem′ f pre)
swapOk _    pre = true

TOP : Table
TOP = atom 3 3

SOURCE TARGET : Word
SOURCE = y ∷ a ∷ b ∷ c ∷ x ∷ []
TARGET = x ∷ h ∷ f ∷ y ∷ []

-- The 4-cell of a path of moves: its one-step tables composed at cut 3.
pathTable : List Mv → Maybe Table
pathTable ms = go ms SOURCE nothing
  where
  go : List Mv → Word → Maybe Table → Maybe Table
  go [] w acc = guard (eqW w TARGET) λ _ → acc
  go (m ∷ ms) w acc with rewrite′ (fst (move m)) (snd (move m)) w
  ... | nothing = nothing
  ... | just (pre , w′) =
    guard (swapOk m pre) λ _ →
    chainW w  >>= λ bf →
    chainW w′ >>= λ af →
    step (take 3 TOP) bf af (basis m pre) >>= λ st →
    (acc′ acc st) >>= λ r → go ms w′ (just r)
    where
    acc′ : Maybe Table → Table → Maybe Table
    acc′ nothing  st = just st
    acc′ (just t) st = compose t st 3

P P′ Lr R′ Dr : List Mv
P  = ay ∷ by ∷ cy ∷ swap ∷ W ∷ fx ∷ hx ∷ []
P′ = ay ∷ by ∷ cy ∷ W ∷ swap ∷ fx ∷ hx ∷ []
Lr = W ∷ hy ∷ fy ∷ swap ∷ fx ∷ hx ∷ []
R′ = ay ∷ by ∷ cy ∷ swap ∷ cx ∷ bx ∷ K ∷ []
Dr = cx ∷ bx ∷ J ∷ fy ∷ []

-- A 5-route through the given 4-paths with the given basis pairs.
route : List (Maybe Table) → List (Maybe E) → Maybe Table
route ts bs = go ts bs nothing
  where
  go : List (Maybe Table) → List (Maybe E) → Maybe Table → Maybe Table
  go (just l ∷ just r ∷ ts) (β ∷ bs) acc with nth (length l ∸ 1) l | nth (length r ∸ 1) r
  ... | just (lm , _) | just (rm , _) =
    guard (tabEq (take (length l ∸ 1) l) (take (length r ∸ 1) r)) λ _ →
    step (take (length l ∸ 1) l) lm rm β >>= λ st →
    (acc′ acc st) >>= λ res → go (just r ∷ ts) bs (just res)
    where
    acc′ : Maybe Table → Table → Maybe Table
    acc′ nothing  st = just st
    acc′ (just t) st = compose t st 4
  ... | _ | _ = nothing
  go (_ ∷ []) [] acc = acc
  go _ _ _ = nothing

eqM : Maybe Table → Maybe Table → Bool
eqM (just s) (just t) = tabEq s t
eqM _        _        = false

f2 : Bool → Maybe Table
f2 ε = face TOP ε >>= λ t → face t ε

f1 : Bool → Maybe Table
f1 ε = face TOP ε

-- The 4-paths P and D are the 4-faces of ⟨x ⊗ y⟩.
paths-ok : (eqM (pathTable P) (f2 false) ∧ eqM (pathTable Dr) (f2 true)) ≡ true
paths-ok = refl

-- The two 5-routes are the 5-faces of ⟨x ⊗ y⟩.
routes-ok :
  ( eqM (route (pathTable P ∷ pathTable P′ ∷ pathTable Lr ∷ pathTable Dr ∷ [])
               (nothing ∷ just (g 2 mi ⊗ g 3 tp) ∷ just (g 3 tp ⊗ g 2 pl) ∷ []))
        (f1 false)
  ∧ eqM (route (pathTable P ∷ pathTable R′ ∷ pathTable Dr ∷ [])
               (just (g 3 tp ⊗ g 2 mi) ∷ just (g 2 pl ⊗ g 3 tp) ∷ []))
        (f1 true)) ≡ true
routes-ok = refl

-- Every path of the table is a composable 4-cell from SOURCE to TARGET.
all-paths : (is-just (pathTable P) ∧ is-just (pathTable P′) ∧ is-just (pathTable Lr)
             ∧ is-just (pathTable R′) ∧ is-just (pathTable Dr)) ≡ true
all-paths = refl

-- Non-vacuity: the wrong side on the placed E₃₂ of the second route breaks it.
private
  bad : eqM (route (pathTable P ∷ pathTable R′ ∷ pathTable Dr ∷ [])
                   (just (g 3 tp ⊗ g 2 pl) ∷ just (g 2 pl ⊗ g 3 tp) ∷ []))
            (f1 true) ≡ false
  bad = refl

------------------------------------------------------------------------
-- The (3,2) and (2,3) seeds: each face of ⟨x ⊗ y⟩ (resp. ⟨y ⊗ x⟩) is
-- the route of one-step tables whose basis pairs are, in order, the
-- file's events (`check_mixed_disks` of scripts/e6/interchange_cylinders.py):
--   E₃₂ source  W⁻, –, R⁺     target  R⁻, –, W⁺
--   E₂₃ source  T⁻, –, –, W⁻  target  W⁺, –, T⁺
-- where W^ε is the (2,2) principal on the ε-face of the moving 3-cell,
-- R^ε, T^ε the unaries against the ε-face of the fixed 2-cell, and –
-- a positional move. The route starts at the 3-source row of the face
-- and each event adds its boundary.

remove1 : E → Bag → Maybe Bag
remove1 e []       = nothing
remove1 e (z ∷ zs) with eqE z e
... | true  = just zs
... | false = remove1 e zs >>= λ r → just (z ∷ r)

removeAll : Bag → Bag → Maybe Bag
removeAll []       ys = just ys
removeAll (e ∷ es) ys = remove1 e ys >>= removeAll es

tableauRoute : Table → List (Maybe E) → Maybe Table
tableauRoute expected evs with nth 3 expected
... | nothing = nothing
... | just (cur , _) = go evs cur nothing
  where
  go : List (Maybe E) → Bag → Maybe Table → Maybe Table
  go [] cur acc = acc
  go (ev ∷ evs) cur acc =
    next ev >>= λ af →
    (acc′ acc (take 3 expected ++ (cur , af) ∷ (act ev , act ev) ∷ [])) >>= λ r →
    go evs af (just r)
    where
    act : Maybe E → Bag
    act nothing  = []
    act (just β) = β ∷ []
    next : Maybe E → Maybe Bag
    next nothing  = just cur
    next (just β) = removeAll (dE false β) cur >>= λ r → just (r ++ dE true β)
    acc′ : Maybe Table → Table → Maybe Table
    acc′ nothing  st = just st
    acc′ (just t) st = compose t st 3

mixed-ok :
  ( eqM (face (atom 3 2) false >>= λ t → tableauRoute t
           (just (g 2 mi ⊗ g 2 tp) ∷ nothing ∷ just (g 3 tp ⊗ g 1 pl) ∷ []))
        (face (atom 3 2) false)
  ∧ eqM (face (atom 3 2) true >>= λ t → tableauRoute t
           (just (g 3 tp ⊗ g 1 mi) ∷ nothing ∷ just (g 2 pl ⊗ g 2 tp) ∷ []))
        (face (atom 3 2) true)
  ∧ eqM (face (atom 2 3) false >>= λ t → tableauRoute t
           (just (g 1 mi ⊗ g 3 tp) ∷ nothing ∷ nothing ∷ just (g 2 tp ⊗ g 2 mi) ∷ []))
        (face (atom 2 3) false)
  ∧ eqM (face (atom 2 3) true >>= λ t → tableauRoute t
           (just (g 2 tp ⊗ g 2 pl) ∷ nothing ∷ just (g 1 pl ⊗ g 3 tp) ∷ []))
        (face (atom 2 3) true)) ≡ true
mixed-ok = refl
