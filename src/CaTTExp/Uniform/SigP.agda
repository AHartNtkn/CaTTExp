------------------------------------------------------------------------
-- The raw signature of the support-free presentation P, as data
-- (ledger S3a: raw syntax; r10 (K45), original construction (4)–(29),
-- round 5 Response 3).
--
-- This is a transcription of `scripts/e6/reachability_theory.py`, the
-- presentation that `scripts/e6/interchange_free.py` grounds on finite
-- pasting trees. Sorts are cell dimensions. A term is a variable or an
-- operation applied to terms; dimensions are computed (`dim`), and the
-- typing conditions are guards, i.e. equations between faces, because
-- the theory is essentially algebraic.
--
--   sesqui n      the sesquicategory structure in dimension n, for
--                 EVERY n ≥ 1: faces, units, composition, the left and
--                 right actions of k-cells (k < n) with their laws, and
--                 globularity. The Python stops at n = 4; nothing in the
--                 schemas depends on that bound.
--   compOps,      the comparison operations χ, r, t, ι, h with their
--   comparisons   boundaries, degeneracies and whiskering laws;
--   outer         equations (7a)–(21) and the binary join factorization;
--   rules         the directed 5-cell schemas W, δ, N_L, N_R, U_r, U_t.
--
-- Names follow the Python, so that the transcription can be compared
-- term by term with its output (notes/archive/uniform-checker.md §1.8). Nothing
-- here is proved yet: this module only fixes the raw syntax. The free
-- algebra on a pasting tree, its normal forms and their agreement with
-- (K45) are the next steps of S3a.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)

module CaTTExp.Uniform.SigP where

------------------------------------------------------------------------
-- Terms.

data CmpOp : Set where
  chiO rO tO iotaO hO : CmpOp

-- Operation tags beyond the five binary comparisons (S50 (b);
-- notes/archive/uniform-checker.md §1.10): the elementary top-cut square on two
-- n-cells, in every degree n (sqT n; δ is sqT 4), and the other
-- directed 5-cells of `rules` (W, N_L, N_R, U_r, U_t), and the cut-one
-- head h₁ of the degree-5 table of
-- notes/archive/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md
-- §5 (the shifted join; cf. `shifted_join` in
-- scripts/e6/response12_degree_five.py), which `rules` (and
-- scripts/e6/reachability_theory.py) lack.
data Tag : Set where
  sqT : Nat → Tag
  wT nLT nRT urT utT h1T : Tag
  hLT hRT kseedT jT : Tag          -- the seeds H_L, H_R, K, J
  -- the unary family (answered presentation file §1, unary recursion):
  -- varT side k n is the n-th variation of the top-cut square at cut k
  -- (on (k+2)-cells), left input moving (side false) or right (true);
  -- its moving input has dimension k+2+n, its fixed input k+2.
  varT : Bool → Nat → Nat → Tag

data Tm : Set where
  v    : Nat → String → Tm             -- a variable of the given dimension
  sF   : Nat → Tm → Tm                 -- s_n of an n-cell
  tF   : Nat → Tm → Tm                 -- t_n of an n-cell
  idT  : Nat → Tm → Tm                 -- id_n of an n-cell (an (n+1)-cell)
  comp : Nat → Tm → Tm → Tm            -- comp_n of two n-cells
  lft  : Nat → Nat → Tm → Tm → Tm      -- left_{k,n}: a k-cell acting on an n-cell
  rgt  : Nat → Nat → Tm → Tm → Tm      -- right_{k,n}: an n-cell acted on by a k-cell
  cmp  : CmpOp → Tm → Tm → Tm
  opT  : Tag → Tm → Tm → Tm            -- a tagged operation on two cells

cmpDim : CmpOp → Nat
cmpDim chiO = 3
cmpDim _    = 4

-- the dimension of a tagged operation's result is suc (tagBase t)
tagBase : Tag → Nat
tagBase (sqT n)      = n
tagBase (varT _ k n) = suc (suc (k + n))
tagBase _            = 4

-- the cut along which its two operands meet
tagCut : Tag → Nat
tagCut (sqT n) = n ∸ 2
tagCut wT      = 0
tagCut nLT     = 1
tagCut nRT     = 1
tagCut h1T     = 1
tagCut hLT     = 0
tagCut hRT     = 0
tagCut kseedT  = 0
tagCut jT      = 0
tagCut urT     = 0
tagCut utT     = 0
tagCut (varT _ k _) = k

dim : Tm → Nat
dim (v d _)       = d
dim (sF n _)      = n ∸ 1
dim (tF n _)      = n ∸ 1
dim (idT n _)     = suc n
dim (comp n _ _)  = n
dim (lft _ n _ _) = n
dim (rgt _ n _ _) = n
dim (cmp o _ _)   = cmpDim o
dim (opT t _ _)   = suc (tagBase t)

-- Top composition or a single primitive whisker, arguments in order.
paste : Tm → Tm → Tm
paste x y with dim x | dim y
... | p | q = if p ==ℕ q then comp p x y
              else if p <ℕ q then lft p q x y
              else rgt q p x y

iterS : Nat → (Tm → Tm) → Tm → Tm
iterS zero    f x = x
iterS (suc k) f x = iterS k f (f x)

private
  iter : Nat → (Tm → Tm) → Tm → Tm
  iter = iterS

-- One face step (the former where-clause of `face`).
faceStep : Bool → Tm → Tm
faceStep tgt y = (if tgt then tF else sF) (dim y) y

-- The d-dimensional source or target face.
face : Nat → Bool → Tm → Tm
face d tgt x = iter (dim x ∸ d) (faceStep tgt) x

src tgt : Tm → Tm
src x = face (dim x ∸ 1) false x
tgt x = face (dim x ∸ 1) true x

unit : Tm → Tm
unit x = idT (dim x) x

-- A guard: two terms that must be equal.
Guard : Set
Guard = Tm × Tm

adjacent : Tm → Tm → Nat → Guard
adjacent x y d = face d true x , face d false y

ctx : Maybe Tm → Tm → Maybe Tm → Tm
ctx p x q = after q (before p x)
  where before : Maybe Tm → Tm → Tm
        before nothing  x = x
        before (just p) x = paste p x
        after : Maybe Tm → Tm → Tm
        after nothing  x = x
        after (just q) x = paste x q

vertical : Tm → List Tm → Tm
vertical x []       = x
vertical x (y ∷ ys) = vertical (paste x y) ys

------------------------------------------------------------------------
-- Schemas.

record Schema : Set where
  constructor schema
  field
    name   : String
    vars   : List Tm
    guards : List Guard
    lhs    : Tm
    rhs    : Tm

-- An operation with its guards and boundary (as the faces of its
-- result on generic arguments).
record OpSpec : Set where
  constructor opSpec
  field
    opName  : String
    args    : List Tm
    guardsO : List Guard
    applied : Tm
    srcO    : Tm
    tgtO    : Tm

------------------------------------------------------------------------
-- Blocks: cells on outer spans with their stationary 1-whiskers
-- (Python's `Block`).

record Block : Set where
  constructor blk
  field
    cell    : Tm
    start   : Nat
    initial : List Tm
    final   : List Tm
open Block

-- upFrom k i = i, i+1, …, i+k−1 (range a b below is upFrom (b ∸ a) a).
upFrom : Nat → Nat → List Nat
upFrom zero    i = []
upFrom (suc k) i = i ∷ upFrom k (suc i)

private
  len : ∀ {A : Set} → List A → Nat
  len []       = 0
  len (_ ∷ xs) = suc (len xs)

  nth : List Tm → Nat → Tm
  nth []       _       = v 0 "?"
  nth (x ∷ _)  zero    = x
  nth (_ ∷ xs) (suc i) = nth xs i

  range : Nat → Nat → List Nat
  range a b = upFrom (b ∸ a) a

  rev : ∀ {A : Set} → List A → List A
  rev = go []
    where go : ∀ {A : Set} → List A → List A → List A
          go acc []       = acc
          go acc (x ∷ xs) = go (x ∷ acc) xs

  mapL : ∀ {A B : Set} → (A → B) → List A → List B
  mapL f []       = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

  foldl : ∀ {A B : Set} → (B → A → B) → B → List A → B
  foldl f z []       = z
  foldl f z (x ∷ xs) = foldl f (f z x) xs

  minN : Nat → Nat → Nat
  minN a b = if a <ℕ b then a else b

stop : Block → Nat
stop b = start b + len (initial b)

bvar : Tm → Nat → Block
bvar c s = blk c s (face 1 false c ∷ []) (face 1 true c ∷ [])

bface : Bool → Block → Block
bface t b = blk ((if t then tgt else src) (cell b)) (start b) (initial b) (final b)

private
  extend : Block → Block → List Tm → Tm
  extend x y faces =
    foldl (λ c i → paste c (nth faces (i ∸ start y)))
      (foldl (λ c i → paste (nth faces (i ∸ start y)) c) (cell x) (rev (range (start y) (start x))))
      (range (stop x) (stop y))

  inRange : Block → Nat → Bool
  inRange b i = (start b <ℕ suc i) ∧ (i <ℕ stop b)

merge : Block → Block → (Tm → Tm → Tm) → Block
merge x y combine =
  blk (combine first second) lo
      (mapL (λ i → if inRange x i then nth (initial x) (i ∸ start x) else nth (initial y) (i ∸ start y)) (range lo hi))
      (mapL (λ i → if inRange y i then nth (final y) (i ∸ start y) else nth (final x) (i ∸ start x)) (range lo hi))
  where
  lo hi : Nat
  lo = minN (start x) (start y)
  hi = max (stop x) (stop y)
  first second : Tm
  first  = extend x y (initial y)
  second = extend y x (final x)

word inner : Block → Block → Block
word x y  = merge x y paste
inner x y = merge x y (cmp iotaO)

outer : CmpOp → Block → Block → Block
outer o x y = blk (cmp o (cell x) (cell y)) (start x) (initial x ++ initial y) (final x ++ final y)

chiB rB tB hB : Block → Block → Block
chiB = outer chiO
rB   = outer rO
tB   = outer tO
hB   = outer hO

c : Maybe Block → Block → Maybe Block → Tm
c p x q = ctx (mcell p) (cell x) (mcell q)
  where mcell : Maybe Block → Maybe Tm
        mcell nothing  = nothing
        mcell (just b) = just (cell b)

record Join : Set where
  field
    S U0 plus minus t0 t1 r0 r1 : Tm

binaryJoin : Block → Block → Join
binaryJoin A B = record
  { S     = vertical (cell (word B a)) (cell (chiB a bb) ∷ cell (word A bb) ∷ [])
  ; U0    = vertical (cell (word b A)) (cell (word B aa) ∷ cell (chiB aa bb) ∷ [])
  ; plus  = c (just (chiB a b)) (inner A B) nothing
  ; minus = c nothing (inner B A) (just (chiB aa bb))
  ; t0    = c nothing (tB a B) (just (word A bb))
  ; t1    = c (just (word b A)) (tB aa B) nothing
  ; r0    = c nothing (rB A b) (just (word aa B))
  ; r1    = c (just (word B a)) (rB A bb) nothing
  }
  where
  a aa b bb : Block
  a = bface false A ; aa = bface true A
  b = bface false B ; bb = bface true B

------------------------------------------------------------------------
-- The sesquicategory structure in dimension n ≥ 1.
--
-- The per-k pieces (sesquiActOps, sesquiPerK, sesquiSide) are top-level
-- so that membership in sesquiOps n and sesqui n can be proved for a
-- symbolic n (CaTTExp.Uniform.FreeAll). They are the former where-
-- clauses of sesquiOps and sesqui, unchanged.

concatMapS : ∀ {A B : Set} → (A → List B) → List A → List B
concatMapS f []       = []
concatMapS f (x ∷ xs) = f x ++ concatMapS f xs

private
  showN : Nat → String
  showN = primShowNat

  _&_ : String → String → String
  _&_ = primStringAppend
  infixr 5 _&_

  concatMapL : ∀ {A B : Set} → (A → List B) → List A → List B
  concatMapL = concatMapS

sesquiActOps : Nat → Nat → List OpSpec
sesquiActOps n k =
    opSpec ("left" & showN k & "_" & showN n) (u ∷ f ∷ [])
      (adjacent u f (k ∸ 1) ∷ []) (lft k n u f) (paste u (src f)) (paste u (tgt f)) ∷
    opSpec ("right" & showN k & "_" & showN n) (f′ ∷ u′ ∷ [])
      (adjacent f′ u′ (k ∸ 1) ∷ []) (rgt k n f′ u′) (paste (src f′) u′) (paste (tgt f′) u′) ∷ []
    where
    u f u′ f′ : Tm
    u = v k "x0" ; f = v n "x1" ; u′ = v k "x1" ; f′ = v n "x0"

sesquiOps : Nat → List OpSpec
sesquiOps n =
  opSpec ("s" & showN n) (x ∷ []) [] (sF n x) (v 0 "?") (v 0 "?") ∷
  opSpec ("t" & showN n) (x ∷ []) [] (tF n x) (v 0 "?") (v 0 "?") ∷
  opSpec ("id" & showN (n ∸ 1)) (base ∷ []) [] (idT (n ∸ 1) base) base base ∷
  opSpec ("comp" & showN n) (x ∷ y ∷ []) (adjacent x y (n ∸ 1) ∷ []) (comp n x y) (src x) (tgt y) ∷
  concatMapL (sesquiActOps n) (range 1 n)
  where
  x y base : Tm
  x = v n "x0" ; y = v n "x1" ; base = v (n ∸ 1) "x0"

sesquiSide : Nat → Nat → Bool → List Schema
sesquiSide n k left =
      schema (nm & " preserves identities " & showN k & "," & showN n) (l ∷ F ∷ [])
        (glue l F ∷ []) (act l (unit F)) (unit (act l F)) ∷
      schema (nm & " preserves composition " & showN k & "," & showN n) (l ∷ f ∷ g ∷ [])
        (glue l f ∷ adjacent f g (n ∸ 1) ∷ []) (act l (paste f g)) (paste (act l f) (act l g)) ∷
      schema (nm & " identity acts trivially " & showN k & "," & showN n) (f ∷ [])
        [] (act (unit (face (k ∸ 1) (not left) f)) f) f ∷
      schema (nm & " action " & showN k & "," & showN n) (l ∷ ll ∷ f ∷ [])
        (glue l ll ∷ glue ll f ∷ []) (act pair f) (act l (act ll f)) ∷
      concatMapL inside (range (suc k) n)
      where
      l ll f g F : Tm
      l = v k "l" ; ll = v k "m" ; f = v n "f" ; g = v n "g" ; F = v (n ∸ 1) "F"
      nm : String
      nm = if left then "left" else "right"
      act : Tm → Tm → Tm
      act low high = if left then paste low high else paste high low
      glue : Tm → Tm → Guard
      glue low high = if left then adjacent low high (k ∸ 1) else adjacent high low (k ∸ 1)
      pair : Tm
      pair = if left then paste l ll else paste ll l
      inside : Nat → List Schema
      inside j = one false ∷ one true ∷ []
        where
        m : Tm
        m = v j "m"
        one : Bool → Schema
        one il = schema (nm & " preserves " & (if il then "left" else "right") & " "
                            & showN k & "," & showN j & "," & showN n)
                   (l ∷ m ∷ f ∷ []) (glue l f ∷ adjacent a b (j ∸ 1) ∷ [])
                   (act l (paste a b)) (paste (act l a) (act l b))
          where a b : Tm
                a = if il then m else f
                b = if il then f else m

sesquiPerK : Nat → Nat → List Schema
sesquiPerK n k = sesquiSide n k true ++ sesquiSide n k false ++
    schema ("commuting left and right actions " & showN k & "," & showN n) (l ∷ f ∷ rr ∷ [])
      (adjacent l f (k ∸ 1) ∷ adjacent f rr (k ∸ 1) ∷ [])
      (paste (paste l f) rr) (paste l (paste f rr)) ∷ []
    where
    l f rr : Tm
    l = v k "l" ; f = v n "f" ; rr = v k "r"

sesqui : Nat → List Schema
sesqui n =
  schema ("associativity " & showN n) (x ∷ y ∷ z ∷ [])
    (adjacent x y (n ∸ 1) ∷ adjacent y z (n ∸ 1) ∷ [])
    (paste (paste x y) z) (paste x (paste y z)) ∷
  schema ("left unit " & showN n) (x ∷ []) [] (paste (unit (src x)) x) x ∷
  schema ("right unit " & showN n) (x ∷ []) [] (paste x (unit (tgt x))) x ∷
  globular ++ concatMapL (sesquiPerK n) (range 1 n)
  where
  x y z : Tm
  x = v n "x0" ; y = v n "x1" ; z = v n "x2"
  globular : List Schema
  globular = if n <ℕ 2 then [] else
    (schema ("globular source " & showN n) (x ∷ []) [] (src (src x)) (src (tgt x)) ∷
     schema ("globular target " & showN n) (x ∷ []) [] (tgt (src x)) (tgt (tgt x)) ∷ [])

------------------------------------------------------------------------
-- The comparison operations χ, r, t, ι, h.

private
  cmpName : CmpOp → String
  cmpName chiO  = "chi"
  cmpName rO    = "r"
  cmpName tO    = "t"
  cmpName iotaO = "iota"
  cmpName hO    = "h"

  -- (op, p, q, cut)
  cmpTable : List (CmpOp × (Nat × (Nat × Nat)))
  cmpTable = (chiO , 2 , 2 , 0) ∷ (rO , 3 , 2 , 0) ∷ (tO , 2 , 3 , 0) ∷
             (iotaO , 3 , 3 , 1) ∷ (hO , 3 , 3 , 0) ∷ []

compBounds : CmpOp → Tm → Tm → Tm × Tm
compBounds o x y = go o
  where
  X Y : Block
  X = bvar x 0 ; Y = bvar y 1
  go : CmpOp → Tm × Tm
  go chiO  = cell (word Y X) , cell (word X Y)
  go rO    = vertical (cell (chiB (bface false X) Y)) (cell (word X Y) ∷ []) ,
             vertical (cell (word Y X)) (cell (chiB (bface true X) Y) ∷ [])
  go tO    = vertical (cell (word Y X)) (cell (chiB X (bface true Y)) ∷ []) ,
             vertical (cell (chiB X (bface false Y))) (cell (word X Y) ∷ [])
  go iotaO = vertical (paste (src x) y) (paste x (tgt y) ∷ []) ,
             vertical (paste x (src y)) (paste (tgt x) y ∷ [])
  go hO    = Join.S (binaryJoin X Y) , Join.U0 (binaryJoin X Y)

compOps : List OpSpec
compOps = mapL one cmpTable
  where
  one : CmpOp × (Nat × (Nat × Nat)) → OpSpec
  one (o , p , q , cut) =
    opSpec (cmpName o) (x ∷ y ∷ []) (adjacent x y cut ∷ []) (cmp o x y)
      (fst (compBounds o x y)) (snd (compBounds o x y))
    where x y : Tm
          x = v p "x0" ; y = v q "x1"

comparisons : List Schema
comparisons = concatMapL degen cmpTable ++ concatMapL whisk whiskTable
  where
  degen : CmpOp × (Nat × (Nat × Nat)) → List Schema
  degen (o , p , q , cut) = one true ∷ one false ∷ []
    where
    x y : Tm
    x = v p "x0" ; y = v q "x1"
    one : Bool → Schema
    one left = schema (cmpName o & (if left then " left" else " right") & " degeneracy")
                 (u ∷ w ∷ []) (adjacent u w cut ∷ []) whole degenerate
      where
      u w : Tm
      u = if left then v (p ∸ 1) "u" else x
      w = if left then y else v (q ∸ 1) "v"
      whole degenerate : Tm
      whole = cmp o (if left then unit u else u) (if left then w else unit w)
      degenerate = if (isH o) ∧ not left then cmp rO u w else unit (src whole)
        where isH : CmpOp → Bool
              isH hO = true
              isH _  = false

  whiskTable : List (CmpOp × (Nat × Nat))
  whiskTable = (chiO , 2 , 2) ∷ (rO , 3 , 2) ∷ (tO , 2 , 3) ∷ (iotaO , 3 , 3) ∷ []

  whisk : CmpOp × (Nat × Nat) → List Schema
  whisk (o , p , q) =
    schema (nm & " left whisker") (l ∷ x ∷ y ∷ []) (adjacent l x k ∷ adjacent x y k ∷ [])
      (J (paste l x) y) (paste l (J x y)) ∷
    schema (nm & " balanced whisker") (x ∷ l ∷ y ∷ []) (adjacent x l k ∷ adjacent l y k ∷ [])
      (J (paste x l) y) (J x (paste l y)) ∷
    schema (nm & " right whisker") (x ∷ y ∷ l ∷ []) (adjacent x y k ∷ adjacent y l k ∷ [])
      (J x (paste y l)) (paste (J x y) l) ∷
    extra o
    where
    nm : String
    nm = cmpName o
    ld : Nat
    ld = isIota o
      where isIota : CmpOp → Nat
            isIota iotaO = 2
            isIota _     = 1
    k : Nat
    k = ld ∸ 1
    l x y f : Tm
    l = v ld "l" ; x = v p "x" ; y = v q "y" ; f = v 1 "f"
    J : Tm → Tm → Tm
    J = cmp o
    extra : CmpOp → List Schema
    extra iotaO =
      schema "iota preserves left 1-whiskering" (f ∷ x ∷ y ∷ [])
        (adjacent f x 0 ∷ adjacent x y 1 ∷ []) (J (paste f x) (paste f y)) (paste f (J x y)) ∷
      schema "iota preserves right 1-whiskering" (x ∷ y ∷ f ∷ [])
        (adjacent x y 1 ∷ adjacent y f 0 ∷ []) (J (paste x f) (paste y f)) (paste (J x y) f) ∷ []
    extra _ = []

------------------------------------------------------------------------
-- Equations (7a)–(21), the binary join factorization, and W.

private
  eqB : String → List Block → List (Block × (Block × Nat)) → Tm → Tm → Schema
  eqB nm vs joins l r =
    schema nm (mapL cell vs) (mapL (λ { (u , w , d) → adjacent (cell u) (cell w) d }) joins) l r

outerEqs : List Schema
outerEqs =
  eqB "7a" (a1 ∷ a2 ∷ bv ∷ []) ((a1 , a2 , 1) ∷ (a1 , bv , 0) ∷ [])
    (cell (chiB (word a1 a2) bv))
    (vertical (cell (word (chiB a1 bv) a2)) (cell (word a1 (chiB a2 bv)) ∷ [])) ∷
  eqB "7b" (av ∷ b1 ∷ b2 ∷ []) ((b1 , b2 , 1) ∷ (av , b1 , 0) ∷ [])
    (cell (chiB av (word b1 b2)))
    (vertical (cell (word b1 (chiB av b2))) (cell (word (chiB av b1) b2) ∷ [])) ∷
  eqB "10" (A ∷ A2 ∷ bv ∷ []) ((A , A2 , 2) ∷ (A , bv , 0) ∷ [])
    (cell (rB (chain A A2) bv))
    (vertical (c nothing (rB A bv) (just (word A2 bv))) (c (just (word bv A)) (rB A2 bv) nothing ∷ [])) ∷
  eqB "11" (av ∷ B ∷ B2 ∷ []) ((B , B2 , 2) ∷ (av , B , 0) ∷ [])
    (cell (tB av (chain B B2)))
    (vertical (c (just (word B av)) (tB av B2) nothing) (c nothing (tB av B) (just (word av B2)) ∷ [])) ∷
  eqB "12" (A ∷ b1 ∷ b2 ∷ []) ((A , b1 , 0) ∷ (b1 , b2 , 1) ∷ [])
    (cell (rB A (word b1 b2)))
    (vertical (c (just (word b1 (chiB a b2))) (word (rB A b1) b2) nothing)
              (c nothing (word b1 (rB A b2)) (just (word (chiB aa b1) b2)) ∷ [])) ∷
  eqB "13" (a1 ∷ a2 ∷ B ∷ []) ((a1 , a2 , 1) ∷ (a1 , B , 0) ∷ [])
    (cell (tB (word a1 a2) B))
    (vertical (c nothing (word (tB a1 B) a2) (just (word a1 (chiB a2 bb))))
              (c (just (word (chiB a1 b) a2)) (word a1 (tB a2 B)) nothing ∷ [])) ∷
  eqB "14" (A ∷ a2 ∷ bv ∷ []) ((A , a2 , 1) ∷ (A , bv , 0) ∷ [])
    (cell (rB (word A a2) bv))
    (vertical (c (just (word (chiB a bv) a2)) (inner A (chiB a2 bv)) nothing)
              (c nothing (word (rB A bv) a2) (just (word aa (chiB a2 bv))) ∷ [])) ∷
  eqB "15" (a1 ∷ A ∷ bv ∷ []) ((a1 , A , 1) ∷ (A , bv , 0) ∷ [])
    (vertical (cell (rB (word a1 A) bv)) (c nothing (inner (chiB a1 bv) A) (just (word a1 (chiB aa bv))) ∷ []))
    (c (just (word (chiB a1 bv) a)) (word a1 (rB A bv)) nothing) ∷
  eqB "16" (av ∷ B ∷ b2 ∷ []) ((av , B , 0) ∷ (B , b2 , 1) ∷ [])
    (vertical (c nothing (inner B (chiB av b2)) (just (word (chiB av bb) b2))) (cell (tB av (word B b2)) ∷ []))
    (c (just (word b (chiB av b2))) (word (tB av B) b2) nothing) ∷
  eqB "17" (av ∷ b1 ∷ B ∷ []) ((av , b1 , 0) ∷ (b1 , B , 1) ∷ [])
    (cell (tB av (word b1 B)))
    (vertical (c nothing (word b1 (tB av B)) (just (word (chiB av b1) bb)))
              (c (just (word b1 (chiB av b))) (inner (chiB av b1) B) nothing ∷ [])) ∷
  eqB "18" (av ∷ bv ∷ d ∷ []) ((av , bv , 0) ∷ (bv , d , 0) ∷ [])
    (cell (rB (chiB av bv) d)) (cell (tB av (chiB bv d))) ∷
  schema "20" (F ∷ F2 ∷ cell av ∷ cell bv ∷ [])
    (crossGuard ∷ adjacent F F2 2 ∷ adjacent F cross 1 ∷ [])
    (cmp iotaO (paste F F2) cross)
    (vertical (ctx nothing (cmp iotaO F cross) (just (paste F2 (tgt cross))))
              (ctx (just (paste F (src cross))) (cmp iotaO F2 cross) nothing ∷ [])) ∷
  schema "21" (cell av ∷ cell bv ∷ F ∷ F2 ∷ [])
    (crossGuard ∷ adjacent F F2 2 ∷ adjacent cross F 1 ∷ [])
    (cmp iotaO cross (paste F F2))
    (vertical (ctx (just (paste (src cross) F)) (cmp iotaO cross F2) nothing)
              (ctx nothing (cmp iotaO cross F) (just (paste (tgt cross) F2)) ∷ [])) ∷
  eqB "binary join factorization" (A ∷ B ∷ []) ((A , B , 0) ∷ [])
    (Join.r1 J) (vertical join (Join.minus J ∷ [])) ∷ []
  where
  A A2 B B2 a aa b bb a1 a2 b1 b2 av bv d : Block
  A = bvar (v 3 "A") 0 ; A2 = bvar (v 3 "A2") 0
  B = bvar (v 3 "B") 1 ; B2 = bvar (v 3 "B2") 1
  a = bface false A ; aa = bface true A ; b = bface false B ; bb = bface true B
  a1 = bvar (v 2 "a1") 0 ; a2 = bvar (v 2 "a2") 0
  b1 = bvar (v 2 "b1") 1 ; b2 = bvar (v 2 "b2") 1
  av = bvar (v 2 "a") 0 ; bv = bvar (v 2 "b") 1
  d = bvar (v 2 "d") 2
  chain : Block → Block → Block
  chain u w = blk (paste (cell u) (cell w)) (start u) (initial u) (final u)
  F F2 cross : Tm
  F = v 3 "F" ; F2 = v 3 "F2"
  cross = cell (chiB av bv)
  crossGuard : Guard
  crossGuard = adjacent (cell av) (cell bv) 0
  J : Join
  J = binaryJoin A B
  join : Tm
  join = cell (hB A B)

------------------------------------------------------------------------
-- Directed 5-cell schemas (lhs ⇒ rhs).

rules : List Schema
rules =
  schema "W" (cell A ∷ cell B ∷ []) (adjacent (cell A) (cell B) 0 ∷ [])
    (vertical (Join.t0 J) (Join.plus J ∷ Join.r0 J ∷ []))
    (vertical (cell (hB A B)) (Join.t1 J ∷ [])) ∷
  schema "delta" (X ∷ Y ∷ []) (adjacent X Y 2 ∷ [])
    (vertical (paste (src X) Y) (paste X (tgt Y) ∷ []))
    (vertical (paste X (src Y)) (paste (tgt X) Y ∷ [])) ∷
  schema "N_L" (X ∷ G ∷ []) (adjacent X G 1 ∷ [])
    (vertical (cmp iotaO (src X) G) (ctx nothing (paste X (src G)) (just (paste (tgt (src X)) G)) ∷ []))
    (vertical (ctx (just (paste (src (src X)) G)) (paste X (tgt G)) nothing) (cmp iotaO (tgt X) G ∷ [])) ∷
  schema "N_R" (F ∷ Y ∷ []) (adjacent F Y 1 ∷ [])
    (vertical (ctx nothing (paste (src F) Y) (just (paste F (tgt (src Y))))) (cmp iotaO F (tgt Y) ∷ []))
    (vertical (cmp iotaO F (src Y)) (ctx (just (paste F (src (src Y)))) (paste (tgt F) Y) nothing ∷ [])) ∷
  schema "U_r" (X ∷ cell Bb ∷ []) (adjacent X (cell Bb) 0 ∷ [])
    (vertical (cell (rB LA Bb)) (c nothing (word Bb L) (just (chiB (bface true LA) Bb)) ∷ []))
    (vertical (c (just (chiB (bface false LA) Bb)) (word L Bb) nothing) (cell (rB LA2 Bb) ∷ [])) ∷
  schema "U_t" (cell av ∷ Y ∷ []) (adjacent (cell av) Y 0 ∷ [])
    (vertical (c nothing (word Q av) (just (chiB av (bface true QB)))) (cell (tB av QB2) ∷ []))
    (vertical (cell (tB av QB)) (c (just (chiB av (bface false QB))) (word av Q) nothing ∷ [])) ∷ []
  where
  A B : Block
  A = bvar (v 3 "A") 0 ; B = bvar (v 3 "B") 1
  J : Join
  J = binaryJoin A B
  X Y F G : Tm
  X = v 4 "X" ; Y = v 4 "Y" ; F = v 3 "F" ; G = v 3 "G"
  L Bb LA LA2 av Q QB QB2 : Block
  L = bvar X 0 ; Bb = bvar (v 2 "b") 1
  LA = bface false L ; LA2 = bface true L
  av = bvar (v 2 "a") 0 ; Q = bvar Y 1
  QB = bface false Q ; QB2 = bface true Q

------------------------------------------------------------------------
-- The presentation through dimension N (the Python takes N = 4).

operationsUpTo : Nat → List OpSpec
operationsUpTo N = concatMapL sesquiOps (range 1 (suc N)) ++ compOps

equationsUpTo : Nat → List Schema
equationsUpTo N = concatMapL sesqui (range 1 (suc N)) ++ comparisons ++ outerEqs

------------------------------------------------------------------------
-- The directed 5-cell schemas of `rules` as operations (S50 (b)): the
-- operation tagged t applied to the schema's two variables, with the
-- schema's guards, source lhs and target rhs. δ is the square sqT 4
-- (below), so it is not repeated here.

ruleOp : Tag → Schema → List OpSpec
ruleOp t (schema nm (x ∷ y ∷ []) gs l r) = opSpec nm (x ∷ y ∷ []) gs (opT t x y) l r ∷ []
ruleOp t _ = []

-- h₁ (the table of the answered presentation file, §5, row
-- "1, h₁(X,Y), 2"): X : F → F′ and Y : G → G′ are 4-cells whose
-- 3-cells F, G are composable along their 1-boundary (as for ι(F, G)).
-- With u = s F, u′ = t F, v = s G, v′ = t G, its faces are
--   YF ; ι(F, G′) ; XG′   =  [ε | uY | Fv′] ; ι(F, G′) ; [ε | Xv | u′G′]
--   GX ; YF′ ; ι(F′, G′)  =  [uG | Xv′ | ε] ; [ε | uY | F′v′] ; ι(F′, G′),
-- both 4-cells (uG)(Fv′) ⇒ (F′v)(u′G′). The terms are those of
-- `_shifted_join` (whisker faces read off the current state, e.g. v′ as
-- t G′ in the first step); Uniform/SeedCheck compares them by refl.
h1Op : OpSpec
h1Op = opSpec "h1" (X ∷ Y ∷ []) (adjacent X Y 1 ∷ []) (opT h1T X Y)
  (vertical (cell (word B a)) (cmp iotaO (cell a) (cell bb) ∷ cell (word A bb) ∷ []))
  (vertical (cell (word b A)) (cell (word B aa) ∷ cmp iotaO (cell aa) (cell bb) ∷ []))
  where
  -- as `_shifted_join` in scripts/e6/response12_degree_five.py: inside
  -- the hom, the stationary whiskers are 2-cells and the crossing is ι
  X Y : Tm
  X = v 4 "X" ; Y = v 4 "Y"
  A B a aa b bb : Block
  A = blk X 0 (face 2 false X ∷ []) (face 2 true X ∷ [])
  B = blk Y 1 (face 2 false Y ∷ []) (face 2 true Y ∷ [])
  a = bface false A ; aa = bface true A ; b = bface false B ; bb = bface true B

-- The degree-5 variation seeds H_L, H_R, K, J of
-- scripts/e6/response12_degree_five.py (directed 5-boundaries of
-- researcher Responses 8–12, the seeds of the answered presentation
-- file §1), transcribed: one 4-cell variable X (resp. Y) is inserted
-- into the histories S, V0, U0 of a binary join.
private
  variation : Block → Block → Tm × Tm × Tm
  variation A B = S′ , V0 , U0
    where
    a aa b bb : Block
    a  = bvar (face 2 false (cell A)) 0 ; aa = bvar (face 2 true (cell A)) 0
    b  = bvar (face 2 false (cell B)) 1 ; bb = bvar (face 2 true (cell B)) 1
    S′ V0 U0 : Tm
    S′ = vertical (cell (word B a)) (cell (chiB a bb) ∷ cell (word A bb) ∷ [])
    V0 = vertical (cell (chiB a b)) (cell (word a B) ∷ cell (word A bb) ∷ [])
    U0 = vertical (cell (word b A)) (cell (word B aa) ∷ cell (chiB aa bb) ∷ [])

  vS vV vU : Block → Block → Tm
  vS A B = fst (variation A B)
  vV A B = fst (snd (variation A B))
  vU A B = snd (snd (variation A B))

seedOps : List OpSpec
seedOps =
  opSpec "H_L" (x ∷ cell B ∷ []) (adjacent x (cell B) 0 ∷ []) (opT hLT x (cell B))
    (vertical (cell (hB A0 B)) (vU X B ∷ []))
    (vertical (vS X B) (cell (hB A1 B) ∷ [])) ∷
  opSpec "H_R" (cell A ∷ y ∷ []) (adjacent (cell A) y 0 ∷ []) (opT hRT (cell A) y)
    (vertical (vS A Y) (cell (hB A B1) ∷ []))
    (vertical (cell (hB A B0)) (vU A Y ∷ [])) ∷
  opSpec "K" (x ∷ cell B ∷ []) (adjacent x (cell B) 0 ∷ []) (opT kseedT x (cell B))
    (vertical (Join.t0 (binaryJoin A0 B))
              (vV X B ∷ Join.plus (binaryJoin A1 B) ∷ Join.r0 (binaryJoin A1 B) ∷ []))
    (vertical (vS X B) (cell (hB A1 B) ∷ Join.t1 (binaryJoin A1 B) ∷ [])) ∷
  opSpec "J" (x ∷ y ∷ []) (adjacent x y 0 ∷ []) (opT jT x y)
    (vertical (vS A0 Y)
              (Join.t0 (binaryJoin A0 B1) ∷ vV X B1 ∷ Join.plus (binaryJoin A1 B1) ∷ Join.r0 (binaryJoin A1 B1) ∷ []))
    (vertical (vS X B0) (cell (hB A1 B0) ∷ vU A1 Y ∷ Join.t1 (binaryJoin A1 B1) ∷ [])) ∷ []
  where
  x y : Tm
  x = v 4 "X" ; y = v 4 "Y"
  X Y A B A0 A1 B0 B1 : Block
  X = bvar x 0 ; Y = bvar y 1
  A = bvar (v 3 "A") 0 ; B = bvar (v 3 "B") 1
  A0 = bface false X ; A1 = bface true X ; B0 = bface false Y ; B1 = bface true Y

ruleOps : List OpSpec
ruleOps = go (just wT ∷ nothing ∷ just nLT ∷ just nRT ∷ just urT ∷ just utT ∷ []) rules ++ h1Op ∷ seedOps
  where
  go : List (Maybe Tag) → List Schema → List OpSpec
  go (just t ∷ ts)  (e ∷ es) = ruleOp t e ++ go ts es
  go (nothing ∷ ts) (e ∷ es) = go ts es
  go _              _        = []

-- The elementary square at the top cut on two n-cells F, G composable
-- along their (n−2)-boundary:
--   (s F ◁ G)·(F ▷ t G)  ⇒  (F ▷ s G)·(t F ◁ G).
-- At n = 3 this is ι's boundary, at n = 4 δ's.
sqSrcT sqTgtT : Nat → Tm → Tm → Tm
sqSrcT n F G = comp n (lft (n ∸ 1) n (src F) G) (rgt (n ∸ 1) n F (tgt G))
sqTgtT n F G = comp n (rgt (n ∸ 1) n F (src G)) (lft (n ∸ 1) n (tgt F) G)

squareOp : Nat → OpSpec
squareOp n = opSpec ("square " & showN n) (F ∷ G ∷ []) (adjacent F G (n ∸ 2) ∷ [])
                    (opT (sqT n) F G) (sqSrcT n F G) (sqTgtT n F G)
  where
  F G : Tm
  F = v n "F" ; G = v n "G"

------------------------------------------------------------------------
-- The unary recursion (answered presentation file §1, second bullet;
-- Uniform/UnaryRaise checks that it reproduces r, t, U_r, U_t, N_L,
-- N_R). A stage is a principal E(x) : L(x) → T(x) as functions of the
-- moving input x, which occurs purely once; every other use of x is an
-- absolute face, so applying a stage to a higher cell z inserts z and
-- reads the flanks off z at the same rank (`paste` lifts lower flanks
-- by whiskering). Left variation by z : x⁻ → x⁺ gives
-- E(x⁻)·T[z] → L[z]·E(x⁺); right variation swaps the two faces.

record Stage : Set where
  constructor stage
  field
    mdim : Nat          -- dimension of the moving input
    E Lf Tf : Tm → Tm   -- head, source, target

leftV rightV : (Tm → Tm) → Stage → Stage
leftV head s = stage (suc (Stage.mdim s)) head
  (λ z → paste (Stage.E s (face (Stage.mdim s) false z)) (Stage.Tf s z))
  (λ z → paste (Stage.Lf s z) (Stage.E s (face (Stage.mdim s) true z)))
rightV head s = stage (suc (Stage.mdim s)) head
  (λ z → paste (Stage.Lf s z) (Stage.E s (face (Stage.mdim s) true z)))
  (λ z → paste (Stage.E s (face (Stage.mdim s) false z)) (Stage.Tf s z))

-- The top-cut square at cut k on (k+2)-cells as a stage, the other
-- input fixed (at x of dimension k+2 its faces are sqSrcT, sqTgtT).
sqStage : Bool → Nat → Tm → Stage
sqStage false k G = stage (suc (suc k)) (λ x → opT (sqT (suc (suc k))) x G)
  (λ x → paste (paste (face (suc k) false x) G) (paste x (tgt G)))
  (λ x → paste (paste x (src G)) (paste (face (suc k) true x) G))
sqStage true  k F = stage (suc (suc k)) (λ y → opT (sqT (suc (suc k))) F y)
  (λ y → paste (paste (src F) y) (paste F (face (suc k) true y)))
  (λ y → paste (paste F (face (suc k) false y)) (paste (tgt F) y))

-- n variations of the square at cut k; the fixed input is the argument
varStage : Bool → Nat → Nat → Tm → Stage
varStage side k zero    w = sqStage side k w
varStage false k (suc n) w = leftV  (λ x → opT (varT false k (suc n)) x w) (varStage false k n w)
varStage true  k (suc n) w = rightV (λ y → opT (varT true k (suc n)) w y) (varStage true k n w)

varOp : Bool → Nat → Nat → OpSpec
varOp false k n = opSpec "varL" (X ∷ G ∷ []) (adjacent X G k ∷ []) (opT (varT false k n) X G)
  (Stage.Lf (varStage false k n G) X) (Stage.Tf (varStage false k n G) X)
  where X G : Tm
        X = v (suc (suc (k + n))) "X" ; G = v (suc (suc k)) "G"
varOp true k n = opSpec "varR" (F ∷ Y ∷ []) (adjacent F Y k ∷ []) (opT (varT true k n) F Y)
  (Stage.Lf (varStage true k n F) Y) (Stage.Tf (varStage true k n F) Y)
  where F Y : Tm
        F = v (suc (suc k)) "F" ; Y = v (suc (suc (k + n))) "Y"

private
  nthO : Nat → List OpSpec → OpSpec
  nthO _       []       = squareOp 0
  nthO zero    (o ∷ _)  = o
  nthO (suc i) (_ ∷ os) = nthO i os

-- The operation spec of each tag (the rule tags as in ruleOps).
tagOp : Tag → OpSpec
tagOp (sqT n) = squareOp n
tagOp h1T     = h1Op
tagOp hLT     = nthO 0 seedOps
tagOp hRT     = nthO 1 seedOps
tagOp kseedT  = nthO 2 seedOps
tagOp jT      = nthO 3 seedOps
tagOp (varT b k n) = varOp b k n
tagOp t       = firstO (ruleOp t (ruleAt t rules))
  where
  firstO : List OpSpec → OpSpec
  firstO (o ∷ _) = o
  firstO []      = squareOp 0
  nthS : Nat → List Schema → Schema
  nthS _       (e ∷ []) = e
  nthS zero    (e ∷ _)  = e
  nthS (suc i) (_ ∷ es) = nthS i es
  nthS _       []       = schema "none" [] [] (v 0 "none") (v 0 "none")
  ruleAt : Tag → List Schema → Schema
  ruleAt wT  = nthS 0
  ruleAt nLT = nthS 2
  ruleAt nRT = nthS 3
  ruleAt urT = nthS 4
  ruleAt utT = nthS 5
  ruleAt _   = nthS 1
