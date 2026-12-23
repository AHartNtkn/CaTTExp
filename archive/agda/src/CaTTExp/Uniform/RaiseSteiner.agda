------------------------------------------------------------------------
-- The two-variable raise of the all-degree presentation, read in the
-- Steiner complex of the Gray tensor of two globes: its typing
-- induction in every bidegree (ledger S50 (b), step 3; the answered
-- presentation file
-- notes/archive/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md
-- §1, "Here is the one remaining constructor schema").
--
-- Setting. The hom of ΣD_{p+1} ∨ ΣD_q (resp. ΣD_q ∨ ΣD_{p+1}) between
-- its outer objects is the Gray tensor λD_{p+1} ⊗ λD_q (resp.
-- λD_q ⊗ λD_{p+1}). A globe basis element is g n s: degree n, side
-- s = mi (−), pl (+) or tp (the top cell of the globe). Its boundary
-- is ∂^α (g (suc n) s) = g n α, and a 0-element has none. A basis pair
-- has the Leibniz boundary
--     ∂^α (a ⊗ b) = ∂^α a ⊗ b + a ⊗ ∂^{(−1)^{deg a} α} b      (`dE`).
-- A cell is read as its Steiner table: row k, sign b, is a chain of
-- degree k, here a multiplicity function on basis pairs (`Tb`). Faces,
-- composites (`face`, `comp`) are Steiner's (2004, §2):
--     s_c X = (X₀, …, X_{c−1}, (X_c⁻, X_c⁻)),
--     X #_c Y = (X₀, …, X_{c−1}, (X_c⁻, Y_c⁺), X_{c+1} + Y_{c+1}, …).
-- The atom of a pair of globe atoms is the tensor of tables (Steiner
-- 2004 §§2–3; Ara–Maltsiniotis 1607.00668 §A; CaTTExp.Strict.Tensor)
--     (X ⊗ Y) b k = Σ_{i+j=k} X b i ⊗ Y ((−1)^i b) j        (`tens`),
-- with the globe atom ⟨g n t⟩ b i = g i b for i < n and g n t at i = n
-- (`atomG`). (Checked against the iterated-boundary atoms of
-- tools/gray/gray_globe_comparison.py for p, q ≤ 5.)
--
-- The raise (moving input on the left, `module Left p q`). The old
-- principal on (x, y), x a p-cell, y a q-cell, reads as its atom
-- D d = ⟨x^d ⊗ y⟩, where x^0 = g p mi, x^1 = g p pl are the two
-- p-faces of the new moving input v = g (suc p) tp. Its rank-a rows
-- r_a^ε(x^d) are the faces `face a ε (D d)`. For j = 0 … q (a = j + p)
-- the end at level j is the context C_j^d applied to that row
-- (`endT j ε d`), and the bridge b_j^ε from the end on x^0 to the end
-- on x^1 is the table with that common prefix, top row (before,
-- after) and the basis pair v ⊗ g j s on top, where s is tp at j = q
-- (the top bridge is the new principal) and ε xor (p mod 2) below
-- (the hemisphere of y, as the file's lift prescribes). The contexts
-- are C_{j+1}^0[z] = C_j^0[z] #_a b_j^+ and C_{j+1}^1[z] = b_j^- #_a
-- C_j^1[z] (`Ctx`). In `module Right p q` the moving input is on the
-- right, the roles (i, j) of the two ends swap at odd j, and the
-- bridge pair is g j ε ⊗ v.
--
-- Results, for every p, q, both sides, every level j ≤ q and sign ε:
--   `pre-ok`  the two ends of b_j^ε agree below their top row;
--   `bd-ok`   ∂⁺β + before = ∂⁻β + after for the bridge's pair β,
--             i.e. ∂β = after − before (`bd-Br`: the same on the
--             bridge's own table): the bridge is a cell from the
--             end on one face of v to the end on the other;
--   `compF-ok`, `compT-ok` (right: `compI-ok`, `compJ-ok`, with
--             `ctxI`, `ctxJ` naming the composite) every composite in
--             the contexts is composable (prefixes agree, target row =
--             source row);
--   `top-ok`  the top bridge b_q^ε is, row by row, the atom ⟨v ⊗ y⟩
--             (resp. ⟨y ⊗ v⟩).
-- So the declared boundary of the raised principal (the two routes
-- built from the old principal's rows and the bridges) is exactly the
-- pair of faces of its Gray atom, in every bidegree; with the old
-- principal read as its atom this is the induction step of the
-- typing induction, in the generic Gray tables of the file's guard
-- table. The file's script checked it for 3 ≤ p ≤ 7, 2 ≤ q ≤ 9
-- (scripts/e6/check_all_degree_presentation.py); here p, q ≥ 0 are
-- arbitrary. Not covered: the seeds (2,2), (3,2), (2,3), (3,3), the
-- unit cases, and the syntactic tags in SigP.
------------------------------------------------------------------------
module CaTTExp.Uniform.RaiseSteiner where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)

------------------------------------------------------------------------
-- Booleans, naturals.

_xor_ : Bool → Bool → Bool
false xor b = b
true  xor b = not b

not-not : ∀ b → not (not b) ≡ b
not-not false = refl
not-not true  = refl

eqB : Bool → Bool → Bool
eqB false false = true
eqB true  true  = true
eqB _     _     = false

odd : Nat → Bool
odd zero    = false
odd (suc n) = not (odd n)

ind : Bool → Nat
ind false = 0
ind true  = 1

+0 : ∀ n → n + 0 ≡ n
+0 zero    = refl
+0 (suc n) = cong suc (+0 n)

+s : ∀ m n → m + suc n ≡ suc (m + n)
+s zero    n = refl
+s (suc m) n = cong suc (+s m n)

+comm : ∀ m n → m + n ≡ n + m
+comm zero    n = sym (+0 n)
+comm (suc m) n = trans (cong suc (+comm m n)) (sym (+s n m))

+assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+assoc zero    b c = refl
+assoc (suc a) b c = cong suc (+assoc a b c)

-- a + b + c + d rearrangements used for chain identities.
swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap4 a b c d =
  trans (+assoc a b (c + d))
  (trans (cong (a +_) (trans (sym (+assoc b c d))
                       (trans (cong (_+ d) (+comm b c)) (+assoc c b d))))
         (sym (+assoc a c (b + d))))

*dist : ∀ a b c → (a + b) * c ≡ a * c + b * c
*dist zero    b c = refl
*dist (suc a) b c = trans (cong (c +_) (*dist a b c)) (sym (+assoc c (a * c) (b * c)))

1* : ∀ n → 1 * n ≡ n
1* n = +0 n

==-sound : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) h = cong suc (==-sound m n h)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

==-refl : ∀ n → (n ==ℕ n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

==-sym : ∀ m n → (m ==ℕ n) ≡ (n ==ℕ m)
==-sym zero    zero    = refl
==-sym zero    (suc n) = refl
==-sym (suc m) zero    = refl
==-sym (suc m) (suc n) = ==-sym m n

==-+r : ∀ a b c → ((a + c) ==ℕ (b + c)) ≡ (a ==ℕ b)
==-+r a b zero    = cong₂ _==ℕ_ (+0 a) (+0 b)
==-+r a b (suc c) = trans (cong₂ _==ℕ_ (+s a c) (+s b c)) (==-+r a b c)

-- Three-way comparison.
data Tri : Set where
  LT EQ GT : Tri

tri : Nat → Nat → Tri
tri zero    zero    = EQ
tri zero    (suc _) = LT
tri (suc _) zero    = GT
tri (suc a) (suc b) = tri a b

tri-refl : ∀ n → tri n n ≡ EQ
tri-refl zero    = refl
tri-refl (suc n) = tri-refl n

tri-EQ : ∀ a b → tri a b ≡ EQ → a ≡ b
tri-EQ zero    zero    _ = refl
tri-EQ (suc a) (suc b) h = cong suc (tri-EQ a b h)
tri-EQ zero    (suc b) ()
tri-EQ (suc a) zero    ()

tri-sucL : ∀ n → tri (suc n) n ≡ GT
tri-sucL zero    = refl
tri-sucL (suc n) = tri-sucL n

tri-ltS : ∀ n → tri n (suc n) ≡ LT
tri-ltS zero    = refl
tri-ltS (suc n) = tri-ltS n

-- A view of tri that does not abstract tri itself.
data TriV (k c : Nat) : Set where
  lt′ : tri k c ≡ LT → TriV k c
  eq′ : tri k c ≡ EQ → TriV k c
  gt′ : tri k c ≡ GT → TriV k c

triV : ∀ k c → TriV k c
triV k c with tri k c in h
... | LT = lt′ h
... | EQ = eq′ h
... | GT = gt′ h

-- k < suc c means k < c or k = c; k > c means k = suc c or k > suc c.
data LtS (k c : Nat) : Set where
  below : tri k c ≡ LT → LtS k c
  at    : k ≡ c → LtS k c

ltS : ∀ k c → tri k (suc c) ≡ LT → LtS k c
ltS zero    zero    _ = at refl
ltS zero    (suc c) _ = below refl
ltS (suc zero)    zero ()
ltS (suc (suc k)) zero ()
ltS (suc k) (suc c) h with ltS k c h
... | below h′ = below h′
... | at e     = at (cong suc e)

data GtS (k c : Nat) : Set where
  just  : k ≡ suc c → GtS k c
  above : tri k (suc c) ≡ GT → GtS k c

gtS : ∀ k c → tri k c ≡ GT → GtS k c
gtS zero    zero    ()
gtS zero    (suc c) ()
gtS (suc zero)    zero _ = just refl
gtS (suc (suc k)) zero _ = above refl
gtS (suc k) (suc c) h with gtS k c h
... | just e    = just (cong suc e)
... | above h′  = above h′

lt-weak : ∀ k c → tri k c ≡ LT → tri k (suc c) ≡ LT
lt-weak zero    zero    ()
lt-weak zero    (suc c) _ = refl
lt-weak (suc k) zero    ()
lt-weak (suc k) (suc c) h = lt-weak k c h

gt-weak : ∀ k c → tri k (suc c) ≡ GT → tri k c ≡ GT
gt-weak zero    zero    ()
gt-weak zero    (suc c) ()
gt-weak (suc k) zero    _ = refl
gt-weak (suc k) (suc c) h = gt-weak k c h

lt-not-eq : ∀ k c → tri k c ≡ LT → (c ==ℕ k) ≡ false
lt-not-eq zero    zero    ()
lt-not-eq zero    (suc c) _ = refl
lt-not-eq (suc k) zero    ()
lt-not-eq (suc k) (suc c) h = lt-not-eq k c h

gt-not-eq : ∀ k c → tri k c ≡ GT → (c ==ℕ k) ≡ false
gt-not-eq zero    zero    ()
gt-not-eq zero    (suc c) ()
gt-not-eq (suc k) zero    _ = refl
gt-not-eq (suc k) (suc c) h = gt-not-eq k c h

-- k < j + p with j ≤ j′ gives k < j′ + p.
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤     = z≤
≤-step (s≤ h) = s≤ (≤-step h)

≤-pred : ∀ {m n} → suc m ≤ n → m ≤ n
≤-pred (s≤ h) = ≤-step h

≤-plus : ∀ j p → p ≤ (j + p)
≤-plus zero    p = ≤-refl p
≤-plus (suc j) p = ≤-step (≤-plus j p)

≤+ : ∀ {j j′} p → j ≤ j′ → (j + p) ≤ (j′ + p)
≤+ {j′ = j′} p z≤ = ≤-plus j′ p
≤+ p (s≤ h) = s≤ (≤+ p h)

lt-le : ∀ k a b → tri k a ≡ LT → a ≤ b → tri k b ≡ LT
lt-le zero    (suc a) (suc b) _ _      = refl
lt-le (suc k) (suc a) (suc b) h (s≤ le) = lt-le k a b h le
lt-le zero    zero    b       () _
lt-le (suc k) zero    b       () _

lt-mono : ∀ k j j′ p → j ≤ j′ → tri k (j + p) ≡ LT → tri k (j′ + p) ≡ LT
lt-mono k j j′ p le h = lt-le k (j + p) (j′ + p) h (≤+ p le)

-- u + w = q + p with u < p forces w > q.
lt-sum : ∀ u w q p → tri u p ≡ LT → u + w ≡ q + p → tri w q ≡ GT
lt-sum zero    w q (suc p) _ e = subst (λ x → tri x q ≡ GT) (sym e) (help q p)
  where
  help : ∀ q p → tri (q + suc p) q ≡ GT
  help zero    p = refl
  help (suc q) p = help q p
lt-sum (suc u) w q (suc p) h e =
  lt-sum u w q p h (sinj (trans e (+s q p)))
  where
  sinj : ∀ {a b} → suc a ≡ suc b → a ≡ b
  sinj refl = refl
lt-sum zero    w q zero    () e
lt-sum (suc u) w q zero    () e

-- p + w = q + p forces w = q.
eq-sum : ∀ w q p → p + w ≡ q + p → w ≡ q
eq-sum w q p e = cancel p (trans e (+comm q p))
  where
  cancel : ∀ p {a b} → p + a ≡ p + b → a ≡ b
  cancel zero    e = e
  cancel (suc p) e = cancel p (sinj e)
    where
    sinj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    sinj refl = refl

-- w < suc (r + w); and u + w = q + p with u > p forces w < q.
tri-lt-plus : ∀ r w → tri w (suc (r + w)) ≡ LT
tri-lt-plus r zero    = refl
tri-lt-plus r (suc w) = subst (λ m → tri (suc w) (suc m) ≡ LT) (sym (+s r w)) (tri-lt-plus r w)

suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
suc-inj refl = refl

gt-sum : ∀ u w q p → tri u p ≡ GT → u + w ≡ q + p → tri w q ≡ LT
gt-sum (suc u) w q zero    h e =
  subst (λ m → tri w m ≡ LT) (trans e (+0 q)) (tri-lt-plus u w)
gt-sum (suc u) w q (suc p) h e = gt-sum u w q p h (suc-inj (trans e (+s q p)))
gt-sum zero    w q zero    () e
gt-sum zero    w q (suc p) () e

------------------------------------------------------------------------
-- Globe basis elements, basis pairs, chains.

data Sd : Set where
  mi pl tp : Sd

eqSd : Sd → Sd → Bool
eqSd mi mi = true
eqSd pl pl = true
eqSd tp tp = true
eqSd _  _  = false

eqSd-sym : ∀ s t → eqSd s t ≡ eqSd t s
eqSd-sym mi mi = refl
eqSd-sym mi pl = refl
eqSd-sym mi tp = refl
eqSd-sym pl mi = refl
eqSd-sym pl pl = refl
eqSd-sym pl tp = refl
eqSd-sym tp mi = refl
eqSd-sym tp pl = refl
eqSd-sym tp tp = refl

eqSd-sound : ∀ s t → eqSd s t ≡ true → s ≡ t
eqSd-sound mi mi _ = refl
eqSd-sound pl pl _ = refl
eqSd-sound tp tp _ = refl
eqSd-sound mi pl ()
eqSd-sound mi tp ()
eqSd-sound pl mi ()
eqSd-sound pl tp ()
eqSd-sound tp mi ()
eqSd-sound tp pl ()

sdB : Bool → Sd
sdB false = mi
sdB true  = pl

record G : Set where
  constructor g
  field
    dg : Nat
    sd : Sd
open G public

infix 5 _⊗_
record E : Set where
  constructor _⊗_
  field
    fstE sndE : G
open E public

eqG : G → G → Bool
eqG (g u s) (g w t) = (u ==ℕ w) ∧ eqSd s t

eqE : E → E → Bool
eqE (a ⊗ b) (c ⊗ d) = eqG a c ∧ eqG b d

δ : E → E → Nat
δ x e = ind (eqE x e)

Row : Set
Row = E → Nat

-- The Leibniz boundary of a basis pair, as a list of pairs.
dG : Bool → G → List G
dG α (g zero    s) = []
dG α (g (suc n) s) = g n (sdB α) ∷ []

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

dE : Bool → E → List E
dE α (a ⊗ b) = map (_⊗ b) (dG α a) ++ map (a ⊗_) (dG (α xor odd (dg a)) b)

chain : List E → Row
chain []       e = 0
chain (x ∷ xs) e = δ x e + chain xs e

------------------------------------------------------------------------
-- Steiner tables: row k, sign b (false = −, true = +).

record Tb : Set where
  constructor mk
  field rw : Nat → Bool → Row
open Tb public

-- The c-face on side ε.
face : Nat → Bool → Tb → Tb
face c ε X = mk λ k b → fc (tri k c) k b
  where
  fc : Tri → Nat → Bool → Row
  fc LT k b = rw X k b
  fc EQ k b = rw X k ε
  fc GT k b = λ _ → 0

-- Composition along c (X first).
comp : Nat → Tb → Tb → Tb
comp c X Y = mk λ k b → cp (tri k c) k b
  where
  cp : Tri → Nat → Bool → Row
  cp LT k b     = rw X k b
  cp EQ k false = rw X k false
  cp EQ k true  = rw Y k true
  cp GT k b     = λ e → rw X k b e + rw Y k b e

-- A one-step table: prefix of `pre` below c, top row (before, after)
-- at c, the single basis pair β at c + 1.
bridge : Nat → Tb → Row → Row → E → Tb
bridge c pre before after β = mk λ k b → br (tri k c) k b
  where
  br : Tri → Nat → Bool → Row
  br LT k b     = rw pre k b
  br EQ k false = before
  br EQ k true  = after
  br GT k b with tri k (suc c)
  ... | EQ = δ β
  ... | _  = λ _ → 0

-- Globe atoms ⟨g n t⟩ (t the name of the top cell) and the tensor of
-- tables.
atomT : Tri → Sd → Sd → Bool → Nat
atomT LT s t b = ind (eqSd s (sdB b))
atomT EQ s t b = ind (eqSd s t)
atomT GT s t b = 0

atomG : Nat → Sd → Bool → G → Nat
atomG n t b (g u s) = atomT (tri u n) s t b

tens : (Bool → G → Nat) → (Bool → G → Nat) → Tb
tens X Y = mk λ k b e →
  if ((dg (fstE e) + dg (sndE e)) ==ℕ k)
  then X b (fstE e) * Y (b xor odd (dg (fstE e))) (sndE e) else 0

------------------------------------------------------------------------
-- Arithmetic of rows.

ifz : ∀ (c : Bool) → (if c then 0 else 0) ≡ 0
ifz true  = refl
ifz false = refl

if-dist : ∀ (c : Bool) x y z →
  (if c then (x + y) * z else 0) ≡ (if c then x * z else 0) + (if c then y * z else 0)
if-dist true  x y z = *dist x y z
if-dist false x y z = refl

*0 : ∀ n → n * 0 ≡ 0
*0 zero    = refl
*0 (suc n) = *0 n

xor-not : ∀ b o → b xor (not o) ≡ (not b) xor o
xor-not false o = refl
xor-not true  o = not-not o

andF : ∀ {y} x → ind (x ∧ false ∧ y) ≡ 0
andF true  = refl
andF false = refl

andF2 : ∀ x → ind (x ∧ false) ≡ 0
andF2 true  = refl
andF2 false = refl

∧T : ∀ x → x ∧ true ≡ x
∧T true  = refl
∧T false = refl

*1 : ∀ n → n * 1 ≡ n
*1 zero    = refl
*1 (suc n) = cong suc (*1 n)

*distl : ∀ c a b → c * (a + b) ≡ c * a + c * b
*distl zero    a b = refl
*distl (suc c) a b = trans (cong ((a + b) +_) (*distl c a b)) (swap4 a b (c * a) (c * b))

if-distl : ∀ (c : Bool) x y z →
  (if c then z * (x + y) else 0) ≡ (if c then z * x else 0) + (if c then z * y else 0)
if-distl true  x y z = *distl z x y
if-distl false x y z = refl

eqB-true : ∀ d o → eqB d o ≡ true → d ≡ o
eqB-true false false _ = refl
eqB-true true  true  _ = refl
eqB-true false true  ()
eqB-true true  false ()

eqB-false : ∀ d o → eqB d o ≡ false → d ≡ not o
eqB-false false true  _ = refl
eqB-false true  false _ = refl
eqB-false false false ()
eqB-false true  true  ()

eqB-refl : ∀ o → eqB o o ≡ true
eqB-refl false = refl
eqB-refl true  = refl

eqB-not : ∀ o → eqB (not o) o ≡ false
eqB-not false = refl
eqB-not true  = refl

eqB-xor : ∀ b o → eqB (b xor not o) o ≡ b
eqB-xor false false = refl
eqB-xor false true  = refl
eqB-xor true  false = refl
eqB-xor true  true  = refl

ind-tp : ∀ s t → ind (eqSd s tp) * ind (eqSd t tp) ≡ ind ((true ∧ eqSd tp s) ∧ (true ∧ eqSd tp t))
ind-tp mi mi = refl
ind-tp mi pl = refl
ind-tp mi tp = refl
ind-tp pl mi = refl
ind-tp pl pl = refl
ind-tp pl tp = refl
ind-tp tp mi = refl
ind-tp tp pl = refl
ind-tp tp tp = refl

le-not-gt : ∀ {a b} → a ≤ b → tri a b ≡ GT → ⊥
le-not-gt {zero}  {zero}  z≤ ()
le-not-gt {zero}  {suc b} z≤ ()
le-not-gt (s≤ h) e = le-not-gt h e

notgt-le : ∀ a b → (tri a b ≡ GT → ⊥) → a ≤ b
notgt-le zero    b       _ = z≤
notgt-le (suc a) zero    f with f refl
... | ()
notgt-le (suc a) (suc b) f = s≤ (notgt-le a b f)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤     _      = z≤
≤-trans (s≤ h) (s≤ k) = s≤ (≤-trans h k)

le-add : ∀ {u n w m} → u ≤ n → w ≤ m → (u + w) ≤ (m + n)
le-add {u} {n} {w} {m} h1 h2 = subst (λ x → (u + w) ≤ x) (+comm n m) (go h1 h2)
  where
  plus-r : ∀ {w m} c → w ≤ m → (c + w) ≤ (c + m)
  plus-r zero    h = h
  plus-r (suc c) h = s≤ (plus-r c h)
  go : ∀ {u n w m} → u ≤ n → w ≤ m → (u + w) ≤ (n + m)
  go {n = n} z≤ h2 = ≤-trans h2 (≤-plus n _)
  go (s≤ h1) h2 = s≤ (go h1 h2)

sum-lt : ∀ u w k p → u + w ≡ k → tri k p ≡ LT → tri u p ≡ LT
sum-lt zero    w k (suc p) _ _ = refl
sum-lt (suc u) w .(suc (u + w)) (suc p) refl h = sum-lt u w (u + w) p refl h
sum-lt zero    w zero    zero e ()
sum-lt zero    w (suc k) zero e ()
sum-lt (suc u) w .(suc (u + w)) zero refl ()

le-of-lt : ∀ j q → suc j ≤ q → (j ==ℕ q) ≡ false
le-of-lt zero    (suc q) (s≤ h) = refl
le-of-lt (suc j) (suc q) (s≤ h) = le-of-lt j q h

------------------------------------------------------------------------
-- Atom lemmas.

-- ⟨g (p+1) tp⟩ is ⟨g p (sdB b)⟩ on side b plus the top cell.
A1 : ∀ p u s b →
  atomT (tri u (suc p)) s tp b ≡ atomT (tri u p) s (sdB b) b + ind ((suc p ==ℕ u) ∧ eqSd tp s)
A1 zero    zero          s b = sym (+0 _)
A1 (suc p) zero          s b = sym (+0 _)
A1 zero    (suc zero)    s b = cong ind (eqSd-sym s tp)
A1 zero    (suc (suc u)) s b = refl
A1 (suc p) (suc u)       s b = A1 p u s b

-- ⟨x¹⟩ + x⁰ = ⟨x⁰⟩ + x¹ on degree-p elements.
A2 : ∀ p u s b →
  atomT (tri u p) s pl b + ind ((p ==ℕ u) ∧ eqSd mi s)
  ≡ atomT (tri u p) s mi b + ind ((p ==ℕ u) ∧ eqSd pl s)
A2 p u s b with tri u p in h
... | LT rewrite lt-not-eq u p h = refl
... | GT rewrite gt-not-eq u p h = refl
... | EQ rewrite tri-EQ u p h | ==-refl p with s
...   | mi = refl
...   | pl = refl
...   | tp = refl

-- Away from degree n the name of the top is irrelevant.
A3 : ∀ n u s t t′ b → (n ==ℕ u) ≡ false → atomT (tri u n) s t b ≡ atomT (tri u n) s t′ b
A3 n u s t t′ b ne with tri u n in h
... | LT = refl
... | GT = refl
... | EQ with trans (sym ne) (subst (λ x → (n ==ℕ x) ≡ true) (sym (tri-EQ u n h)) (==-refl n))
...   | ()

-- The side of a fixed-globe element of degree j ≤ q on side c.
yS : Nat → Nat → Bool → Sd
yS q j c = if j ==ℕ q then tp else sdB c

Ylem : ∀ q j s c → j ≤ q → atomT (tri j q) s tp c ≡ ind (eqSd s (yS q j c))
Ylem q j s c le with tri j q in h
... | LT rewrite ==-sym j q | lt-not-eq j q h = refl
... | EQ rewrite tri-EQ j q h | ==-refl q = refl
... | GT with le-not-gt le h
...   | ()

yS-lt : ∀ q j c → suc j ≤ q → yS q j c ≡ sdB c
yS-lt q j c le rewrite le-of-lt j q le = refl

yS-top : ∀ q c → yS q q c ≡ tp
yS-top q c rewrite ==-refl q = refl

------------------------------------------------------------------------
-- Unfolding faces, composites and one-step tables.

module _ where
  face-lt : ∀ c ε X k b e → tri k c ≡ LT → rw (face c ε X) k b e ≡ rw X k b e
  face-lt c ε X k b e h rewrite h = refl

  face-eq : ∀ c ε X b e → rw (face c ε X) c b e ≡ rw X c ε e
  face-eq c ε X b e rewrite tri-refl c = refl

  comp-lt : ∀ c X Y k b e → tri k c ≡ LT → rw (comp c X Y) k b e ≡ rw X k b e
  comp-lt c X Y k b e h rewrite h = refl

  comp-eqF : ∀ c X Y e → rw (comp c X Y) c false e ≡ rw X c false e
  comp-eqF c X Y e rewrite tri-refl c = refl

  comp-eqT : ∀ c X Y e → rw (comp c X Y) c true e ≡ rw Y c true e
  comp-eqT c X Y e rewrite tri-refl c = refl

  comp-gt : ∀ c X Y k b e → tri k c ≡ GT → rw (comp c X Y) k b e ≡ rw X k b e + rw Y k b e
  comp-gt c X Y k b e h rewrite h = refl

  br-lt : ∀ c pre bf af β k b e → tri k c ≡ LT → rw (bridge c pre bf af β) k b e ≡ rw pre k b e
  br-lt c pre bf af β k b e h rewrite h = refl

  br-eqF : ∀ c pre bf af β e → rw (bridge c pre bf af β) c false e ≡ bf e
  br-eqF c pre bf af β e rewrite tri-refl c = refl

  br-eqT : ∀ c pre bf af β e → rw (bridge c pre bf af β) c true e ≡ af e
  br-eqT c pre bf af β e rewrite tri-refl c = refl

  br-top : ∀ c pre bf af β b e → rw (bridge c pre bf af β) (suc c) b e ≡ δ β e
  br-top c pre bf af β b e rewrite tri-sucL c | tri-refl c = refl

  br-above : ∀ c pre bf af β k b e → tri k (suc c) ≡ GT → rw (bridge c pre bf af β) k b e ≡ 0
  br-above c pre bf af β k b e h rewrite gt-weak k c h | h = refl

-- A product of two globe-atom entries vanishes above the sum of the
-- globes' dimensions.
prodZ : ∀ n m t t′ b c u s w r k → u + w ≡ k → tri k (m + n) ≡ GT →
  atomT (tri u n) s t b * atomT (tri w m) r t′ c ≡ 0
prodZ n m t t′ b c u s w r k e h with tri u n in h1
... | GT = refl
... | LT = rest (λ x → case1 (trans (sym h1) x))
  where
  case1 : LT ≡ GT → ⊥
  case1 ()
  rest : (tri u n ≡ GT → ⊥) → ind (eqSd s (sdB b)) * atomT (tri w m) r t′ c ≡ 0
  rest nu with tri w m in h2
  ... | GT = *0 (ind (eqSd s (sdB b)))
  ... | LT = ⊥-elim (le-not-gt (subst (λ x → x ≤ (m + n)) e (le-add (notgt-le u n nu) (notgt-le w m (λ x → c2 (trans (sym h2) x))))) h)
    where c2 : LT ≡ GT → ⊥
          c2 ()
  ... | EQ = ⊥-elim (le-not-gt (subst (λ x → x ≤ (m + n)) e (le-add (notgt-le u n nu) (notgt-le w m (λ x → c2 (trans (sym h2) x))))) h)
    where c2 : EQ ≡ GT → ⊥
          c2 ()
... | EQ = rest (λ x → case1 (trans (sym h1) x))
  where
  case1 : EQ ≡ GT → ⊥
  case1 ()
  rest : (tri u n ≡ GT → ⊥) → ind (eqSd s t) * atomT (tri w m) r t′ c ≡ 0
  rest nu with tri w m in h2
  ... | GT = *0 (ind (eqSd s t))
  ... | LT = ⊥-elim (le-not-gt (subst (λ x → x ≤ (m + n)) e (le-add (notgt-le u n nu) (notgt-le w m (λ x → c2 (trans (sym h2) x))))) h)
    where c2 : LT ≡ GT → ⊥
          c2 ()
  ... | EQ = ⊥-elim (le-not-gt (subst (λ x → x ≤ (m + n)) e (le-add (notgt-le u n nu) (notgt-le w m (λ x → c2 (trans (sym h2) x))))) h)
    where c2 : EQ ≡ GT → ⊥
          c2 ()

arith0 : ∀ a a′ c c′ → c′ + a′ ≡ c + a → (a + 0) + (c + 0) ≡ (a′ + 0) + (c′ + 0)
arith0 a a′ c c′ h rewrite +0 a | +0 a′ | +0 c | +0 c′ =
  trans (+comm a c) (trans (sym h) (+comm c′ a′))

arith1 : ∀ a a′ c c′ x y → c′ + a′ ≡ c + a →
  (a + (x + 0)) + (c + y) ≡ (a′ + (y + 0)) + (c′ + x)
arith1 a a′ c c′ x y h rewrite +0 x | +0 y =
  trans (swap4 a x c y)
  (trans (cong₂ _+_ (trans (+comm a c) (sym h)) (+comm x y))
  (trans (cong (_+ (y + x)) (+comm c′ a′)) (sym (swap4 a′ y c′ x))))

------------------------------------------------------------------------
-- The raise with the moving input on the left: pairs (moving, fixed).

module Left (p q : Nat) where

  Xat : Bool → Bool → G → Nat
  Xat d = atomG p (sdB d)

  Yat : Bool → G → Nat
  Yat = atomG q tp

  Vat : Bool → G → Nat
  Vat = atomG (suc p) tp

  -- The old principal on the face x^d of v, and the new principal.
  D : Bool → Tb
  D d = tens (Xat d) Yat

  V : Tb
  V = tens Vat Yat

  v : G
  v = g (suc p) tp

  -- Side of the fixed operand of the bridge b_j^ε: its hemisphere
  -- ε xor (p mod 2) below the top, the whole globe at j = q.
  yside : Nat → Bool → Sd
  yside j ε = yS q j (ε xor odd p)

  β : Nat → Bool → E
  β j ε = v ⊗ g j (yside j ε)

  -- What the context at level j adds to its own top row.
  pad : Nat → Bool → Row
  pad zero    d = λ _ → 0
  pad (suc j) d = δ (β j (not d))

  mutual
    -- The bridge b_j^ε from the end on x^0 to the end on x^1.
    Br : Nat → Bool → Tb
    Br j ε = bridge (j + p) (endT j ε false)
               (rw (endT j ε false) (j + p) false)
               (rw (endT j ε true) (j + p) false) (β j ε)

    -- C_j^0 and C_j^1.
    Ctx : Nat → Bool → Tb → Tb
    Ctx zero    d     Z = Z
    Ctx (suc j) false Z = comp (j + p) (Ctx j false Z) (Br j true)
    Ctx (suc j) true  Z = comp (j + p) (Br j false) (Ctx j true Z)

    -- D_d^ε at level j: the context applied to the rank-(j+p) row.
    endT : Nat → Bool → Bool → Tb
    endT j ε d = Ctx j d (face (j + p) ε (D d))

  ----------------------------------------------------------------------
  -- Rows of the atoms.

  Sx : G → Nat → Bool → Row
  Sx g0 k b e =
    if ((dg (fstE e) + dg (sndE e)) ==ℕ k)
    then ind (eqG g0 (fstE e)) * Yat (b xor odd (dg (fstE e))) (sndE e) else 0

  Sgen : ∀ n s0 j b e → j ≤ q → Sx (g n s0) (j + n) b e ≡ δ (g n s0 ⊗ g j (yS q j (b xor odd n))) e
  Sgen n s0 j b (g u s ⊗ g w t) le with n ==ℕ u in h1
  ... | false = ifz _
  ... | true with ==-sound n u h1
  ...   | refl with eqSd s0 s
  ...     | false = ifz _
  ...     | true rewrite +comm n w | ==-+r w j n with w ==ℕ j in h3
  ...       | false rewrite ==-sym j w | h3 = refl
  ...       | true with ==-sound w j h3
  ...         | refl rewrite ==-refl w =
                trans (1* _) (trans (Ylem q w t (b xor odd n) le) (cong ind (eqSd-sym t _)))

  suc-plus-ne : ∀ p w → ((suc p + w) ==ℕ p) ≡ false
  suc-plus-ne zero    w = refl
  suc-plus-ne (suc p) w = suc-plus-ne p w

  S0 : ∀ b e → Sx v p b e ≡ 0
  S0 b (g u s ⊗ g w t) with suc p ==ℕ u in h1
  ... | false = ifz _
  ... | true with ==-sound (suc p) u h1
  ...   | refl rewrite suc-plus-ne p w = refl

  VD : ∀ b k e → rw V k b e ≡ rw (D b) k b e + Sx v k b e
  VD b k (g u s ⊗ g w t) rewrite A1 p u s b =
    if-dist ((u + w) ==ℕ k) (atomT (tri u p) s (sdB b) b) (ind ((suc p ==ℕ u) ∧ eqSd tp s))
            (atomT (tri w q) t tp (b xor odd u))

  Spad : ∀ j b e → j ≤ q → Sx v (j + p) b e ≡ pad j b e
  Spad zero    b e le = S0 b e
  Spad (suc j) b e le =
    trans (cong (λ k → Sx v k b e) (sym (+s j p)))
    (trans (Sgen (suc p) tp j b e (≤-pred le))
           (cong (λ c → δ (v ⊗ g j (yS q j c)) e) (xor-not b (odd p))))

  -- Row j+p of the new atom on side b: the old atom on x^b plus the
  -- pair of the bridge that the context puts there.
  VMP : ∀ j b e → j ≤ q → rw V (j + p) b e ≡ rw (D b) (j + p) b e + pad j b e
  VMP j b e le = trans (VD b (j + p) e) (cong (rw (D b) (j + p) b e +_) (Spad j b e le))

  Dsw : ∀ k b e → rw (D true) k b e + Sx (g p mi) k b e ≡ rw (D false) k b e + Sx (g p pl) k b e
  Dsw k b (g u s ⊗ g w t) =
    trans (sym (if-dist ((u + w) ==ℕ k) (atomT (tri u p) s pl b) (ind ((p ==ℕ u) ∧ eqSd mi s)) Y))
    (trans (cong (λ x → if ((u + w) ==ℕ k) then x * Y else 0) (A2 p u s b))
           (if-dist ((u + w) ==ℕ k) (atomT (tri u p) s mi b) (ind ((p ==ℕ u) ∧ eqSd pl s)) Y))
    where Y = Yat (b xor odd u) (g w t)

  -- Swapping the face of v: ⟨x¹ ⊗ y⟩ + x⁰⊗y_j = ⟨x⁰ ⊗ y⟩ + x¹⊗y_j.
  Dswap : ∀ j b e → j ≤ q →
    rw (D true) (j + p) b e + δ (g p mi ⊗ g j (yside j b)) e
    ≡ rw (D false) (j + p) b e + δ (g p pl ⊗ g j (yside j b)) e
  Dswap j b e le =
    trans (cong (rw (D true) (j + p) b e +_) (sym (Sgen p mi j b e le)))
    (trans (Dsw (j + p) b e) (cong (rw (D false) (j + p) b e +_) (Sgen p pl j b e le)))

  -- The top row of an old atom is the same on both sides.
  Dtop : ∀ d e → rw (D d) (q + p) true e ≡ rw (D d) (q + p) false e
  Dtop d (g u s ⊗ g w t) with (u + w) ==ℕ (q + p) in h
  ... | false = refl
  ... | true with tri u p in h2
  ...   | GT = refl
  ...   | LT rewrite lt-sum u w q p h2 (==-sound _ _ h) =
          trans (*0 (ind (eqSd s pl))) (sym (*0 (ind (eqSd s mi))))
  ...   | EQ with tri-EQ u p h2
  ...     | refl with eq-sum w q u (==-sound _ _ h)
  ...       | refl rewrite tri-refl w = refl

  Dsign : ∀ d ε ε′ e → rw (D d) (q + p) ε e ≡ rw (D d) (q + p) ε′ e
  Dsign d false false e = refl
  Dsign d true  true  e = refl
  Dsign d true  false e = Dtop d e
  Dsign d false true  e = sym (Dtop d e)

  Vtop : ∀ b e → rw V (suc (q + p)) b e ≡ δ (v ⊗ g q tp) e
  Vtop b (g u s ⊗ g w t) with (u + w) ==ℕ suc (q + p) in hc
  ... | true = on (subst (λ m → u + w ≡ m) (sym (+s q p)) (==-sound _ _ hc))
    where
    on : u + w ≡ q + suc p →
      atomT (tri u (suc p)) s tp b * atomT (tri w q) t tp (b xor odd u)
      ≡ ind (((suc p ==ℕ u) ∧ eqSd tp s) ∧ ((q ==ℕ w) ∧ eqSd tp t))
    on e with tri u (suc p) in h
    ... | LT rewrite lt-sum u w q (suc p) h e | lt-not-eq u (suc p) h = *0 (ind (eqSd s (sdB b)))
    ... | GT rewrite gt-not-eq u (suc p) h = refl
    ... | EQ with tri-EQ u (suc p) h
    ...   | refl with eq-sum w q u e
    ...     | refl rewrite ==-refl u | ==-refl w | tri-refl w = ind-tp s t
  ... | false with suc p ==ℕ u in h1
  ...   | false = refl
  ...   | true with ==-sound (suc p) u h1
  ...     | refl with q ==ℕ w in h2
  ...       | false = sym (andF {eqSd tp t} (eqSd tp s))
  ...       | true with ==-sound q w h2
  ...         | refl with trans (sym hc) (trans (cong (λ m → suc m ==ℕ suc (q + p)) (+comm p q)) (==-refl (suc (q + p))))
  ...           | ()

  Vabove : ∀ k b e → tri k (suc (q + p)) ≡ GT → rw V k b e ≡ 0
  Vabove k b (g u s ⊗ g w t) h with (u + w) ==ℕ k in hc
  ... | false = refl
  ... | true = prodZ (suc p) q tp tp b (b xor odd u) u s w t k (==-sound _ _ hc)
                 (subst (λ m → tri k m ≡ GT) (sym (+s q p)) h)

  Vlow : ∀ d k b e → tri k p ≡ LT → rw V k b e ≡ rw (D d) k b e
  Vlow d k b (g u s ⊗ g w t) h with (u + w) ==ℕ k in hc
  ... | false = refl
  ... | true rewrite lt-weak u p (sum-lt u w k p (==-sound _ _ hc) h)
                   | sum-lt u w k p (==-sound _ _ hc) h = refl

  ----------------------------------------------------------------------
  -- The shape of the contexts.

  HypZ : Nat → Bool → Tb → Set
  HypZ j d Z = ∀ k b e → tri k (j + p) ≡ LT → rw Z k b e ≡ rw (D d) k b e

  hypW : ∀ j d Z → HypZ (suc j) d Z → HypZ j d Z
  hypW j d Z H k b e h = H k b e (lt-weak k (j + p) h)

  hypFace : ∀ j a ε d → j ≤ a → HypZ j d (face (a + p) ε (D d))
  hypFace j a ε d le k b e h = face-lt (a + p) ε (D d) k b e (lt-mono k j a p le h)

  L1-gt : ∀ j d Z k b e → tri k (j + p) ≡ GT → rw (Ctx j d Z) k b e ≡ rw Z k b e
  L1-gt zero    d     Z k b e h = refl
  L1-gt (suc j) false Z k b e h =
    trans (comp-gt (j + p) _ _ k b e (gt-weak k (j + p) h))
    (trans (cong₂ _+_ (L1-gt j false Z k b e (gt-weak k (j + p) h))
                      (br-above (j + p) _ _ _ _ k b e h))
           (+0 _))
  L1-gt (suc j) true  Z k b e h =
    trans (comp-gt (j + p) _ _ k b e (gt-weak k (j + p) h))
          (cong₂ _+_ (br-above (j + p) _ _ _ _ k b e h) (L1-gt j true Z k b e (gt-weak k (j + p) h)))

  L1-eq : ∀ j d Z b e → rw (Ctx j d Z) (j + p) b e ≡ rw Z (j + p) b e + pad j d e
  L1-eq zero    d     Z b e = sym (+0 _)
  L1-eq (suc j) false Z b e =
    trans (comp-gt (j + p) _ _ (suc (j + p)) b e (tri-sucL (j + p)))
          (cong₂ _+_ (L1-gt j false Z (suc (j + p)) b e (tri-sucL (j + p)))
                     (br-top (j + p) _ _ _ _ b e))
  L1-eq (suc j) true  Z b e =
    trans (comp-gt (j + p) _ _ (suc (j + p)) b e (tri-sucL (j + p)))
    (trans (cong₂ _+_ (br-top (j + p) _ _ _ _ b e)
                      (L1-gt j true Z (suc (j + p)) b e (tri-sucL (j + p))))
           (+comm (δ (β j false) e) (rw Z (suc (j + p)) b e)))

  L1-lt : ∀ j → j ≤ q → ∀ d Z → HypZ j d Z → ∀ k b e → tri k (j + p) ≡ LT →
    rw (Ctx j d Z) k b e ≡ rw V k b e
  L1-lt zero le d Z H k b e h = trans (H k b e h) (sym (Vlow d k b e h))
  L1-lt (suc j) le false Z H k b e h with ltS k (j + p) h
  ... | below h′ = trans (comp-lt (j + p) _ _ k b e h′)
                         (L1-lt j (≤-pred le) false Z (hypW j false Z H) k b e h′)
  L1-lt (suc j) le false Z H .(j + p) false e h | at refl =
    trans (comp-eqF (j + p) _ _ e)
    (trans (L1-eq j false Z false e)
    (trans (cong (_+ pad j false e) (H (j + p) false e (tri-ltS (j + p))))
           (sym (VMP j false e (≤-pred le)))))
  L1-lt (suc j) le false Z H .(j + p) true e h | at refl =
    trans (comp-eqT (j + p) _ _ e)
    (trans (br-eqT (j + p) _ _ _ _ e)
    (trans (L1-eq j true (face (j + p) true (D true)) false e)
    (trans (cong (_+ pad j true e) (face-eq (j + p) true (D true) false e))
           (sym (VMP j true e (≤-pred le))))))
  L1-lt (suc j) le true Z H k b e h with ltS k (j + p) h
  ... | below h′ = trans (comp-lt (j + p) _ _ k b e h′)
                   (trans (br-lt (j + p) _ _ _ _ k b e h′)
                          (L1-lt j (≤-pred le) false (face (j + p) false (D false))
                                 (hypFace j j false false (≤-refl j)) k b e h′))
  L1-lt (suc j) le true Z H .(j + p) false e h | at refl =
    trans (comp-eqF (j + p) _ _ e)
    (trans (br-eqF (j + p) _ _ _ _ e)
    (trans (L1-eq j false (face (j + p) false (D false)) false e)
    (trans (cong (_+ pad j false e) (face-eq (j + p) false (D false) false e))
           (sym (VMP j false e (≤-pred le))))))
  L1-lt (suc j) le true Z H .(j + p) true e h | at refl =
    trans (comp-eqT (j + p) _ _ e)
    (trans (L1-eq j true Z true e)
    (trans (cong (_+ pad j true e) (H (j + p) true e (tri-ltS (j + p))))
           (sym (VMP j true e (≤-pred le)))))

  ----------------------------------------------------------------------
  -- The typing induction.

  before-eq : ∀ j ε e → rw (endT j ε false) (j + p) false e ≡ rw (D false) (j + p) ε e + pad j false e
  before-eq j ε e = trans (L1-eq j false (face (j + p) ε (D false)) false e)
                          (cong (_+ pad j false e) (face-eq (j + p) ε (D false) false e))

  after-eq : ∀ j ε e → rw (endT j ε true) (j + p) false e ≡ rw (D true) (j + p) ε e + pad j true e
  after-eq j ε e = trans (L1-eq j true (face (j + p) ε (D true)) false e)
                         (cong (_+ pad j true e) (face-eq (j + p) ε (D true) false e))

  -- The two ends of b_j^ε agree below their top row.
  pre-ok : ∀ j → j ≤ q → ∀ ε k b e → tri k (j + p) ≡ LT →
    rw (endT j ε false) k b e ≡ rw (endT j ε true) k b e
  pre-ok j le ε k b e h =
    trans (L1-lt j le false _ (hypFace j j ε false (≤-refl j)) k b e h)
          (sym (L1-lt j le true _ (hypFace j j ε true (≤-refl j)) k b e h))

  -- ∂β = after − before.
  bd-ok : ∀ j → j ≤ q → ∀ ε e →
    chain (dE true (β j ε)) e + rw (endT j ε false) (j + p) false e
    ≡ chain (dE false (β j ε)) e + rw (endT j ε true) (j + p) false e
  bd-ok zero le ε e =
    trans (cong (chain (dE true (β zero ε)) e +_) (before-eq zero ε e))
    (trans (arith0 (δ (g p pl ⊗ g zero (yside zero ε)) e) (δ (g p mi ⊗ g zero (yside zero ε)) e)
                   (rw (D false) p ε e) (rw (D true) p ε e) (Dswap zero ε e le))
           (sym (cong (chain (dE false (β zero ε)) e +_) (after-eq zero ε e))))
  bd-ok (suc j) le ε e
    rewrite before-eq (suc j) ε e | after-eq (suc j) ε e
          | yS-lt q j (true xor odd p) le | yS-lt q j (false xor odd p) le
          | not-not (odd p) =
    arith1 (δ (g p pl ⊗ g (suc j) (yside (suc j) ε)) e) (δ (g p mi ⊗ g (suc j) (yside (suc j) ε)) e)
           (rw (D false) (suc (j + p)) ε e) (rw (D true) (suc (j + p)) ε e)
           (δ (v ⊗ g j (sdB (odd p))) e) (δ (v ⊗ g j (sdB (not (odd p)))) e)
           (Dswap (suc j) ε e le)

  -- The same, read on the bridge's own table: ∂β = (Br)⁺ − (Br)⁻ at row j+p.
  bd-Br : ∀ j → j ≤ q → ∀ ε e →
    chain (dE true (β j ε)) e + rw (Br j ε) (j + p) false e
    ≡ chain (dE false (β j ε)) e + rw (Br j ε) (j + p) true e
  bd-Br j le ε e =
    trans (cong (chain (dE true (β j ε)) e +_) (br-eqF (j + p) _ _ _ _ e))
    (trans (bd-ok j le ε e)
           (sym (cong (chain (dE false (β j ε)) e +_) (br-eqT (j + p) _ _ _ _ e))))

  -- Every composite in the contexts is composable.
  compF-ok : ∀ j → suc j ≤ q → ∀ Z → HypZ (suc j) false Z →
    (∀ k b e → tri k (j + p) ≡ LT → rw (Ctx j false Z) k b e ≡ rw (Br j true) k b e)
    × (∀ e → rw (Ctx j false Z) (j + p) true e ≡ rw (Br j true) (j + p) false e)
  compF-ok j le Z H =
    (λ k b e h → trans (L1-lt j (≤-pred le) false Z (hypW j false Z H) k b e h)
                 (sym (trans (br-lt (j + p) _ _ _ _ k b e h)
                             (L1-lt j (≤-pred le) false _ (hypFace j j true false (≤-refl j)) k b e h))))
    , λ e → trans (L1-eq j false Z true e)
            (trans (cong (_+ pad j false e) (H (j + p) true e (tri-ltS (j + p))))
                   (sym (trans (br-eqF (j + p) _ _ _ _ e) (before-eq j true e))))

  compT-ok : ∀ j → suc j ≤ q → ∀ Z → HypZ (suc j) true Z →
    (∀ k b e → tri k (j + p) ≡ LT → rw (Br j false) k b e ≡ rw (Ctx j true Z) k b e)
    × (∀ e → rw (Br j false) (j + p) true e ≡ rw (Ctx j true Z) (j + p) false e)
  compT-ok j le Z H =
    (λ k b e h → trans (br-lt (j + p) _ _ _ _ k b e h)
                 (trans (L1-lt j (≤-pred le) false _ (hypFace j j false false (≤-refl j)) k b e h)
                        (sym (L1-lt j (≤-pred le) true Z (hypW j true Z H) k b e h))))
    , λ e → trans (br-eqT (j + p) _ _ _ _ e)
            (trans (after-eq j false e)
                   (sym (trans (L1-eq j true Z false e)
                               (cong (_+ pad j true e) (H (j + p) false e (tri-ltS (j + p)))))))

  -- The top bridge is the atom ⟨v ⊗ y⟩ of the new principal.
  top-ok : ∀ ε k b e → rw (Br q ε) k b e ≡ rw V k b e
  top-ok ε k b e with triV k (q + p)
  ... | lt′ h = trans (br-lt (q + p) _ _ _ _ k b e h)
                   (L1-lt q (≤-refl q) false _ (hypFace q q ε false (≤-refl q)) k b e h)
  ... | gt′ h with gtS k (q + p) h
  ...   | above h′ = trans (br-above (q + p) _ _ _ _ k b e h′) (sym (Vabove k b e h′))
  ...   | just refl = trans (br-top (q + p) _ _ _ _ b e)
                      (trans (cong (λ s → δ (v ⊗ g q s) e) (yS-top q (ε xor odd p)))
                             (sym (Vtop b e)))
  top-ok ε k false e | eq′ h with tri-EQ k (q + p) h
  ... | refl = trans (br-eqF (q + p) _ _ _ _ e)
               (trans (before-eq q ε e)
               (trans (cong (_+ pad q false e) (Dsign false ε false e))
                      (sym (VMP q false e (≤-refl q)))))
  top-ok ε k true e | eq′ h with tri-EQ k (q + p) h
  ... | refl = trans (br-eqT (q + p) _ _ _ _ e)
               (trans (after-eq q ε e)
               (trans (cong (_+ pad q true e) (Dsign true ε true e))
                      (sym (VMP q true e (≤-refl q)))))

arith2 : ∀ P M X X′ C C′ → C + X ≡ C′ + X′ →
  (P + (X + 0)) + (C + M) ≡ (M + (X′ + 0)) + (C′ + P)
arith2 P M X X′ C C′ h rewrite +0 X | +0 X′ =
  trans (re P X C M)
  (trans (cong₂ _+_ h (+comm P M)) (sym (re M X′ C′ P)))
  where
  re : ∀ a x c m → (a + x) + (c + m) ≡ (c + x) + (a + m)
  re a x c m = trans (swap4 a x c m)
               (trans (cong (_+ (x + m)) (+comm a c))
               (trans (swap4 c a x m) refl))

+cancel-r : ∀ a b c → a + c ≡ b + c → a ≡ b
+cancel-r a b c e = go c (trans (+comm c a) (trans e (+comm b c)))
  where
  go : ∀ c {a b} → c + a ≡ c + b → a ≡ b
  go zero    e = e
  go (suc c) e = go c (suc-inj e)

------------------------------------------------------------------------
-- The raise with the moving input on the right: pairs (fixed, moving).
-- The ends swap roles at odd levels: b_j^ε goes from the end on
-- x^{j mod 2} to the end on the other face.

module Right (p q : Nat) where

  Xat : Bool → Bool → G → Nat
  Xat d = atomG p (sdB d)

  Yat : Bool → G → Nat
  Yat = atomG q tp

  Vat : Bool → G → Nat
  Vat = atomG (suc p) tp

  D : Bool → Tb
  D d = tens Yat (Xat d)

  V : Tb
  V = tens Yat Vat

  v : G
  v = g (suc p) tp

  yside : Nat → Bool → Sd
  yside j ε = yS q j ε

  β : Nat → Bool → E
  β j ε = g j (yside j ε) ⊗ v

  pad : Nat → Bool → Row
  pad zero    d = λ _ → 0
  pad (suc j) d = δ (β j (eqB d (odd j)))

  mutual
    Br : Nat → Bool → Tb
    Br j ε = bridge (j + p) (endT j ε (odd j))
               (rw (endT j ε (odd j)) (j + p) false)
               (rw (endT j ε (not (odd j))) (j + p) false) (β j ε)

    -- The end on x^{j mod 2} gets b_j^+ on the right, the other end
    -- gets b_j^- on the left.
    step : Nat → Bool → Tb → Tb
    step j true  X = comp (j + p) X (Br j true)
    step j false X = comp (j + p) (Br j false) X

    Ctx : Nat → Bool → Tb → Tb
    Ctx zero    d Z = Z
    Ctx (suc j) d Z = step j (eqB d (odd j)) (Ctx j d Z)

    endT : Nat → Bool → Bool → Tb
    endT j ε d = Ctx j d (face (j + p) ε (D d))

  ctxI : ∀ j Z → Ctx (suc j) (odd j) Z ≡ comp (j + p) (Ctx j (odd j) Z) (Br j true)
  ctxI j Z rewrite eqB-refl (odd j) = refl

  ctxJ : ∀ j Z → Ctx (suc j) (not (odd j)) Z ≡ comp (j + p) (Br j false) (Ctx j (not (odd j)) Z)
  ctxJ j Z rewrite eqB-not (odd j) = refl

  ----------------------------------------------------------------------
  -- Rows of the atoms.

  Sx : G → Nat → Bool → Row
  Sx g0 k b e =
    if ((dg (fstE e) + dg (sndE e)) ==ℕ k)
    then Yat b (fstE e) * ind (eqG g0 (sndE e)) else 0

  Mx : Nat → Bool → Row
  Mx k b e =
    if ((dg (fstE e) + dg (sndE e)) ==ℕ k)
    then Yat b (fstE e) * atomG p (sdB (b xor odd (dg (fstE e)))) (b xor odd (dg (fstE e))) (sndE e)
    else 0

  Sgen : ∀ n s0 j b e → j ≤ q → Sx (g n s0) (j + n) b e ≡ δ (g j (yS q j b) ⊗ g n s0) e
  Sgen n s0 j b (g w r ⊗ g u s) le with n ==ℕ u in h1
  ... | false rewrite *0 (atomT (tri w q) r tp b) | andF2 ((j ==ℕ w) ∧ eqSd (yS q j b) r) = ifz _
  ... | true with ==-sound n u h1
  ...   | refl with eqSd s0 s
  ...     | false rewrite *0 (atomT (tri w q) r tp b) | andF2 ((j ==ℕ w) ∧ eqSd (yS q j b) r) = ifz _
  ...     | true rewrite ==-+r w j n | ==-refl n | ∧T ((j ==ℕ w) ∧ eqSd (yS q j b) r) with w ==ℕ j in h3
  ...       | false rewrite ==-sym j w | h3 = refl
  ...       | true with ==-sound w j h3
  ...         | refl rewrite ==-refl w =
                trans (*1 _) (trans (Ylem q w r b le) (cong ind (eqSd-sym r _)))

  plus-suc-ne : ∀ w p → ((w + suc p) ==ℕ p) ≡ false
  plus-suc-ne w zero    rewrite +s w zero = refl
  plus-suc-ne w (suc p) rewrite +s w (suc p) | sym (+s w p) = plus-suc-ne w p

  S0 : ∀ b e → Sx v p b e ≡ 0
  S0 b (g w r ⊗ g u s) with suc p ==ℕ u in h1
  ... | false rewrite *0 (atomT (tri w q) r tp b) = ifz _
  ... | true with ==-sound (suc p) u h1
  ...   | refl rewrite plus-suc-ne w p = refl

  VD : ∀ b k e → rw V k b e ≡ Mx k b e + Sx v k b e
  VD b k (g w r ⊗ g u s) rewrite A1 p u s (b xor odd w) =
    if-distl ((w + u) ==ℕ k) (atomT (tri u p) s (sdB (b xor odd w)) (b xor odd w))
             (ind ((suc p ==ℕ u) ∧ eqSd tp s)) (atomT (tri w q) r tp b)

  -- At row j+p the mixed part is the old atom on x^{b xor (j mod 2)}.
  Mx-eq : ∀ j b e → Mx (j + p) b e ≡ rw (D (b xor odd j)) (j + p) b e
  Mx-eq j b (g w r ⊗ g u s) with (w + u) ==ℕ (j + p) in hc
  ... | false = refl
  ... | true with p ==ℕ u in hu
  ...   | false = cong (atomT (tri w q) r tp b *_)
                       (A3 p u s (sdB (b xor odd w)) (sdB (b xor odd j)) (b xor odd w) hu)
  ...   | true with ==-sound p u hu
  ...     | refl with +cancel-r w j p (==-sound _ _ hc)
  ...       | refl = refl

  Spad : ∀ j b e → j ≤ q → Sx v (j + p) b e ≡ pad j (b xor odd j) e
  Spad zero    b e le = S0 b e
  Spad (suc j) b e le =
    trans (cong (λ k → Sx v k b e) (sym (+s j p)))
    (trans (Sgen (suc p) tp j b e (≤-pred le))
           (cong (λ c → δ (g j (yS q j c) ⊗ v) e) (sym (eqB-xor b (odd j)))))

  VMP : ∀ j b e → j ≤ q →
    rw V (j + p) b e ≡ rw (D (b xor odd j)) (j + p) b e + pad j (b xor odd j) e
  VMP j b e le = trans (VD b (j + p) e) (cong₂ _+_ (Mx-eq j b e) (Spad j b e le))

  Dsw : ∀ k b e → rw (D true) k b e + Sx (g p mi) k b e ≡ rw (D false) k b e + Sx (g p pl) k b e
  Dsw k b (g w r ⊗ g u s) =
    trans (sym (if-distl ((w + u) ==ℕ k) (atomT (tri u p) s pl c) (ind ((p ==ℕ u) ∧ eqSd mi s)) Y))
    (trans (cong (λ x → if ((w + u) ==ℕ k) then Y * x else 0) (A2 p u s c))
           (if-distl ((w + u) ==ℕ k) (atomT (tri u p) s mi c) (ind ((p ==ℕ u) ∧ eqSd pl s)) Y))
    where
    c = b xor odd w
    Y = atomT (tri w q) r tp b

  Dswap : ∀ j b e → j ≤ q →
    rw (D true) (j + p) b e + δ (g j (yside j b) ⊗ g p mi) e
    ≡ rw (D false) (j + p) b e + δ (g j (yside j b) ⊗ g p pl) e
  Dswap j b e le =
    trans (cong (rw (D true) (j + p) b e +_) (sym (Sgen p mi j b e le)))
    (trans (Dsw (j + p) b e) (cong (rw (D false) (j + p) b e +_) (Sgen p pl j b e le)))

  DswapO : ∀ o j b e → j ≤ q →
    δ (g j (yside j b) ⊗ g p (sdB o)) e + rw (D (not o)) (j + p) b e
    ≡ δ (g j (yside j b) ⊗ g p (sdB (not o))) e + rw (D o) (j + p) b e
  DswapO false j b e le =
    trans (+comm (δ (g j (yside j b) ⊗ g p mi) e) (rw (D true) (j + p) b e))
    (trans (Dswap j b e le) (+comm (rw (D false) (j + p) b e) (δ (g j (yside j b) ⊗ g p pl) e)))
  DswapO true  j b e le =
    sym (trans (+comm (δ (g j (yside j b) ⊗ g p mi) e) (rw (D true) (j + p) b e))
        (trans (Dswap j b e le) (+comm (rw (D false) (j + p) b e) (δ (g j (yside j b) ⊗ g p pl) e))))

  Dtop : ∀ d e → rw (D d) (q + p) true e ≡ rw (D d) (q + p) false e
  Dtop d (g w r ⊗ g u s) with (w + u) ==ℕ (q + p) in h
  ... | false = refl
  ... | true with tri w q in h2
  ...   | GT = refl
  ...   | LT rewrite lt-sum w u p q h2 (trans (==-sound _ _ h) (+comm q p)) =
          trans (*0 (ind (eqSd r pl))) (sym (*0 (ind (eqSd r mi))))
  ...   | EQ with tri-EQ w q h2
  ...     | refl with eq-sum u p w (trans (==-sound _ _ h) (+comm w p))
  ...       | refl rewrite tri-refl u = refl

  Dsign : ∀ d ε ε′ e → rw (D d) (q + p) ε e ≡ rw (D d) (q + p) ε′ e
  Dsign d false false e = refl
  Dsign d true  true  e = refl
  Dsign d true  false e = Dtop d e
  Dsign d false true  e = sym (Dtop d e)

  Vtop : ∀ b e → rw V (suc (q + p)) b e ≡ δ (g q tp ⊗ v) e
  Vtop b (g w r ⊗ g u s) with (w + u) ==ℕ suc (q + p) in hc
  ... | true = on (trans (==-sound _ _ hc) (trans (sym (+s q p)) (+comm q (suc p))))
    where
    on : w + u ≡ suc p + q →
      atomT (tri w q) r tp b * atomT (tri u (suc p)) s tp (b xor odd w)
      ≡ ind (((q ==ℕ w) ∧ eqSd tp r) ∧ ((suc p ==ℕ u) ∧ eqSd tp s))
    on e with tri w q in h
    ... | LT rewrite lt-sum w u (suc p) q h e | lt-not-eq w q h = *0 (ind (eqSd r (sdB b)))
    ... | GT rewrite gt-not-eq w q h = refl
    ... | EQ with tri-EQ w q h
    ...   | refl with eq-sum u (suc p) w e
    ...     | refl rewrite ==-refl u | ==-refl w | tri-refl u = ind-tp r s
  ... | false with q ==ℕ w in h1
  ...   | false = refl
  ...   | true with ==-sound q w h1
  ...     | refl with suc p ==ℕ u in h2
  ...       | false = sym (andF2 (eqSd tp r))
  ...       | true with ==-sound (suc p) u h2
  ...         | refl with trans (sym hc) (trans (cong (_==ℕ suc (q + p)) (+s q p)) (==-refl (suc (q + p))))
  ...           | ()

  Vabove : ∀ k b e → tri k (suc (q + p)) ≡ GT → rw V k b e ≡ 0
  Vabove k b (g w r ⊗ g u s) h with (w + u) ==ℕ k in hc
  ... | false = refl
  ... | true = prodZ q (suc p) tp tp b (b xor odd w) w r u s k (==-sound _ _ hc)
                 (subst (λ m → tri k m ≡ GT) (cong suc (+comm q p)) h)

  Vlow : ∀ d k b e → tri k p ≡ LT → rw V k b e ≡ rw (D d) k b e
  Vlow d k b (g w r ⊗ g u s) h with (w + u) ==ℕ k in hc
  ... | false = refl
  ... | true rewrite lt-weak u p (sum-lt u w k p (trans (+comm u w) (==-sound _ _ hc)) h)
                   | sum-lt u w k p (trans (+comm u w) (==-sound _ _ hc)) h = refl

  ----------------------------------------------------------------------
  -- The shape of the contexts.

  HypZ : Nat → Bool → Tb → Set
  HypZ j d Z = ∀ k b e → tri k (j + p) ≡ LT → rw Z k b e ≡ rw (D d) k b e

  hypW : ∀ j d Z → HypZ (suc j) d Z → HypZ j d Z
  hypW j d Z H k b e h = H k b e (lt-weak k (j + p) h)

  hypFace : ∀ j a ε d → j ≤ a → HypZ j d (face (a + p) ε (D d))
  hypFace j a ε d le k b e h = face-lt (a + p) ε (D d) k b e (lt-mono k j a p le h)

  L1-gt : ∀ j d Z k b e → tri k (j + p) ≡ GT → rw (Ctx j d Z) k b e ≡ rw Z k b e
  L1-gt zero    d Z k b e h = refl
  L1-gt (suc j) d Z k b e h with eqB d (odd j)
  ... | true =
    trans (comp-gt (j + p) _ _ k b e (gt-weak k (j + p) h))
    (trans (cong₂ _+_ (L1-gt j d Z k b e (gt-weak k (j + p) h))
                      (br-above (j + p) _ _ _ _ k b e h))
           (+0 _))
  ... | false =
    trans (comp-gt (j + p) _ _ k b e (gt-weak k (j + p) h))
          (cong₂ _+_ (br-above (j + p) _ _ _ _ k b e h) (L1-gt j d Z k b e (gt-weak k (j + p) h)))

  L1-eq : ∀ j d Z b e → rw (Ctx j d Z) (j + p) b e ≡ rw Z (j + p) b e + pad j d e
  L1-eq zero    d Z b e = sym (+0 _)
  L1-eq (suc j) d Z b e with eqB d (odd j)
  ... | true =
    trans (comp-gt (j + p) _ _ (suc (j + p)) b e (tri-sucL (j + p)))
          (cong₂ _+_ (L1-gt j d Z (suc (j + p)) b e (tri-sucL (j + p)))
                     (br-top (j + p) _ _ _ _ b e))
  ... | false =
    trans (comp-gt (j + p) _ _ (suc (j + p)) b e (tri-sucL (j + p)))
    (trans (cong₂ _+_ (br-top (j + p) _ _ _ _ b e)
                      (L1-gt j d Z (suc (j + p)) b e (tri-sucL (j + p))))
           (+comm (δ (β j false) e) (rw Z (suc (j + p)) b e)))

  L1-lt : ∀ j → j ≤ q → ∀ d Z → HypZ j d Z → ∀ k b e → tri k (j + p) ≡ LT →
    rw (Ctx j d Z) k b e ≡ rw V k b e
  L1-lt zero le d Z H k b e h = trans (H k b e h) (sym (Vlow d k b e h))
  L1-lt (suc j) le d Z H k b e h with ltS k (j + p) h | eqB d (odd j) in hd
  ... | below h′ | true = trans (comp-lt (j + p) _ _ k b e h′)
                                (L1-lt j (≤-pred le) d Z (hypW j d Z H) k b e h′)
  ... | below h′ | false =
    trans (comp-lt (j + p) _ _ k b e h′)
    (trans (br-lt (j + p) _ _ _ _ k b e h′)
           (L1-lt j (≤-pred le) (odd j) (face (j + p) false (D (odd j)))
                  (hypFace j j false (odd j) (≤-refl j)) k b e h′))
  L1-lt (suc j) le d Z H .(j + p) false e h | at refl | true with eqB-true d (odd j) hd
  ... | refl =
    trans (comp-eqF (j + p) _ _ e)
    (trans (L1-eq j d Z false e)
    (trans (cong (_+ pad j d e) (H (j + p) false e (tri-ltS (j + p))))
           (sym (VMP j false e (≤-pred le)))))
  L1-lt (suc j) le d Z H .(j + p) true e h | at refl | true =
    trans (comp-eqT (j + p) _ _ e)
    (trans (br-eqT (j + p) _ _ _ _ e)
    (trans (L1-eq j (not (odd j)) (face (j + p) true (D (not (odd j)))) false e)
    (trans (cong (_+ pad j (not (odd j)) e) (face-eq (j + p) true (D (not (odd j))) false e))
           (sym (VMP j true e (≤-pred le))))))
  L1-lt (suc j) le d Z H .(j + p) false e h | at refl | false =
    trans (comp-eqF (j + p) _ _ e)
    (trans (br-eqF (j + p) _ _ _ _ e)
    (trans (L1-eq j (odd j) (face (j + p) false (D (odd j))) false e)
    (trans (cong (_+ pad j (odd j) e) (face-eq (j + p) false (D (odd j)) false e))
           (sym (VMP j false e (≤-pred le))))))
  L1-lt (suc j) le d Z H .(j + p) true e h | at refl | false with eqB-false d (odd j) hd
  ... | refl =
    trans (comp-eqT (j + p) _ _ e)
    (trans (L1-eq j d Z true e)
    (trans (cong (_+ pad j d e) (H (j + p) true e (tri-ltS (j + p))))
           (sym (VMP j true e (≤-pred le)))))

  ----------------------------------------------------------------------
  -- The typing induction.

  before-eq : ∀ j ε e → rw (endT j ε (odd j)) (j + p) false e
                       ≡ rw (D (odd j)) (j + p) ε e + pad j (odd j) e
  before-eq j ε e = trans (L1-eq j (odd j) (face (j + p) ε (D (odd j))) false e)
                          (cong (_+ pad j (odd j) e) (face-eq (j + p) ε (D (odd j)) false e))

  after-eq : ∀ j ε e → rw (endT j ε (not (odd j))) (j + p) false e
                      ≡ rw (D (not (odd j))) (j + p) ε e + pad j (not (odd j)) e
  after-eq j ε e = trans (L1-eq j (not (odd j)) (face (j + p) ε (D (not (odd j)))) false e)
                         (cong (_+ pad j (not (odd j)) e) (face-eq (j + p) ε (D (not (odd j))) false e))

  pre-ok : ∀ j → j ≤ q → ∀ ε k b e → tri k (j + p) ≡ LT →
    rw (endT j ε (odd j)) k b e ≡ rw (endT j ε (not (odd j))) k b e
  pre-ok j le ε k b e h =
    trans (L1-lt j le (odd j) _ (hypFace j j ε (odd j) (≤-refl j)) k b e h)
          (sym (L1-lt j le (not (odd j)) _ (hypFace j j ε (not (odd j)) (≤-refl j)) k b e h))

  bd-ok : ∀ j → j ≤ q → ∀ ε e →
    chain (dE true (β j ε)) e + rw (endT j ε (odd j)) (j + p) false e
    ≡ chain (dE false (β j ε)) e + rw (endT j ε (not (odd j))) (j + p) false e
  bd-ok zero le ε e =
    trans (cong (chain (dE true (β zero ε)) e +_) (before-eq zero ε e))
    (trans (arith0 (δ (g zero (yside zero ε) ⊗ g p pl) e) (δ (g zero (yside zero ε) ⊗ g p mi) e)
                   (rw (D false) p ε e) (rw (D true) p ε e) (Dswap zero ε e le))
           (sym (cong (chain (dE false (β zero ε)) e +_) (after-eq zero ε e))))
  bd-ok (suc j) le ε e
    rewrite before-eq (suc j) ε e | after-eq (suc j) ε e
          | eqB-not (odd j) | not-not (odd j) | eqB-refl (odd j)
          | yS-lt q j true le | yS-lt q j false le =
    arith2 (δ (g j pl ⊗ v) e) (δ (g j mi ⊗ v) e)
           (δ (g (suc j) (yside (suc j) ε) ⊗ g p (sdB (odd j))) e)
           (δ (g (suc j) (yside (suc j) ε) ⊗ g p (sdB (not (odd j)))) e)
           (rw (D (not (odd j))) (suc (j + p)) ε e) (rw (D (odd j)) (suc (j + p)) ε e)
           (trans (+comm (rw (D (not (odd j))) (suc (j + p)) ε e)
                         (δ (g (suc j) (yside (suc j) ε) ⊗ g p (sdB (odd j))) e))
           (trans (DswapO (odd j) (suc j) ε e le)
                  (+comm (δ (g (suc j) (yside (suc j) ε) ⊗ g p (sdB (not (odd j)))) e)
                         (rw (D (odd j)) (suc (j + p)) ε e))))

  bd-Br : ∀ j → j ≤ q → ∀ ε e →
    chain (dE true (β j ε)) e + rw (Br j ε) (j + p) false e
    ≡ chain (dE false (β j ε)) e + rw (Br j ε) (j + p) true e
  bd-Br j le ε e =
    trans (cong (chain (dE true (β j ε)) e +_) (br-eqF (j + p) _ _ _ _ e))
    (trans (bd-ok j le ε e)
           (sym (cong (chain (dE false (β j ε)) e +_) (br-eqT (j + p) _ _ _ _ e))))

  -- The end on x^{j mod 2} composes with b_j^+, b_j^- with the other.
  compI-ok : ∀ j → suc j ≤ q → ∀ Z → HypZ (suc j) (odd j) Z →
    (∀ k b e → tri k (j + p) ≡ LT → rw (Ctx j (odd j) Z) k b e ≡ rw (Br j true) k b e)
    × (∀ e → rw (Ctx j (odd j) Z) (j + p) true e ≡ rw (Br j true) (j + p) false e)
  compI-ok j le Z H =
    (λ k b e h → trans (L1-lt j (≤-pred le) (odd j) Z (hypW j (odd j) Z H) k b e h)
                 (sym (trans (br-lt (j + p) _ _ _ _ k b e h)
                             (L1-lt j (≤-pred le) (odd j) _ (hypFace j j true (odd j) (≤-refl j)) k b e h))))
    , λ e → trans (L1-eq j (odd j) Z true e)
            (trans (cong (_+ pad j (odd j) e) (H (j + p) true e (tri-ltS (j + p))))
                   (sym (trans (br-eqF (j + p) _ _ _ _ e) (before-eq j true e))))

  compJ-ok : ∀ j → suc j ≤ q → ∀ Z → HypZ (suc j) (not (odd j)) Z →
    (∀ k b e → tri k (j + p) ≡ LT → rw (Br j false) k b e ≡ rw (Ctx j (not (odd j)) Z) k b e)
    × (∀ e → rw (Br j false) (j + p) true e ≡ rw (Ctx j (not (odd j)) Z) (j + p) false e)
  compJ-ok j le Z H =
    (λ k b e h → trans (br-lt (j + p) _ _ _ _ k b e h)
                 (trans (L1-lt j (≤-pred le) (odd j) _ (hypFace j j false (odd j) (≤-refl j)) k b e h)
                        (sym (L1-lt j (≤-pred le) (not (odd j)) Z (hypW j (not (odd j)) Z H) k b e h))))
    , λ e → trans (br-eqT (j + p) _ _ _ _ e)
            (trans (after-eq j false e)
                   (sym (trans (L1-eq j (not (odd j)) Z false e)
                               (cong (_+ pad j (not (odd j)) e) (H (j + p) false e (tri-ltS (j + p)))))))

  -- The top bridge is the atom ⟨y ⊗ v⟩ of the new principal.
  top-ok : ∀ ε k b e → rw (Br q ε) k b e ≡ rw V k b e
  top-ok ε k b e with triV k (q + p)
  ... | lt′ h = trans (br-lt (q + p) _ _ _ _ k b e h)
                      (L1-lt q (≤-refl q) (odd q) _ (hypFace q q ε (odd q) (≤-refl q)) k b e h)
  ... | gt′ h with gtS k (q + p) h
  ...   | above h′ = trans (br-above (q + p) _ _ _ _ k b e h′) (sym (Vabove k b e h′))
  ...   | just refl = trans (br-top (q + p) _ _ _ _ b e)
                      (trans (cong (λ s → δ (g q s ⊗ v) e) (yS-top q ε))
                             (sym (Vtop b e)))
  top-ok ε k false e | eq′ h with tri-EQ k (q + p) h
  ... | refl = trans (br-eqF (q + p) _ _ _ _ e)
               (trans (before-eq q ε e)
               (trans (cong (_+ pad q (odd q) e) (Dsign (odd q) ε false e))
                      (sym (VMP q false e (≤-refl q)))))
  top-ok ε k true e | eq′ h with tri-EQ k (q + p) h
  ... | refl = trans (br-eqT (q + p) _ _ _ _ e)
               (trans (after-eq q ε e)
               (trans (cong (_+ pad q (not (odd q)) e) (Dsign (not (odd q)) ε true e))
                      (sym (VMP q true e (≤-refl q)))))
