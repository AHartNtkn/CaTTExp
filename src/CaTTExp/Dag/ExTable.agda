------------------------------------------------------------------------
-- Expression nodes for the sharing-aware cone construction
-- (CaTTExp.Dag.ConeD): the expressions of CaTTExp.Cones (the fragment
-- v, bn, raw that ConeGenS builds) as a table of nodes addressed by
-- ids, each with untrusted claims (its symbolic type, its evaluation as
-- an id of a term table, and two fuel bounds), checked locally in
-- CaTTExp.Dag.ExSem.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Dag.Table using (RTy)

module CaTTExp.Dag.ExTable where

-- A symbolic type over node ids (mirrors ExTy).
data DTy : Set where
  dob  : DTy
  dhom : DTy → Nat → Nat → DTy

-- A node: v i, bn k a b, or raw w a b (w an id of the term table).
data XIt : Set where
  xv   : Nat → XIt
  xbn  : Nat → Nat → Nat → XIt
  xraw : Nat → Nat → Nat → XIt

-- A node with its claims: its type, its evaluation (a term id), the
-- fuel its symbolic type needs (ht) and the fuel its evaluation needs
-- (hv), and, for a composite whose type is a composite of faces, the
-- ids of those face composites (sn, tn).
record XNode : Set where
  constructor xnode
  field
    it : XIt
    ty : DTy
    ev : Nat
    ht : Nat
    hv : Nat
    sn : Nat
    tn : Nat

------------------------------------------------------------------------
-- Equalities

_==D_ : DTy → DTy → Bool
dob        ==D dob          = true
dhom A s t ==D dhom B s' t' = (A ==D B) ∧ ((s ==ℕ s') ∧ (t ==ℕ t'))
_          ==D _            = false

==D-sound : ∀ A B → T (A ==D B) → A ≡ B
==D-sound dob dob _ = refl
==D-sound (dhom A s t) (dhom B s' t') p
  with ==D-sound A B (∧-fst p)
     | ==ℕ-sound s s' (∧-fst (∧-snd {A ==D B} p))
     | ==ℕ-sound t t' (∧-snd {s ==ℕ s'} (∧-snd {A ==D B} p))
... | refl | refl | refl = refl

_==X_ : XIt → XIt → Bool
xv i       ==X xv j          = i ==ℕ j
xbn k a b  ==X xbn k' a' b'  = (k ==ℕ k') ∧ ((a ==ℕ a') ∧ (b ==ℕ b'))
xraw w a b ==X xraw w' a' b' = (w ==ℕ w') ∧ ((a ==ℕ a') ∧ (b ==ℕ b'))
_          ==X _             = false

==X-sound : ∀ x y → T (x ==X y) → x ≡ y
==X-sound (xv i) (xv j) p = cong xv (==ℕ-sound i j p)
==X-sound (xbn k a b) (xbn k' a' b') p
  with ==ℕ-sound k k' (∧-fst p)
     | ==ℕ-sound a a' (∧-fst (∧-snd {k ==ℕ k'} p))
     | ==ℕ-sound b b' (∧-snd {a ==ℕ a'} (∧-snd {k ==ℕ k'} p))
... | refl | refl | refl = refl
==X-sound (xraw w a b) (xraw w' a' b') p
  with ==ℕ-sound w w' (∧-fst p)
     | ==ℕ-sound a a' (∧-fst (∧-snd {w ==ℕ w'} p))
     | ==ℕ-sound b b' (∧-snd {a ==ℕ a'} (∧-snd {w ==ℕ w'} p))
... | refl | refl | refl = refl

isX : Maybe XIt → XIt → Bool
isX (just x) y = x ==X y
isX nothing  y = false

isX-sound : ∀ m y → T (isX m y) → m ≡ just y
isX-sound (just x) y p = cong just (==X-sound x y p)

------------------------------------------------------------------------
-- Symbolic types (mirroring dimE, baseE, srcE, tgtE; v0 is the node
-- of the variable 0, which srcE and tgtE return on ob)

ddim : DTy → Nat
ddim dob          = 0
ddim (dhom A _ _) = suc (ddim A)

dbase : DTy → DTy
dbase (dhom A _ _) = A
dbase dob          = dob

dsrc dtgt : Nat → DTy → Nat
dsrc v0 (dhom _ s _) = s
dsrc v0 dob          = v0
dtgt v0 (dhom _ _ t) = t
dtgt v0 dob          = v0

------------------------------------------------------------------------
-- An oracle entry over a term table (CaTTExp.Dag.RCTab): the query's
-- context id, type, and terms, and the answer's term id.

record Entry : Set where
  constructor entry
  field
    eg : Nat
    eA : RTy
    et eu ew : Nat
