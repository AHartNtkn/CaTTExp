------------------------------------------------------------------------
-- The cone construction of CaTTExp.ConeRC (ConeGenS with fillCore and
-- eqCore) on shared tables.
--
-- ConeGenS works on expression trees: it recomputes symbolic types
-- (tyE), evaluates expressions to CaTT terms (ev) and compares them as
-- trees (==Tm), and none of this is shared, so on large cones its cost
-- is exponential. Here the same construction runs on node ids:
--
--   * expressions are nodes of a table X (CaTTExp.Dag.ExTable); a node
--     built by the construction (a composite or an oracle cell) is
--     looked up in X, and the run fails if it is not there;
--   * the symbolic type and the evaluation of a node are its claims
--     (checked once per node, CaTTExp.Dag.ExSem);
--   * terms are ids of a term table R, compared by CaTTExp.Dag.TmEq;
--   * the oracle is a table of entries (CaTTExp.Dag.RCTab), then RC(1)
--     (rc1) on the unfolded query, as in `rcTab ents orRC rc1`.
--
-- The functions mirror ConeGenS clause by clause, with Out for every
-- step that can fail here. CaTTExp.Dag.ConeSim is to prove that when
-- this run returns a context, ConeRCS returns the context it stands for
-- (so far it proves the per-stage lemmas, not this statement).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure hiding (build)
open import CaTTExp.Cones using (fuel; length; map)
open import CaTTExp.ConeRC using (Out; ret; miss; fail; _⟫=_; rc1)
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.ExTable
import CaTTExp.Dag.RCTab
import CaTTExp.Dag.Unfold
import CaTTExp.Dag.TmEq
import CaTTExp.Dag.ExSem

module CaTTExp.Dag.ConeD
  (Rt : Nat → Maybe Item)                -- the term table
  (X : Nat → Maybe XNode)                -- the expression nodes, with claims
  (vnode : Nat → Maybe Nat)              -- the node of each variable
  (bnode : Nat → Nat → Nat → Maybe Nat)  -- the node of bn k a b (untrusted)
  (rnode : Nat → Nat → Maybe Nat)        -- the oracle cell a → b (untrusted)
  (v0n : Nat)                            -- the node of the variable 0
  (ents : List Entry)                    -- the oracle table
  (split : Bool)
  (n : Nat)                              -- the length of the diagram
  where

open CaTTExp.Dag.Unfold Rt
open CaTTExp.Dag.TmEq Rt
open CaTTExp.Dag.ExSem Rt X vnode v0n
open CaTTExp.Dag.RCTab Rt using (tabD)

-- Fuel for comparing terms (each comparison walks one path of
-- differing ids on a hash-consed table).
eqFuel : Nat
eqFuel = 1000000000

-- The evaluated context of a list of symbolic types (as evCtxGo).
ctxGoR : Ctx → List RTy → Ctx
ctxGoR acc []       = acc
ctxGoR acc (A ∷ As) = ctxGoR (acc ▸ ⟦ A ⟧ty) As

revR : List RTy → List RTy → List RTy
revR []       acc = acc
revR (x ∷ xs) acc = revR xs (x ∷ acc)

-- The variable i, below the bound N.
vDI : Nat → Nat → Maybe Nat → Out Nat
vDI N i (just m) = if isX (itOf m) (xv i) ∧ (i <ℕ N) then ret m else fail
vDI N i nothing  = fail

vD : Nat → Nat → Out Nat
vD N i = vDI N i (vnode i)

-- The composite bn k a b, if the table has it.
mkBnI : Nat → Nat → Nat → Maybe Nat → Out Nat
mkBnI k a b (just m) = if isX (itOf m) (xbn k a b) then ret m else fail
mkBnI k a b nothing  = fail

mkBn : Nat → Nat → Nat → Out Nat
mkBn k a b = mkBnI k a b (bnode k a b)

-- The oracle cell a → b with the answer w (a term id).
rawDI : Nat → Nat → Nat → Maybe Nat → Out Nat
rawDI w a b (just m) = if isX (itOf m) (xraw w a b) then ret m else fail
rawDI w a b nothing  = fail

rawD : Nat → Nat → Nat → Out Nat
rawD w a b = rawDI w a b (rnode a b)

-- The oracle cell a → b with an answer given as a term.
rawTJ : Tm → Nat → Nat → Nat → Maybe XIt → Out Nat
rawTJ w a b m (just (xraw w' a' b')) =
  if (a' ==ℕ a) ∧ ((b' ==ℕ b) ∧ (⟦ w' ⟧ ==Tm w)) then ret m else fail
rawTJ w a b m _ = fail

rawTI : Tm → Nat → Nat → Maybe Nat → Out Nat
rawTI w a b (just m) = rawTJ w a b m (itOf m)
rawTI w a b nothing  = fail

rawT : Tm → Nat → Nat → Out Nat
rawT w a b = rawTI w a b (rnode a b)

fromM : Maybe Bool → Out Bool
fromM (just x) = ret x
fromM nothing  = fail

-- nz, on nodes (fuel bounds the depth).
mutual
  nzD : Nat → Nat → Bool
  nzD zero    m = false
  nzD (suc f) m = nzI f m (itOf m)

  nzI : Nat → Nat → Maybe XIt → Bool
  nzI f m (just (xv _))      = true
  nzI f m (just (xbn k a b)) =
    ((ddim (tyOf a) ==ℕ ddim (tyOf m)) ∧ nzD f a) ∨ ((ddim (tyOf b) ==ℕ ddim (tyOf m)) ∧ nzD f b)
  nzI f m _                  = false

isVarI : Maybe XIt → Maybe Nat
isVarI (just (xv i)) = just i
isVarI _             = nothing

module AtD (KD : List DTy) where
  N : Nat
  N = length KD

  dimK : Nat → Nat
  dimK e = ddim (tyOf e)

  sE tE : Nat → Nat
  sE e = dsrc v0n (tyOf e)
  tE e = dtgt v0n (tyOf e)

  iter : Nat → (Nat → Nat) → Nat → Nat
  iter zero    f e = e
  iter (suc k) f e = iter k f (f e)

  face : Bool → Nat → Nat → Nat
  face b r e =
    if r <ℕ dimK e
    then (if b then iter (dimK e ∸ r) sE e else tE (iter (dimK e ∸ suc r) sE e))
    else e

  eq : Nat → Nat → Out Bool
  eq a b = fromM (dEqT eqFuel (evOf a) (evOf b))

  -- The query of a cell a → b, and its answer.
  fillRC1 : Nat → Nat → Maybe Tm → Out Nat
  fillRC1 a b (just w) = rawT w a b
  fillRC1 a b nothing  = fail

  fillGo : Nat → Nat → Maybe (Maybe Nat) → Out Nat
  fillGo a b (just (just w)) = rawD w a b
  fillGo a b (just nothing)  =
    fillRC1 a b (rc1 (ctxGoR ε (map evR KD)) ⟦ evR (tyOf a) ⟧ty ⟦ evOf a ⟧ ⟦ evOf b ⟧)
  fillGo a b nothing         = fail

  fillE : Nat → Nat → Out Nat
  fillE a b = fillGo a b (tabD eqFuel ents (revR (map evR KD) []) (evR (tyOf a)) (evOf a) (evOf b))

  fixS : Nat → Nat → Nat → Out Nat
  fixS r L W = eq L (face true r W) ⟫= λ x →
               if x then ret W else (fillE L (face true r W) ⟫= λ l → mkBn r l W)

  fixT : Nat → Nat → Nat → Out Nat
  fixT r W Q = eq (face false r W) Q ⟫= λ x →
               if x then ret W else (fillE (face false r W) Q ⟫= λ ρ → mkBn r W ρ)

  transportGo : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat → Nat → Out Nat
  transportGo m L Q zero    r W = ret W
  transportGo m L Q (suc f) r W =
    if m <ℕ r then ret W
    else (fixS r (L r) W ⟫= λ W₁ → fixT r W₁ (Q r) ⟫= λ W₂ → transportGo m L Q f (suc r) W₂)

  transport : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Out Nat
  transport m L Q W = transportGo m L Q m 1 W

  compose : Nat → Nat → Nat → Out Nat
  compose zero    X Y = mkBn 0 X Y
  compose (suc j) X Y =
    transport j (λ r → face true r X) (λ r → face false r X) Y ⟫= λ Y₁ →
    fixS (suc j) (face false (suc j) X) Y₁ ⟫= λ Y₂ →
    mkBn (suc j) X Y₂

  nz : Nat → Bool
  nz = nzD 64

  isVar : Nat → Maybe Nat
  isVar m = isVarI (itOf m)

  pr : Nat → Out Nat
  pr i = vD N (suc (n + i))

  mutual
    P : Nat → Nat → Out Nat
    P zero    _ = fail
    P (suc f) u = PI (suc f) u (isVar u)

    PI : Nat → Nat → Maybe Nat → Out Nat
    PI zero    u _        = fail
    PI (suc f) u (just i) = pr i
    PI (suc f) u nothing  =
      if nz u then lift f u
      else (P f (tE u) ⟫= λ Pt → Tc f u ⟫= λ Tu → fillE Pt Tu)

    Ps : Nat → Nat → Out Nat
    Ps zero    _ = fail
    Ps (suc f) u = PsI (suc f) u (isVar u)

    PsI : Nat → Nat → Maybe Nat → Out Nat
    PsI zero    u _        = fail
    PsI (suc f) u (just i) = pr i
    PsI (suc f) u nothing  = if split ∧ nz u then liftG false f u else P (suc f) u

    lift : Nat → Nat → Out Nat
    lift = liftG true

    liftG : Bool → Nat → Nat → Out Nat
    liftG full f u = liftGI full f u (itOf u)

    liftGI : Bool → Nat → Nat → Maybe XIt → Out Nat
    liftGI full f u (just (xbn k a b)) = liftB full f u k a b
    liftGI full f u _                  = fail

    liftB : Bool → Nat → Nat → Nat → Nat → Nat → Out Nat
    liftB full f u k a b =
      if split ∧ ((suc k <ℕ dimK a) ∧ (suc k <ℕ dimK b)) then hsplit
      else straight
      where
      m = dimK u
      top = if full then m else (m ∸ 1)
      hsplit : Out Nat
      hsplit =
        mkBn k a (face true (suc k) b) ⟫= λ x → mkBn k (face false (suc k) a) b ⟫= λ y →
        mkBn (suc k) x y ⟫= λ u′ →
        transport (m ∸ 1) (λ r → face true r u) (λ r → face false r u) u′ ⟫= λ u″ →
        fillE u″ u ⟫= λ w → P f u″ ⟫= λ Pu′ → R f m w ⟫= λ Rw →
        P f (tE u) ⟫= λ Pt → Tc f u ⟫= λ Tu →
        mkBn m Pu′ Rw ⟫= λ W →
        transport m (λ r → if r ==ℕ m then Pt else face true r Pt)
                    (λ r → if r ==ℕ m then Tu else face false r Pt) W
      straight : Out Nat
      straight =
        Ps f a ⟫= λ Pa → Ps f b ⟫= λ Pb →
        R f k (face false (suc k) b) ⟫= λ Rb →
        compose k Pa Rb ⟫= λ X → compose (suc k) Pb X ⟫= λ W₀ →
        P f (tE u) ⟫= λ Pt → Tc f u ⟫= λ Tu →
        transport top (λ r → if r ==ℕ m then Pt else face true r Pt)
                      (λ r → if r ==ℕ m then Tu else face false r Pt) W₀

    R : Nat → Nat → Nat → Out Nat
    R f zero    w = ret w
    R f (suc j) w = P f (face true j w) ⟫= λ p → R f j w ⟫= λ r → mkBn j p r

    Tc : Nat → Nat → Out Nat
    Tc f u = R f (dimK u) u

  PK : Nat → Out Nat
  PK = P fuel

  TK : Nat → Out Nat
  TK = Tc fuel

projTy : List DTy → Nat → DTy → Out DTy
projTy KD x dob          = vD (length KD) n ⟫= λ c → vD (length KD) x ⟫= λ vx → ret (dhom dob c vx)
projTy KD x (dhom A s t) = AtD.PK KD t ⟫= λ pt → vD (length KD) x ⟫= λ vx →
                           AtD.TK KD vx ⟫= λ l → ret (dhom (tyOf pt) pt l)

-- Appending B to KD: B must be the type the node of the new variable
-- claims.
extendI : List DTy → DTy → Maybe Nat → Out (List DTy)
extendI KD B (just m) = if tyOf m ==D B then ret (KD ++ (B ∷ [])) else fail
extendI KD B nothing  = fail

extend : List DTy → DTy → Out (List DTy)
extend KD B = extendI KD B (vnode (length KD))

build : Nat → List DTy → List DTy → Out (List DTy)
build x KD []       = ret KD
build x KD (A ∷ As) = projTy KD x A ⟫= λ B → extend KD B ⟫= λ KD′ → build (suc x) KD′ As

-- The diagram and the cone point, checked against the variable nodes.
extendAll : List DTy → List DTy → Out (List DTy)
extendAll KD []       = ret KD
extendAll KD (B ∷ Bs) = extend KD B ⟫= λ KD′ → extendAll KD′ Bs

-- The cone over the diagram ΓD (its types as nodes).
coneO : List DTy → Out (List DTy)
coneO ΓD = extendAll [] (ΓD ++ (dob ∷ [])) ⟫= λ K₀ → build 0 K₀ ΓD
