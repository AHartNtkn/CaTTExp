------------------------------------------------------------------------
-- The inverse law of the dimension-1 naturality fillers (ledger S52
-- (b3), for J1/J2 at composite-target cells of BREP's generic model).
--
-- CaTTExp.Naturality.DimOne builds the filler c↑ : a_c → b_c of a
-- chain coherence c from the edge cylinders e↑ : a_e → b_e, and
-- CaTTExp.Naturality.DimOneRev builds c↓ : b_c → a_c from reversed
-- edge cylinders e↓ : b_e → a_e. Given, for every selected edge, a
-- 3-cell
--
--   ι_e : e↓ ; e↑ ⇛ id_{b_e}
--
-- this module builds the 3-cell
--
--   c↓ ; c↑ ⇛ id_{b_c}.
--
-- It is the induction behind DimOne's chain H_j : U_j → V_j and
-- DimOneRev's H⁻_j : V_j → U_j. I_j : H⁻_j ; H_j ⇛ id_{V_j}:
--
--   I_0     = fill(V_0,U_0) ; fill(U_0,V_0) ⇛ id                (a coherence)
--   I_{j+1}: H⁻_{j+1} ; H_{j+1} is the list
--              f₁ ; (H⁻_j ▹ e⁺) ; f₂ ; (c⁻_j ◃ e↓) ; f₃
--            ; f₃' ; (c⁻_j ◃ e↑) ; f₂' ; (H_j ▹ e⁺) ; f₁'
--            (primed fills reversed); after rebracketing, the middle
--            pair is cancelled repeatedly, from the inside out: a fill
--            pair by a coherence, the squares by c⁻_j ◃ ι_e, the
--            whiskers by I_j ▹ e⁺ (both up to coherences that distribute
--            the whisker over the composite and send a whiskered
--            identity to an identity);
--   top:     c↓ ; c↑ = fill(b,V) ; H⁻_m ; fill(U,a) ; fill(a,U) ; H_m ; fill(V,b),
--            cancelled the same way, the middle by I_m.
--
-- Each cancellation of the pair (c, c') at depth d in a list
-- xs ++ c ∷ c' ∷ ys is
--
--   rn(xs ++ c ∷ c' ∷ ys) ⇛ xs ◃ ((c ; c') ; ys)      (coherence)
--                         ⇛ xs ◃ (id ; ys)            (xs ◃ (θ ▹ ys))
--                         ⇛ rn(xs ++ ys)              (coherence)
--
-- with θ : c ; c' ⇛ id; the coherences are over the pasting context of
-- a chain of 2-cells in one hom (ThC n), substituted.
--
-- The 3-cell ι_e is taken in the form of CaTTExp.Binder.Des (the
-- composite over Des's compPC 1 = VCc here, the identity over the disk
-- D1), so that BREP's law β⁻ ; β ⇛ id (BrepCoh) fits it unchanged.
--
-- `invCtx` is the cylinder context of DimOne extended, for every
-- selected edge in order, by e↓ and ι_e; over it `invK` is the law for
-- the generic data, and the examples type it with the certified pure
-- checker (CaTTExp.Naturality.DimOneInvExamples). No typing proof is
-- given here.
------------------------------------------------------------------------
module CaTTExp.Naturality.DimOneInv where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.DerivedBoundary
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.DimOne using (module Raw1; K₀; chainLen)
open import CaTTExp.Naturality.DimOneRev using (module Raw1R)
open import CaTTExp.GraphFillerTotal using (path; ∣_∣; lift; wsub)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx; edge)
open import CaTTExp.Derived using (idS)

------------------------------------------------------------------------
-- Cells in one hom.

hT : Ty
hT = arr ⋆ (var 0) (var 1)

D1 : Ctx
D1 = ε ▸ ⋆ ▸ ⋆ ▸ hT

-- The identity 2-cell on f : x → y (Des's idc 1).
id2 : Tm → Tm → Tm → Tm
id2 x y f = coh D1 (arr hT (var 2) (var 2)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)

-- Des's composite of 2-cells (compPC 1).
VCc : Ctx
VCc = D1 ▸ hT ▸ arr hT (var 2) (var 3) ▸ hT ▸ arr hT (var 3) (var 5)

vcV : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vcV x y f g α h β = coh VCc (arr hT (var 2) (var 5)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ α ,ₛ h ,ₛ β)

-- DimOne's composite of 2-cells α : S → T, β : T → Z in hom(x, y).
vcR : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vcR x y S T Z α β = rwT 1 0 α (arr (arr ⋆ x y) S T) Z β

-- The composite of 3-cells θ₁ : P ⇛ Q, θ₂ : Q ⇛ R between 2-cells S → Z.
v3 : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
v3 x y S Z P Q R θ₁ θ₂ = rwT 2 0 θ₁ (arr (arr (arr ⋆ x y) S Z) P Q) R θ₂

-- v3L x y S Z P₀ steps: left-nested composite, carrying targets.
v3L : Tm → Tm → Tm → Tm → Tm → List (Tm × Tm) → Tm
v3L x y S Z P₀ []                 = junk
v3L x y S Z P₀ ((θ , P₁) ∷ rest) = go P₁ θ rest
  where
  go : Tm → Tm → List (Tm × Tm) → Tm
  go Q acc []               = acc
  go Q acc ((θ' , R) ∷ rs) = go R (v3 x y S Z P₀ Q R acc θ') rs

------------------------------------------------------------------------
-- Chains of 2-cells in one hom: the pasting context ThC n
-- (x, y, f₀, f₁, α₁ : f₀ → f₁, …, f_n, α_n : f_{n-1} → f_n).

fI : Nat → Nat
fI zero    = 2
fI (suc i) = 3 + (i + i)

aI : Nat → Nat
aI i = suc (fI i)

ThC : Nat → Ctx
ThC zero    = D1
ThC (suc n) = ThC n ▸ hT ▸ arr hT (var (fI n)) (var (fI (suc n)))

id2T : Nat → Tm
id2T f = id2 (var 0) (var 1) (var f)

vcT : Nat → Nat → Nat → Tm → Tm → Tm
vcT S T Z a b = rwT 1 0 a (arr hT (var S) (var T)) (var Z) b

-- The right-nested composite of the k cells after f_i (id for k = 0).
rnT : Nat → Nat → Tm
rnT i zero          = id2T (fI i)
rnT i (suc zero)    = var (aI (suc i))
rnT i (suc (suc k)) = vcT (fI i) (fI (suc i)) (fI (suc (suc k) + i)) (var (aI (suc i))) (rnT (suc i) (suc k))

record CL : Set where
  constructor cl
  field
    cx cy s0 : Tm
    cs       : List (Tm × Tm)       -- (cell, its target)
open CL

lenC : List (Tm × Tm) → Nat
lenC []       = 0
lenC (_ ∷ xs) = suc (lenC xs)

takeC dropC : Nat → List (Tm × Tm) → List (Tm × Tm)
takeC zero    _        = []
takeC (suc n) []       = []
takeC (suc n) (x ∷ xs) = x ∷ takeC n xs
dropC zero    xs       = xs
dropC (suc n) []       = []
dropC (suc n) (x ∷ xs) = dropC n xs

_++C_ : List (Tm × Tm) → List (Tm × Tm) → List (Tm × Tm)
[]       ++C ys = ys
(x ∷ xs) ++C ys = x ∷ (xs ++C ys)

σC : CL → Sub
σC L = go (⟨⟩ ,ₛ cx L ,ₛ cy L ,ₛ s0 L) (cs L)
  where
  go : Sub → List (Tm × Tm) → Sub
  go σ []             = σ
  go σ ((c , t) ∷ r) = go (σ ,ₛ t ,ₛ c) r

atC : CL → Tm → Tm
atC L t = t [ σC L ]tm

rnC : CL → Tm
rnC L = atC L (rnT 0 (lenC (cs L)))

fC : CL → Nat → Tm
fC L i = atC L (var (fI i))

-- Rebracketing rn L₁ ; rn L₂ ⇛ rn (L₁ ++ L₂) (both nonempty), as a step.
reb : CL → CL → Tm × Tm
reb L₁ L₂ = coh (ThC n) (arr (arr hT (var 2) (var (fI n))) src (rnT 0 n)) σ , rnC L
  where
  n₁ = lenC (cs L₁)
  n₂ = lenC (cs L₂)
  n  = n₁ + n₂
  L  = cl (cx L₁) (cy L₁) (s0 L₁) (cs L₁ ++C cs L₂)
  σ  = σC L
  src = vcT 2 (fI n₁) (fI n) (rnT 0 n₁) (rnT n₁ n₂)

catC : CL → CL → CL
catC L₁ L₂ = cl (cx L₁) (cy L₁) (s0 L₁) (cs L₁ ++C cs L₂)

-- Cancel the pair at depth d with θ : c ; c' ⇛ id: the new list and
-- the steps from rn L to rn L'.
cancelAt : CL → Nat → Tm → CL × List (Tm × Tm)
cancelAt L d θ = L' , steps
  where
  n  = lenC (cs L)
  r  = n ∸ (2 + d)
  m  = d + r
  L' = cl (cx L) (cy L) (s0 L) (takeC d (cs L) ++C dropC (2 + d) (cs L))
  σ  = σC L
  σ' = σC L'
  x = cx L
  y = cy L
  A = arr ⋆ x y
  Sd = fC L d
  Sn = fC L n
  inner = vcT (fI d) (fI (suc d)) (fI (2 + d)) (var (aI (suc d))) (var (aI (2 + d)))
  ysT   = rnT (2 + d) r
  withR = if 0 <ℕ r then vcT (fI d) (fI (2 + d)) (fI n) inner ysT else inner
  full  = if 0 <ℕ d then lwT 1 0 (rnT 0 d) (var 2) withR (arr hT (var (fI d)) (var (fI n))) else withR
  c₁    = coh (ThC n) (arr (arr hT (var 2) (var (fI n))) (rnT 0 n) full) σ
  -- the whiskered θ
  innerR = inner [ σ ]tm
  ysR    = ysT [ σ ]tm
  θty    = arr (arr A Sd Sd) innerR (id2 x y Sd)
  wR     = if 0 <ℕ r then rwT 1 1 θ θty Sn ysR else θ
  wRty   = if 0 <ℕ r then arr (arr A Sd Sn) (withR [ σ ]tm) (vcR x y Sd Sd Sn (id2 x y Sd) ysR) else θty
  wL     = if 0 <ℕ d then lwT 1 1 (rnT 0 d [ σ ]tm) (s0 L) wR wRty else wR
  -- back to the right-nested form
  withR' = if 0 <ℕ r then vcT (fI d) (fI d) (fI m) (id2T (fI d)) (rnT d r) else id2T (fI d)
  full'  = if 0 <ℕ d then lwT 1 0 (rnT 0 d) (var 2) withR' (arr hT (var (fI d)) (var (fI m))) else withR'
  c₂     = coh (ThC m) (arr (arr hT (var 2) (var (fI m))) full' (rnT 0 m)) σ'
  steps : List (Tm × Tm)
  steps = (c₁ , full [ σ ]tm) ∷ (wL , full' [ σ' ]tm) ∷
          (if 0 <ℕ m then (c₂ , rnC L') ∷ [] else [])

-- A sequence of cancellations, depths and 3-cells given.
cancels : CL → List (Nat × Tm) → List (Tm × Tm)
cancels L []              = []
cancels L ((d , θ) ∷ ds) with cancelAt L d θ
... | L' , st = st ++L cancels L' ds
  where
  _++L_ : List (Tm × Tm) → List (Tm × Tm) → List (Tm × Tm)
  [] ++L ys = ys
  (z ∷ zs) ++L ys = z ∷ (zs ++L ys)

-- The law for L₁ ; L₂ ⇛ id: rebracket, then cancel.
lawOf : CL → CL → List (Nat × Tm) → Tm
lawOf L₁ L₂ ds = v3L (cx L₁) (cy L₁) (s0 L₁) (s0 L₁) P₀ (reb L₁ L₂ ∷ cancels (catC L₁ L₂) ds)
  where
  n₁ = lenC (cs L₁)
  n  = n₁ + lenC (cs L₂)
  P₀ = atC (catC L₁ L₂) (vcT 2 (fI n₁) (fI n) (rnT 0 n₁) (rnT n₁ (lenC (cs L₂))))

------------------------------------------------------------------------
-- fill(u, v) ; fill(v, u) ⇛ id_u, a coherence over the chain of u's path.

fillInv : Ctx → Tm → Tm → Ty → Tm
fillInv Γ u v (arr ⋆ (var a) _) =
  coh Θ (arr (arr A₀ lu lu) (rwT 1 0 (F lu lv) (arr A₀ lu lv) lu (F lv lu))
                            (id2 (var 0) (var (vtx n)) lu))
      (wsub Γ a (path u))
  where
  n  = ∣ path u ∣
  Θ  = chainC n
  A₀ = arr ⋆ (var 0) (var (vtx n))
  lu = lift u 0
  lv = lift v 0
  F : Tm → Tm → Tm
  F s t = coh Θ (arr A₀ s t) (idS (len Θ))
fillInv Γ u v _ = u

------------------------------------------------------------------------
-- The law. ι j is the 3-cell e↓_j ; e↑_j ⇛ id for a selected edge j.

module Inv (Γ : Ctx) (D DR : Datum) (ι : Nat → Tm) where
  module F = Raw1 Γ D
  module G = Raw1 Γ DR
  module R = Raw1R Γ DR
  open F using (xm; xp; ep; cm; Aj; U; V; aE; bE; es; fillA; rq; lq; RW; Sq; ac; bc)

  fillInvA : Nat → Tm → Tm → Tm
  fillInvA j u v = fillInv Γ u v (Aj j)

  -- c⁻_j ◃ e↓ ; c⁻_j ◃ e↑ ⇛ id.
  θsq : Nat → Tm
  θsq j = v3L (xm 0) (xp (suc j)) (lq j (bE j)) (lq j (bE j)) P₀
            ((s₁ , tgt₁ [ σ₁ ]tm) ∷ (s₂ , src₃ [ σ₀ ]tm) ∷ (s₃ , id2 (xm 0) (xp (suc j)) (lq j (bE j))) ∷ [])
    where
    W₁ W₀ : Ctx
    W₀ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)
    W₁ = W₀ ▸ arr ⋆ (var 1) (var 3) ▸ arr (arr ⋆ (var 1) (var 3)) (var 4) (var 5)
            ▸ arr ⋆ (var 1) (var 3) ▸ arr (arr ⋆ (var 1) (var 3)) (var 5) (var 7)
    σ₁ σ₀ : Sub
    σ₁ = ⟨⟩ ,ₛ xm 0 ,ₛ xm j ,ₛ cm j ,ₛ xp (suc j) ,ₛ bE j ,ₛ aE j ,ₛ G.et j ,ₛ bE j ,ₛ F.et j
    σ₀ = ⟨⟩ ,ₛ xm 0 ,ₛ xm j ,ₛ cm j ,ₛ xp (suc j) ,ₛ bE j
    lqW : Tm → Tm
    lqW p = lwT 0 0 (var 2) (var 0) p (arr ⋆ (var 1) (var 3))
    lwW : Tm → Tm → Tm → Tm
    lwW δ s t = lwT 0 1 (var 2) (var 0) δ (arr (arr ⋆ (var 1) (var 3)) s t)
    src₁ tgt₁ src₃ tgt₃ : Tm
    src₁ = rwT 1 0 (lwW (var 6) (var 4) (var 5)) (arr (arr ⋆ (var 0) (var 3)) (lqW (var 4)) (lqW (var 5)))
                   (lqW (var 7)) (lwW (var 8) (var 5) (var 7))
    tgt₁ = lwT 0 1 (var 2) (var 0) (vcV (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
                   (arr (arr ⋆ (var 1) (var 3)) (var 4) (var 7))
    src₃ = lwT 0 1 (var 2) (var 0) (id2 (var 1) (var 3) (var 4)) (arr (arr ⋆ (var 1) (var 3)) (var 4) (var 4))
    tgt₃ = id2 (var 0) (var 3) (lqW (var 4))
    P₀ = src₁ [ σ₁ ]tm
    s₁ s₂ s₃ : Tm
    s₁ = coh W₁ (arr (arr (arr ⋆ (var 0) (var 3)) (lqW (var 4)) (lqW (var 7))) src₁ tgt₁) σ₁
    s₂ = lwT 0 2 (cm j) (xm 0) (ι j)
           (arr (arr (arr ⋆ (xm j) (xp (suc j))) (bE j) (bE j))
                (vcV (xm j) (xp (suc j)) (bE j) (aE j) (G.et j) (bE j) (F.et j))
                (id2 (xm j) (xp (suc j)) (bE j)))
    s₃ = coh W₀ (arr (arr (arr ⋆ (var 0) (var 3)) (lqW (var 4)) (lqW (var 4))) src₃ tgt₃) σ₀

  -- (H⁻ ▹ e⁺) ; (H ▹ e⁺) ⇛ id, from I : H⁻ ; H ⇛ id.
  θR : Nat → Tm → Tm → Tm → Tm
  θR j hr h I = v3L (xm 0) (xp (suc j)) (rq j (V j)) (rq j (V j)) P₀
                  ((r₁ , tgt₁ [ σ₂ ]tm) ∷ (r₂ , src₃ [ σ₃ ]tm) ∷ (r₃ , id2 (xm 0) (xp (suc j)) (rq j (V j))) ∷ [])
    where
    W₂ W₃ : Ctx
    W₂ = ε ▸ ⋆ ▸ ⋆ ▸ hT ▸ hT ▸ arr hT (var 2) (var 3) ▸ hT ▸ arr hT (var 3) (var 5)
           ▸ ⋆ ▸ arr ⋆ (var 1) (var 7)
    W₃ = ε ▸ ⋆ ▸ ⋆ ▸ hT ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)
    σ₂ σ₃ : Sub
    σ₂ = ⟨⟩ ,ₛ xm 0 ,ₛ xp j ,ₛ V j ,ₛ U j ,ₛ hr ,ₛ V j ,ₛ h ,ₛ xp (suc j) ,ₛ ep j
    σ₃ = ⟨⟩ ,ₛ xm 0 ,ₛ xp j ,ₛ V j ,ₛ xp (suc j) ,ₛ ep j
    rqW : Tm → Tm
    rqW f = rwT 0 0 f hT (var 7) (var 8)
    RWW : Tm → Tm → Tm → Tm
    RWW α s t = rwT 0 1 α (arr hT s t) (var 7) (var 8)
    src₁ tgt₁ src₃ tgt₃ : Tm
    src₁ = rwT 1 0 (RWW (var 4) (var 2) (var 3)) (arr (arr ⋆ (var 0) (var 7)) (rqW (var 2)) (rqW (var 3)))
                   (rqW (var 5)) (RWW (var 6) (var 3) (var 5))
    tgt₁ = RWW (vcR (var 0) (var 1) (var 2) (var 3) (var 5) (var 4) (var 6)) (var 2) (var 5)
    src₃ = rwT 0 1 (id2 (var 0) (var 1) (var 2)) (arr hT (var 2) (var 2)) (var 3) (var 4)
    tgt₃ = id2 (var 0) (var 3) (rwT 0 0 (var 2) hT (var 3) (var 4))
    P₀ = src₁ [ σ₂ ]tm
    r₁ r₂ r₃ : Tm
    r₁ = coh W₂ (arr (arr (arr ⋆ (var 0) (var 7)) (rqW (var 2)) (rqW (var 5))) src₁ tgt₁) σ₂
    r₂ = rwT 0 2 I (arr (arr (Aj j) (V j) (V j)) (vcR (xm 0) (xp j) (V j) (U j) (V j) hr h)
                        (id2 (xm 0) (xp j) (V j)))
           (xp (suc j)) (ep j)
    r₃ = coh W₃ (arr (arr (arr ⋆ (var 0) (var 3)) (rwT 0 0 (var 2) hT (var 3) (var 4))
                                                  (rwT 0 0 (var 2) hT (var 3) (var 4))) src₃ tgt₃) σ₃

  -- I_j : H⁻_j ; H_j ⇛ id_{V_j}.
  I : Nat → Tm
  I zero    = fillInvA 0 (V 0) (U 0)
  I (suc j) = stepI (es j)
    where
    x = xm 0
    y = xp (suc j)
    V' = V (suc j)
    U' = U (suc j)
    hr = R.HR j
    h  = F.H j
    Rh⁻ = RW j (V j) (U j) hr
    Rh  = RW j (U j) (V j) h
    θRj = θR j hr h (I j)
    stepI : Bool → Tm
    stepI true = lawOf L₁ L₂
      ((4 , fillInvA (suc j) (lq j (aE j)) U') ∷ (3 , θsq j) ∷
       (2 , fillInvA (suc j) (rq j (U j)) (lq j (bE j))) ∷ (1 , θRj) ∷
       (0 , fillInvA (suc j) V' (rq j (V j))) ∷ [])
      where
      L₁ L₂ : CL
      L₁ = cl x y V' ((fillA (suc j) V' (rq j (V j)) , rq j (V j)) ∷ (Rh⁻ , rq j (U j)) ∷
                      (fillA (suc j) (rq j (U j)) (lq j (bE j)) , lq j (bE j)) ∷
                      (R.SqR j , lq j (aE j)) ∷ (fillA (suc j) (lq j (aE j)) U' , U') ∷ [])
      L₂ = cl x y U' ((fillA (suc j) U' (lq j (aE j)) , lq j (aE j)) ∷ (Sq j , lq j (bE j)) ∷
                      (fillA (suc j) (lq j (bE j)) (rq j (U j)) , rq j (U j)) ∷ (Rh , rq j (V j)) ∷
                      (fillA (suc j) (rq j (V j)) V' , V') ∷ [])
    stepI false = lawOf L₁ L₂
      ((2 , fillInvA (suc j) (rq j (U j)) U') ∷ (1 , θRj) ∷
       (0 , fillInvA (suc j) V' (rq j (V j))) ∷ [])
      where
      L₁ L₂ : CL
      L₁ = cl x y V' ((fillA (suc j) V' (rq j (V j)) , rq j (V j)) ∷ (Rh⁻ , rq j (U j)) ∷
                      (fillA (suc j) (rq j (U j)) U' , U') ∷ [])
      L₂ = cl x y U' ((fillA (suc j) U' (rq j (U j)) , rq j (U j)) ∷ (Rh , rq j (V j)) ∷
                      (fillA (suc j) (rq j (V j)) V' , V') ∷ [])

  -- c↓ ; c↑ ⇛ id_{b_c}.
  top : Nat → Tm → Tm
  top m c = lawOf L₁ L₂
    ((2 , fillInvA m (U m) (ac m c)) ∷ (1 , I m) ∷ (0 , fillInvA m (bc m c) (V m)) ∷ [])
    where
    L₁ L₂ : CL
    L₁ = cl (xm 0) (xp m) (bc m c) ((fillA m (bc m c) (V m) , V m) ∷ (R.HR m , U m) ∷
                                    (fillA m (U m) (ac m c) , ac m c) ∷ [])
    L₂ = cl (xm 0) (xp m) (ac m c) ((fillA m (ac m c) (U m) , U m) ∷ (F.H m , V m) ∷
                                    (fillA m (V m) (bc m c) , bc m c) ∷ [])

------------------------------------------------------------------------
-- The generic data: DimOne's cylinder context, extended by e↓ and ι_e
-- for every selected edge (in order).

module Generic (Q : Ctx) (B : Ty) (Y : Sel) where
  Γ₀ : Ctx
  Γ₀ = Cyl.cylCtx K₀ Q Y

  D : Datum
  D = Cyl.gen K₀ Y

  m : Nat
  m = chainLen Q

  module F = Raw1 Γ₀ D

  -- the number of selected edges before edge j
  before : Nat → Nat
  before zero    = 0
  before (suc j) = before j + (if F.es j then 1 else 0)

  dnI ιI : Nat → Nat
  dnI j = cnt Y + (before j + before j)
  ιI j  = suc (dnI j)

  isEdge : Nat → Nat → Maybe Nat     -- the edge j with edge (suc j) = i, j < k
  isEdge i zero    = nothing
  isEdge i (suc k) = if i ==ℕ edge (suc k) then just k else isEdge i k

  thR : Nat → Tm
  thR i with isEdge i m
  ... | just j  = if F.es j then var (dnI j) else th D i
  ... | nothing = th D i

  DR : Datum
  DR = datum (mm D) (mp D) (sel D) thR

  module G = Raw1 Γ₀ DR

  ext : Nat → Ctx → Ctx
  ext zero    Γ = Γ
  ext (suc j) Γ = if F.es j then ext j Γ ▸ eTy ▸ ιTy else ext j Γ
    where
    eTy ιTy : Ty
    eTy = arr (arr ⋆ (F.xm j) (F.xp (suc j))) (F.bE j) (F.aE j)
    ιTy = arr (arr (arr ⋆ (F.xm j) (F.xp (suc j))) (F.bE j) (F.bE j))
              (vcV (F.xm j) (F.xp (suc j)) (F.bE j) (F.aE j) (var (dnI j)) (F.bE j) (F.et j))
              (id2 (F.xm j) (F.xp (suc j)) (F.bE j))

  invCtx : Ctx
  invCtx = ext m Γ₀

  ιv : Nat → Tm
  ιv j = var (ιI j)

  open Inv invCtx D DR ιv public using (top; I)

  c : Tm
  c = Cyl.cohId K₀ Q B

  invK : Tm
  invK = top m c

  -- The expected type: c↓ ; c↑ ⇛ id_{b_c}.
  invTy : Ty
  invTy = arr (arr (F.Aj m) (F.bc m c) (F.bc m c))
                   (vcR (F.xm 0) (F.xp m) (F.bc m c) (F.ac m c) (F.bc m c)
                        (Raw1R.fill1R invCtx DR m c) (Raw1.fill1 invCtx D m c))
              (id2 (F.xm 0) (F.xp m) (F.bc m c))
