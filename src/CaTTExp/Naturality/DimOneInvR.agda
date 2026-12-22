------------------------------------------------------------------------
-- The other inverse law of the dimension-1 naturality fillers (ledger
-- S79 (c″), the coh clause's second law).
--
-- CaTTExp.Naturality.DimOneInv builds c↓ ; c↑ ⇛ id_{b_c} from edge
-- laws e↓ ; e↑ ⇛ id_{b_e}. This module builds the mirror
--
--   c↑ ; c↓ ⇛ id_{a_c}
--
-- from edge laws ι′_e : e↑ ; e↓ ⇛ id_{a_e}, by the same induction with
-- the two halves of each list exchanged: I′_j : H_j ; H⁻_j ⇛ id_{U_j},
-- the middle pair cancelled repeatedly from the inside out (a fill pair
-- by a coherence, the squares by c⁻_j ◃ ι′_e, the whiskers by
-- I′_j ▹ e⁺), and at the top fill(a,U) ; H_m ; fill(V,b) ; fill(b,V) ;
-- H⁻_m ; fill(U,a) cancelled the same way. The list machinery (lawOf,
-- fillInv, v3L, …) is DimOneInv's, unchanged.
--
-- `invCtxR` is DimOne's cylinder context extended, for every selected
-- edge, by e↓ and ι′_e; over it `invKR` is the law for the generic
-- data; the examples type it with the certified pure checker
-- (CaTTExp.Naturality.DimOneInvRExamples). No typing proof is given.
------------------------------------------------------------------------
module CaTTExp.Naturality.DimOneInvR where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.DerivedBoundary
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.DimOne using (module Raw1; K₀; chainLen)
open import CaTTExp.Naturality.DimOneRev using (module Raw1R)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx; edge)
open import CaTTExp.Naturality.DimOneInv
  using (hT; id2; vcV; vcR; v3L; CL; cl; lawOf; fillInv)

-- ι′ j is the 3-cell e↑_j ; e↓_j ⇛ id for a selected edge j.
module InvR (Γ : Ctx) (D DR : Datum) (ι′ : Nat → Tm) where
  module F = Raw1 Γ D
  module G = Raw1 Γ DR
  module R = Raw1R Γ DR
  open F using (xm; xp; ep; cm; Aj; U; V; aE; bE; es; fillA; rq; lq; RW; Sq; ac; bc)

  fillInvA : Nat → Tm → Tm → Tm
  fillInvA j u v = fillInv Γ u v (Aj j)

  -- c⁻_j ◃ e↑ ; c⁻_j ◃ e↓ ⇛ id.
  θsq : Nat → Tm
  θsq j = v3L (xm 0) (xp (suc j)) (lq j (aE j)) (lq j (aE j)) P₀
            ((s₁ , tgt₁ [ σ₁ ]tm) ∷ (s₂ , src₃ [ σ₀ ]tm) ∷ (s₃ , id2 (xm 0) (xp (suc j)) (lq j (aE j))) ∷ [])
    where
    W₁ W₀ : Ctx
    W₀ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)
    W₁ = W₀ ▸ arr ⋆ (var 1) (var 3) ▸ arr (arr ⋆ (var 1) (var 3)) (var 4) (var 5)
            ▸ arr ⋆ (var 1) (var 3) ▸ arr (arr ⋆ (var 1) (var 3)) (var 5) (var 7)
    σ₁ σ₀ : Sub
    σ₁ = ⟨⟩ ,ₛ xm 0 ,ₛ xm j ,ₛ cm j ,ₛ xp (suc j) ,ₛ aE j ,ₛ bE j ,ₛ F.et j ,ₛ aE j ,ₛ G.et j
    σ₀ = ⟨⟩ ,ₛ xm 0 ,ₛ xm j ,ₛ cm j ,ₛ xp (suc j) ,ₛ aE j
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
    s₂ = lwT 0 2 (cm j) (xm 0) (ι′ j)
           (arr (arr (arr ⋆ (xm j) (xp (suc j))) (aE j) (aE j))
                (vcV (xm j) (xp (suc j)) (aE j) (bE j) (F.et j) (aE j) (G.et j))
                (id2 (xm j) (xp (suc j)) (aE j)))
    s₃ = coh W₀ (arr (arr (arr ⋆ (var 0) (var 3)) (lqW (var 4)) (lqW (var 4))) src₃ tgt₃) σ₀

  -- (H ▹ e⁺) ; (H⁻ ▹ e⁺) ⇛ id, from I′ : H ; H⁻ ⇛ id.
  θR : Nat → Tm → Tm → Tm → Tm
  θR j h hr I′ = v3L (xm 0) (xp (suc j)) (rq j (U j)) (rq j (U j)) P₀
                  ((r₁ , tgt₁ [ σ₂ ]tm) ∷ (r₂ , src₃ [ σ₃ ]tm) ∷ (r₃ , id2 (xm 0) (xp (suc j)) (rq j (U j))) ∷ [])
    where
    W₂ W₃ : Ctx
    W₂ = ε ▸ ⋆ ▸ ⋆ ▸ hT ▸ hT ▸ arr hT (var 2) (var 3) ▸ hT ▸ arr hT (var 3) (var 5)
           ▸ ⋆ ▸ arr ⋆ (var 1) (var 7)
    W₃ = ε ▸ ⋆ ▸ ⋆ ▸ hT ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)
    σ₂ σ₃ : Sub
    σ₂ = ⟨⟩ ,ₛ xm 0 ,ₛ xp j ,ₛ U j ,ₛ V j ,ₛ h ,ₛ U j ,ₛ hr ,ₛ xp (suc j) ,ₛ ep j
    σ₃ = ⟨⟩ ,ₛ xm 0 ,ₛ xp j ,ₛ U j ,ₛ xp (suc j) ,ₛ ep j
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
    r₂ = rwT 0 2 I′ (arr (arr (Aj j) (U j) (U j)) (vcR (xm 0) (xp j) (U j) (V j) (U j) h hr)
                        (id2 (xm 0) (xp j) (U j)))
           (xp (suc j)) (ep j)
    r₃ = coh W₃ (arr (arr (arr ⋆ (var 0) (var 3)) (rwT 0 0 (var 2) hT (var 3) (var 4))
                                                  (rwT 0 0 (var 2) hT (var 3) (var 4))) src₃ tgt₃) σ₃

  -- I′_j : H_j ; H⁻_j ⇛ id_{U_j}.
  I′ : Nat → Tm
  I′ zero    = fillInvA 0 (U 0) (V 0)
  I′ (suc j) = stepI (es j)
    where
    x = xm 0
    y = xp (suc j)
    V' = V (suc j)
    U' = U (suc j)
    hr = R.HR j
    h  = F.H j
    Rh⁻ = RW j (V j) (U j) hr
    Rh  = RW j (U j) (V j) h
    θRj = θR j h hr (I′ j)
    stepI : Bool → Tm
    stepI true = lawOf L₂ L₁
      ((4 , fillInvA (suc j) (rq j (V j)) V') ∷ (3 , θRj) ∷
       (2 , fillInvA (suc j) (lq j (bE j)) (rq j (U j))) ∷ (1 , θsq j) ∷
       (0 , fillInvA (suc j) U' (lq j (aE j))) ∷ [])
      where
      L₁ L₂ : CL
      L₁ = cl x y V' ((fillA (suc j) V' (rq j (V j)) , rq j (V j)) ∷ (Rh⁻ , rq j (U j)) ∷
                      (fillA (suc j) (rq j (U j)) (lq j (bE j)) , lq j (bE j)) ∷
                      (R.SqR j , lq j (aE j)) ∷ (fillA (suc j) (lq j (aE j)) U' , U') ∷ [])
      L₂ = cl x y U' ((fillA (suc j) U' (lq j (aE j)) , lq j (aE j)) ∷ (Sq j , lq j (bE j)) ∷
                      (fillA (suc j) (lq j (bE j)) (rq j (U j)) , rq j (U j)) ∷ (Rh , rq j (V j)) ∷
                      (fillA (suc j) (rq j (V j)) V' , V') ∷ [])
    stepI false = lawOf L₂ L₁
      ((2 , fillInvA (suc j) (rq j (V j)) V') ∷ (1 , θRj) ∷
       (0 , fillInvA (suc j) U' (rq j (U j))) ∷ [])
      where
      L₁ L₂ : CL
      L₁ = cl x y V' ((fillA (suc j) V' (rq j (V j)) , rq j (V j)) ∷ (Rh⁻ , rq j (U j)) ∷
                      (fillA (suc j) (rq j (U j)) U' , U') ∷ [])
      L₂ = cl x y U' ((fillA (suc j) U' (rq j (U j)) , rq j (U j)) ∷ (Rh , rq j (V j)) ∷
                      (fillA (suc j) (rq j (V j)) V' , V') ∷ [])

  -- c↑ ; c↓ ⇛ id_{a_c}.
  top : Nat → Tm → Tm
  top m c = lawOf L₂ L₁
    ((2 , fillInvA m (V m) (bc m c)) ∷ (1 , I′ m) ∷ (0 , fillInvA m (ac m c) (U m)) ∷ [])
    where
    L₁ L₂ : CL
    L₁ = cl (xm 0) (xp m) (bc m c) ((fillA m (bc m c) (V m) , V m) ∷ (R.HR m , U m) ∷
                                    (fillA m (U m) (ac m c) , ac m c) ∷ [])
    L₂ = cl (xm 0) (xp m) (ac m c) ((fillA m (ac m c) (U m) , U m) ∷ (F.H m , V m) ∷
                                    (fillA m (V m) (bc m c) , bc m c) ∷ [])

------------------------------------------------------------------------
-- The generic data: DimOne's cylinder context, extended by e↓ and ι′_e
-- for every selected edge (in order).

module GenericR (Q : Ctx) (B : Ty) (Y : Sel) where
  Γ₀ : Ctx
  Γ₀ = Cyl.cylCtx K₀ Q Y

  D : Datum
  D = Cyl.gen K₀ Y

  m : Nat
  m = chainLen Q

  module F = Raw1 Γ₀ D

  before : Nat → Nat
  before zero    = 0
  before (suc j) = before j + (if F.es j then 1 else 0)

  dnI ιI : Nat → Nat
  dnI j = cnt Y + (before j + before j)
  ιI j  = suc (dnI j)

  isEdge : Nat → Nat → Maybe Nat
  isEdge i zero    = nothing
  isEdge i (suc k) = if i ==ℕ edge (suc k) then just k else isEdge i k

  thR : Nat → Tm
  thR i with isEdge i m
  ... | just j  = if F.es j then var (dnI j) else th D i
  ... | nothing = th D i

  DR : Datum
  DR = datum (mm D) (mp D) (sel D) thR

  ext : Nat → Ctx → Ctx
  ext zero    Γ = Γ
  ext (suc j) Γ = if F.es j then ext j Γ ▸ eTy ▸ ιTy else ext j Γ
    where
    eTy ιTy : Ty
    eTy = arr (arr ⋆ (F.xm j) (F.xp (suc j))) (F.bE j) (F.aE j)
    ιTy = arr (arr (arr ⋆ (F.xm j) (F.xp (suc j))) (F.aE j) (F.aE j))
              (vcV (F.xm j) (F.xp (suc j)) (F.aE j) (F.bE j) (F.et j) (F.aE j) (var (dnI j)))
              (id2 (F.xm j) (F.xp (suc j)) (F.aE j))

  invCtxR : Ctx
  invCtxR = ext m Γ₀

  ιv : Nat → Tm
  ιv j = var (ιI j)

  open InvR invCtxR D DR ιv public using (top; I′)

  c : Tm
  c = Cyl.cohId K₀ Q B

  invKR : Tm
  invKR = top m c

  -- The expected type: c↑ ; c↓ ⇛ id_{a_c}.
  invTyR : Ty
  invTyR = arr (arr (F.Aj m) (F.ac m c) (F.ac m c))
                   (vcR (F.xm 0) (F.xp m) (F.ac m c) (F.bc m c) (F.ac m c)
                        (Raw1.fill1 invCtxR D m c) (Raw1R.fill1R invCtxR DR m c))
              (id2 (F.xm 0) (F.xp m) (F.ac m c))
