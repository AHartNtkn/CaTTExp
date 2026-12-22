-- Tests meant to break (SLOT-coh) (notes/archive/reviews/slot-coherence-check-2026-12-22.md).
-- Run from the repository root:
--   agda -i src -i tools/researcher-checks/slot-coh-2026-12-22 \
--     tools/researcher-checks/slot-coh-2026-12-22/Brk.agda
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; pt)
open import CaTTExp.Binder.BrepMM using (MF; old; lst; act; rsd; dz; rLam; rBeta; Shape)
open import CaTTExp.Binder.BrepMMSlot
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module Brk where

data NK : Set where
  ⊤c : NK

base : SBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK SF as Syntax

𝕊 = slotSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open SlotConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape

open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
import CaTTExp.Binder.CheckWith as CW
module V = CW 𝕊 cattSide varMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = V.infer Γ t >>= λ r → just (fst r)

open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy

-- p then q, 2-cells x ⇒ y ⇒ z between maps P → Q.
vc : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vc P Q x y z p q = Cy.rwT 1 0 p (arr (arr ⋆ P Q) x y) z q


b0 : Nat → Tm
b0 = bvar 0
idt : Tm → Tm
idt X = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X)
-- The side condition alone.
ps : Ctx → Bool
ps Tel = slotSide pc 0 Tel
bv : Nat → Sub
bv zero = ⟨⟩
bv (suc n) = bv n ,ₛ bvar 0 n
el : ∀ {a}{X : Set a} → Maybe X → Bool
el (just _) = true
el nothing = false
-- typed in the outer context with the same entries, arguments var 0..n-1
vs : Nat → Sub
vs zero = ⟨⟩
vs (suc n) = vs n ,ₛ var n

-- P1: (L U V W R ; m : <U,V> -> W): <L,1_<U,V>,R> ; <L,m,R>  =  <L,m,R>  (flat source)
L U V W R m UV : Tm
L = b0 0 ; U = b0 1 ; V = b0 2 ; W = b0 3 ; R = b0 4 ; m = b0 5
UV = lstT (U ∷ V ∷ [])
P1 G1 : Ctx
P1 = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ UV W
G1 = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 1 ∷ var 2 ∷ [])) (var 3)
s1 t1 : Tm
s1 = cmp (lstT (L ∷ U ∷ V ∷ R ∷ [])) (lstT (L ∷ UV ∷ R ∷ [])) (lstT (L ∷ W ∷ R ∷ []))
       (actT (L ∷ []) (U ∷ V ∷ []) UV (R ∷ []) (idt UV)) (actT (L ∷ []) (UV ∷ []) W (R ∷ []) m)
t1 = actT (L ∷ []) (U ∷ V ∷ []) W (R ∷ []) m
A1 : Ty
A1 = arr (arr ⋆ (lstT (L ∷ U ∷ V ∷ R ∷ [])) (lstT (L ∷ W ∷ R ∷ []))) s1 t1

-- P2: nullary a b : <> -> x ; both orders of a|b, and the braiding b|a
x a b xx e0 : Tm
x = b0 0 ; a = b0 1 ; b = b0 2 ; e0 = lstT [] ; xx = lstT (x ∷ x ∷ [])
P2 G2 : Ctx
P2 = ε ▸ ⋆ ▸ arr ⋆ e0 x ▸ arr ⋆ e0 x
G2 = ε ▸ ⋆ ▸ arr ⋆ e0 (var 0) ▸ arr ⋆ e0 (var 0)
ab ab' ba : Tm
ab  = cmp e0 x xx a (actT (x ∷ []) [] x [] b)
ab' = cmp e0 x xx b (actT [] [] x (x ∷ []) a)
ba  = cmp e0 x xx b (actT (x ∷ []) [] x [] a)
H2 : Tm → Tm → Ty
H2 s u = arr (arr ⋆ e0 xx) s u

-- P3: a loop h : x -> x and k : x -> x : h;k vs k;h ; (h;h);h vs h;(h;h)
h k : Tm
h = b0 1 ; k = b0 2
P3 G3 : Ctx
P3 = ε ▸ ⋆ ▸ arr ⋆ x x ▸ arr ⋆ x x
G3 = ε ▸ ⋆ ▸ arr ⋆ (var 0) (var 0) ▸ arr ⋆ (var 0) (var 0)
c3 : Tm → Tm → Tm
c3 = cmp x x x
P3' : Ctx
P3' = ε ▸ ⋆ ▸ arr ⋆ x x
H3 : Tm → Tm → Ty
H3 s u = arr (arr ⋆ x x) s u

-- P4: the slot action on a slot law, <E, nest, F>: refused as a head in A
module NF = Nest 1 0 1 0 0
nT : Tm
nT = slotCohT NF.arity (NF.resTy true) (bv 6)
E' F' : Tm
E' = b0 6 ; F' = b0 7
P4 : Ctx
P4 = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (b0 1) (b0 2) ▸ arr ⋆ (b0 2) (b0 3) ▸ ⋆
i4 : Tm → Tm
i4 f = actT (E' ∷ []) (b0 0 ∷ b0 1 ∷ []) (lstT (b0 0 ∷ b0 3 ∷ [])) [] f
q4 : Tm
q4 = cellActT (E' ∷ []) (b0 0 ∷ b0 1 ∷ []) (lstT (b0 0 ∷ b0 3 ∷ [])) [] 1 (⟨⟩ ,ₛ NF.lhs ,ₛ NF.rhs ,ₛ nT)
B4 : Ty
B4 = arr (arr ⋆ (lstT (E' ∷ b0 0 ∷ b0 1 ∷ [])) (lstT (E' ∷ lstT (b0 0 ∷ b0 3 ∷ []) ∷ []))) (i4 NF.lhs) (i4 NF.rhs)
low4 : Bool
low4 = ps (P4 ▸ B4)
hi4 : Bool
hi4 = ps (P4 ▸ arr B4 q4 q4)

-- P5: a cell entry; a one-dimensional type; marked node
P5 : Ctx
P5 = ε ▸ ⋆ ▸ arr ⋆ x x ▸ arr ⋆ x x ▸ arr (arr ⋆ x x) (b0 1) (b0 2)

results : List Bool
results =
  ps (P1 ▸ A1) ∷ el (tyOf G1 (slotCohT P1 A1 (vs 6))) ∷
  ps (P2 ▸ H2 ab ab') ∷ el (tyOf G2 (slotCohT P2 (H2 ab ab') (vs 3))) ∷ ps (P2 ▸ H2 ab ba) ∷
  ps (P3 ▸ H3 (c3 h k) (c3 k h)) ∷ ps (P3' ▸ H3 (c3 (c3 h h) h) (c3 h (c3 h h))) ∷ ps (P3' ▸ H3 h (c3 h h)) ∷
  low4 ∷ hi4 ∷
  ps (P5 ▸ H3 h h) ∷ ps (P5 ▸ H3 h k) ∷ ps (P3' ▸ arr ⋆ x x) ∷ []

--          P1:side,type  P2:ok,type,braid  P3:h;k/k;h, assoc, h/h;h  P4: low, sc head  P5: cell, cell, dim 1
expected : results ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []
expected = refl

-- Controls: the refused types are well typed, so the side condition refuses them.
Γh : Ctx
Γh = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 2) (var 3) ▸ ⋆
nTv : Tm
nTv = slotCohT NF.arity (NF.resTy true) (vs 6)
bdry : Maybe (Tm × Tm)
bdry with tyOf Γh nTv
... | just (arr _ l r) = just (l , r)
... | _ = nothing
q4v : Bool
q4v with bdry
... | nothing = false
... | just (l , r) = el (tyOf Γh (cellActT (var 6 ∷ []) (var 0 ∷ var 1 ∷ []) (lstT (var 0 ∷ var 3 ∷ [])) [] 1 (⟨⟩ ,ₛ l ,ₛ r ,ₛ nTv)))
-- with R nonempty the unmarked slot law is refused by the action itself
q4r : Bool
q4r with bdry
... | nothing = false
... | just (l , r) = el (tyOf Γh (cellActT [] (var 0 ∷ var 1 ∷ []) (lstT (var 0 ∷ var 3 ∷ [])) (var 6 ∷ []) 1 (⟨⟩ ,ₛ l ,ₛ r ,ₛ nTv)))
ctl : el (tyOf Γh nTv) ∷ q4v ∷ q4r ∷ [] ≡ true ∷ true ∷ false ∷ []
ctl = refl
baΓ : Tm
baΓ = cmp (lstT []) (var 0) (lstT (var 0 ∷ var 0 ∷ [])) (var 2) (actT (var 0 ∷ []) [] (var 0) [] (var 1))
ctl2 : el (tyOf G2 baΓ) ≡ true
ctl2 = refl
