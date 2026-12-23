------------------------------------------------------------------------
-- The augmentation as a shape map, and the projections of a tensor
-- (ledger E16, increment 4).
--
-- `bang T : ShapeMap T pointS` sends each generator of degree 0 to the
-- point and every other generator to 0, so on chains it is the
-- augmentation, c ↦ ε(c)·pt (`bang-f`). ChainQ is ε∂⁺ = ε∂⁻ on
-- generators: both are 0 in degree 0 (no boundary) and in degrees ≥ 2
-- (boundaries in degree ≥ 1), and equal in degree 1 by Hyp.aug1.
--
-- The projections of a tensor (Steiner's ν(K ⊗ L) → ν(K), ν(L)):
--   projL S T = ρ⁻¹ ∘ (id ⊗ bang) : S ⊗ T → S,  u ⊗ v ↦ ε(v)·u  (`projL-f`)
--   projR S T = λ⁻¹ ∘ (bang ⊗ id) : S ⊗ T → T,  u ⊗ v ↦ ε(u)·v  (`projR-f`)
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Bang where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.Generation using (Hyp; dP; dM)
open import CaTTExp.Strict.BasisCheck using (mapV; at-map; ⊙-0c; zipV; at-zip; degFix)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Cylinder using (lin-units)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit)
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Compose
open import CaTTExp.Strict.GrayTensor.Inverses using (module LeftInv; module RightInv; module InvFun; hd)
open import CaTTExp.Strict.GrayTensor.Functor using (module TF; comp-f)

private
  ind0 : Nat → Nat
  ind0 g = if g ==ℕ 0 then 1 else 0

  ⊙-single : ∀ k a → k ⊙ (a ∷ []) ≡ (k * a) ∷ []
  ⊙-single zero    a = refl
  ⊙-single (suc k) a = cong ((a ∷ []) +c_) (⊙-single k a)

  ind-mul : ∀ k g → k * ind0 g ≡ (if g ==ℕ 0 then k else 0)
  ind-mul k zero    = *1 k
    where
    *1 : ∀ k → k * 1 ≡ k
    *1 zero    = refl
    *1 (suc k) = cong suc (*1 k)
  ind-mul k (suc g) = *0 k
    where
    *0 : ∀ k → k * 0 ≡ 0
    *0 zero    = refl
    *0 (suc k) = *0 k

  augm-prj : ∀ {m} j (gs : Vec Nat m) c → augm gs (prj (suc j) gs c) ≡ 0
  augm-prj j []             []      = refl
  augm-prj j (zero  ∷ gs)   (k ∷ c) = augm-prj j gs c
  augm-prj j (suc g ∷ gs)   (k ∷ c) = augm-prj j gs c

  augm-deg : ∀ {m} j (gs : Vec Nat m) c → prj (suc j) gs c ≡ c → augm gs c ≡ 0
  augm-deg j gs c e = trans (cong (augm gs) (sym e)) (augm-prj j gs c)

  zero-bd : ∀ {P} (D : Basis P) (bs : Vec (Vec Nat P) P) → zipV (degFix D) (Basis.gdeg D) bs ≡ bs →
            ∀ k → at 0 (Basis.gdeg D) k ≡ 0 → at 0c bs k ≡ 0c
  zero-bd D bs E k e =
    trans (cong (λ v → at 0c v k) (sym E))
      (trans (at-zip (degFix D) 0 0c 0c refl (Basis.gdeg D) bs k) (cong (λ g → degFix D g (at 0c bs k)) e))

  augm-0c : ∀ {m} (gs : Vec Nat m) → augm gs 0c ≡ 0
  augm-0c []       = refl
  augm-0c (zero  ∷ gs) = augm-0c gs
  augm-0c (suc g ∷ gs) = augm-0c gs

------------------------------------------------------------------------
-- The augmentation map.

module BangM (T : Shape) where
  private
    module T = Shape T
    gs = Basis.gdeg T.B
    bp = Basis.bplus T.B
    bm = Basis.bminus T.B

  Qb : Vec (Chn 1) T.N
  Qb = mapV (λ g → ind0 g ∷ []) gs

  lin-Qb : ∀ {m} (hs : Vec Nat m) c → lin c (mapV (λ g → ind0 g ∷ []) hs) ≡ augm hs c ∷ []
  lin-Qb []       []      = refl
  lin-Qb (h ∷ hs) (k ∷ c) =
    trans (cong₂ _+c_ (trans (⊙-single k (ind0 h)) (cong (_∷ []) (ind-mul k h))) (lin-Qb hs c)) refl

  at-irr : ∀ {A : Set} {m} (d d′ : A) (xs : Vec A m) i → i < m → at d xs i ≡ at d′ xs i
  at-irr d d′ (x ∷ xs) zero    _       = refl
  at-irr d d′ (x ∷ xs) (suc i) (s≤s l) = at-irr d d′ xs i l

  at-Qb : ∀ i → i < T.N → at 0c Qb i ≡ ind0 (at 0 gs i) ∷ []
  at-Qb i l = trans (at-map (λ g → ind0 g ∷ []) 1 0c refl gs i) (cong (λ g → ind0 g ∷ []) (at-irr 1 0 gs i l))

  pt0 : ∀ (w : Chn 1) → lin w (Basis.bplus (Shape.B pointS)) ≡ 0c
  pt0 (a ∷ []) = cong (_+c 0c) (⊙-0c a)
  pt0′ : ∀ (w : Chn 1) → lin w (Basis.bminus (Shape.B pointS)) ≡ 0c
  pt0′ (a ∷ []) = cong (_+c 0c) (⊙-0c a)

  -- ε∂⁺ = ε∂⁻ on generators
  aug-bd : ∀ i → i < T.N → augm gs (at 0c bp i) ≡ augm gs (at 0c bm i)
  aug-bd i l = go (at 0 gs i) refl
    where
    open Hyp T.H
    ui : ∀ g → at 0 gs i ≡ g → prj g gs (unit i) ≡ unit i
    ui g e = prj-unit gs i g l e
    go : ∀ g → at 0 gs i ≡ g → augm gs (at 0c bp i) ≡ augm gs (at 0c bm i)
    go zero e = trans (cong (augm gs) (zero-bd T.B bp T.dgp i e))
                  (sym (cong (augm gs) (zero-bd T.B bm T.dgm i e)))
    go (suc zero) e =
      trans (cong (augm gs) (sym (lin-unit i l bp)))
        (trans (aug1 (unit i) (ui 1 e)) (cong (augm gs) (lin-unit i l bm)))
    go (suc (suc j)) e =
      trans (cong (augm gs) (sym (lin-unit i l bp)))
        (trans (augm-deg j gs _ (deg-dp (suc j) (unit i) (ui (suc (suc j)) e)))
          (sym (trans (cong (augm gs) (sym (lin-unit i l bm)))
                      (augm-deg j gs _ (deg-dm (suc j) (unit i) (ui (suc (suc j)) e))))))

  ch : LinHom.ChainQ T.B (Shape.B pointS) Qb
  ch i l =
    trans (cong₂ _+c_ (lin-Qb gs (at 0c bp i)) (pt0′ (at 0c Qb i)))
      (trans (cong (λ a → (a ∷ []) +c 0c) (aug-bd i l))
             (sym (cong₂ _+c_ (lin-Qb gs (at 0c bm i)) (pt0 (at 0c Qb i)))))

  dq : LinHom.DegQ T.B (Shape.B pointS) Qb
  dq i l = trans (cong (prj (at 0 gs i) (0 ∷ [])) (at-Qb i l)) (trans (d (at 0 gs i)) (sym (at-Qb i l)))
    where
    d : ∀ g → prj g (0 ∷ []) (ind0 g ∷ []) ≡ ind0 g ∷ []
    d zero    = refl
    d (suc g) = refl

  aq : LinHom.AugQ T.B (Shape.B pointS) Qb
  aq i l = trans (cong (augm (0 ∷ [])) (at-Qb i l)) (a (at 0 gs i))
    where
    a : ∀ g → augm (0 ∷ []) (ind0 g ∷ []) ≡ (if g ==ℕ 0 then 1 else 0)
    a zero    = refl
    a (suc g) = refl

bang : ∀ T → ShapeMap T pointS
ShapeMap.Q  (bang T) = BangM.Qb T
ShapeMap.ch (bang T) = BangM.ch T
ShapeMap.dq (bang T) = BangM.dq T
ShapeMap.aq (bang T) = BangM.aq T

bang-f : ∀ T (c : Chn (Shape.N T)) → MapFacts.f {T} {pointS} (bang T) c ≡ augm (Basis.gdeg (Shape.B T)) c ∷ []
bang-f T c = BangM.lin-Qb T (Basis.gdeg (Shape.B T)) c

------------------------------------------------------------------------
-- Projections of a tensor.

projL : ∀ S T → ShapeMap (S ⊗S T) S
projL S T = _∘M_ {S ⊗S T} {S ⊗S pointS} {S} (RightInv.runitInv S) (_⊗M_ {S} {S} {T} {pointS} (idM S) (bang T))

projR : ∀ S T → ShapeMap (S ⊗S T) T
projR S T = _∘M_ {S ⊗S T} {pointS ⊗S T} {T} (LeftInv.lunitInv T) (_⊗M_ {S} {pointS} {T} {T} (bang S) (idM T))

private
  map-col : ∀ {m} (u : Vec Nat m) a → mapV hd (outer u (a ∷ [])) ≡ mapV (λ x → x * a) u
  map-col []      a = refl
  map-col (x ∷ u) a = cong₂ _∷_ (cong hd (⊙-single x a)) (map-col u a)

projL-f : ∀ S T (u : Chn (Shape.N S)) (v : Chn (Shape.N T)) →
          MapFacts.f {S ⊗S T} {S} (projL S T) (flatA (Basis.gdeg (Shape.B S)) (outer u v))
          ≡ mapV (λ x → x * augm (Basis.gdeg (Shape.B T)) v) u
projL-f S T u v =
  trans (comp-f {S ⊗S T} {S ⊗S pointS} {S} (RightInv.runitInv S) (_⊗M_ {S} {S} {T} {pointS} (idM S) (bang T)) (flatA gB (outer u v)))
    (trans (cong (MapFacts.f {S ⊗S pointS} {S} (RightInv.runitInv S))
                 (trans (TF.f⊗-outer {S} {S} {T} {pointS} (idM S) (bang T) u v)
                        (cong₂ (λ a b → flatA gB (outer a b)) (lin-units u) (bang-f T v))))
      (trans (InvFun.linψ (Right.runitM S) (RightInv.ru⁻ S) (RightInv.gf S) (RightInv.fg S) (flatA gB (outer u (augm (Basis.gdeg (Shape.B T)) v ∷ []))))
        (trans (cong (mapV hd) (unflat-flat gB (outer u (augm (Basis.gdeg (Shape.B T)) v ∷ []))))
               (map-col u (augm (Basis.gdeg (Shape.B T)) v)))))
  where gB = Basis.gdeg (Shape.B S)

projR-f : ∀ S T (u : Chn (Shape.N S)) (v : Chn (Shape.N T)) →
          MapFacts.f {S ⊗S T} {T} (projR S T) (flatA (Basis.gdeg (Shape.B S)) (outer u v))
          ≡ augm (Basis.gdeg (Shape.B S)) u ⊙ v
projR-f S T u v =
  trans (comp-f {S ⊗S T} {pointS ⊗S T} {T} (LeftInv.lunitInv T) (_⊗M_ {S} {pointS} {T} {T} (bang S) (idM T)) (flatA (Basis.gdeg (Shape.B S)) (outer u v)))
    (trans (cong (MapFacts.f {pointS ⊗S T} {T} (LeftInv.lunitInv T))
                 (trans (TF.f⊗-outer {S} {pointS} {T} {T} (bang S) (idM T) u v)
                        (cong₂ (λ a b → flatA gpt (outer a b)) (bang-f S u) (lin-units v))))
      (trans (InvFun.linψ (Left.lunitM T) (LeftInv.lu⁻ T) (LeftInv.gf T) (LeftInv.fg T) (flatA gpt (outer (augm (Basis.gdeg (Shape.B S)) u ∷ []) v)))
             (cong hd (unflat-flat gpt (outer (augm (Basis.gdeg (Shape.B S)) u ∷ []) v)))))
  where gpt = Basis.gdeg (Shape.B pointS)
