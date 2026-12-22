------------------------------------------------------------------------
-- Shapes: finite ordered unital Steiner bases with their degree
-- conditions, closed under the Gray tensor (ledger E16, increment 1;
-- notes/archive/gray-tensor-agda.md).
--
-- A shape is a finite basis B (CaTTExp.Strict.FreeADC) with
--   * `Hyp B` (CaTTExp.Strict.Generation: ∂∂ = 0, degrees, the order
--     "negative faces before, positive faces after", augmentation,
--     unitality: Steiner 2004 Def. 3.4–3.6 in the ordered form),
--   * `DegP B`, `DegM B` (CaTTExp.Strict.BasisCheck: ∂^± of a generator
--     sits in degree deg − 1, and is zero in degree 0), and
--   * a length `len` bounding every degree (deg < len): ν(K) is taken as
--     CaTTExp.Strict.Nu.nu K len, whose cells are tables of length
--     len + 1 (cells of dimension ≤ len). Every cell of ν(K) is one
--     because the rows at or above len are zero (argued, not formalized).
--
-- `_⊗S_` is the Gray tensor of shapes: the layout B⊗ of
-- CaTTExp.Strict.TensorBasis (Steiner 2004 §7, the Leibniz rule
-- ∂(k ⊗ l) = ∂k ⊗ l + (−1)^{deg k} k ⊗ ∂l), with `Hyp` from
-- CaTTExp.Strict.TensorUnit.Hyp⊗ and length len K + len L. New here:
-- `DegP`/`DegM` of B⊗ (`dgp⊗`, `dgm⊗`), from the degree statement of
-- `TensorHyp` and `deg0⊗` (∂ of a generator k ⊗ l of degree 0 is
-- zero), through the general converse `deg-to` of BasisCheck.deg-from.
-- So shapes are closed under ⊗, with no hypothesis beyond the shapes.
--
-- Every ordered globular presentation (CaTTExp.Strict.GlobBasis.GData),
-- in particular every Batanin tree (`treeG`), is a shape (`globS`), so
-- Θ is contained in the shapes; `pointS` is λD⁰. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Shape where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans; ≤-suc)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit; module Atom)
open import CaTTExp.Strict.Generation using (Hyp; dP; dM; at0)
open import CaTTExp.Strict.BasisCheck using (DegP; DegM; degFix; at-zip; zipV)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.TensorUnit using (module TensorUnit)
open import CaTTExp.Strict.GlobBasis using (GData; module GB; vextV)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.Cylinder using (even)

------------------------------------------------------------------------
-- Small facts about unit vectors.

private
  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  lin-unit : ∀ {M m} i → i < m → (vs : Vec (Vec Nat M) m) → lin (unit {m} i) vs ≡ at 0c vs i
  lin-unit {M} {suc m} zero    _       (v ∷ vs) =
    trans (cong₂ _+c_ (trans (+c-comm v 0c) (+c-id v)) (lin-0 vs)) (trans (+c-comm v 0c) (+c-id v))
  lin-unit {M} {suc m} (suc i) (s≤s l) (v ∷ vs) = trans (+c-id (lin (unit {m} i) vs)) (lin-unit i l vs)

  prj-unit : ∀ {m} (gs : Vec Nat m) k j → k < m → at 0 gs k ≡ j → prj j gs (unit k) ≡ unit k
  prj-unit (g ∷ gs) zero    j _       e rewrite e | ==-refl′ j = cong (1 ∷_) (prj-0 j gs)
  prj-unit (g ∷ gs) (suc k) j (s≤s l) e = cong₂ _∷_ (if-z (g ==ℕ j)) (prj-unit gs k j l e)
    where
    if-z : ∀ b → (if b then 0 else 0) ≡ 0
    if-z true  = refl
    if-z false = refl

  +-0ˡ : ∀ {a b} → a + b ≡ 0 → a ≡ 0
  +-0ˡ {zero}  _ = refl
  +-0ˡ {suc a} ()

  +-0ʳ : ∀ {a b} → a + b ≡ 0 → b ≡ 0
  +-0ʳ {zero}  e = e
  +-0ʳ {suc a} ()

------------------------------------------------------------------------
-- The converse of BasisCheck.deg-from: the degree statement of `Hyp`
-- for a vector of boundaries, plus "zero in degree 0", gives DegP/DegM.

module _ {N : Nat} (B : Basis N) where
  open Basis B

  deg-to : (bs : Vec (Vec Nat N) N) →
           (∀ j c → prj (suc j) gdeg c ≡ c → prj j gdeg (lin c bs) ≡ lin c bs) →
           (∀ i → i < N → at 0 gdeg i ≡ 0 → at 0c bs i ≡ 0c) →
           zipV (degFix B) gdeg bs ≡ bs
  deg-to bs dg d0 = vextV 0c _ _ λ i l →
    trans (at-zip (degFix B) 0 0c 0c refl gdeg bs i) (go i l)
    where
    go : ∀ i → i < N → degFix B (at 0 gdeg i) (at 0c bs i) ≡ at 0c bs i
    go i l with at 0 gdeg i in e
    ... | zero  = sym (d0 i l e)
    ... | suc j =
      trans (cong (prj j gdeg) (sym (lin-unit i l bs)))
        (trans (dg j (unit i) (prj-unit gdeg i (suc j) l e)) (lin-unit i l bs))

------------------------------------------------------------------------
-- DegP and DegM of the tensor basis.

module TensorDeg0 {N M : Nat} (B : Basis N) (C : Basis M) (HB : Hyp B) (HC : Hyp C)
                  (dgpB : DegP B) (dgmB : DegM B) (dgpC : DegP C) (dgmC : DegM C) where
  open Tensor B C
  open TensorHyp B C HB HC dgpB dgmB dgpC dgmC
  open TensorOrd B C HB HC using (gen⊗)
  private
    module B = Basis B
    module C = Basis C
    gK = B.gdeg
    gL = C.gdeg

    -- a degree-0 generator has zero boundaries, from DegP/DegM
    zero-bd : ∀ {P} (D : Basis P) (bs : Vec (Vec Nat P) P) → zipV (degFix D) (Basis.gdeg D) bs ≡ bs →
              ∀ k → at 0 (Basis.gdeg D) k ≡ 0 → at 0c bs k ≡ 0c
    zero-bd D bs E k e =
      trans (cong (λ v → at 0c v k) (sym E))
        (trans (at-zip (degFix D) 0 0c 0c refl (Basis.gdeg D) bs k) (cong (λ g → degFix D g (at 0c bs k)) e))

    bK0 : ∀ β k → k < N → at 0 gK k ≡ 0 → lin (unit {N} k) (bK β) ≡ 0c
    bK0 true  k kN e = trans (lin-unit k kN B.bplus)  (zero-bd B B.bplus dgpB k e)
    bK0 false k kN e = trans (lin-unit k kN B.bminus) (zero-bd B B.bminus dgmB k e)

    bL0 : ∀ γ l → l < M → at 0 gL l ≡ 0 → lin (unit {M} l) (bL γ) ≡ 0c
    bL0 true  l lM e = trans (lin-unit l lM C.bplus)  (zero-bd C C.bplus dgpC l e)
    bL0 false l lM e = trans (lin-unit l lM C.bminus) (zero-bd C C.bminus dgmC l e)

    -- the only nonzero entry of unit k is at k, of even degree
    par : ∀ k → at 0 gK k ≡ 0 → ∀ k′ → at 0 (unit {N} k) k′ ≡ 0 ⊎ even (at 0 gK k′) ≡ not false
    par k e k′ = go {N} k k′ gK e
      where
      go : ∀ {m} k k′ (gs : Vec Nat m) → at 0 gs k ≡ 0 → at 0 (unit {m} k) k′ ≡ 0 ⊎ even (at 0 gs k′) ≡ true
      go {zero}  k       k′       []       _ = inj₁ refl
      go {suc m} zero    zero     (g ∷ gs) e = inj₂ (cong even e)
      go {suc m} zero    (suc k′) (g ∷ gs) e = inj₁ (at-0c′ {m} k′)
        where
        at-0c′ : ∀ {m} d → at 0 (0c {m}) d ≡ 0
        at-0c′ {zero}  d       = refl
        at-0c′ {suc m} zero    = refl
        at-0c′ {suc m} (suc d) = at-0c′ {m} d
      go {suc m} (suc k) zero     (g ∷ gs) e = inj₁ refl
      go {suc m} (suc k) (suc k′) (g ∷ gs) e = go {m} k k′ gs e

    D-gen0 : ∀ α k l → k < N → l < M → at 0 gK k ≡ 0 → at 0 gL l ≡ 0 →
             D α (outer (unit {N} k) (unit {M} l)) ≡ 0m
    D-gen0 α k l kN lM ek el =
      trans (cong₂ _+m_
               (trans (osum-outer (bK α) (unit k) (unit l)) (trans (cong (λ f → outer f (unit l)) (bK0 α k kN ek)) (outer-0l (unit l))))
               (trans (outer-row gK bL α (unit k) (unit l) false (par k ek))
                      (trans (cong (outer (unit k)) (bL0 (sg false (not α)) l lM el)) (outer-0r (unit k)))))
            (+m-id 0m)

  deg0⊗ : ∀ α i → i < N * M → at 0 gdeg⊗ i ≡ 0 → lin (unit {N * M} i) (flatA gK (fam α)) ≡ 0c
  deg0⊗ α i iNM e with gen⊗ i iNM
  ... | (k , l , kN , lM , fl , gi) =
    trans (d⊗ α (unit i))
      (trans (cong (λ c → flatA gK (D α (unflat gK c))) (sym fl))
        (trans (cong (λ X → flatA gK (D α X)) (unflat-flat gK (outer (unit k) (unit l))))
          (trans (cong (flatA gK) (D-gen0 α k l kN lM (+-0ˡ e′) (+-0ʳ e′))) (flat-0 gK))))
    where
    e′ : at 0 gK k + at 0 gL l ≡ 0
    e′ = trans (sym gi) e

  dgp⊗ : DegP B⊗
  dgp⊗ = deg-to B⊗ (flatA gK (fam true)) deg-dp′
           (λ i l e → trans (sym (lin-unit i l (flatA gK (fam true)))) (deg0⊗ true i l e))

  dgm⊗ : DegM B⊗
  dgm⊗ = deg-to B⊗ (flatA gK (fam false)) deg-dm′
           (λ i l e → trans (sym (lin-unit i l (flatA gK (fam false)))) (deg0⊗ false i l e))

------------------------------------------------------------------------
-- Shapes.

record Shape : Set where
  field
    N     : Nat
    B     : Basis N
    H     : Hyp B
    dgp   : DegP B
    dgm   : DegM B
    len   : Nat
    bound : ∀ i → i < N → at 0 (Basis.gdeg B) i < len

  K : _
  K = Atom.K B

open Shape public using (len)

infixr 6 _⊗S_
⊗S-bound : ∀ S T → ∀ i → i < Shape.N S * Shape.N T → at 0 (TensorLay.gdeg⊗ (Shape.B S) (Shape.B T)) i < Shape.len S + Shape.len T
⊗S-bound S T = bd
  where
  module S = Shape S
  module T = Shape T
  bd : ∀ i → i < S.N * T.N → at 0 (TensorLay.gdeg⊗ S.B T.B) i < S.len + T.len
  bd i l with TensorOrd.gen⊗ S.B T.B S.H T.H i l
  ... | (k , m , kN , mM , _ , gi) =
    subst (_< S.len + T.len) (sym gi) (+-<-mono (S.bound k kN) (T.bound m mM))
    where
    +-≤-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
    +-≤-mono {b = b} z≤n     q = ≤-+ˡ b q
      where
      ≤-+ˡ : ∀ b {c d} → c ≤ d → c ≤ b + d
      ≤-+ˡ zero    q = q
      ≤-+ˡ (suc b) q = ≤-suc (≤-+ˡ b q)
    +-≤-mono (s≤s p) q = s≤s (+-≤-mono p q)
    +-<-mono : ∀ {a b c d} → a < b → c < d → a + c < b + d
    +-<-mono {c = c} p q = +-≤-mono p (≤-trans (≤-suc (≤-refl c)) q)

-- Defined by copatterns, so that S ⊗S T does not unfold unless one of its
-- fields is projected (normalizing a type that mentions (S ⊗S T) ⊗S U
-- would otherwise expand the tensor bases).
_⊗S_ : Shape → Shape → Shape
Shape.N     (S ⊗S T) = Shape.N S * Shape.N T
Shape.B     (S ⊗S T) = TensorLay.B⊗ (Shape.B S) (Shape.B T)
Shape.H     (S ⊗S T) = TensorUnit.Hyp⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T) (Shape.dgp S) (Shape.dgm S) (Shape.dgp T) (Shape.dgm T)
Shape.dgp   (S ⊗S T) = TensorDeg0.dgp⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T) (Shape.dgp S) (Shape.dgm S) (Shape.dgp T) (Shape.dgm T)
Shape.dgm   (S ⊗S T) = TensorDeg0.dgm⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T) (Shape.dgp S) (Shape.dgm S) (Shape.dgp T) (Shape.dgm T)
Shape.len   (S ⊗S T) = Shape.len S + Shape.len T
Shape.bound (S ⊗S T) = ⊗S-bound S T

------------------------------------------------------------------------
-- Globular presentations, hence Batanin trees, are shapes.

globS : (D : GData) (len : Nat) → (∀ i → i < GData.N D → GData.gd D i < len) → Shape
globS D L lim = record
  { N = GData.N D ; B = GB.basis D ; H = GB.hyp D ; dgp = GB.DegP-ok D ; dgm = GB.DegM-ok D
  ; len = L ; bound = λ i l → subst (_< L) (sym (GB.gdeg-at D i l)) (lim i l) }
