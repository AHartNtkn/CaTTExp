------------------------------------------------------------------------
-- Atoms of a shape as maps from globes (ledger E16, increment 5c).
--
-- For a shape S and a basis element k of degree n, `ι S k` is the map
-- of shapes λDⁿ → S (globeShape n) sending the generator of λDⁿ that is
-- the d-source (d-target) to the row ⟨k⟩_d⁻ (⟨k⟩_d⁺) of the atom of k,
-- and the top generator to k (CaTTExp.Strict.Atoms). The three checks:
-- the chain condition is Steiner's boundary condition for the rows of
-- an atom (Atoms.Bd⁻, Bd⁺, one step down), degrees by Deg.deg-entK, and
-- the augmentation by unitality (Hyp.unital) in degree 0 and by degree
-- above. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.AtomMap where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms
open import CaTTExp.Strict.Generation using (Hyp)
open import CaTTExp.Strict.GlobBasis using (GData; module GB; tab; at-tab0)
open import CaTTExp.Strict.BasisCheck using (⊙-0c; degFix; at-zip; zipV)
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Bag using (+-comm; +-zero)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit)
open import CaTTExp.Strict.GrayTensor.Globes

private
  augm-prj : ∀ {m} j (gs : Vec Nat m) c → augm gs (prj (suc j) gs c) ≡ 0
  augm-prj j []             []      = refl
  augm-prj j (zero  ∷ gs)   (k ∷ c) = augm-prj j gs c
  augm-prj j (suc g ∷ gs)   (k ∷ c) = augm-prj j gs c

  augm-deg : ∀ {m} j (gs : Vec Nat m) c → prj (suc j) gs c ≡ c → augm gs c ≡ 0
  augm-deg j gs c e = trans (cong (augm gs) (sym e)) (augm-prj j gs c)

  -- a chain of degree 0 has zero boundary, when degree-0 generators do
  lin0 : ∀ {m P} (gs c : Vec Nat m) (bs : Vec (Vec Nat P) m) → prj 0 gs c ≡ c →
         (∀ i → at 0 gs i ≡ 0 → at 0c bs i ≡ 0c) → lin c bs ≡ 0c
  lin0 []           []      []       _ _ = refl
  lin0 (zero  ∷ gs) (k ∷ c) (v ∷ vs) e h =
    trans (cong₂ _+c_ (trans (cong (k ⊙_) (h 0 refl)) (⊙-0c k)) (lin0 gs c vs (tl e) (λ i → h (suc i)))) (+c-id 0c)
    where
    tl : ∀ {m a b} {u v : Vec Nat m} → _≡_ {A = Vec Nat (suc m)} (a ∷ u) (b ∷ v) → u ≡ v
    tl refl = refl
  lin0 (suc g ∷ gs) (k ∷ c) (v ∷ vs) e h with hd e
    where
    hd : ∀ {m a b} {u v : Vec Nat m} → _≡_ {A = Vec Nat (suc m)} (a ∷ u) (b ∷ v) → a ≡ b
    hd refl = refl
  ... | refl = trans (+c-id (lin c vs)) (lin0 gs c vs (tl e) (λ i → h (suc i)))
    where
    tl : ∀ {m a b} {u v : Vec Nat m} → _≡_ {A = Vec Nat (suc m)} (a ∷ u) (b ∷ v) → u ≡ v
    tl refl = refl

  zero-bd : ∀ {P} (D : Basis P) (bs : Vec (Vec Nat P) P) → zipV (degFix D) (Basis.gdeg D) bs ≡ bs →
            ∀ k → at 0 (Basis.gdeg D) k ≡ 0 → at 0c bs k ≡ 0c
  zero-bd D bs E k e =
    trans (cong (λ v → at 0c v k) (sym E))
      (trans (at-zip (degFix D) 0 0c 0c refl (Basis.gdeg D) bs k) (cong (λ g → degFix D g (at 0c bs k)) e))

module AtomMapM (S : Shape) (k : Nat) (kN : k < Shape.N S) where
  private
    module S = Shape S
    open Basis S.B
    open Hyp S.H
    open Atom S.B
    open Cells dd
    open Deg deg-dp deg-dm
    n = deg k
    G = globeG n
    NG = GData.N G
    module GBn = GB G

  row : Nat × Bool → Chn S.N
  row (d , false) = fst (ent k d)
  row (d , true)  = snd (ent k d)

  Q : Vec (Chn S.N) NG
  Q = tab NG (λ i → row (sel n i)) 0

  Q-at : ∀ i → i < NG → at 0c Q i ≡ row (sel n i)
  Q-at i l = at-tab0 0c (λ i → row (sel n i)) i l

  private
    ar0 : ∀ d m → d ≤ m → d + (m ∸ d) ≡ m
    ar0 zero    m       _       = refl
    ar0 (suc d) (suc m) (s≤s l) = cong suc (ar0 d m l)

    ar1 : ∀ d m → suc d ≤ m → d + suc (m ∸ suc d) ≡ m
    ar1 zero    (suc m) _       = refl
    ar1 (suc d) (suc m) (s≤s l) = cong suc (ar1 d m l)

    ar2 : ∀ d m → d ≤ m → m ≡ (m ∸ d) + d
    ar2 d m l = trans (sym (ar0 d m l)) (+-comm d (m ∸ d))

  ent-K : ∀ d → d ≤ n → ent k d ≡ entK k (n ∸ d)
  ent-K d l = ent-in k d (n ∸ d) (sym (ar0 d n l))

  ent-step : ∀ m → suc m ≤ n → ent k m ≡ step (ent k (suc m))
  ent-step m l = trans (ent-in k m (suc (n ∸ suc m)) (sym (ar1 m n l))) (cong step (sym (ent-K (suc m) l)))

  inv-ent : ∀ d → d ≤ n → Inv (ent k d)
  inv-ent d l = subst Inv (sym (ent-K d l)) (Inv-entK k (n ∸ d))

  row-deg : ∀ d b → d ≤ n → prj d gdeg (row (d , b)) ≡ row (d , b)
  row-deg d false l = subst (λ c → prj d gdeg (fst c) ≡ fst c) (sym (ent-K d l)) (fst (deg-entK k (n ∸ d) d (ar2 d n l)))
  row-deg d true  l = subst (λ c → prj d gdeg (snd c) ≡ snd c) (sym (ent-K d l)) (snd (deg-entK k (n ∸ d) d (ar2 d n l)))

  private
    module L = LinHom (Shape.B (globeShape n)) S.B Q
    dP′ dM′ : Chn S.N → Chn S.N
    dP′ c = lin c bplus
    dM′ c = lin c bminus

    sel≤ : ∀ i → i < NG → fst (sel n i) ≤ n
    sel≤ i l = subst (_≤ n) (sel-deg n i l) (globe-deg n i l)

    bd-val : ∀ (f : Nat → Nat) i → i < NG → ∀ m → GData.gd G i ≡ suc m → GB.bd G f i ≡ unit (f i)
    bd-val f i l m e = cong (λ g → if g ==ℕ 0 then 0c else unit (f i)) e

    bd-zero : ∀ (f : Nat → Nat) i → GData.gd G i ≡ 0 → GB.bd G f i ≡ 0c
    bd-zero f i e = cong (λ g → if g ==ℕ 0 then 0c else unit (f i)) e

    -- the boundary condition of one row, in the ChainQ form
    bdrow : ∀ m b → suc m ≤ n → snd (ent k m) +c dM′ (row (suc m , b)) ≡ fst (ent k m) +c dP′ (row (suc m , b))
    bdrow m false l =
      trans (cong (λ c → snd c +c dM′ (fst (ent k (suc m)))) (ent-step m l))
        (trans (+c-comm _ _)
          (trans (sym (Bd⁻ (ent k (suc m)) (inv-ent (suc m) l)))
            (trans (+c-comm _ _) (cong (λ c → fst c +c dP′ (fst (ent k (suc m)))) (sym (ent-step m l))))))
    bdrow m true l =
      trans (cong (λ c → snd c +c dM′ (snd (ent k (suc m)))) (ent-step m l))
        (trans (+c-comm _ _)
          (trans (sym (Bd⁺ (ent k (suc m)) (inv-ent (suc m) l)))
            (trans (+c-comm _ _) (cong (λ c → fst c +c dP′ (snd (ent k (suc m)))) (sym (ent-step m l))))))

    -- degree-0 rows have zero boundary
    row0-bd : ∀ b (bs : Vec (Chn S.N) S.N) → zipV (degFix S.B) gdeg bs ≡ bs → lin (row (0 , b)) bs ≡ 0c
    row0-bd b bs E = lin0 gdeg (row (0 , b)) bs (row-deg 0 b z≤n) (zero-bd S.B bs E)

  ch : L.ChainQ
  ch i l with GData.gd G i in e
  ... | zero =
    trans (cong₂ _+c_ (trans (cong L.qf (trans (GBn.bp-at i l) (bd-zero (GData.t G) i e))) (lin-0 Q))
                      (trans (cong dM′ (Q-at i l)) (subst (λ d → dM′ (row (d , snd (sel n i))) ≡ 0c) (trans (sym e) (sel-deg n i l))
                                                     (row0-bd (snd (sel n i)) bminus S.dgm))))
      (sym (cong₂ _+c_ (trans (cong L.qf (trans (GBn.bm-at i l) (bd-zero (GData.s G) i e))) (lin-0 Q))
                       (trans (cong dP′ (Q-at i l)) (subst (λ d → dP′ (row (d , snd (sel n i))) ≡ 0c) (trans (sym e) (sel-deg n i l))
                                                      (row0-bd (snd (sel n i)) bplus S.dgp)))))
  ... | suc m =
    trans (cong₂ _+c_ (trans (cong L.qf (trans (GBn.bp-at i l) (bd-val (GData.t G) i l m e)))
                        (trans (lin-unit (GData.t G i) tl Q) (trans (Q-at (GData.t G i) tl) (cong row (trans (sel-t n i l p) (cong (λ d → d ∸ 1 , true) e))))))
                      (cong dM′ (trans (Q-at i l) (cong row sl))))
      (trans (bdrow m (snd (sel n i)) ml)
        (sym (cong₂ _+c_ (trans (cong L.qf (trans (GBn.bm-at i l) (bd-val (GData.s G) i l m e)))
                           (trans (lin-unit (GData.s G i) sl′ Q) (trans (Q-at (GData.s G i) sl′) (cong row (trans (sel-s n i l p) (cong (λ d → d ∸ 1 , false) e))))))
                         (cong dP′ (trans (Q-at i l) (cong row sl))))))
    where
    p : 1 ≤ GData.gd G i
    p = subst (1 ≤_) (sym e) (s≤s z≤n)
    tl = GData.tN G i l p
    sl′ = GData.sN G i l p
    sl : sel n i ≡ (suc m , snd (sel n i))
    sl = cong (λ d → d , snd (sel n i)) (trans (sym (sel-deg n i l)) e)
    ml : suc m ≤ n
    ml = subst (_≤ n) e (globe-deg n i l)

  dq : L.DegQ
  dq i l =
    trans (cong₂ (λ d c → prj d gdeg c) (trans (GBn.gdeg-at i l) (sel-deg n i l)) (Q-at i l))
          (trans (row-deg (fst (sel n i)) (snd (sel n i)) (sel≤ i l)) (sym (Q-at i l)))

  private
    aux : ∀ d b → d ≤ n → augm gdeg (row (d , b)) ≡ (if d ==ℕ 0 then 1 else 0)
    aux zero    false _ = fst (unital k kN)
    aux zero    true  _ = snd (unital k kN)
    aux (suc m) b     l = augm-deg m gdeg _ (row-deg (suc m) b l)

  aq : L.AugQ
  aq i l =
    trans (cong (augm gdeg) (Q-at i l))
      (trans (aux (fst (sel n i)) (snd (sel n i)) (sel≤ i l))
             (cong (λ d → if d ==ℕ 0 then 1 else 0) (sym (trans (GBn.gdeg-at i l) (sel-deg n i l)))))

  -- the atom ⟨k⟩ as a map of shapes from the globe of its degree
  ι : ShapeMap (globeShape n) S
  ι = record { Q = Q ; ch = ch ; dq = dq ; aq = aq }

atomMap : ∀ S k (kN : k < Shape.N S) → ShapeMap (globeShape (Atom.deg (Shape.B S) k)) S
atomMap S k kN = AtomMapM.ι S k kN
