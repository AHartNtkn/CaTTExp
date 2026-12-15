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
open import CaTTExp.Strict.Generation using (Hyp; ≤-dec)
open import CaTTExp.Strict.Nu using (≡-cell)
open import CaTTExp.Strict.NuRows using (module Rows)
open import CaTTExp.Strict.NuWords using (ιν)
open import CaTTExp.Strict.NuMap using (fP)
open import CaTTExp.Strict.Tables using (zP)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.GrayTensor.OmegaS using (Functor≈)
open import CaTTExp.Strict.GrayTensor.Resize using ()
open import CaTTExp.Strict.GrayTensor.NuFunctor using (νM-at)
open import CaTTExp.Strict.GlobBasis using (GData; module GB; tab; at-tab0)
open import CaTTExp.Strict.BasisCheck using (⊙-0c; degFix; at-zip; zipV)
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Bag using (+-comm; +-zero)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit)
open import CaTTExp.Strict.GrayTensor.Globes
open import CaTTExp.Strict.GlobAtoms using (iter; module GA)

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

------------------------------------------------------------------------
-- Tables of atoms, at every index.

private
  at-beyond : ∀ {A : Set} {m} (d : A) (xs : Vec A m) j → m ≤ j → at d xs j ≡ d
  at-beyond d []       j       _       = refl
  at-beyond d (x ∷ xs) (suc j) (s≤s l) = at-beyond d xs j l

  beyond : ∀ n j → n < j → Σ Nat (λ j′ → j ≡ suc (n + j′))
  beyond zero    (suc j) _       = j , refl
  beyond (suc n) (suc j) (s≤s l) = let (j′ , e) = beyond n j l in j′ , cong suc e

  vext-at : ∀ {A : Set} {m} (d : A) (xs ys : Vec A m) → (∀ j → j < m → at d xs j ≡ at d ys j) → xs ≡ ys
  vext-at d []       []       h = refl
  vext-at d (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h 0 (s≤s z≤n)) (vext-at d xs ys (λ j l → h (suc j) (s≤s l)))

atAll : ∀ {N} (B : Basis N) (H : Hyp B) L i (iN : i < N) (iL : Atom.deg B i ≤ L) j →
        at (zP (chainMon N)) (fst (ιν B H L (i , iN , iL))) j ≡ Atom.ent B i j
atAll B H L i iN iL j with ≤-dec j L
... | inj₁ l = Rows.rows-atom B H L i iN iL j l
... | inj₂ l with beyond (Atom.deg B i) j (≤-trans (s≤s iL) l)
...   | j′ , refl = trans (at-beyond _ (fst (ιν B H L (i , iN , iL))) _ l)
                          (sym (Atom.Cells.Deg.ent-out B (Hyp.dd H) (Hyp.deg-dp H) (Hyp.deg-dm H) i j′))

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
    module AG = Atom (GB.basis G)
    module HG = Hyp (GB.hyp G)
    module DG = AG.Cells.Deg HG.dd HG.deg-dp HG.deg-dm
    module GAn = GA G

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

  ----------------------------------------------------------------------
  -- ν(ι) sends the top atom of the globe to ⟨k⟩.

  private
    ≤+ : ∀ a b → a ≤ a + b
    ≤+ zero    b = z≤n
    ≤+ (suc a) b = s≤s (≤+ a b)

    complete<′ : ∀ a b → a < b → (a <ℕ b) ≡ true
    complete<′ zero    (suc b) _       = refl
    complete<′ (suc a) (suc b) (s≤s l) = complete<′ a b l

    sel-top : ∀ m → sel m m ≡ (m , false)
    sel-top zero    = refl
    sel-top (suc m) rewrite complete<′ m (GData.N (globeG m)) (subst (m <_) (sym (globe-N m)) (s≤s (≤+ m m))) =
      cong (λ q → suc (fst q) , snd q) (sel-top m)

    ∸suc : ∀ a b → (a ∸ 1) ∸ b ≡ a ∸ suc b
    ∸suc zero    zero    = refl
    ∸suc zero    (suc b) = refl
    ∸suc (suc a) b       = refl

  τ : Nat
  τ = n

  τN : τ < NG
  τN = subst (n <_) (sym (globe-N n)) (s≤s (≤+ n n))

  gd-τ : GData.gd G τ ≡ n
  gd-τ = trans (sel-deg n τ τN) (cong fst (sel-top n))

  -- iterated faces land on the rows
  sel-iter : ∀ (f : Nat → Nat) (b : Bool) →
             (∀ i → i < NG → 1 ≤ GData.gd G i → f i < NG) →
             (∀ i → i < NG → 1 ≤ GData.gd G i → GData.gd G (f i) ≡ GData.gd G i ∸ 1) →
             (∀ i → i < NG → 1 ≤ GData.gd G i → sel n (f i) ≡ (GData.gd G i ∸ 1 , b)) →
             ∀ d x → x < NG → 1 ≤ d → d ≤ GData.gd G x → sel n (iter f d x) ≡ (GData.gd G x ∸ d , b)
  sel-iter f b fN df sf (suc zero)    x xN _ l = sf x xN l
  sel-iter f b fN df sf (suc (suc d)) x xN _ l =
    trans (sel-iter f b fN df sf (suc d) (f x) (fN x xN p) (s≤s z≤n) l′)
          (cong (λ m → m , b) (trans (cong (_∸ suc d) (df x xN p)) (∸suc (GData.gd G x) (suc d))))
    where
    p : 1 ≤ GData.gd G x
    p = ≤-trans (s≤s z≤n) l
    pred : ∀ {a g} → suc a ≤ g → a ≤ g ∸ 1
    pred {g = suc g} (s≤s q) = q
    l′ : suc d ≤ GData.gd G (f x)
    l′ = subst (suc d ≤_) (sym (df x xN p)) (pred l)

  private
    n∸n : ∀ m → m ∸ m ≡ 0
    n∸n zero    = refl
    n∸n (suc m) = n∸n m

    ∸∸ : ∀ j m → j ≤ m → m ∸ (m ∸ j) ≡ j
    ∸∸ zero    m       _       = n∸n m
    ∸∸ (suc j) (suc m) (s≤s l) = trans (suc∸ m (m ∸ j) (∸≤ m j)) (cong suc (∸∸ j m l))
      where
      suc∸ : ∀ a b → b ≤ a → suc a ∸ b ≡ suc (a ∸ b)
      suc∸ a       zero    _       = refl
      suc∸ (suc a) (suc b) (s≤s q) = suc∸ a b q
      ∸≤ : ∀ a b → a ∸ b ≤ a
      ∸≤ zero    zero    = z≤n
      ∸≤ zero    (suc b) = z≤n
      ∸≤ (suc a) zero    = ≤-refl _
      ∸≤ (suc a) (suc b) = ≤-trans (∸≤ a b) (≤-suc′ a)
        where
        ≤-suc′ : ∀ a → a ≤ suc a
        ≤-suc′ zero    = z≤n
        ≤-suc′ (suc a) = s≤s (≤-suc′ a)

    ∸0 : ∀ j m → j ≤ m → m ∸ j ≡ 0 → j ≡ m
    ∸0 zero    zero    _       _ = refl
    ∸0 (suc j) (suc m) (s≤s l) e = cong suc (∸0 j m l e)

    ent-top : fst (ent k n) ≡ snd (ent k n)
    ent-top = trans (cong fst (ent-K n (≤-refl n))) (trans (cong (λ d → fst (entK k d)) (n∸n n))
                (sym (trans (cong snd (ent-K n (≤-refl n))) (cong (λ d → snd (entK k d)) (n∸n n)))))

    degτ : AG.deg τ ≡ n
    degτ = trans (GBn.gdeg-at τ τN) gd-τ

    qf : Chn NG → Chn S.N
    qf c = lin c Q

    qf-unit : ∀ a → a < NG → qf (unit a) ≡ row (sel n a)
    qf-unit a l = trans (lin-unit a l Q) (Q-at a l)

  -- the top generator of λDⁿ has degree n
  deg-τ : AG.deg τ ≡ n
  deg-τ = degτ

  -- the rows of ⟨τ⟩, mapped by ι, are those of ⟨k⟩
  rowsτ : ∀ j → j ≤ n → (qf (fst (AG.ent τ j)) ≡ fst (ent k j)) × (qf (snd (AG.ent τ j)) ≡ snd (ent k j))
  rowsτ j l = go (n ∸ j) refl
   where
   go : ∀ d → n ∸ j ≡ d → (qf (fst (AG.ent τ j)) ≡ fst (ent k j)) × (qf (snd (AG.ent τ j)) ≡ snd (ent k j))
   go zero e = subst (λ j′ → (qf (fst (AG.ent τ j′)) ≡ fst (ent k j′)) × (qf (snd (AG.ent τ j′)) ≡ snd (ent k j′)))
                     (sym (∸0 j n l e)) top
    where
    eτ : AG.ent τ n ≡ (unit τ , unit τ)
    eτ = trans (DG.ent-in τ n 0 (trans degτ (sym (+-zero n)))) (GAn.entK-glob 0 τ τN z≤n)
    top : (qf (fst (AG.ent τ n)) ≡ fst (ent k n)) × (qf (snd (AG.ent τ n)) ≡ snd (ent k n))
    top = trans (cong (λ c → qf (fst c)) eτ) (trans (qf-unit τ τN) (cong row (sel-top n))) ,
          trans (cong (λ c → qf (snd c)) eτ) (trans (qf-unit τ τN) (trans (cong row (sel-top n)) ent-top))
   go (suc d) e = trans (cong (λ c → qf (fst c)) eτ) (trans (qf-unit _ (fst sN′)) (cong row sl)) ,
                trans (cong (λ c → qf (snd c)) eτ) (trans (qf-unit _ (fst tN′)) (cong row tl))
    where
    dl : suc d ≤ GData.gd G τ
    dl = subst (_≤ GData.gd G τ) e (subst (n ∸ j ≤_) (sym gd-τ) (∸≤′ n j))
      where
      ∸≤′ : ∀ a b → a ∸ b ≤ a
      ∸≤′ zero    zero    = z≤n
      ∸≤′ zero    (suc b) = z≤n
      ∸≤′ (suc a) zero    = ≤-refl _
      ∸≤′ (suc a) (suc b) = ≤-trans (∸≤′ a b) (sucr a)
        where
        sucr : ∀ a → a ≤ suc a
        sucr zero    = z≤n
        sucr (suc a) = s≤s (sucr a)
    eτ : AG.ent τ j ≡ (unit (iter (GData.s G) (suc d) τ) , unit (iter (GData.t G) (suc d) τ))
    eτ = trans (DG.ent-in τ j (suc d) (trans degτ (trans (sym (ar0 j n l)) (cong (j +_) e))))
               (GAn.entK-glob (suc d) τ τN dl)
    sN′ = GAn.iter-ok (GData.s G) (GData.sN G) (GData.ds G) (suc d) τ τN dl
    tN′ = GAn.iter-ok (GData.t G) (GData.tN G) (GData.dt G) (suc d) τ τN dl
    jeq : GData.gd G τ ∸ suc d ≡ j
    jeq = trans (cong (_∸ suc d) gd-τ) (trans (cong (n ∸_) (sym e)) (∸∸ j n l))
    sl : sel n (iter (GData.s G) (suc d) τ) ≡ (j , false)
    sl = trans (sel-iter (GData.s G) false (GData.sN G) (GData.ds G) (sel-s n) (suc d) τ τN (s≤s z≤n) dl) (cong (λ m → m , false) jeq)
    tl : sel n (iter (GData.t G) (suc d) τ) ≡ (j , true)
    tl = trans (sel-iter (GData.t G) true (GData.tN G) (GData.dt G) (sel-t n) (suc d) τ τN (s≤s z≤n) dl) (cong (λ m → m , true) jeq)

  -- ν(ι) sends the top atom ⟨τ⟩ of λDⁿ to ⟨k⟩
  νι-top : ∀ (τL : AG.deg τ ≤ len (globeShape n)) (kL : deg k ≤ len S) →
           Functor≈.F (νM {globeShape n} {S} ι) (ιν (GB.basis G) (GB.hyp G) (len (globeShape n)) (τ , τN , τL))
           ≡ ιν S.B S.H (len S) (k , kN , kL)
  νι-top τL kL =
    ≡-cell (adc S.B) (len S)
      (vext-at (zP (chainMon S.N)) _ _ λ j jl →
        trans (νM-at {globeShape n} {S} ι (ιν (GB.basis G) (GB.hyp G) (len (globeShape n)) (τ , τN , τL)) j jl)
          (trans (cong (fP (L.hom ch dq aq) (len (globeShape n))) (atAll (GB.basis G) (GB.hyp G) (len (globeShape n)) τ τN τL j))
            (trans (rowsP j) (sym (atAll S.B S.H (len S) k kN kL j)))))
    where
    rowsP : ∀ j → fP (L.hom ch dq aq) (len (globeShape n)) (AG.ent τ j) ≡ ent k j
    rowsP j with ≤-dec j n
    ... | inj₁ l = cong₂ _,_ (fst (rowsτ j l)) (snd (rowsτ j l))
    ... | inj₂ l with beyond n j l
    ...   | j′ , refl = trans (cong (fP (L.hom ch dq aq) (len (globeShape n)))
                                    (trans (cong (λ m → AG.ent τ (suc (m + j′))) (sym degτ)) (DG.ent-out τ j′)))
                              (trans (cong₂ _,_ (lin-0 Q) (lin-0 Q)) (sym (ent-out k j′)))

atomMap : ∀ S k (kN : k < Shape.N S) → ShapeMap (globeShape (Atom.deg (Shape.B S) k)) S
atomMap S k kN = AtomMapM.ι S k kN
