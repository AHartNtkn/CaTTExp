------------------------------------------------------------------------
-- The unary family (SigP.varOp) in the Gray reading, in every degree,
-- at every positive cut (S50 (b); notes/archive/uniform-checker.md §1.10).
--
-- Results, for every cut k = suc c ≥ 1 and every n:
--
--   VarLGray.varL-src / varL-tgt     in the Gray reading (cmAll, tgAll),
--     under any valuation, the source and target faces of
--     varL_{k,n}(X, G) have the tables of its boundary terms
--     OpSpec.srcO / tgtO of SigP.varOp false k n;
--   VarLGray.varL-src-sub / -tgt-sub the same after any FreeP
--     substitution: the Gray boundary conditions (FreeP.Models sat-src,
--     sat-tgt) of varOp false k n;
--   VarRGray.*                       the same for varOp true k n.
--
-- Method. At a positive cut every whisker in the family has rank ≥ 2
-- (no tensor products) and every head has an empty top (GrayTab.opTop).
-- So both boundary composites L_n(z), T_n(z) of every stage, at every
-- moving cell z of dimension D at least the stage's own, have the same
-- Gray table: the closed form CG of the composite of z with the fixed
-- cell (up to set equality of the levels and the top). The proof follows the strict
-- one (UnaryRaiseChain): the base square (BaseL, BaseR), flank lemmas
-- (Flank: a head that agrees with the closed form below its dimension
-- and has an empty top is absorbed), and induction on the number of
-- variations (LeftG.ok-all, RightG.ok-all), for any reading of the tags
-- that is correct on the heads (HeadOKL, HeadOKR). The fuelled reading
-- GrayTab.tgF is correct on every head by a second induction (FuelL,
-- FuelR), and so is tgAll.
--
-- Not covered: the cut-0 family (k = 0), where whiskers by 1-cells and
-- the heads' tops are tensor products and L_n(z), T_n(z) are not equal
-- as tables (face naturality is needed there).
------------------------------------------------------------------------
module CaTTExp.Uniform.GrayUnary where

open import CaTTExp.Prelude
open import Agda.Builtin.String using (String)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Uniform.ListKit
open import CaTTExp.Uniform.SuppAlg
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.GrayTab
open import CaTTExp.Uniform.FreeChain
  using (ord3; LT; EQ; GT; lt-ne; gt-nlt; gt-ne; <-irr; ==-refl; T→≡; <-trans′)

------------------------------------------------------------------------
-- Arithmetic and Booleans.

private
  lt-suc : ∀ n → T (n <ℕ suc n)
  lt-suc zero    = tt
  lt-suc (suc n) = lt-suc n

  lt-sucR : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
  lt-sucR zero    b       _ = tt
  lt-sucR (suc a) (suc b) p = lt-sucR a b p

  lt-gap : ∀ a i → T (a <ℕ i) → T (i <ℕ suc a) → ⊥
  lt-gap zero    (suc i) _ ()
  lt-gap (suc a) (suc i) p q = lt-gap a i p q

  lt-suc-cases : ∀ i d → T (i <ℕ suc d) → T (i <ℕ d) ⊎ (i ≡ d)
  lt-suc-cases zero    zero    _ = inj₂ refl
  lt-suc-cases zero    (suc d) _ = inj₁ tt
  lt-suc-cases (suc i) (suc d) p with lt-suc-cases i d p
  ... | inj₁ q = inj₁ q
  ... | inj₂ e = inj₂ (cong suc e)

  +-zeroR : ∀ a → a + 0 ≡ a
  +-zeroR zero    = refl
  +-zeroR (suc a) = cong suc (+-zeroR a)

  +-sucR : ∀ a b → a + suc b ≡ suc (a + b)
  +-sucR zero    b = refl
  +-sucR (suc a) b = cong suc (+-sucR a b)

  +∸ : ∀ j a → (j + a) ∸ j ≡ a
  +∸ zero    a = refl
  +∸ (suc j) a = +∸ j a

  split-lt : ∀ j D → T (j <ℕ D) → Σ Nat (λ m → D ≡ j + suc m)
  split-lt zero    (suc D) _ = D , refl
  split-lt (suc j) (suc D) p with split-lt j D p
  ... | m , e = m , cong suc e

  ifT : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  ifT refl = refl
  ifF : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  ifF refl = refl

  inR-in : ∀ l j → T (0 <ℕ l) → T (l <ℕ j) → inR l j ≡ true
  inR-in (suc l) j _ p = T→≡ p

------------------------------------------------------------------------
-- Faces of a variable, read in Gray.

record FaceOf {O K : Set} (b : Bool) (j : Nat) (Z A : Tab O K) : Set where
  field
    f-dm  : dm A ≡ j
    f-lo  : lo A ≡ lo Z
    f-hi  : hi A ≡ hi Z
    f-s   : ∀ l → s A l ≡ (if inR l j then s Z l else [])
    f-t   : ∀ l → t A l ≡ (if inR l j then t Z l else [])
    f-top : top A ≡ (if b then t Z j else s Z j)
open FaceOf

module _ {O K : Set} where
  private
    inR-up : ∀ l j → inR l j ≡ true → inR l (suc j) ≡ true
    inR-up (suc l) (suc j) e = T→≡ (lt-sucR l j (subst T (sym e) tt))
    inR-top : ∀ j → inR (suc j) (suc (suc j)) ≡ true
    inR-top j = T→≡ (lt-suc j)

  -- one face step from the (j+1)-face to the j-face, j ≥ 1
  face-step : ∀ b j (Z A : Tab O K) → FaceOf b (suc (suc j)) Z A →
              FaceOf b (suc j) Z (apply (faceSh b (suc (suc j))) (in1 A))
  face-step b j Z A fa = record
    { f-dm = refl
    ; f-lo = trans (lo-b b) (f-lo fa)
    ; f-hi = f-hi fa
    ; f-s = λ l → sl l (inR l (suc j)) refl
    ; f-t = λ l → tl l (inR l (suc j)) refl
    ; f-top = trans (tp b) (sym (tp′ b))
    }
    where
    lo-b : ∀ b → obj (in1 A) ((b ∧ false) , 0) ≡ lo A
    lo-b false = refl
    lo-b true  = refl
    sl : ∀ l c → inR l (suc j) ≡ c → s (apply (faceSh b (suc (suc j))) (in1 A)) l ≡ (if inR l (suc j) then s Z l else [])
    sl l true  e = trans (ifT e) (trans (f-s fa l) (trans (ifT (inR-up l (suc j) e)) (sym (ifT e))))
    sl l false e = trans (ifF e) (sym (ifF e))
    tl : ∀ l c → inR l (suc j) ≡ c → t (apply (faceSh b (suc (suc j))) (in1 A)) l ≡ (if inR l (suc j) then t Z l else [])
    tl l true  e = trans (ifT e) (trans (f-t fa l) (trans (ifT (inR-up l (suc j) e)) (sym (ifT e))))
    tl l false e = trans (ifF e) (sym (ifF e))
    tp : ∀ b → top (apply (faceSh b (suc (suc j))) (in1 A)) ≡ (if b then t A (suc j) else s A (suc j))
    tp false = refl
    tp true  = refl
    tp′ : ∀ b → (if b then t Z (suc j) else s Z (suc j)) ≡ (if b then t A (suc j) else s A (suc j))
    tp′ false = sym (trans (f-s fa (suc j)) (ifT (inR-top j)))
    tp′ true  = sym (trans (f-t fa (suc j)) (ifT (inR-top j)))

  -- the first face step of a variable's table
  face-first : ∀ b j (Z : Tab O K) → FaceOf b (suc j) Z (apply (faceSh b (suc (suc j))) (in1 Z))
  face-first b j Z = record
    { f-dm = refl ; f-lo = lo-b b ; f-hi = refl
    ; f-s = λ l → refl ; f-t = λ l → refl ; f-top = tp b }
    where
    lo-b : ∀ b → obj (in1 Z) ((b ∧ false) , 0) ≡ lo Z
    lo-b false = refl
    lo-b true  = refl
    tp : ∀ b → top (apply (faceSh b (suc (suc j))) (in1 Z)) ≡ (if b then t Z (suc j) else s Z (suc j))
    tp false = refl
    tp true  = refl

open import CaTTExp.Uniform.UnaryRaiseChain using (module UTerms)
open UTerms (λ _ _ _ _ _ → 0) (λ _ _ _ _ → 0)
  using (face-dim; paste-eq; paste-lt; paste-gt; dim-paste-eq; dim-paste-lt; dim-paste-gt)

module GEv {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) where
  ev : Tm → Tab O K
  ev = Eval.ev gen cmAll tg

  private
    step-ev : ∀ b y j Z → dim y ≡ suc (suc j) → FaceOf b (suc (suc j)) Z (ev y) →
              FaceOf b (suc j) Z (ev (faceStep b y))
    step-ev false y j Z e fa rewrite e = face-step false j Z (ev y) fa
    step-ev true  y j Z e fa rewrite e = face-step true j Z (ev y) fa

    stepDim : ∀ b y → dim (faceStep b y) ≡ dim y ∸ 1
    stepDim false y = refl
    stepDim true  y = refl

  iterG : ∀ b m y j Z → dim y ≡ suc (j + m) → FaceOf b (suc (j + m)) Z (ev y) →
          FaceOf b (suc j) Z (ev (iterS m (faceStep b) y))
  iterG b zero y j Z e fa = subst (λ e′ → FaceOf b (suc e′) Z (ev y)) (+-zeroR j) fa
  iterG b (suc m) y j Z e fa =
    iterG b m (faceStep b y) j Z
      (trans (stepDim b y) (cong (_∸ 1) (trans e (cong suc (+-sucR j m)))))
      (step-ev b y (j + m) Z (trans e (cong suc (+-sucR j m)))
        (subst (λ e′ → FaceOf b (suc e′) Z (ev y)) (+-sucR j m) fa))

  face-v′ : ∀ b j m x → FaceOf b (suc j) (gen (suc j + suc m) x) (ev (face (suc j) b (v (suc j + suc m) x)))
  face-v′ b j m x =
    subst (λ e → FaceOf b (suc j) Z (ev (iterS e (faceStep b) (v (suc j + suc m) x)))) (sym (+∸ (suc j) (suc m)))
      (iterG b m (faceStep b (v (suc j + suc m) x)) j Z (trans (stepDim b (v (suc j + suc m) x)) (+-sucR j m))
        (first b))
    where
    Z = gen (suc j + suc m) x
    first : ∀ b → FaceOf b (suc (j + m)) Z (ev (faceStep b (v (suc j + suc m) x)))
    first false = subst (λ e → FaceOf false (suc (j + m)) Z (apply (faceSh false (suc e)) (in1 Z))) (sym (+-sucR j m))
                        (face-first false (j + m) Z)
    first true  = subst (λ e → FaceOf true (suc (j + m)) Z (apply (faceSh true (suc e)) (in1 Z))) (sym (+-sucR j m))
                        (face-first true (j + m) Z)

  face-v : ∀ b j D x → T (suc j <ℕ D) → FaceOf b (suc j) (gen D x) (ev (face (suc j) b (v D x)))
  face-v b j D x p with split-lt (suc j) D p
  ... | m , refl = face-v′ b j m x


------------------------------------------------------------------------
-- Regions of a level suc l relative to the cut κ = suc c: below the
-- whisker rank K1 = κ+1, at K1, at K2 = κ+2, above. The Booleans are
-- stated in the reduced forms the shapes' comparisons take at suc l.

data Reg (c l : Nat) : Set where
  r1 : (l <ℕ suc c) ≡ true → (l ==ℕ suc c) ≡ false →
       (l <ℕ suc (suc c)) ≡ true → (l ==ℕ suc (suc c)) ≡ false → Reg c l
  r2 : l ≡ suc c → (l <ℕ suc c) ≡ false → (l ==ℕ suc c) ≡ true →
       (l <ℕ suc (suc c)) ≡ true → (l ==ℕ suc (suc c)) ≡ false → Reg c l
  r3 : l ≡ suc (suc c) → (l <ℕ suc c) ≡ false → (l ==ℕ suc c) ≡ false →
       (l <ℕ suc (suc c)) ≡ false → (l ==ℕ suc (suc c)) ≡ true → Reg c l
  r4 : (l <ℕ suc c) ≡ false → (l ==ℕ suc c) ≡ false →
       (l <ℕ suc (suc c)) ≡ false → (l ==ℕ suc (suc c)) ≡ false → Reg c l

reg : ∀ c l → Reg c l
reg zero    zero                = r1 refl refl refl refl
reg zero    (suc zero)          = r2 refl refl refl refl refl
reg zero    (suc (suc zero))    = r3 refl refl refl refl refl
reg zero    (suc (suc (suc l))) = r4 refl refl refl refl
reg (suc c) zero                = r1 refl refl refl refl
reg (suc c) (suc l) with reg c l
... | r1 a b p q   = r1 a b p q
... | r2 e a b p q = r2 (cong suc e) a b p q
... | r3 e a b p q = r3 (cong suc e) a b p q
... | r4 a b p q   = r4 a b p q

------------------------------------------------------------------------
-- The closed form: the Gray table of the composite of a moving D-cell Z
-- with the fixed (κ+2)-cell W along the cut κ ≥ 1. Below the whisker
-- rank the source levels come from P and the target levels from Q:
-- (P, Q) = (Z, W) when Z is on the source side (the left family),
-- (W, Z) when W is (the right family).

module _ {O K : Set} where
  CGs : Nat → Tab O K → Tab O K → Tab O K → Nat → SExp K
  CGs κ Z W P l = if l <ℕ suc κ then s P l else if l ==ℕ suc κ then s Z l ++ s W l
                  else if l ==ℕ suc (suc κ) then top W ++ s Z l else s Z l
  CGt : Nat → Tab O K → Tab O K → Tab O K → Nat → SExp K
  CGt κ Z W Q l = if l <ℕ suc κ then t Q l else if l ==ℕ suc κ then t Z l ++ t W l
                  else if l ==ℕ suc (suc κ) then top W ++ t Z l else t Z l

  CG : Nat → Nat → Tab O K → Tab O K → Tab O K → Tab O K → Tab O K
  CG κ D Z W P Q = record
    { dm = D ; lo = lo P ; hi = hi Q
    ; s = λ l → if inR l D then CGs κ Z W P l else []
    ; t = λ l → if inR l D then CGt κ Z W Q l else []
    ; top = if D ==ℕ suc (suc κ) then top W ++ top Z else top Z
    }

  ++-comm-S : ∀ (A B : SExp K) → (A ++ B) ≈S (B ++ A)
  ++-comm-S A B = (λ {w} m → sw A B m) , (λ {w} m → sw B A m)
    where
    sw : ∀ A B {w} → w ∈L (A ++ B) → w ∈L (B ++ A)
    sw A B m with ∈-++⁻ A m
    ... | inj₁ p = ∈-++ʳ B p
    ... | inj₂ q = ∈-++ˡ A q

private
  lt-ne′ : ∀ a b → T (a <ℕ b) → (b ==ℕ a) ≡ false
  lt-ne′ zero    (suc b) _ = refl
  lt-ne′ (suc a) (suc b) p = lt-ne′ a b p

------------------------------------------------------------------------
-- The base squares at a positive cut κ = suc c, on tables. Left family:
-- Z moves, W is fixed, F, Ft are Z's (κ+1)-faces and Gs, Gt W's.

module BaseL {O K : Set} (c : Nat) (Z W F Ft Gs Gt : Tab O K)
             (fF : FaceOf false (suc (suc c)) Z F) (fFt : FaceOf true (suc (suc c)) Z Ft)
             (fGs : FaceOf false (suc (suc c)) W Gs) (fGt : FaceOf true (suc (suc c)) W Gt) where
  κ K1 K2 : Nat
  κ = suc c ; K1 = suc κ ; K2 = suc K1

  A A′ : Tab O K
  A  = apply (lftSh K1 K2) (in2 F W)
  A′ = apply (lftSh K1 K2) (in2 Ft W)
  B B′ : Nat → Tab O K
  B  D = apply (rgtSh K1 D) (in2 Z Gt)
  B′ D = apply (rgtSh K1 D) (in2 Z Gs)

  srcL-lt : ∀ D → T (K2 <ℕ D) → apply (lftSh K2 D) (in2 A (B D)) ≈T CG κ D Z W Z W
  srcL-lt D kD = refl , f-lo fF , hp , sl , tl , tp
    where
    hp : hi (apply (lftSh K2 D) (in2 A (B D))) ≡ hi W
    hp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) = f-hi fGt
    sl : ∀ l → s (apply (lftSh K2 D) (in2 A (B D))) l ≈S s (CG κ D Z W Z W) l
    sl zero = ≈S-refl
    sl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-s fF (suc l) | a = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fF | e = ≈S-refl
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (lftSh K2 D) (in2 A (B D))) l ≈S t (CG κ D Z W Z W) l
    tl zero = ≈S-refl
    tl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-t fGt (suc l) | a = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fGt | e = ≈S-refl
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tp : top (apply (lftSh K2 D) (in2 A (B D))) ≈S top (CG κ D Z W Z W)
    tp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) | lt-ne′ K2 D kD = ≈S-refl

  srcL-eq : apply (compSh K2) (in2 A (B K2)) ≈T CG κ K2 Z W Z W
  srcL-eq = refl , f-lo fF , f-hi fGt , sl , tl , tp
    where
    sl : ∀ l → s (apply (compSh K2) (in2 A (B K2))) l ≈S s (CG κ K2 Z W Z W) l
    sl zero = ≈S-refl
    sl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-s fF (suc l) | a = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fF | e = ≈S-refl
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (compSh K2) (in2 A (B K2))) l ≈S t (CG κ K2 Z W Z W) l
    tl zero = ≈S-refl
    tl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-t fGt (suc l) | a = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fGt | e = ≈S-refl
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tp : top (apply (compSh K2) (in2 A (B K2))) ≈S top (CG κ K2 Z W Z W)
    tp rewrite ==-refl c = ≈S-refl

  tgtL-lt : ∀ D → T (K2 <ℕ D) → apply (rgtSh K2 D) (in2 (B′ D) A′) ≈T CG κ D Z W Z W
  tgtL-lt D kD = refl , refl , hp , sl , tl , tp
    where
    hp : hi (apply (rgtSh K2 D) (in2 (B′ D) A′)) ≡ hi W
    hp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) = refl
    sl : ∀ l → s (apply (rgtSh K2 D) (in2 (B′ D) A′)) l ≈S s (CG κ D Z W Z W) l
    sl zero = ≈S-refl
    sl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fGs | e = ≈S-refl
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ++-comm-S {O} (s Z (suc l)) (top W)
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (rgtSh K2 D) (in2 (B′ D) A′)) l ≈S t (CG κ D Z W Z W) l
    tl zero = ≈S-refl
    tl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fFt | e = ≈S-refl
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ++-comm-S {O} (t Z (suc l)) (top W)
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tp : top (apply (rgtSh K2 D) (in2 (B′ D) A′)) ≈S top (CG κ D Z W Z W)
    tp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) | lt-ne′ K2 D kD = ≈S-refl

  tgtL-eq : apply (compSh K2) (in2 (B′ K2) A′) ≈T CG κ K2 Z W Z W
  tgtL-eq = refl , refl , refl , sl , tl , tp
    where
    sl : ∀ l → s (apply (compSh K2) (in2 (B′ K2) A′)) l ≈S s (CG κ K2 Z W Z W) l
    sl zero = ≈S-refl
    sl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fGs | e = ≈S-refl
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (compSh K2) (in2 (B′ K2) A′)) l ≈S t (CG κ K2 Z W Z W) l
    tl zero = ≈S-refl
    tl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fFt | e = ≈S-refl
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tp : top (apply (compSh K2) (in2 (B′ K2) A′)) ≈S top (CG κ K2 Z W Z W)
    tp rewrite ==-refl c = ++-comm-S {O} (top Z) (top W)

-- Right family: W is fixed (on the source side), Z moves; Zs, Zt are
-- Z's (κ+1)-faces and Ws, Wt W's.

module BaseR {O K : Set} (c : Nat) (Z W Zs Zt Ws Wt : Tab O K)
             (fZs : FaceOf false (suc (suc c)) Z Zs) (fZt : FaceOf true (suc (suc c)) Z Zt)
             (fWs : FaceOf false (suc (suc c)) W Ws) (fWt : FaceOf true (suc (suc c)) W Wt) where
  κ K1 K2 : Nat
  κ = suc c ; K1 = suc κ ; K2 = suc K1

  P Q′ : Nat → Tab O K
  P  D = apply (lftSh K1 D) (in2 Ws Z)
  Q′ D = apply (lftSh K1 D) (in2 Wt Z)
  Q P′ : Tab O K
  Q  = apply (rgtSh K1 K2) (in2 W Zt)
  P′ = apply (rgtSh K1 K2) (in2 W Zs)

  srcR-lt : ∀ D → T (K2 <ℕ D) → apply (rgtSh K2 D) (in2 (P D) Q) ≈T CG κ D Z W W Z
  srcR-lt D kD = refl , f-lo fWs , hp , sl , tl , tp
    where
    hp : hi (apply (rgtSh K2 D) (in2 (P D) Q)) ≡ hi Z
    hp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) = f-hi fZt
    sl : ∀ l → s (apply (rgtSh K2 D) (in2 (P D) Q)) l ≈S s (CG κ D Z W W Z) l
    sl zero = ≈S-refl
    sl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-s fWs (suc l) | a = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fWs | e = ++-comm-S {O} (s W (suc (suc c))) (s Z (suc (suc c)))
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ++-comm-S {O} (s Z (suc l)) (top W)
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (rgtSh K2 D) (in2 (P D) Q)) l ≈S t (CG κ D Z W W Z) l
    tl zero = ≈S-refl
    tl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-t fZt (suc l) | a = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fZt | e = ++-comm-S {O} (t W (suc (suc c))) (t Z (suc (suc c)))
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ++-comm-S {O} (t Z (suc l)) (top W)
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tp : top (apply (rgtSh K2 D) (in2 (P D) Q)) ≈S top (CG κ D Z W W Z)
    tp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) | lt-ne′ K2 D kD = ≈S-refl

  srcR-eq : apply (compSh K2) (in2 (P K2) Q) ≈T CG κ K2 Z W W Z
  srcR-eq = refl , f-lo fWs , f-hi fZt , sl , tl , tp
    where
    sl : ∀ l → s (apply (compSh K2) (in2 (P K2) Q)) l ≈S s (CG κ K2 Z W W Z) l
    sl zero = ≈S-refl
    sl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-s fWs (suc l) | a = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fWs | e = ++-comm-S {O} (s W (suc (suc c))) (s Z (suc (suc c)))
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (compSh K2) (in2 (P K2) Q)) l ≈S t (CG κ K2 Z W W Z) l
    tl zero = ≈S-refl
    tl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-t fZt (suc l) | a = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fZt | e = ++-comm-S {O} (t W (suc (suc c))) (t Z (suc (suc c)))
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tp : top (apply (compSh K2) (in2 (P K2) Q)) ≈S top (CG κ K2 Z W W Z)
    tp rewrite ==-refl c = ++-comm-S {O} (top Z) (top W)

  tgtR-lt : ∀ D → T (K2 <ℕ D) → apply (lftSh K2 D) (in2 P′ (Q′ D)) ≈T CG κ D Z W W Z
  tgtR-lt D kD = refl , refl , hp , sl , tl , tp
    where
    hp : hi (apply (lftSh K2 D) (in2 P′ (Q′ D))) ≡ hi Z
    hp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) = refl
    sl : ∀ l → s (apply (lftSh K2 D) (in2 P′ (Q′ D))) l ≈S s (CG κ D Z W W Z) l
    sl zero = ≈S-refl
    sl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fZs | e = ++-comm-S {O} (s W (suc (suc c))) (s Z (suc (suc c)))
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (lftSh K2 D) (in2 P′ (Q′ D))) l ≈S t (CG κ D Z W W Z) l
    tl zero = ≈S-refl
    tl (suc l) with suc l <ℕ D in eD
    ... | false = ≈S-refl
    ... | true with reg c l
    ...   | r1 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r2 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q | f-top fWt | e = ++-comm-S {O} (t W (suc (suc c))) (t Z (suc (suc c)))
    ...   | r3 e a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    ...   | r4 a b p q rewrite a | b | p | q | eD | a | b | p | q | eD | a | b | p | q = ≈S-refl
    tp : top (apply (lftSh K2 D) (in2 P′ (Q′ D))) ≈S top (CG κ D Z W W Z)
    tp rewrite lt-ne′ 0 D (<-trans′ 0 K2 D tt kD) | lt-ne′ K2 D kD = ≈S-refl

  tgtR-eq : apply (compSh K2) (in2 P′ (Q′ K2)) ≈T CG κ K2 Z W W Z
  tgtR-eq = refl , refl , refl , sl , tl , tp
    where
    sl : ∀ l → s (apply (compSh K2) (in2 P′ (Q′ K2))) l ≈S s (CG κ K2 Z W W Z) l
    sl zero = ≈S-refl
    sl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fZs | e = ++-comm-S {O} (s W (suc (suc c))) (s Z (suc (suc c)))
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tl : ∀ l → t (apply (compSh K2) (in2 P′ (Q′ K2))) l ≈S t (CG κ K2 Z W W Z) l
    tl zero = ≈S-refl
    tl (suc l) with reg c l
    ... | r1 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r2 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q | f-top fWt | e = ++-comm-S {O} (t W (suc (suc c))) (t Z (suc (suc c)))
    ... | r3 e a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    ... | r4 a b p q rewrite a | b | p | q | a | b | p | q | a | b | p | q = ≈S-refl
    tp : top (apply (compSh K2) (in2 P′ (Q′ K2))) ≈S top (CG κ K2 Z W W Z)
    tp rewrite ==-refl c = ≈S-refl

------------------------------------------------------------------------
-- Gray flank lemmas: a (d+1)-cell H whose levels up to d agree with
-- those of A on the side it is pasted on, and whose top is empty, is
-- absorbed by the paste with A.

module _ {O K : Set} where
  record Bounded (D : Nat) (A : Tab O K) : Set where
    field
      b-dm : dm A ≡ D
      b-s  : ∀ l → inR l D ≡ false → s A l ≡ []
      b-t  : ∀ l → inR l D ≡ false → t A l ≡ []

  record AgreeL (d : Nat) (H A : Tab O K) : Set where
    field
      aL-lo  : lo H ≡ lo A
      aL-s   : ∀ l → T (l <ℕ suc d) → s H l ≈S s A l
      aL-top : top H ≈S []

  record AgreeR (d : Nat) (H A : Tab O K) : Set where
    field
      aR-hi  : hi H ≡ hi A
      aR-t   : ∀ l → T (l <ℕ suc d) → t H l ≈S t A l
      aR-top : top H ≈S []

  CG-bd : ∀ κ D (Z W P Q : Tab O K) → Bounded D (CG κ D Z W P Q)
  CG-bd κ D Z W P Q = record { b-dm = refl ; b-s = λ l e → ifF e ; b-t = λ l e → ifF e }

open Bounded
open AgreeL
open AgreeR

private
  inR→lt : ∀ l n → inR l n ≡ true → T (l <ℕ n)
  inR→lt (suc l) n e = subst T (sym e) tt

  ≡true→T : ∀ {b} → b ≡ true → T b
  ≡true→T refl = tt

module Flank {O K : Set} (d D : Nat) (d0 : (d ==ℕ 0) ≡ false) (H A : Tab O K) (bA : Bounded D A) where

  private
    ++-[]-S : ∀ {X Y : SExp K} → Y ≈S [] → (X ++ Y) ≈S X
    ++-[]-S {X} {Y} h = ≈S-trans (∪-cong ≈S-refl h) (≡⇒≈S (++-[] X))
    []-++-S : ∀ {X Y : SExp K} → X ≈S [] → (X ++ Y) ≈S Y
    []-++-S h = ∪-cong h ≈S-refl

    out : ∀ {l} {b} {x : SExp K} (sel : Tab O K → Nat → SExp K) → inR l D ≡ false →
          sel A l ≡ [] → b ≡ false → (if b then x else []) ≈S sel A l
    out sel e z refl = ≡⇒≈S (sym z)

  left-eq : suc d ≡ D → AgreeL d H A → apply (compSh (suc d)) (in2 H A) ≈T A
  left-eq refl ag = sym (b-dm bA) , aL-lo ag , refl , sl , tl ,
      ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (ifF d0))) ([]-++-S (aL-top ag))
    where
    sl : ∀ l → s (apply (compSh (suc d)) (in2 H A)) l ≈S s A l
    sl l = go (inR l (suc d)) refl
      where go : ∀ b → inR l (suc d) ≡ b → s (apply (compSh (suc d)) (in2 H A)) l ≈S s A l
            go true  e = ≈S-trans (≡⇒≈S (ifT e)) (aL-s ag l (inR→lt l (suc d) e))
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bA l e)))
    tl : ∀ l → t (apply (compSh (suc d)) (in2 H A)) l ≈S t A l
    tl l = go (inR l (suc d)) refl
      where go : ∀ b → inR l (suc d) ≡ b → t (apply (compSh (suc d)) (in2 H A)) l ≈S t A l
            go true  e = ≡⇒≈S (ifT e)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bA l e)))

  left-lt : T (suc d <ℕ D) → AgreeL d H A → apply (lftSh (suc d) D) (in2 H A) ≈T A
  left-lt dD ag = sym (b-dm bA) , aL-lo ag , hp , sl , tl , tp
    where
    D0 : (D ==ℕ 0) ≡ false
    D0 = lt-ne′ 0 D (<-trans′ 0 (suc d) D tt dD)
    hp : hi (apply (lftSh (suc d) D) (in2 H A)) ≡ hi A
    hp = ifF D0
    tp : top (apply (lftSh (suc d) D) (in2 H A)) ≈S top A
    tp = ≡⇒≈S (trans (ifF D0) (cong (evalLE (in2 H A)) (ifF d0)))
    sl : ∀ l → s (apply (lftSh (suc d) D) (in2 H A)) l ≈S s A l
    sl l = go (inR l D) refl
      where
      go3 : ∀ b → (l ==ℕ suc d) ≡ b →
            evalLE (in2 H A) (if l ==ℕ suc d then topA 0 ∪E sA 1 l else sA 1 l) ≈S s A l
      go3 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (ifT e))) ([]-++-S (aL-top ag))
      go3 false e = ≡⇒≈S (cong (evalLE (in2 H A)) (ifF e))
      go2 : ∀ b → (l <ℕ suc d) ≡ b → evalLE (in2 H A) (sL (lftSh (suc d) D) l) ≈S s A l
      go2 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (ifT e))) (aL-s ag l (≡true→T e))
      go2 false e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (trans (ifF e) (ifF d0)))) (go3 (l ==ℕ suc d) refl)
      go : ∀ b → inR l D ≡ b → s (apply (lftSh (suc d) D) (in2 H A)) l ≈S s A l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (go2 (l <ℕ suc d) refl)
      go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bA l e)))
    tl : ∀ l → t (apply (lftSh (suc d) D) (in2 H A)) l ≈S t A l
    tl l = go (inR l D) refl
      where
      go3 : ∀ b → (l ==ℕ suc d) ≡ b →
            evalLE (in2 H A) (if l ==ℕ suc d then topA 0 ∪E tA 1 l else tA 1 l) ≈S t A l
      go3 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (ifT e))) ([]-++-S (aL-top ag))
      go3 false e = ≡⇒≈S (cong (evalLE (in2 H A)) (ifF e))
      go2 : ∀ b → (l <ℕ suc d) ≡ b → evalLE (in2 H A) (tL (lftSh (suc d) D) l) ≈S t A l
      go2 true  e = ≡⇒≈S (cong (evalLE (in2 H A)) (ifT e))
      go2 false e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 H A)) (trans (ifF e) (ifF d0)))) (go3 (l ==ℕ suc d) refl)
      go : ∀ b → inR l D ≡ b → t (apply (lftSh (suc d) D) (in2 H A)) l ≈S t A l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (go2 (l <ℕ suc d) refl)
      go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bA l e)))

  right-eq : suc d ≡ D → AgreeR d H A → apply (compSh (suc d)) (in2 A H) ≈T A
  right-eq refl ag = sym (b-dm bA) , refl , aR-hi ag , sl , tl ,
      ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (ifF d0))) (++-[]-S (aR-top ag))
    where
    sl : ∀ l → s (apply (compSh (suc d)) (in2 A H)) l ≈S s A l
    sl l = go (inR l (suc d)) refl
      where go : ∀ b → inR l (suc d) ≡ b → s (apply (compSh (suc d)) (in2 A H)) l ≈S s A l
            go true  e = ≡⇒≈S (ifT e)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bA l e)))
    tl : ∀ l → t (apply (compSh (suc d)) (in2 A H)) l ≈S t A l
    tl l = go (inR l (suc d)) refl
      where go : ∀ b → inR l (suc d) ≡ b → t (apply (compSh (suc d)) (in2 A H)) l ≈S t A l
            go true  e = ≈S-trans (≡⇒≈S (ifT e)) (aR-t ag l (inR→lt l (suc d) e))
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bA l e)))

  right-lt : T (suc d <ℕ D) → AgreeR d H A → apply (rgtSh (suc d) D) (in2 A H) ≈T A
  right-lt dD ag = sym (b-dm bA) , refl , hp , sl , tl , tp
    where
    D0 : (D ==ℕ 0) ≡ false
    D0 = lt-ne′ 0 D (<-trans′ 0 (suc d) D tt dD)
    hp : hi (apply (rgtSh (suc d) D) (in2 A H)) ≡ hi A
    hp = trans (ifF D0) (aR-hi ag)
    tp : top (apply (rgtSh (suc d) D) (in2 A H)) ≈S top A
    tp = ≡⇒≈S (trans (ifF D0) (cong (evalLE (in2 A H)) (ifF d0)))
    sl : ∀ l → s (apply (rgtSh (suc d) D) (in2 A H)) l ≈S s A l
    sl l = go (inR l D) refl
      where
      go3 : ∀ b → (l ==ℕ suc d) ≡ b →
            evalLE (in2 A H) (if l ==ℕ suc d then sA 0 l ∪E topA 1 else sA 0 l) ≈S s A l
      go3 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (ifT e))) (++-[]-S (aR-top ag))
      go3 false e = ≡⇒≈S (cong (evalLE (in2 A H)) (ifF e))
      go2 : ∀ b → (l <ℕ suc d) ≡ b → evalLE (in2 A H) (sL (rgtSh (suc d) D) l) ≈S s A l
      go2 true  e = ≡⇒≈S (cong (evalLE (in2 A H)) (ifT e))
      go2 false e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (trans (ifF e) (ifF d0)))) (go3 (l ==ℕ suc d) refl)
      go : ∀ b → inR l D ≡ b → s (apply (rgtSh (suc d) D) (in2 A H)) l ≈S s A l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (go2 (l <ℕ suc d) refl)
      go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bA l e)))
    tl : ∀ l → t (apply (rgtSh (suc d) D) (in2 A H)) l ≈S t A l
    tl l = go (inR l D) refl
      where
      go3 : ∀ b → (l ==ℕ suc d) ≡ b →
            evalLE (in2 A H) (if l ==ℕ suc d then tA 0 l ∪E topA 1 else tA 0 l) ≈S t A l
      go3 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (ifT e))) (++-[]-S (aR-top ag))
      go3 false e = ≡⇒≈S (cong (evalLE (in2 A H)) (ifF e))
      go2 : ∀ b → (l <ℕ suc d) ≡ b → evalLE (in2 A H) (tL (rgtSh (suc d) D) l) ≈S t A l
      go2 true  e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (ifT e))) (aR-t ag l (≡true→T e))
      go2 false e = ≈S-trans (≡⇒≈S (cong (evalLE (in2 A H)) (trans (ifF e) (ifF d0)))) (go3 (l ==ℕ suc d) refl)
      go : ∀ b → inR l D ≡ b → t (apply (rgtSh (suc d) D) (in2 A H)) l ≈S t A l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (go2 (l <ℕ suc d) refl)
      go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bA l e)))

------------------------------------------------------------------------
-- A head: a tagged operation's table at a positive cut, on the face F
-- of the moving cell Z and the fixed W, whose boundary table is the
-- closed form of F. It agrees with the closed form of Z up to its own
-- dimension, and its top is empty.

private
  ≈T-lo : ∀ {O K} {X Y : Tab O K} → X ≈T Y → lo X ≡ lo Y
  ≈T-lo h = fst (snd h)
  ≈T-hi : ∀ {O K} {X Y : Tab O K} → X ≈T Y → hi X ≡ hi Y
  ≈T-hi h = fst (snd (snd h))
  ≈T-s : ∀ {O K} {X Y : Tab O K} → X ≈T Y → ∀ l → s X l ≈S s Y l
  ≈T-s h = fst (snd (snd (snd h)))
  ≈T-t : ∀ {O K} {X Y : Tab O K} → X ≈T Y → ∀ l → t X l ≈S t Y l
  ≈T-t h = fst (snd (snd (snd (snd h))))
  ≈T-top : ∀ {O K} {X Y : Tab O K} → X ≈T Y → top X ≈S top Y
  ≈T-top h = snd (snd (snd (snd (snd h))))

  ==-sound : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==-sound zero    zero    _ = refl
  ==-sound (suc a) (suc b) e = cong suc (==-sound a b e)

  le-lt : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  le-lt zero    b       (suc c) _ _ = tt
  le-lt (suc a) (suc b) (suc c) p q = le-lt a b c p q

  inR-of : ∀ l n m → inR l n ≡ true → (l <ℕ m) ≡ true → inR l m ≡ true
  inR-of (suc l) n m e p = p

  lt-suc-ne : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  lt-suc-ne zero    zero    _ ()
  lt-suc-ne zero    (suc b) _ _ = tt
  lt-suc-ne (suc a) (suc b) p e = lt-suc-ne a b p e

module HeadAg {O K : Set} (c : Nat) (tg : Tag) (ec : (tagCut tg ==ℕ 0) ≡ false)
              (D : Nat) (Z W F SS TT P Q P′ Q′ A1 A2 : Tab O K) where
  κ d : Nat
  κ = suc c
  d = tagBase tg

  H : Tab O K
  H = apply (opSh tg) (in4 SS TT A1 A2)

  private
    ins = in4 SS TT A1 A2

  CGs-face : ∀ {b} → FaceOf b d Z F → (∀ l → inR l (suc κ) ≡ true → s P′ l ≡ s P l) →
             ∀ l → inR l d ≡ true → CGs κ F W P′ l ≡ CGs κ Z W P l
  CGs-face fa hP l e = go (l <ℕ suc κ) refl
    where
    sF′ : s F l ≡ s Z l
    sF′ = trans (f-s fa l) (ifT e)
    G : SExp K → SExp K
    G x = if l ==ℕ suc κ then x ++ s W l else if l ==ℕ suc (suc κ) then top W ++ x else x
    go : ∀ b → (l <ℕ suc κ) ≡ b → CGs κ F W P′ l ≡ CGs κ Z W P l
    go true  e1 = trans (ifT e1) (trans (hP l (inR-of l d (suc κ) e e1)) (sym (ifT e1)))
    go false e1 = trans (ifF e1) (trans (cong G sF′) (sym (ifF e1)))

  CGt-face : ∀ {b} → FaceOf b d Z F → (∀ l → inR l (suc κ) ≡ true → t Q′ l ≡ t Q l) →
             ∀ l → inR l d ≡ true → CGt κ F W Q′ l ≡ CGt κ Z W Q l
  CGt-face fa hQ l e = go (l <ℕ suc κ) refl
    where
    tF′ : t F l ≡ t Z l
    tF′ = trans (f-t fa l) (ifT e)
    G : SExp K → SExp K
    G x = if l ==ℕ suc κ then x ++ t W l else if l ==ℕ suc (suc κ) then top W ++ x else x
    go : ∀ b → (l <ℕ suc κ) ≡ b → CGt κ F W Q′ l ≡ CGt κ Z W Q l
    go true  e1 = trans (ifT e1) (trans (hQ l (inR-of l d (suc κ) e e1)) (sym (ifT e1)))
    go false e1 = trans (ifF e1) (trans (cong G tF′) (sym (ifF e1)))

  headL : FaceOf false d Z F → T (suc κ <ℕ d) → T (d <ℕ D) →
          SS ≈T CG κ d F W P′ Q′ → (∀ l → inR l (suc κ) ≡ true → s P′ l ≡ s P l) → lo P′ ≡ lo P →
          AgreeL d H (CG κ D Z W P Q)
  headL fa kd dD sSS hP hlo = record
    { aL-lo = trans (≈T-lo sSS) hlo
    ; aL-s = sl
    ; aL-top = ≡⇒≈S (cong (evalLE ins) (ifF ec))
    }
    where
    topF : top (CG κ d F W P′ Q′) ≡ CGs κ Z W P d
    topF = trans (cong (λ x → if d ==ℕ suc (suc κ) then top W ++ x else x) (f-top fa))
                 (sym (trans (ifF (gt-nlt d (suc κ) kd)) (ifF (gt-ne d (suc κ) kd))))
    sl : ∀ l → T (l <ℕ suc d) → s H l ≈S s (CG κ D Z W P Q) l
    sl zero    _ = ≈S-refl
    sl (suc l) p = go (suc l ==ℕ d) refl
      where
      e0 : inR (suc l) (suc d) ≡ true
      e0 = T→≡ p
      eD : inR (suc l) D ≡ true
      eD = T→≡ (le-lt (suc l) d D p dD)
      go : ∀ b → (suc l ==ℕ d) ≡ b → s H (suc l) ≈S s (CG κ D Z W P Q) (suc l)
      go true  eq = ≈S-trans (≡⇒≈S (trans (ifT e0) (cong (evalLE ins) (ifT eq))))
                      (≈S-trans (≈T-top sSS)
                        (≡⇒≈S (trans topF (trans (cong (CGs κ Z W P) (sym (==-sound (suc l) d eq))) (sym (ifT eD))))))
      go false ne = ≈S-trans (≡⇒≈S (trans (ifT e0) (cong (evalLE ins) (ifF ne))))
                      (≈S-trans (≈T-s sSS (suc l))
                        (≡⇒≈S (trans (ifT (T→≡ (lt-suc-ne (suc l) d p ne)))
                                (trans (CGs-face fa hP (suc l) (T→≡ (lt-suc-ne (suc l) d p ne))) (sym (ifT eD))))))

  headR : FaceOf true d Z F → T (suc κ <ℕ d) → T (d <ℕ D) →
          TT ≈T CG κ d F W P′ Q′ → (∀ l → inR l (suc κ) ≡ true → t Q′ l ≡ t Q l) → hi Q′ ≡ hi Q →
          AgreeR d H (CG κ D Z W P Q)
  headR fa kd dD sTT hQ hhi = record
    { aR-hi = trans (≈T-hi sTT) hhi
    ; aR-t = tl
    ; aR-top = ≡⇒≈S (cong (evalLE ins) (ifF ec))
    }
    where
    topF : top (CG κ d F W P′ Q′) ≡ CGt κ Z W Q d
    topF = trans (cong (λ x → if d ==ℕ suc (suc κ) then top W ++ x else x) (f-top fa))
                 (sym (trans (ifF (gt-nlt d (suc κ) kd)) (ifF (gt-ne d (suc κ) kd))))
    tl : ∀ l → T (l <ℕ suc d) → t H l ≈S t (CG κ D Z W P Q) l
    tl zero    _ = ≈S-refl
    tl (suc l) p = go (suc l ==ℕ d) refl
      where
      e0 : inR (suc l) (suc d) ≡ true
      e0 = T→≡ p
      eD : inR (suc l) D ≡ true
      eD = T→≡ (le-lt (suc l) d D p dD)
      go : ∀ b → (suc l ==ℕ d) ≡ b → t H (suc l) ≈S t (CG κ D Z W P Q) (suc l)
      go true  eq = ≈S-trans (≡⇒≈S (trans (ifT e0) (cong (evalLE ins) (ifT eq))))
                      (≈S-trans (≈T-top sTT)
                        (≡⇒≈S (trans topF (trans (cong (CGt κ Z W Q) (sym (==-sound (suc l) d eq))) (sym (ifT eD))))))
      go false ne = ≈S-trans (≡⇒≈S (trans (ifT e0) (cong (evalLE ins) (ifF ne))))
                      (≈S-trans (≈T-t sTT (suc l))
                        (≡⇒≈S (trans (ifT (T→≡ (lt-suc-ne (suc l) d p ne)))
                                (trans (CGt-face fa hQ (suc l) (T→≡ (lt-suc-ne (suc l) d p ne))) (sym (ifT eD))))))

------------------------------------------------------------------------
-- The left family (SigP.varOp false) at the cut k = suc c, in the Gray
-- reading, for any reading tg of the tags whose heads are correct.

private
  ≡⇒≈T : ∀ {O K} {A B : Tab O K} → A ≡ B → A ≈T B
  ≡⇒≈T refl = ≈T-refl

  inR-mono : ∀ l n m → inR l n ≡ true → T (n <ℕ m) → inR l m ≡ true
  inR-mono (suc l) n m e p = T→≡ (<-trans′ (suc l) n m (≡true→T e) p)

  lt-plus : ∀ k n → T (k <ℕ suc (k + n))
  lt-plus zero    n = tt
  lt-plus (suc k) n = lt-plus k n

-- the head tag of the n-th stage
hTL hTR : Nat → Nat → Tag
hTL c zero    = sqT (suc (suc (suc c)))
hTL c (suc n) = varT false (suc c) (suc n)
hTR c zero    = sqT (suc (suc (suc c)))
hTR c (suc n) = varT true (suc c) (suc n)

-- a reading is correct on a head tag t (left family): its table on any
-- X′, W′ is the tagged-operation table on boundary tables that are both
-- the closed form of X′ composed with W′
HeadOKL : ∀ {O K : Set} → (Tag → Tab O K → Tab O K → Tab O K) → Nat → Tag → Set
HeadOKL {O} {K} tg c t = ∀ (X′ W′ : Tab O K) → Σ (Tab O K) λ SS → Σ (Tab O K) λ TT →
  (tg t X′ W′ ≡ apply (opSh t) (in4 SS TT X′ W′)) ×
  (SS ≈T CG (suc c) (tagBase t) X′ W′ X′ W′) × (TT ≈T CG (suc c) (tagBase t) X′ W′ X′ W′)

module LeftG {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) (c : Nat) where
  open GEv gen tg

  k κ : Nat
  k = suc c
  κ = k

  G : Tm
  G = v (suc (suc k)) "G"
  W : Tab O K
  W = gen (suc (suc k)) "G"

  dn : Nat → Nat
  dn n = suc (suc (k + n))

  st : Nat → Stage
  st n = varStage false k n G

  E-eq : ∀ n x → Stage.E (st n) x ≡ opT (hTL c n) x G
  E-eq zero    x = refl
  E-eq (suc n) x = refl

  tb-eq : ∀ n → tagBase (hTL c n) ≡ dn n
  tb-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  tb-eq (suc n) = refl

  mdim-eq : ∀ n → Stage.mdim (st n) ≡ tagBase (hTL c n)
  mdim-eq zero    = refl
  mdim-eq (suc n) = trans (cong suc (trans (mdim-eq n) (tb-eq n))) (cong (λ e → suc (suc e)) (sym (+-sucR k n)))

  hc : ∀ n → (tagCut (hTL c n) ==ℕ 0) ≡ false
  hc zero    = refl
  hc (suc n) = refl

  module AtD (D : Nat) where
    Z : Tab O K
    Z = gen D "X"
    z : Tm
    z = v D "X"
    C : Tab O K
    C = CG κ D Z W Z W

    record Ok (s : Stage) : Set where
      field
        L≈ : ev (Stage.Lf s z) ≈T C
        T≈ : ev (Stage.Tf s z) ≈T C
        Ld : dim (Stage.Lf s z) ≡ D
        Td : dim (Stage.Tf s z) ≡ D
    open Ok

    faceAt : ∀ b m → T (0 <ℕ m) → T (m <ℕ D) → FaceOf b m Z (ev (face m b z))
    faceAt b (suc j) _ p = face-v b j D "X" p

    stepL : ∀ (s : Stage) (h : Tm → Tm) (t : Tag) → (∀ x → Stage.E s x ≡ opT t x G) →
            Stage.mdim s ≡ tagBase t → (tagCut t ==ℕ 0) ≡ false →
            T (suc κ <ℕ tagBase t) → T (tagBase t <ℕ D) → HeadOKL tg c t → Ok s → Ok (leftV h s)
    stepL s h t hE em ec kd dD hok ok = record { L≈ = L′ ; T≈ = T′ ; Ld = Ld′ ; Td = Td′ }
      where
      d m : Nat
      d = tagBase t
      m = Stage.mdim s
      d0 : (d ==ℕ 0) ≡ false
      d0 = lt-ne′ 0 d (<-trans′ 0 (suc κ) d tt kd)
      m<D : T (m <ℕ D)
      m<D = subst (λ i → T (i <ℕ D)) (sym em) dD
      0<m : T (0 <ℕ m)
      0<m = subst (λ i → T (0 <ℕ i)) (sym em) (<-trans′ 0 (suc κ) d tt kd)
      x⁻ x⁺ : Tm
      x⁻ = face m false z
      x⁺ = face m true z
      F⁻ F⁺ : Tab O K
      F⁻ = ev x⁻
      F⁺ = ev x⁺
      fa⁻ : FaceOf false d Z F⁻
      fa⁻ = subst (λ i → FaceOf false i Z F⁻) em (faceAt false m 0<m m<D)
      fa⁺ : FaceOf true d Z F⁺
      fa⁺ = subst (λ i → FaceOf true i Z F⁺) em (faceAt true m 0<m m<D)
      dimE : ∀ x → dim (Stage.E s x) ≡ suc d
      dimE x = cong dim (hE x)
      hd⁻ = hok F⁻ W
      hd⁺ = hok F⁺ W
      SS⁻ TT⁻ SS⁺ TT⁺ H⁻ H⁺ : Tab O K
      SS⁻ = fst hd⁻
      TT⁻ = fst (snd hd⁻)
      SS⁺ = fst hd⁺
      TT⁺ = fst (snd hd⁺)
      H⁻ = apply (opSh t) (in4 SS⁻ TT⁻ F⁻ W)
      H⁺ = apply (opSh t) (in4 SS⁺ TT⁺ F⁺ W)
      evE⁻ : ev (Stage.E s x⁻) ≡ H⁻
      evE⁻ = trans (cong ev (hE x⁻)) (fst (snd (snd hd⁻)))
      evE⁺ : ev (Stage.E s x⁺) ≡ H⁺
      evE⁺ = trans (cong ev (hE x⁺)) (fst (snd (snd hd⁺)))
      agL : AgreeL d H⁻ C
      agL = HeadAg.headL c t ec D Z W F⁻ SS⁻ TT⁻ Z W F⁻ W F⁻ W fa⁻ kd dD (fst (snd (snd (snd hd⁻))))
              (λ l e → trans (f-s fa⁻ l) (ifT (inR-mono l (suc κ) d e kd))) (f-lo fa⁻)
      agR : AgreeR d H⁺ C
      agR = HeadAg.headR c t ec D Z W F⁺ SS⁺ TT⁺ Z W F⁺ W F⁺ W fa⁺ kd dD (snd (snd (snd (snd hd⁺))))
              (λ l e → refl) refl
      bC = CG-bd κ D Z W Z W
      cases = lt-suc-cases (suc d) D dD
      L′ : ev (paste (Stage.E s x⁻) (Stage.Tf s z)) ≈T C
      L′ with cases
      ... | inj₂ eq = ≈T-trans (≡⇒≈T (cong ev (paste-eq (Stage.E s x⁻) (Stage.Tf s z) (suc d) (dimE x⁻) (trans (Td ok) (sym eq)))))
                        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (≡⇒≈T evE⁻) (T≈ ok)))
                          (Flank.left-eq d D d0 H⁻ C bC eq agL))
      ... | inj₁ lt = ≈T-trans (≡⇒≈T (cong ev (paste-lt (Stage.E s x⁻) (Stage.Tf s z) (suc d) D (dimE x⁻) (Td ok) lt)))
                        (≈T-trans (apply-cong (lftSh (suc d) D) (in2-cong (≡⇒≈T evE⁻) (T≈ ok)))
                          (Flank.left-lt d D d0 H⁻ C bC lt agL))
      T′ : ev (paste (Stage.Lf s z) (Stage.E s x⁺)) ≈T C
      T′ with cases
      ... | inj₂ eq = ≈T-trans (≡⇒≈T (cong ev (paste-eq (Stage.Lf s z) (Stage.E s x⁺) (suc d) (trans (Ld ok) (sym eq)) (dimE x⁺))))
                        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (L≈ ok) (≡⇒≈T evE⁺)))
                          (Flank.right-eq d D d0 H⁺ C bC eq agR))
      ... | inj₁ lt = ≈T-trans (≡⇒≈T (cong ev (paste-gt (Stage.Lf s z) (Stage.E s x⁺) D (suc d) (Ld ok) (dimE x⁺) lt)))
                        (≈T-trans (apply-cong (rgtSh (suc d) D) (in2-cong (L≈ ok) (≡⇒≈T evE⁺)))
                          (Flank.right-lt d D d0 H⁺ C bC lt agR))
      Ld′ : dim (paste (Stage.E s x⁻) (Stage.Tf s z)) ≡ D
      Ld′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.E s x⁻) (Stage.Tf s z) (suc d) (dimE x⁻) (trans (Td ok) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt (Stage.E s x⁻) (Stage.Tf s z) (suc d) D (dimE x⁻) (Td ok) lt
      Td′ : dim (paste (Stage.Lf s z) (Stage.E s x⁺)) ≡ D
      Td′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.Lf s z) (Stage.E s x⁺) (suc d) (trans (Ld ok) (sym eq)) (dimE x⁺)) eq
      ... | inj₁ lt = dim-paste-gt (Stage.Lf s z) (Stage.E s x⁺) D (suc d) (Ld ok) (dimE x⁺) lt

  -- the base stage (the square on the moving cell), at D = K2 and D > K2
  private
    K1 K2 : Nat
    K1 = suc k
    K2 = suc K1

  module BaseAt (D : Nat) (p : T (K1 <ℕ D)) where
    z : Tm
    z = v D "X"
    open BaseL c (gen D "X") W (ev (face K1 false z)) (ev (face K1 true z))
               (ev (face K1 false G)) (ev (face K1 true G))
               (face-v false k D "X" p) (face-v true k D "X" p)
               (face-v false k K2 "G" (lt-suc K1)) (face-v true k K2 "G" (lt-suc K1)) public
      hiding (κ; K1; K2)
    dxF : ∀ b → dim (face K1 b z) ≡ K1
    dxF b = face-dim K1 D b "X" p
    dxG : ∀ b → dim (face K1 b G) ≡ K1
    dxG b = face-dim K1 K2 b "G" (lt-suc K1)
    evA : ∀ b → ev (paste (face K1 b z) G) ≡ apply (lftSh K1 K2) (in2 (ev (face K1 b z)) W)
    evA b = cong ev (paste-lt (face K1 b z) G K1 K2 (dxF b) refl (lt-suc K1))
    dA : ∀ b → dim (paste (face K1 b z) G) ≡ K2
    dA b = dim-paste-lt (face K1 b z) G K1 K2 (dxF b) refl (lt-suc K1)
    evB : ∀ b → ev (paste z (face K1 b G)) ≡ apply (rgtSh K1 D) (in2 (gen D "X") (ev (face K1 b G)))
    evB b = cong ev (paste-gt z (face K1 b G) D K1 refl (dxG b) p)
    dB : ∀ b → dim (paste z (face K1 b G)) ≡ D
    dB b = dim-paste-gt z (face K1 b G) D K1 refl (dxG b) p

  base-lt : ∀ D → T (K2 <ℕ D) → AtD.Ok D (st 0)
  base-lt D kD = record
    { L≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-lt (paste (face K1 false z) G) (paste z (face K1 true G)) K2 D (dA false) (dB true) kD))
                                (cong₂ (λ X Y → apply (lftSh K2 D) (in2 X Y)) (evA false) (evB true))))
                    (srcL-lt D kD)
    ; T≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-gt (paste z (face K1 false G)) (paste (face K1 true z) G) D K2 (dB false) (dA true) kD))
                                (cong₂ (λ X Y → apply (rgtSh K2 D) (in2 X Y)) (evB false) (evA true))))
                    (tgtL-lt D kD)
    ; Ld = dim-paste-lt (paste (face K1 false z) G) (paste z (face K1 true G)) K2 D (dA false) (dB true) kD
    ; Td = dim-paste-gt (paste z (face K1 false G)) (paste (face K1 true z) G) D K2 (dB false) (dA true) kD
    }
    where open BaseAt D (<-trans′ K1 K2 D (lt-suc K1) kD)

  base-eq : AtD.Ok K2 (st 0)
  base-eq = record
    { L≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-eq (paste (face K1 false z) G) (paste z (face K1 true G)) K2 (dA false) (dB true)))
                                (cong₂ (λ X Y → apply (compSh K2) (in2 X Y)) (evA false) (evB true))))
                    srcL-eq
    ; T≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-eq (paste z (face K1 false G)) (paste (face K1 true z) G) K2 (dB false) (dA true)))
                                (cong₂ (λ X Y → apply (compSh K2) (in2 X Y)) (evB false) (evA true))))
                    tgtL-eq
    ; Ld = dim-paste-eq (paste (face K1 false z) G) (paste z (face K1 true G)) K2 (dA false) (dB true)
    ; Td = dim-paste-eq (paste z (face K1 false G)) (paste (face K1 true z) G) K2 (dB false) (dA true)
    }
    where open BaseAt K2 (lt-suc K1)

  base : ∀ D → T (K1 <ℕ D) → AtD.Ok D (st 0)
  base D p with lt-suc-cases K2 D p
  ... | inj₁ lt = base-lt D lt
  ... | inj₂ eq = subst (λ D′ → AtD.Ok D′ (st 0)) eq base-eq

  -- every stage, at every moving dimension D ≥ its own
  ok-all : ∀ n D → (∀ i → T (i <ℕ n) → HeadOKL tg c (hTL c i)) → T (suc (k + n) <ℕ D) → AtD.Ok D (st n)
  ok-all zero    D hs p = base D (subst (λ e → T (suc e <ℕ D)) (+-zeroR k) p)
  ok-all (suc n) D hs p =
    AtD.stepL D (st n) (λ x → opT (varT false k (suc n)) x G) (hTL c n) (E-eq n) (mdim-eq n) (hc n)
      kd dD (hs n (lt-suc n)) (ok-all n D (λ i q → hs i (<-trans′ i n (suc n) q (lt-suc n))) p′)
    where
    kd : T (suc κ <ℕ tagBase (hTL c n))
    kd = subst (λ e → T (suc κ <ℕ e)) (sym (tb-eq n)) (lt-plus k n)
    dnD : T (dn n <ℕ D)
    dnD = subst (λ e → T (suc e <ℕ D)) (+-sucR k n) p
    dD : T (tagBase (hTL c n) <ℕ D)
    dD = subst (λ e → T (e <ℕ D)) (sym (tb-eq n)) dnD
    p′ : T (suc (k + n) <ℕ D)
    p′ = <-trans′ (suc (k + n)) (dn n) D (lt-suc (suc (k + n))) dnD

------------------------------------------------------------------------
-- The fuelled reading is correct on every head of the left family, by
-- induction on the stage (the reading of stage j's boundary uses the
-- heads of the earlier stages, one unit of fuel lower).

open import CaTTExp.Uniform.GraySquareAll using (ev-sqSrc; ev-sqTgt)

private
  lt-plus′ : ∀ k n → T (n <ℕ suc (k + n))
  lt-plus′ zero    n = lt-suc n
  lt-plus′ (suc k) n = <-trans′ n (suc (k + n)) (suc (suc (k + n))) (lt-plus′ k n) (lt-suc (suc (k + n)))

module FuelL {O K : Set} (c : Nat) where
  private
    k K1 K2 : Nat
    k = suc c
    K1 = suc k
    K2 = suc K1

  sqOK : ∀ (tgi : Tag → Tab O K → Tab O K → Tab O K) (X′ W′ : Tab O K) →
         (Eval.ev (envO (sqT K2) X′ W′) cmAll tgi (sqSrcT K2 (v K2 "F") (v K2 "G")) ≈T CG k K2 X′ W′ X′ W′) ×
         (Eval.ev (envO (sqT K2) X′ W′) cmAll tgi (sqTgtT K2 (v K2 "F") (v K2 "G")) ≈T CG k K2 X′ W′ X′ W′)
  sqOK tgi X′ W′ =
    ≈T-trans (≡⇒≈T (ev-sqSrc c (envO (sqT K2) X′ W′) tgi)) srcL-eq ,
    ≈T-trans (≡⇒≈T (ev-sqTgt c (envO (sqT K2) X′ W′) tgi)) tgtL-eq
    where open BaseL c X′ W′ _ _ _ _ (face-first false (suc c) X′) (face-first true (suc c) X′)
                                     (face-first false (suc c) W′) (face-first true (suc c) W′)
                     using (srcL-eq; tgtL-eq)

  Qb : ∀ N j f → T (j <ℕ suc N) → T (j <ℕ suc f) → HeadOKL {O} {K} (tgF (suc f)) c (hTL c j)
  Qb N zero f _ _ X′ W′ =
    Eval.ev (envO (sqT K2) X′ W′) cmAll (tgF f) (sqSrcT K2 (v K2 "F") (v K2 "G")) ,
    Eval.ev (envO (sqT K2) X′ W′) cmAll (tgF f) (sqTgtT K2 (v K2 "F") (v K2 "G")) ,
    refl , sqOK (tgF f) X′ W′
  Qb (suc N) (suc j) (suc f) pN pf X′ W′ =
    evj (Stage.Lf (st (suc j)) (v (dn (suc j)) "X")) , evj (Stage.Tf (st (suc j)) (v (dn (suc j)) "X")) ,
    refl , AtD.Ok.L≈ ok , AtD.Ok.T≈ ok
    where
    open LeftG (envO (hTL c (suc j)) X′ W′) (tgF (suc f)) c using (st; dn; module AtD; ok-all)
    evj : Tm → Tab O K
    evj = Eval.ev (envO (hTL c (suc j)) X′ W′) cmAll (tgF (suc f))
    ok : AtD.Ok (dn (suc j)) (st (suc j))
    ok = ok-all (suc j) (dn (suc j)) (λ i q → Qb N i f (le-lt i j (suc N) q pN) (le-lt i j (suc f) q pf))
                (lt-suc (suc (k + suc j)))

  Q : ∀ j f → T (j <ℕ suc f) → HeadOKL {O} {K} (tgF (suc f)) c (hTL c j)
  Q j f p = Qb j j f (lt-suc j) p

  -- tgAll is correct on every head
  QAll : ∀ j → HeadOKL {O} {K} tgAll c (hTL c j)
  QAll zero    = Q zero (tagBase (hTL c zero)) tt
  QAll (suc j) = Q (suc j) (tagBase (hTL c (suc j)))
                   (<-trans′ j (suc j) (suc (suc (k + suc j))) (lt-suc j)
                     (<-trans′ (suc j) (suc (k + suc j)) (suc (suc (k + suc j))) (lt-plus′ k (suc j)) (lt-suc (suc (k + suc j)))))

------------------------------------------------------------------------
-- The faces of a tagged operation's table whose two boundary tables
-- agree with one bounded table C.

private
  inR-ne′ : ∀ l n → inR l n ≡ true → (l ==ℕ n) ≡ false
  inR-ne′ (suc l) n e = lt-ne (suc l) n (≡true→T e)

  inR-top′ : ∀ d → (d ==ℕ 0) ≡ false → inR d (suc d) ≡ true
  inR-top′ (suc d) _ = T→≡ (lt-suc d)

module OpFace {O K : Set} (tg : Tag) (SS TT A1 A2 C : Tab O K)
              (d0 : (tagBase tg ==ℕ 0) ≡ false) (bC : Bounded (tagBase tg) C)
              (hS : SS ≈T C) (hT : TT ≈T C) where
  d : Nat
  d = tagBase tg
  OP : Tab O K
  OP = apply (opSh tg) (in4 SS TT A1 A2)
  private
    ins = in4 SS TT A1 A2

  faceS : apply (faceSh false (suc d)) (in1 OP) ≈T C
  faceS = sym (b-dm bC) , ≈T-lo hS , trans (ifF d0) (≈T-hi hT) , sl , tl , tp
    where
    sl : ∀ l → s (apply (faceSh false (suc d)) (in1 OP)) l ≈S s C l
    sl l = go (inR l d) refl
      where go : ∀ b → inR l d ≡ b → s (apply (faceSh false (suc d)) (in1 OP)) l ≈S s C l
            go true  e = ≈S-trans (≡⇒≈S (trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d)))
                                                          (cong (evalLE ins) (ifF (inR-ne′ l d e))))))
                                  (≈T-s hS l)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bC l e)))
    tl : ∀ l → t (apply (faceSh false (suc d)) (in1 OP)) l ≈S t C l
    tl l = go (inR l d) refl
      where go : ∀ b → inR l d ≡ b → t (apply (faceSh false (suc d)) (in1 OP)) l ≈S t C l
            go true  e = ≈S-trans (≡⇒≈S (trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d)))
                                                          (cong (evalLE ins) (ifF (inR-ne′ l d e))))))
                                  (≈T-t hT l)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bC l e)))
    tp : top (apply (faceSh false (suc d)) (in1 OP)) ≈S top C
    tp = ≈S-trans (≡⇒≈S (trans (ifF d0) (trans (ifT (inR-top′ d d0)) (cong (evalLE ins) (ifT (==-refl d))))))
                  (≈T-top hS)

  faceT : apply (faceSh true (suc d)) (in1 OP) ≈T C
  faceT = sym (b-dm bC) , trans (ifF d0) (≈T-lo hS) , trans (ifF d0) (≈T-hi hT) , sl , tl , tp
    where
    sl : ∀ l → s (apply (faceSh true (suc d)) (in1 OP)) l ≈S s C l
    sl l = go (inR l d) refl
      where go : ∀ b → inR l d ≡ b → s (apply (faceSh true (suc d)) (in1 OP)) l ≈S s C l
            go true  e = ≈S-trans (≡⇒≈S (trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d)))
                                                          (cong (evalLE ins) (ifF (inR-ne′ l d e))))))
                                  (≈T-s hS l)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-s bC l e)))
    tl : ∀ l → t (apply (faceSh true (suc d)) (in1 OP)) l ≈S t C l
    tl l = go (inR l d) refl
      where go : ∀ b → inR l d ≡ b → t (apply (faceSh true (suc d)) (in1 OP)) l ≈S t C l
            go true  e = ≈S-trans (≡⇒≈S (trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d)))
                                                          (cong (evalLE ins) (ifF (inR-ne′ l d e))))))
                                  (≈T-t hT l)
            go false e = ≈S-trans (≡⇒≈S (ifF e)) (≡⇒≈S (sym (b-t bC l e)))
    tp : top (apply (faceSh true (suc d)) (in1 OP)) ≈S top C
    tp = ≈S-trans (≡⇒≈S (trans (ifF d0) (trans (ifT (inR-top′ d d0)) (cong (evalLE ins) (ifT (==-refl d))))))
                  (≈T-top hT)

------------------------------------------------------------------------
-- Result (left family): for every positive cut k = suc c and every
-- number n of variations, in the Gray reading (cmAll, tgAll), under any
-- valuation, the source and target faces of varL_{k,n}(X, G) have the
-- tables of its boundary terms OpSpec.srcO / tgtO (SigP.varOp false k n);
-- and the same after any FreeP substitution (the Gray boundary
-- conditions FreeP.Models sat-src / sat-tgt of varOp false k n).

open import CaTTExp.Uniform.FreeP using (Sub; sub)
open import CaTTExp.Uniform.FreeGray using (sub-ev)

module VarLGray (c n : Nat) where
  private
    k K2 d : Nat
    k = suc c
    K2 = suc (suc k)
    d = suc (suc (k + n))
    tV : Tag
    tV = varT false k n
    Xv Gv : Tm
    Xv = v d "X"
    Gv = v K2 "G"

  module _ {O K : Set} (ρ : Nat → String → Tab O K) where
    private
      X W : Tab O K
      X = ρ d "X"
      W = ρ K2 "G"
      C : Tab O K
      C = CG k d X W X W
      -- the boundary tables inside the operation's own table
      module In = LeftG (envO tV X W) (tgF (suc (suc (k + n)))) c
      okIn : In.AtD.Ok d (In.st n)
      okIn = In.ok-all n d (λ i q → FuelL.Q c i (suc (k + n))
                              (<-trans′ i n (suc (suc (k + n))) q
                                (<-trans′ n (suc (k + n)) (suc (suc (k + n))) (lt-plus′ k n) (lt-suc (suc (k + n))))))
                         (lt-suc (suc (k + n)))
      -- the boundary terms, read in tgAll under ρ
      module Out = LeftG ρ tgAll c
      okOut : Out.AtD.Ok d (Out.st n)
      okOut = Out.ok-all n d (λ i _ → FuelL.QAll c i) (lt-suc (suc (k + n)))
      module OF = OpFace tV (Eval.ev (envO tV X W) cmAll (tgF (suc (suc (k + n)))) (OpSpec.srcO (varOp false k n)))
                    (Eval.ev (envO tV X W) cmAll (tgF (suc (suc (k + n)))) (OpSpec.tgtO (varOp false k n)))
                    X W C refl (CG-bd k d X W X W) (In.AtD.Ok.L≈ okIn) (In.AtD.Ok.T≈ okIn)

    varL-src : Eval.ev ρ cmAll tgAll (sF (suc d) (opT tV Xv Gv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.srcO (varOp false k n))
    varL-src = ≈T-trans OF.faceS (≈T-sym (Out.AtD.Ok.L≈ okOut))

    varL-tgt : Eval.ev ρ cmAll tgAll (tF (suc d) (opT tV Xv Gv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.tgtO (varOp false k n))
    varL-tgt = ≈T-trans OF.faceT (≈T-sym (Out.AtD.Ok.T≈ okOut))

  module _ {O K : Set} (gt : Nat → String → Tab O K) (σ : Sub) where
    varL-src-sub : Eval.ev gt cmAll tgAll (sF (suc d) (sub σ (opT tV Xv Gv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.srcO (varOp false k n)))
    varL-src-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (sF (suc d) (opT tV Xv Gv))))
        (≈T-trans (varL-src (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.srcO (varOp false k n))))))

    varL-tgt-sub : Eval.ev gt cmAll tgAll (tF (suc d) (sub σ (opT tV Xv Gv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.tgtO (varOp false k n)))
    varL-tgt-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (tF (suc d) (opT tV Xv Gv))))
        (≈T-trans (varL-tgt (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.tgtO (varOp false k n))))))

  -- these are the operation's own fields
  varL-fields : (OpSpec.applied (varOp false k n) ≡ opT tV Xv Gv) × (dim (OpSpec.applied (varOp false k n)) ≡ suc d)
  varL-fields = refl , refl

------------------------------------------------------------------------
-- The right family (SigP.varOp true) at the cut k = suc c: the fixed
-- (k+2)-cell F is on the source side, the moving cell Y on the target
-- side, and the closed form is CG κ D Z W W Z.

HeadOKR : ∀ {O K : Set} → (Tag → Tab O K → Tab O K → Tab O K) → Nat → Tag → Set
HeadOKR {O} {K} tg c t = ∀ (W′ Y′ : Tab O K) → Σ (Tab O K) λ SS → Σ (Tab O K) λ TT →
  (tg t W′ Y′ ≡ apply (opSh t) (in4 SS TT W′ Y′)) ×
  (SS ≈T CG (suc c) (tagBase t) Y′ W′ W′ Y′) × (TT ≈T CG (suc c) (tagBase t) Y′ W′ W′ Y′)

module RightG {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) (c : Nat) where
  open GEv gen tg

  k κ : Nat
  k = suc c
  κ = k

  Fv : Tm
  Fv = v (suc (suc k)) "F"
  W : Tab O K
  W = gen (suc (suc k)) "F"

  dn : Nat → Nat
  dn n = suc (suc (k + n))

  st : Nat → Stage
  st n = varStage true k n Fv

  E-eq : ∀ n y → Stage.E (st n) y ≡ opT (hTR c n) Fv y
  E-eq zero    y = refl
  E-eq (suc n) y = refl

  tb-eq : ∀ n → tagBase (hTR c n) ≡ dn n
  tb-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  tb-eq (suc n) = refl

  mdim-eq : ∀ n → Stage.mdim (st n) ≡ tagBase (hTR c n)
  mdim-eq zero    = refl
  mdim-eq (suc n) = trans (cong suc (trans (mdim-eq n) (tb-eq n))) (cong (λ e → suc (suc e)) (sym (+-sucR k n)))

  hc : ∀ n → (tagCut (hTR c n) ==ℕ 0) ≡ false
  hc zero    = refl
  hc (suc n) = refl

  module AtD (D : Nat) where
    Z : Tab O K
    Z = gen D "Y"
    z : Tm
    z = v D "Y"
    C : Tab O K
    C = CG κ D Z W W Z

    record Ok (s : Stage) : Set where
      field
        L≈ : ev (Stage.Lf s z) ≈T C
        T≈ : ev (Stage.Tf s z) ≈T C
        Ld : dim (Stage.Lf s z) ≡ D
        Td : dim (Stage.Tf s z) ≡ D
    open Ok

    faceAt : ∀ b m → T (0 <ℕ m) → T (m <ℕ D) → FaceOf b m Z (ev (face m b z))
    faceAt b (suc j) _ p = face-v b j D "Y" p

    stepR : ∀ (s : Stage) (h : Tm → Tm) (t : Tag) → (∀ y → Stage.E s y ≡ opT t Fv y) →
            Stage.mdim s ≡ tagBase t → (tagCut t ==ℕ 0) ≡ false →
            T (suc κ <ℕ tagBase t) → T (tagBase t <ℕ D) → HeadOKR tg c t → Ok s → Ok (rightV h s)
    stepR s h t hE em ec kd dD hok ok = record { L≈ = L′ ; T≈ = T′ ; Ld = Ld′ ; Td = Td′ }
      where
      d m : Nat
      d = tagBase t
      m = Stage.mdim s
      d0 : (d ==ℕ 0) ≡ false
      d0 = lt-ne′ 0 d (<-trans′ 0 (suc κ) d tt kd)
      m<D : T (m <ℕ D)
      m<D = subst (λ i → T (i <ℕ D)) (sym em) dD
      0<m : T (0 <ℕ m)
      0<m = subst (λ i → T (0 <ℕ i)) (sym em) (<-trans′ 0 (suc κ) d tt kd)
      x⁻ x⁺ : Tm
      x⁻ = face m false z
      x⁺ = face m true z
      F⁻ F⁺ : Tab O K
      F⁻ = ev x⁻
      F⁺ = ev x⁺
      fa⁻ : FaceOf false d Z F⁻
      fa⁻ = subst (λ i → FaceOf false i Z F⁻) em (faceAt false m 0<m m<D)
      fa⁺ : FaceOf true d Z F⁺
      fa⁺ = subst (λ i → FaceOf true i Z F⁺) em (faceAt true m 0<m m<D)
      dimE : ∀ y → dim (Stage.E s y) ≡ suc d
      dimE y = cong dim (hE y)
      hd⁻ = hok W F⁻
      hd⁺ = hok W F⁺
      SS⁻ TT⁻ SS⁺ TT⁺ H⁻ H⁺ : Tab O K
      SS⁻ = fst hd⁻
      TT⁻ = fst (snd hd⁻)
      SS⁺ = fst hd⁺
      TT⁺ = fst (snd hd⁺)
      H⁻ = apply (opSh t) (in4 SS⁻ TT⁻ W F⁻)
      H⁺ = apply (opSh t) (in4 SS⁺ TT⁺ W F⁺)
      evE⁻ : ev (Stage.E s x⁻) ≡ H⁻
      evE⁻ = trans (cong ev (hE x⁻)) (fst (snd (snd hd⁻)))
      evE⁺ : ev (Stage.E s x⁺) ≡ H⁺
      evE⁺ = trans (cong ev (hE x⁺)) (fst (snd (snd hd⁺)))
      agL : AgreeL d H⁻ C
      agL = HeadAg.headL c t ec D Z W F⁻ SS⁻ TT⁻ W Z W F⁻ W F⁻ fa⁻ kd dD (fst (snd (snd (snd hd⁻))))
              (λ l e → refl) refl
      agR : AgreeR d H⁺ C
      agR = HeadAg.headR c t ec D Z W F⁺ SS⁺ TT⁺ W Z W F⁺ W F⁺ fa⁺ kd dD (snd (snd (snd (snd hd⁺))))
              (λ l e → trans (f-t fa⁺ l) (ifT (inR-mono l (suc κ) d e kd))) (f-hi fa⁺)
      bC = CG-bd κ D Z W W Z
      cases = lt-suc-cases (suc d) D dD
      -- source: the previous source, then the head on the target face
      L′ : ev (paste (Stage.Lf s z) (Stage.E s x⁺)) ≈T C
      L′ with cases
      ... | inj₂ eq = ≈T-trans (≡⇒≈T (cong ev (paste-eq (Stage.Lf s z) (Stage.E s x⁺) (suc d) (trans (Ld ok) (sym eq)) (dimE x⁺))))
                        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (L≈ ok) (≡⇒≈T evE⁺)))
                          (Flank.right-eq d D d0 H⁺ C bC eq agR))
      ... | inj₁ lt = ≈T-trans (≡⇒≈T (cong ev (paste-gt (Stage.Lf s z) (Stage.E s x⁺) D (suc d) (Ld ok) (dimE x⁺) lt)))
                        (≈T-trans (apply-cong (rgtSh (suc d) D) (in2-cong (L≈ ok) (≡⇒≈T evE⁺)))
                          (Flank.right-lt d D d0 H⁺ C bC lt agR))
      -- target: the head on the source face, then the previous target
      T′ : ev (paste (Stage.E s x⁻) (Stage.Tf s z)) ≈T C
      T′ with cases
      ... | inj₂ eq = ≈T-trans (≡⇒≈T (cong ev (paste-eq (Stage.E s x⁻) (Stage.Tf s z) (suc d) (dimE x⁻) (trans (Td ok) (sym eq)))))
                        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (≡⇒≈T evE⁻) (T≈ ok)))
                          (Flank.left-eq d D d0 H⁻ C bC eq agL))
      ... | inj₁ lt = ≈T-trans (≡⇒≈T (cong ev (paste-lt (Stage.E s x⁻) (Stage.Tf s z) (suc d) D (dimE x⁻) (Td ok) lt)))
                        (≈T-trans (apply-cong (lftSh (suc d) D) (in2-cong (≡⇒≈T evE⁻) (T≈ ok)))
                          (Flank.left-lt d D d0 H⁻ C bC lt agL))
      Ld′ : dim (paste (Stage.Lf s z) (Stage.E s x⁺)) ≡ D
      Ld′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.Lf s z) (Stage.E s x⁺) (suc d) (trans (Ld ok) (sym eq)) (dimE x⁺)) eq
      ... | inj₁ lt = dim-paste-gt (Stage.Lf s z) (Stage.E s x⁺) D (suc d) (Ld ok) (dimE x⁺) lt
      Td′ : dim (paste (Stage.E s x⁻) (Stage.Tf s z)) ≡ D
      Td′ with cases
      ... | inj₂ eq = trans (dim-paste-eq (Stage.E s x⁻) (Stage.Tf s z) (suc d) (dimE x⁻) (trans (Td ok) (sym eq))) eq
      ... | inj₁ lt = dim-paste-lt (Stage.E s x⁻) (Stage.Tf s z) (suc d) D (dimE x⁻) (Td ok) lt

  private
    K1 K2 : Nat
    K1 = suc k
    K2 = suc K1

  module BaseAt (D : Nat) (p : T (K1 <ℕ D)) where
    z : Tm
    z = v D "Y"
    open BaseR c (gen D "Y") W (ev (face K1 false z)) (ev (face K1 true z))
               (ev (face K1 false Fv)) (ev (face K1 true Fv))
               (face-v false k D "Y" p) (face-v true k D "Y" p)
               (face-v false k K2 "F" (lt-suc K1)) (face-v true k K2 "F" (lt-suc K1)) public
      hiding (κ; K1; K2)
    dxZ : ∀ b → dim (face K1 b z) ≡ K1
    dxZ b = face-dim K1 D b "Y" p
    dxF : ∀ b → dim (face K1 b Fv) ≡ K1
    dxF b = face-dim K1 K2 b "F" (lt-suc K1)
    -- the fixed cell whiskered by a face of the moving one
    evQ : ∀ b → ev (paste Fv (face K1 b z)) ≡ apply (rgtSh K1 K2) (in2 W (ev (face K1 b z)))
    evQ b = cong ev (paste-gt Fv (face K1 b z) K2 K1 refl (dxZ b) (lt-suc K1))
    dQ : ∀ b → dim (paste Fv (face K1 b z)) ≡ K2
    dQ b = dim-paste-gt Fv (face K1 b z) K2 K1 refl (dxZ b) (lt-suc K1)
    -- a face of the fixed cell whiskering the moving one
    evP : ∀ b → ev (paste (face K1 b Fv) z) ≡ apply (lftSh K1 D) (in2 (ev (face K1 b Fv)) (gen D "Y"))
    evP b = cong ev (paste-lt (face K1 b Fv) z K1 D (dxF b) refl p)
    dP : ∀ b → dim (paste (face K1 b Fv) z) ≡ D
    dP b = dim-paste-lt (face K1 b Fv) z K1 D (dxF b) refl p

  base-lt : ∀ D → T (K2 <ℕ D) → AtD.Ok D (st 0)
  base-lt D kD = record
    { L≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-gt (paste (face K1 false Fv) z) (paste Fv (face K1 true z)) D K2 (dP false) (dQ true) kD))
                                (cong₂ (λ X Y → apply (rgtSh K2 D) (in2 X Y)) (evP false) (evQ true))))
                    (srcR-lt D kD)
    ; T≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-lt (paste Fv (face K1 false z)) (paste (face K1 true Fv) z) K2 D (dQ false) (dP true) kD))
                                (cong₂ (λ X Y → apply (lftSh K2 D) (in2 X Y)) (evQ false) (evP true))))
                    (tgtR-lt D kD)
    ; Ld = dim-paste-gt (paste (face K1 false Fv) z) (paste Fv (face K1 true z)) D K2 (dP false) (dQ true) kD
    ; Td = dim-paste-lt (paste Fv (face K1 false z)) (paste (face K1 true Fv) z) K2 D (dQ false) (dP true) kD
    }
    where open BaseAt D (<-trans′ K1 K2 D (lt-suc K1) kD)

  base-eq : AtD.Ok K2 (st 0)
  base-eq = record
    { L≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-eq (paste (face K1 false Fv) z) (paste Fv (face K1 true z)) K2 (dP false) (dQ true)))
                                (cong₂ (λ X Y → apply (compSh K2) (in2 X Y)) (evP false) (evQ true))))
                    srcR-eq
    ; T≈ = ≈T-trans (≡⇒≈T (trans (cong ev (paste-eq (paste Fv (face K1 false z)) (paste (face K1 true Fv) z) K2 (dQ false) (dP true)))
                                (cong₂ (λ X Y → apply (compSh K2) (in2 X Y)) (evQ false) (evP true))))
                    tgtR-eq
    ; Ld = dim-paste-eq (paste (face K1 false Fv) z) (paste Fv (face K1 true z)) K2 (dP false) (dQ true)
    ; Td = dim-paste-eq (paste Fv (face K1 false z)) (paste (face K1 true Fv) z) K2 (dQ false) (dP true)
    }
    where open BaseAt K2 (lt-suc K1)

  base : ∀ D → T (K1 <ℕ D) → AtD.Ok D (st 0)
  base D p with lt-suc-cases K2 D p
  ... | inj₁ lt = base-lt D lt
  ... | inj₂ eq = subst (λ D′ → AtD.Ok D′ (st 0)) eq base-eq

  ok-all : ∀ n D → (∀ i → T (i <ℕ n) → HeadOKR tg c (hTR c i)) → T (suc (k + n) <ℕ D) → AtD.Ok D (st n)
  ok-all zero    D hs p = base D (subst (λ e → T (suc e <ℕ D)) (+-zeroR k) p)
  ok-all (suc n) D hs p =
    AtD.stepR D (st n) (λ y → opT (varT true k (suc n)) Fv y) (hTR c n) (E-eq n) (mdim-eq n) (hc n)
      kd dD (hs n (lt-suc n)) (ok-all n D (λ i q → hs i (<-trans′ i n (suc n) q (lt-suc n))) p′)
    where
    kd : T (suc κ <ℕ tagBase (hTR c n))
    kd = subst (λ e → T (suc κ <ℕ e)) (sym (tb-eq n)) (lt-plus k n)
    dnD : T (dn n <ℕ D)
    dnD = subst (λ e → T (suc e <ℕ D)) (+-sucR k n) p
    dD : T (tagBase (hTR c n) <ℕ D)
    dD = subst (λ e → T (e <ℕ D)) (sym (tb-eq n)) dnD
    p′ : T (suc (k + n) <ℕ D)
    p′ = <-trans′ (suc (k + n)) (dn n) D (lt-suc (suc (k + n))) dnD

module FuelR {O K : Set} (c : Nat) where
  private
    k K1 K2 : Nat
    k = suc c
    K1 = suc k
    K2 = suc K1

  sqOK : ∀ (tgi : Tag → Tab O K → Tab O K → Tab O K) (W′ Y′ : Tab O K) →
         (Eval.ev (envO (sqT K2) W′ Y′) cmAll tgi (sqSrcT K2 (v K2 "F") (v K2 "G")) ≈T CG k K2 Y′ W′ W′ Y′) ×
         (Eval.ev (envO (sqT K2) W′ Y′) cmAll tgi (sqTgtT K2 (v K2 "F") (v K2 "G")) ≈T CG k K2 Y′ W′ W′ Y′)
  sqOK tgi W′ Y′ =
    ≈T-trans (≡⇒≈T (ev-sqSrc c (envO (sqT K2) W′ Y′) tgi)) srcR-eq ,
    ≈T-trans (≡⇒≈T (ev-sqTgt c (envO (sqT K2) W′ Y′) tgi)) tgtR-eq
    where open BaseR c Y′ W′ _ _ _ _ (face-first false (suc c) Y′) (face-first true (suc c) Y′)
                                     (face-first false (suc c) W′) (face-first true (suc c) W′)
                     using (srcR-eq; tgtR-eq)

  Qb : ∀ N j f → T (j <ℕ suc N) → T (j <ℕ suc f) → HeadOKR {O} {K} (tgF (suc f)) c (hTR c j)
  Qb N zero f _ _ W′ Y′ =
    Eval.ev (envO (sqT K2) W′ Y′) cmAll (tgF f) (sqSrcT K2 (v K2 "F") (v K2 "G")) ,
    Eval.ev (envO (sqT K2) W′ Y′) cmAll (tgF f) (sqTgtT K2 (v K2 "F") (v K2 "G")) ,
    refl , sqOK (tgF f) W′ Y′
  Qb (suc N) (suc j) (suc f) pN pf W′ Y′ =
    evj (Stage.Lf (st (suc j)) (v (dn (suc j)) "Y")) , evj (Stage.Tf (st (suc j)) (v (dn (suc j)) "Y")) ,
    refl , AtD.Ok.L≈ ok , AtD.Ok.T≈ ok
    where
    open RightG (envO (hTR c (suc j)) W′ Y′) (tgF (suc f)) c using (st; dn; module AtD; ok-all)
    evj : Tm → Tab O K
    evj = Eval.ev (envO (hTR c (suc j)) W′ Y′) cmAll (tgF (suc f))
    ok : AtD.Ok (dn (suc j)) (st (suc j))
    ok = ok-all (suc j) (dn (suc j)) (λ i q → Qb N i f (le-lt i j (suc N) q pN) (le-lt i j (suc f) q pf))
                (lt-suc (suc (k + suc j)))

  Q : ∀ j f → T (j <ℕ suc f) → HeadOKR {O} {K} (tgF (suc f)) c (hTR c j)
  Q j f p = Qb j j f (lt-suc j) p

  QAll : ∀ j → HeadOKR {O} {K} tgAll c (hTR c j)
  QAll zero    = Q zero (tagBase (hTR c zero)) tt
  QAll (suc j) = Q (suc j) (tagBase (hTR c (suc j)))
                   (<-trans′ j (suc j) (suc (suc (k + suc j))) (lt-suc j)
                     (<-trans′ (suc j) (suc (k + suc j)) (suc (suc (k + suc j))) (lt-plus′ k (suc j)) (lt-suc (suc (k + suc j)))))

------------------------------------------------------------------------
-- Result (right family): the same for varR_{k,n}(F, Y), SigP.varOp true k n.

module VarRGray (c n : Nat) where
  private
    k K2 d : Nat
    k = suc c
    K2 = suc (suc k)
    d = suc (suc (k + n))
    tV : Tag
    tV = varT true k n
    Fv Yv : Tm
    Fv = v K2 "F"
    Yv = v d "Y"

  module _ {O K : Set} (ρ : Nat → String → Tab O K) where
    private
      W Y : Tab O K
      W = ρ K2 "F"
      Y = ρ d "Y"
      C : Tab O K
      C = CG k d Y W W Y
      module In = RightG (envO tV W Y) (tgF (suc (suc (k + n)))) c
      okIn : In.AtD.Ok d (In.st n)
      okIn = In.ok-all n d (λ i q → FuelR.Q c i (suc (k + n))
                              (<-trans′ i n (suc (suc (k + n))) q
                                (<-trans′ n (suc (k + n)) (suc (suc (k + n))) (lt-plus′ k n) (lt-suc (suc (k + n))))))
                         (lt-suc (suc (k + n)))
      module Out = RightG ρ tgAll c
      okOut : Out.AtD.Ok d (Out.st n)
      okOut = Out.ok-all n d (λ i _ → FuelR.QAll c i) (lt-suc (suc (k + n)))
      module OF = OpFace tV (Eval.ev (envO tV W Y) cmAll (tgF (suc (suc (k + n)))) (OpSpec.srcO (varOp true k n)))
                    (Eval.ev (envO tV W Y) cmAll (tgF (suc (suc (k + n)))) (OpSpec.tgtO (varOp true k n)))
                    W Y C refl (CG-bd k d Y W W Y) (In.AtD.Ok.L≈ okIn) (In.AtD.Ok.T≈ okIn)

    varR-src : Eval.ev ρ cmAll tgAll (sF (suc d) (opT tV Fv Yv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.srcO (varOp true k n))
    varR-src = ≈T-trans OF.faceS (≈T-sym (Out.AtD.Ok.L≈ okOut))

    varR-tgt : Eval.ev ρ cmAll tgAll (tF (suc d) (opT tV Fv Yv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.tgtO (varOp true k n))
    varR-tgt = ≈T-trans OF.faceT (≈T-sym (Out.AtD.Ok.T≈ okOut))

  module _ {O K : Set} (gt : Nat → String → Tab O K) (σ : Sub) where
    varR-src-sub : Eval.ev gt cmAll tgAll (sF (suc d) (sub σ (opT tV Fv Yv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.srcO (varOp true k n)))
    varR-src-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (sF (suc d) (opT tV Fv Yv))))
        (≈T-trans (varR-src (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.srcO (varOp true k n))))))

    varR-tgt-sub : Eval.ev gt cmAll tgAll (tF (suc d) (sub σ (opT tV Fv Yv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.tgtO (varOp true k n)))
    varR-tgt-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (tF (suc d) (opT tV Fv Yv))))
        (≈T-trans (varR-tgt (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.tgtO (varOp true k n))))))

  varR-fields : (OpSpec.applied (varOp true k n) ≡ opT tV Fv Yv) × (dim (OpSpec.applied (varOp true k n)) ≡ suc d)
  varR-fields = refl , refl
