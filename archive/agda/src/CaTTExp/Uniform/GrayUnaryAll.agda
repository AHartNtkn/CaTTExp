------------------------------------------------------------------------
-- The unary family (SigP.varOp) in the Gray reading, in every degree,
-- at every cut, including cut 0 (S50 (b); notes/archive/uniform-checker.md
-- §1.10). This file: the shared lemmas and the left family; the right
-- family is GrayUnaryAllR. Supersedes GrayUnary (positive cuts only).
--
-- Results, for every cut k ≥ 0 and every n:
--
--   VarL.varL-src / varL-tgt          in the Gray reading (cmAll, tgAll),
--     under any valuation, the source and target faces of
--     varL_{k,n}(X, G) have the tables of its boundary terms
--     OpSpec.srcO / tgtO of SigP.varOp false k n;
--   VarL.varL-src-sub / -tgt-sub      the same after any FreeP
--     substitution: the Gray boundary conditions (FreeP.Models sat-src,
--     sat-tgt) of varOp false k n. No hypothesis on the tables.
--
-- Method: face naturality. At cut 0 the two boundary composites L_s(z),
-- T_s(z) of a stage do not have the same table when z has dimension
-- above the stage's own. Instead:
--   * F-lft-eq, F-lft-gt, F-rgt-eq, F-rgt-gt: the faces of a whisker's
--     Gray table are the whisker of the faces, at every rank k ≥ 1
--     (tensor products at rank 1 included);
--   * ClosedL: table-level stage tables LT s D Z W, TT s D Z W and heads
--     HL s, defined from those shapes (pasteT chooses the shape by
--     dimension, as paste does);
--   * ClosedL.FN-L / FN-T: face naturality of the stage tables, the
--     j-face of LT s D Z is LT s j (j-face of Z), for dn s ≤ j < D;
--   * ParL.par: at the stage's own dimension, LT and TT are parallel
--     (same levels below the top); the step uses only FN at the
--     previous stage;
--   * EvL.ok-all: the terms read as those tables, for any reading of the
--     tags that agrees with HL on the heads; FuelL: tgF and tgAll do;
--   * OpFace: so the tagged operation's faces are its boundary tables.
-- Levels are compared up to set equality (GrayTab's ≈T, ≈S).
------------------------------------------------------------------------
module CaTTExp.Uniform.GrayUnaryAll where

open import CaTTExp.Prelude
open import Agda.Builtin.String using (String)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import CaTTExp.Uniform.ListKit
open import CaTTExp.Uniform.SuppAlg
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.GrayTab
open import CaTTExp.Uniform.FreeChain using (lt-ne; gt-nlt; gt-ne; <-irr; ==-refl; T→≡; <-trans′)
open import CaTTExp.Uniform.GrayUnary using (FaceOf; face-first; module GEv)
open FaceOf

------------------------------------------------------------------------
-- Arithmetic and Booleans.

private
  lt-suc : ∀ n → T (n <ℕ suc n)
  lt-suc zero    = tt
  lt-suc (suc n) = lt-suc n

  ≡true→T : ∀ {b} → b ≡ true → T b
  ≡true→T refl = tt

  ifT : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  ifT refl = refl
  ifF : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  ifF refl = refl

  lt-ne′ : ∀ a b → T (a <ℕ b) → (b ==ℕ a) ≡ false
  lt-ne′ zero    (suc b) _ = refl
  lt-ne′ (suc a) (suc b) p = lt-ne′ a b p

  inR-in : ∀ l j → T (0 <ℕ l) → T (l <ℕ j) → inR l j ≡ true
  inR-in (suc l) j _ p = T→≡ p

  inR-mono : ∀ l n m → inR l n ≡ true → T (n <ℕ m) → inR l m ≡ true
  inR-mono (suc l) n m e p = T→≡ (<-trans′ (suc l) n m (≡true→T e) p)

  ≡⇒≈T : ∀ {O K} {A B : Tab O K} → A ≡ B → A ≈T B
  ≡⇒≈T refl = ≈T-refl

  if-cong : ∀ {A : Set} (R : A → A → Set) b {x x′ y y′} → R x x′ → R y y′ →
            R (if b then x else y) (if b then x′ else y′)
  if-cong R true  p q = p
  if-cong R false p q = q

------------------------------------------------------------------------
-- Faces as tables.

module _ {O K : Set} where
  -- the j-face of a table, in one step
  FT : Bool → Nat → Tab O K → Tab O K
  FT b j A = apply (faceSh b (suc j)) (in1 A)

  ft-face : ∀ b j (Z : Tab O K) → T (0 <ℕ j) → FaceOf b j Z (FT b j Z)
  ft-face b (suc j) Z _ = face-first b j Z

  face-uniq : ∀ {b j} {Z A A′ : Tab O K} → FaceOf b j Z A → FaceOf b j Z A′ → A ≈T A′
  face-uniq fa fa′ = trans (f-dm fa) (sym (f-dm fa′)) , trans (f-lo fa) (sym (f-lo fa′)) , trans (f-hi fa) (sym (f-hi fa′)) ,
                     (λ l → ≡⇒≈S (trans (f-s fa l) (sym (f-s fa′ l)))) , (λ l → ≡⇒≈S (trans (f-t fa l) (sym (f-t fa′ l)))) ,
                     ≡⇒≈S (trans (f-top fa) (sym (f-top fa′)))

  -- a face of a face is a face
  face-trans : ∀ {b′ a b j} {Z X A : Tab O K} → T (0 <ℕ a) → T (a <ℕ j) →
               FaceOf b′ a X A → FaceOf b j Z X → FaceOf b′ a Z A
  face-trans {b′} {a} {b} {j} {Z} {X} {A} a0 aj fA fX = record
    { f-dm = f-dm fA ; f-lo = trans (f-lo fA) (f-lo fX) ; f-hi = trans (f-hi fA) (f-hi fX)
    ; f-s = λ l → go (inR l a) refl (f-s fA l) (f-s fX l)
    ; f-t = λ l → go (inR l a) refl (f-t fA l) (f-t fX l)
    ; f-top = tp b′ (f-top fA)
    }
    where
    ea : inR a j ≡ true
    ea = inR-in a j a0 aj
    go : ∀ {l} {x z : SExp K} {y : SExp K} c → inR l a ≡ c → y ≡ (if inR l a then x else []) →
         x ≡ (if inR l j then z else []) → y ≡ (if inR l a then z else [])
    go {l} true  e p q = trans p (trans (ifT e) (trans q (trans (ifT (inR-mono l a j e aj)) (sym (ifT e)))))
    go false e p q = trans p (trans (ifF e) (sym (ifF e)))
    tp : ∀ b′ → top A ≡ (if b′ then t X a else s X a) → top A ≡ (if b′ then t Z a else s Z a)
    tp false p = trans p (trans (f-s fX a) (ifT ea))
    tp true  p = trans p (trans (f-t fX a) (ifT ea))

  ft-ft : ∀ b′ a b j (Z : Tab O K) → T (0 <ℕ a) → T (a <ℕ j) → FT b′ a (FT b j Z) ≈T FT b′ a Z
  ft-ft b′ a b j Z a0 aj =
    face-uniq (face-trans a0 aj (ft-face b′ a (FT b j Z) a0) (ft-face b j Z (<-trans′ 0 a j a0 aj))) (ft-face b′ a Z a0)

------------------------------------------------------------------------
-- The shapes as table operations, and paste on tables.

module _ {O K : Set} where
  compT : Nat → Tab O K → Tab O K → Tab O K
  compT n X Y = apply (compSh n) (in2 X Y)
  lftT rgtT : Nat → Nat → Tab O K → Tab O K → Tab O K
  lftT k n X Y = apply (lftSh k n) (in2 X Y)
  rgtT k n X Y = apply (rgtSh k n) (in2 X Y)

  pasteT : Nat → Nat → Tab O K → Tab O K → Tab O K
  pasteT p q X Y = if p ==ℕ q then compT p X Y else if p <ℕ q then lftT p q X Y else rgtT q p X Y

  pasteT-eq : ∀ p (X Y : Tab O K) → pasteT p p X Y ≡ compT p X Y
  pasteT-eq p X Y = ifT (==-refl p)
  pasteT-lt : ∀ p q (X Y : Tab O K) → T (p <ℕ q) → pasteT p q X Y ≡ lftT p q X Y
  pasteT-lt p q X Y pq = trans (ifF (lt-ne p q pq)) (ifT (T→≡ pq))
  pasteT-gt : ∀ p q (X Y : Tab O K) → T (q <ℕ p) → pasteT p q X Y ≡ rgtT q p X Y
  pasteT-gt p q X Y qp = trans (ifF (gt-ne p q qp)) (ifF (gt-nlt p q qp))

  pasteT-cong : ∀ p q {X X′ Y Y′ : Tab O K} → X ≈T X′ → Y ≈T Y′ → pasteT p q X Y ≈T pasteT p q X′ Y′
  pasteT-cong p q h k = if-cong _≈T_ (p ==ℕ q) (apply-cong (compSh p) (in2-cong h k))
                          (if-cong _≈T_ (p <ℕ q) (apply-cong (lftSh p q) (in2-cong h k)) (apply-cong (rgtSh q p) (in2-cong h k)))

  ft-cong : ∀ b j {X X′ : Tab O K} → X ≈T X′ → FT b j X ≈T FT b j X′
  ft-cong b j h = apply-cong (faceSh b (suc j)) (in1-cong h)

------------------------------------------------------------------------
-- Face naturality of the whiskers, on tables (every rank k ≥ 1, so the
-- tensor products of rank 1 are included).

module _ {O K : Set} where
  private
    ag : ∀ (ins ins′ : Nat → Tab O K) (e1 e2 e3 e4 : LE) →
         evalLE ins e1 ≡ evalLE ins′ e1 → evalLE ins e2 ≡ evalLE ins′ e2 →
         evalLE ins e3 ≡ evalLE ins′ e3 → evalLE ins e4 ≡ evalLE ins′ e4 → ∀ b1 b2 b3 →
         evalLE ins (if b1 then e1 else if b2 then e2 else if b3 then e3 else e4)
         ≡ evalLE ins′ (if b1 then e1 else if b2 then e2 else if b3 then e3 else e4)
    ag ins ins′ e1 e2 e3 e4 p1 p2 p3 p4 true  _     _     = p1
    ag ins ins′ e1 e2 e3 e4 p1 p2 p3 p4 false true  _     = p2
    ag ins ins′ e1 e2 e3 e4 p1 p2 p3 p4 false false true  = p3
    ag ins ins′ e1 e2 e3 e4 p1 p2 p3 p4 false false false = p4

  F-lft-eq : ∀ b k n (X Y A B : Tab O K) → T (0 <ℕ k) → T (k <ℕ n) →
             FaceOf b k (lftT k n X Y) A → FaceOf b k Y B → A ≈T compT k X B
  F-lft-eq b (suc k) n X Y A B _ kn fA fB = f-dm fA , f-lo fA , hp , sl , tl , tp b fA fB
    where
    n0 : (n ==ℕ 0) ≡ false
    n0 = lt-ne′ 0 n (<-trans′ 0 (suc k) n tt kn)
    hp : hi A ≡ hi (compT (suc k) X B)
    hp = trans (f-hi fA) (trans (ifF n0) (sym (f-hi fB)))
    sl : ∀ l → s A l ≈S s (compT (suc k) X B) l
    sl zero rewrite f-s fA zero = ≈S-refl
    sl (suc l) rewrite f-s fA (suc l) with l <ℕ k in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc k) n (≡true→T e) kn) | e = ≈S-refl
    tl : ∀ l → t A l ≈S t (compT (suc k) X B) l
    tl zero rewrite f-t fA zero = ≈S-refl
    tl (suc l) rewrite f-t fA (suc l) with l <ℕ k in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc k) n (≡true→T e) kn) | e | f-t fB (suc l) | e = ≈S-refl
    tp : ∀ b → FaceOf b (suc k) (lftT (suc k) n X Y) A → FaceOf b (suc k) Y B → top A ≈S top (compT (suc k) X B)
    tp false fA fB rewrite f-top fA | T→≡ kn | <-irr k with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB | ==-refl k = ≈S-refl
    tp true fA fB rewrite f-top fA | T→≡ kn | <-irr k with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB | ==-refl k = ≈S-refl

  F-lft-gt : ∀ b k j n (X Y A B : Tab O K) → T (0 <ℕ k) → T (k <ℕ j) → T (j <ℕ n) →
             FaceOf b j (lftT k n X Y) A → FaceOf b j Y B → A ≈T lftT k j X B
  F-lft-gt b (suc k) (suc j) n X Y A B _ kj jn fA fB = f-dm fA , f-lo fA , hp , sl , tl , tp b fA fB
    where
    n0 : (n ==ℕ 0) ≡ false
    n0 = lt-ne′ 0 n (<-trans′ 0 (suc j) n tt jn)
    hp : hi A ≡ hi (lftT (suc k) (suc j) X B)
    hp = trans (f-hi fA) (trans (ifF n0) (sym (f-hi fB)))
    sl : ∀ l → s A l ≈S s (lftT (suc k) (suc j) X B) l
    sl zero rewrite f-s fA zero = ≈S-refl
    sl (suc l) rewrite f-s fA (suc l) with l <ℕ j in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc j) n (≡true→T e) jn) with l <ℕ k | k ==ℕ 0 | l ==ℕ k
    ...   | b1 | b2 | b3 = ≡⇒≈S (ag _ _ (sA 0 (suc l)) (topA 0 ·E sA 1 (suc l)) (topA 0 ∪E sA 1 (suc l)) (sA 1 (suc l))
                              refl (cong (prodE (top X)) sY) (cong (top X ++_) sY) sY b1 b2 b3)
      where sY = sym (trans (f-s fB (suc l)) (ifT e))
    tl : ∀ l → t A l ≈S t (lftT (suc k) (suc j) X B) l
    tl zero rewrite f-t fA zero = ≈S-refl
    tl (suc l) rewrite f-t fA (suc l) with l <ℕ j in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc j) n (≡true→T e) jn) with l <ℕ k | k ==ℕ 0 | l ==ℕ k
    ...   | b1 | b2 | b3 = ≡⇒≈S (ag _ _ (tA 1 (suc l)) (topA 0 ·E tA 1 (suc l)) (topA 0 ∪E tA 1 (suc l)) (tA 1 (suc l))
                              tY (cong (prodE (top X)) tY) (cong (top X ++_) tY) tY b1 b2 b3)
      where tY = sym (trans (f-t fB (suc l)) (ifT e))
    tp : ∀ b → FaceOf b (suc j) (lftT (suc k) n X Y) A → FaceOf b (suc j) Y B → top A ≈S top (lftT (suc k) (suc j) X B)
    tp false fA fB rewrite f-top fA | T→≡ jn | gt-nlt j k kj | gt-ne j k kj with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB = ≈S-refl
    tp true fA fB rewrite f-top fA | T→≡ jn | gt-nlt j k kj | gt-ne j k kj with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB = ≈S-refl

  F-rgt-eq : ∀ b k n (X Y A B : Tab O K) → T (0 <ℕ k) → T (k <ℕ n) →
             FaceOf b k (rgtT k n X Y) A → FaceOf b k X B → A ≈T compT k B Y
  F-rgt-eq b (suc k) n X Y A B _ kn fA fB = f-dm fA , trans (f-lo fA) (sym (f-lo fB)) , hp , sl , tl , tp b fA fB
    where
    n0 : (n ==ℕ 0) ≡ false
    n0 = lt-ne′ 0 n (<-trans′ 0 (suc k) n tt kn)
    hp : hi A ≡ hi (compT (suc k) B Y)
    hp = trans (f-hi fA) (ifF n0)
    sl : ∀ l → s A l ≈S s (compT (suc k) B Y) l
    sl zero rewrite f-s fA zero = ≈S-refl
    sl (suc l) rewrite f-s fA (suc l) with l <ℕ k in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc k) n (≡true→T e) kn) | e | f-s fB (suc l) | e = ≈S-refl
    tl : ∀ l → t A l ≈S t (compT (suc k) B Y) l
    tl zero rewrite f-t fA zero = ≈S-refl
    tl (suc l) rewrite f-t fA (suc l) with l <ℕ k in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc k) n (≡true→T e) kn) | e = ≈S-refl
    tp : ∀ b → FaceOf b (suc k) (rgtT (suc k) n X Y) A → FaceOf b (suc k) X B → top A ≈S top (compT (suc k) B Y)
    tp false fA fB rewrite f-top fA | T→≡ kn | <-irr k with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB | ==-refl k = ≈S-refl
    tp true fA fB rewrite f-top fA | T→≡ kn | <-irr k with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB | ==-refl k = ≈S-refl

  F-rgt-gt : ∀ b k j n (X Y A B : Tab O K) → T (0 <ℕ k) → T (k <ℕ j) → T (j <ℕ n) →
             FaceOf b j (rgtT k n X Y) A → FaceOf b j X B → A ≈T rgtT k j B Y
  F-rgt-gt b (suc k) (suc j) n X Y A B _ kj jn fA fB = f-dm fA , trans (f-lo fA) (sym (f-lo fB)) , hp , sl , tl , tp b fA fB
    where
    n0 : (n ==ℕ 0) ≡ false
    n0 = lt-ne′ 0 n (<-trans′ 0 (suc j) n tt jn)
    hp : hi A ≡ hi (rgtT (suc k) (suc j) B Y)
    hp = trans (f-hi fA) (ifF n0)
    sl : ∀ l → s A l ≈S s (rgtT (suc k) (suc j) B Y) l
    sl zero rewrite f-s fA zero = ≈S-refl
    sl (suc l) rewrite f-s fA (suc l) with l <ℕ j in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc j) n (≡true→T e) jn) with l <ℕ k | k ==ℕ 0 | l ==ℕ k
    ...   | b1 | b2 | b3 = ≡⇒≈S (ag _ _ (sA 0 (suc l)) (sA 0 (suc l) ·E topA 1) (sA 0 (suc l) ∪E topA 1) (sA 0 (suc l))
                              sX (cong (λ z → prodE z (top Y)) sX) (cong (_++ top Y) sX) sX b1 b2 b3)
      where sX = sym (trans (f-s fB (suc l)) (ifT e))
    tl : ∀ l → t A l ≈S t (rgtT (suc k) (suc j) B Y) l
    tl zero rewrite f-t fA zero = ≈S-refl
    tl (suc l) rewrite f-t fA (suc l) with l <ℕ j in e
    ... | false = ≈S-refl
    ... | true rewrite T→≡ (<-trans′ (suc l) (suc j) n (≡true→T e) jn) with l <ℕ k | k ==ℕ 0 | l ==ℕ k
    ...   | b1 | b2 | b3 = ≡⇒≈S (ag _ _ (tA 1 (suc l)) (tA 0 (suc l) ·E topA 1) (tA 0 (suc l) ∪E topA 1) (tA 0 (suc l))
                              refl (cong (λ z → prodE z (top Y)) tX) (cong (_++ top Y) tX) tX b1 b2 b3)
      where tX = sym (trans (f-t fB (suc l)) (ifT e))
    tp : ∀ b → FaceOf b (suc j) (rgtT (suc k) n X Y) A → FaceOf b (suc j) X B → top A ≈S top (rgtT (suc k) (suc j) B Y)
    tp false fA fB rewrite f-top fA | T→≡ jn | gt-nlt j k kj | gt-ne j k kj with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB = ≈S-refl
    tp true fA fB rewrite f-top fA | T→≡ jn | gt-nlt j k kj | gt-ne j k kj with k ==ℕ 0
    ... | true rewrite f-top fB = ≈S-refl
    ... | false rewrite f-top fB = ≈S-refl

------------------------------------------------------------------------
-- Arithmetic for the stage dimensions.

private
  +-zeroR : ∀ a → a + 0 ≡ a
  +-zeroR zero    = refl
  +-zeroR (suc a) = cong suc (+-zeroR a)

  +-sucR : ∀ a b → a + suc b ≡ suc (a + b)
  +-sucR zero    b = refl
  +-sucR (suc a) b = cong suc (+-sucR a b)

  lt-suc-cases : ∀ i d → T (i <ℕ suc d) → T (i <ℕ d) ⊎ (i ≡ d)
  lt-suc-cases zero    zero    _ = inj₂ refl
  lt-suc-cases zero    (suc d) _ = inj₁ tt
  lt-suc-cases (suc i) (suc d) p with lt-suc-cases i d p
  ... | inj₁ q = inj₁ q
  ... | inj₂ e = inj₂ (cong suc e)

  le-lt : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  le-lt zero    b       (suc c) _ _ = tt
  le-lt (suc a) (suc b) (suc c) p q = le-lt a b c p q

  lt-le : ∀ a b c → T (a <ℕ b) → T (b <ℕ suc c) → T (a <ℕ c)
  lt-le zero    (suc b) (suc c) _ _ = tt
  lt-le (suc a) (suc b) (suc c) p q = lt-le a b c p q

-- the head tag of the n-th stage at the cut k (k ≥ 0)
hTL hTR : Nat → Nat → Tag
hTL k zero    = sqT (suc (suc k))
hTL k (suc n) = varT false k (suc n)
hTR k zero    = sqT (suc (suc k))
hTR k (suc n) = varT true k (suc n)

------------------------------------------------------------------------
-- The left family's stage tables: LT s D Z W and TT s D Z W are the
-- Gray tables of the stage-s boundaries L_s(z), T_s(z) at a moving cell
-- of table Z and dimension D, the fixed cell having table W; HL s F W is
-- the stage-s head on F, W.

module ClosedL {O K : Set} (k : Nat) where
  K1 K2 : Nat
  K1 = suc k
  K2 = suc K1

  dn : Nat → Nat
  dn s = tagBase (hTL k s)

  dn-eq : ∀ s → dn s ≡ suc (suc (k + s))
  dn-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  dn-eq (suc s) = refl

  dn-suc : ∀ s → dn (suc s) ≡ suc (dn s)
  dn-suc s = trans (cong (λ e → suc (suc e)) (+-sucR k s)) (cong suc (sym (dn-eq s)))

  dn-pos : ∀ s → T (0 <ℕ dn s)
  dn-pos zero    = tt
  dn-pos (suc s) = tt

  K2≤dn : ∀ s → T (K2 <ℕ suc (dn s))
  K2≤dn zero    = lt-suc K2
  K2≤dn (suc s) = subst (λ e → T (K2 <ℕ suc e)) (sym (dn-suc s)) (<-trans′ K2 (suc (dn s)) (suc (suc (dn s))) (K2≤dn s) (lt-suc (suc (dn s))))

  mutual
    LT TT : Nat → Nat → Tab O K → Tab O K → Tab O K
    LT zero    D Z W = pasteT K2 D (lftT K1 K2 (FT false K1 Z) W) (rgtT K1 D Z (FT true K1 W))
    LT (suc s) D Z W = pasteT (suc (dn s)) D (HL s (FT false (dn s) Z) W) (TT s D Z W)
    TT zero    D Z W = pasteT D K2 (rgtT K1 D Z (FT false K1 W)) (lftT K1 K2 (FT true K1 Z) W)
    TT (suc s) D Z W = pasteT D (suc (dn s)) (LT s D Z W) (HL s (FT true (dn s) Z) W)

    HL : Nat → Tab O K → Tab O K → Tab O K
    HL s F W = apply (opSh (hTL k s)) (in4 (LT s (dn s) F W) (TT s (dn s) F W) F W)

  mutual
    LT-cong : ∀ s D {Z Z′ : Tab O K} (W : Tab O K) → Z ≈T Z′ → LT s D Z W ≈T LT s D Z′ W
    LT-cong zero    D W h = pasteT-cong K2 D (apply-cong (lftSh K1 K2) (in2-cong (ft-cong false K1 h) ≈T-refl))
                                             (apply-cong (rgtSh K1 D) (in2-cong h ≈T-refl))
    LT-cong (suc s) D W h = pasteT-cong (suc (dn s)) D (HL-cong s W (ft-cong false (dn s) h)) (TT-cong s D W h)

    TT-cong : ∀ s D {Z Z′ : Tab O K} (W : Tab O K) → Z ≈T Z′ → TT s D Z W ≈T TT s D Z′ W
    TT-cong zero    D W h = pasteT-cong D K2 (apply-cong (rgtSh K1 D) (in2-cong h ≈T-refl))
                                             (apply-cong (lftSh K1 K2) (in2-cong (ft-cong true K1 h) ≈T-refl))
    TT-cong (suc s) D W h = pasteT-cong D (suc (dn s)) (LT-cong s D W h) (HL-cong s W (ft-cong true (dn s) h))

    HL-cong : ∀ s {F F′ : Tab O K} (W : Tab O K) → F ≈T F′ → HL s F W ≈T HL s F′ W
    HL-cong s W h = apply-cong (opSh (hTL k s)) (in4-cong (LT-cong s (dn s) W h) (TT-cong s (dn s) W h) h ≈T-refl)

  -- a lower face of a face of Z is that face of Z
  fft : ∀ b′ a b j {Z Zj : Tab O K} → T (0 <ℕ a) → T (a <ℕ j) → FaceOf b j Z Zj → FT b′ a Zj ≈T FT b′ a Z
  fft b′ a b j a0 aj fZ = face-uniq (face-trans a0 aj (ft-face b′ a _ a0) fZ) (ft-face b′ a _ a0)

  private
    sbF : ∀ {b j} {X X′ A : Tab O K} → X ≡ X′ → FaceOf b j X A → FaceOf b j X′ A
    sbF refl f = f

  -- Face naturality of the stage tables: the j-face of a stage table at
  -- a D-cell is the stage table at the j-face, for dn s ≤ j < D.
  mutual
    FN-L : ∀ s D j b (Z W A Zj : Tab O K) → T (dn s <ℕ suc j) → T (j <ℕ D) →
           FaceOf b j (LT s D Z W) A → FaceOf b j Z Zj → A ≈T LT s j Zj W
    FN-L zero D j b Z W A Zj sj jD fA fZ with lt-suc-cases K2 j sj
    ... | inj₂ refl =
      ≈T-trans (F-lft-eq b K2 D _ _ A (FT b K2 B0) tt jD (sbF (pasteT-lt K2 D _ _ jD) fA) (ft-face b K2 B0 tt))
        (≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (lftSh K1 K2) (in2-cong (≈T-sym (fft false K1 b K2 tt (lt-suc K1) fZ)) ≈T-refl))
                    (F-rgt-gt b K1 K2 D Z (FT true K1 W) (FT b K2 B0) Zj tt (lt-suc K1) jD (ft-face b K2 B0 tt) fZ)))
          (≡⇒≈T (sym (pasteT-eq K2 _ _))))
      where B0 = rgtT K1 D Z (FT true K1 W)
    ... | inj₁ lt =
      ≈T-trans (F-lft-gt b K2 j D _ _ A (FT b j B0) tt lt jD (sbF (pasteT-lt K2 D _ _ (<-trans′ K2 j D lt jD)) fA) (ft-face b j B0 j0))
        (≈T-trans (apply-cong (lftSh K2 j) (in2-cong (apply-cong (lftSh K1 K2) (in2-cong (≈T-sym (fft false K1 b j tt K1j fZ)) ≈T-refl))
                    (F-rgt-gt b K1 j D Z (FT true K1 W) (FT b j B0) Zj tt K1j jD (ft-face b j B0 j0) fZ)))
          (≡⇒≈T (sym (pasteT-lt K2 j _ _ lt))))
      where B0 = rgtT K1 D Z (FT true K1 W)
            K1j = <-trans′ K1 K2 j (lt-suc K1) lt
            j0 = <-trans′ 0 K2 j tt lt
    FN-L (suc s) D j b Z W A Zj sj jD fA fZ with lt-suc-cases (suc d) j (subst (λ e → T (e <ℕ suc j)) (dn-suc s) sj)
      where d = dn s
    ... | inj₂ refl =
      ≈T-trans (F-lft-eq b (suc d) D _ _ A (FT b (suc d) T0) tt jD (sbF (pasteT-lt (suc d) D _ _ jD) fA) (ft-face b (suc d) T0 tt))
        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (HL-cong s W (≈T-sym (fft false d b (suc d) (dn-pos s) (lt-suc d) fZ)))
                    (FN-T s D (suc d) b Z W (FT b (suc d) T0) Zj (<-trans′ d (suc d) (suc (suc d)) (lt-suc d) (lt-suc (suc d))) jD (ft-face b (suc d) T0 tt) fZ)))
          (≡⇒≈T (sym (pasteT-eq (suc d) _ _))))
      where d = dn s
            T0 = TT s D Z W
    ... | inj₁ lt =
      ≈T-trans (F-lft-gt b (suc d) j D _ _ A (FT b j T0) tt lt jD (sbF (pasteT-lt (suc d) D _ _ (<-trans′ (suc d) j D lt jD)) fA) (ft-face b j T0 j0))
        (≈T-trans (apply-cong (lftSh (suc d) j) (in2-cong (HL-cong s W (≈T-sym (fft false d b j (dn-pos s) dj fZ)))
                    (FN-T s D j b Z W (FT b j T0) Zj (<-trans′ d (suc d) (suc j) (lt-suc d) (<-trans′ (suc d) j (suc j) lt (lt-suc j))) jD (ft-face b j T0 j0) fZ)))
          (≡⇒≈T (sym (pasteT-lt (suc d) j _ _ lt))))
      where d = dn s
            T0 = TT s D Z W
            dj = <-trans′ d (suc d) j (lt-suc d) lt
            j0 = <-trans′ 0 (suc d) j tt lt

    FN-T : ∀ s D j b (Z W A Zj : Tab O K) → T (dn s <ℕ suc j) → T (j <ℕ D) →
           FaceOf b j (TT s D Z W) A → FaceOf b j Z Zj → A ≈T TT s j Zj W
    FN-T zero D j b Z W A Zj sj jD fA fZ with lt-suc-cases K2 j sj
    ... | inj₂ refl =
      ≈T-trans (F-rgt-eq b K2 D _ _ A (FT b K2 B0) tt jD (sbF (pasteT-gt D K2 _ _ jD) fA) (ft-face b K2 B0 tt))
        (≈T-trans (apply-cong (compSh K2) (in2-cong (F-rgt-gt b K1 K2 D Z (FT false K1 W) (FT b K2 B0) Zj tt (lt-suc K1) jD (ft-face b K2 B0 tt) fZ)
                    (apply-cong (lftSh K1 K2) (in2-cong (≈T-sym (fft true K1 b K2 tt (lt-suc K1) fZ)) ≈T-refl))))
          (≡⇒≈T (sym (pasteT-eq K2 _ _))))
      where B0 = rgtT K1 D Z (FT false K1 W)
    ... | inj₁ lt =
      ≈T-trans (F-rgt-gt b K2 j D _ _ A (FT b j B0) tt lt jD (sbF (pasteT-gt D K2 _ _ (<-trans′ K2 j D lt jD)) fA) (ft-face b j B0 j0))
        (≈T-trans (apply-cong (rgtSh K2 j) (in2-cong (F-rgt-gt b K1 j D Z (FT false K1 W) (FT b j B0) Zj tt K1j jD (ft-face b j B0 j0) fZ)
                    (apply-cong (lftSh K1 K2) (in2-cong (≈T-sym (fft true K1 b j tt K1j fZ)) ≈T-refl))))
          (≡⇒≈T (sym (pasteT-gt j K2 _ _ lt))))
      where B0 = rgtT K1 D Z (FT false K1 W)
            K1j = <-trans′ K1 K2 j (lt-suc K1) lt
            j0 = <-trans′ 0 K2 j tt lt
    FN-T (suc s) D j b Z W A Zj sj jD fA fZ with lt-suc-cases (suc d) j (subst (λ e → T (e <ℕ suc j)) (dn-suc s) sj)
      where d = dn s
    ... | inj₂ refl =
      ≈T-trans (F-rgt-eq b (suc d) D _ _ A (FT b (suc d) L0) tt jD (sbF (pasteT-gt D (suc d) _ _ jD) fA) (ft-face b (suc d) L0 tt))
        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (FN-L s D (suc d) b Z W (FT b (suc d) L0) Zj (<-trans′ d (suc d) (suc (suc d)) (lt-suc d) (lt-suc (suc d))) jD (ft-face b (suc d) L0 tt) fZ)
                    (HL-cong s W (≈T-sym (fft true d b (suc d) (dn-pos s) (lt-suc d) fZ)))))
          (≡⇒≈T (sym (pasteT-eq (suc d) _ _))))
      where d = dn s
            L0 = LT s D Z W
    ... | inj₁ lt =
      ≈T-trans (F-rgt-gt b (suc d) j D _ _ A (FT b j L0) tt lt jD (sbF (pasteT-gt D (suc d) _ _ (<-trans′ (suc d) j D lt jD)) fA) (ft-face b j L0 j0))
        (≈T-trans (apply-cong (rgtSh (suc d) j) (in2-cong (FN-L s D j b Z W (FT b j L0) Zj (<-trans′ d (suc d) (suc j) (lt-suc d) (<-trans′ (suc d) j (suc j) lt (lt-suc j))) jD (ft-face b j L0 j0) fZ)
                    (HL-cong s W (≈T-sym (fft true d b j (dn-pos s) dj fZ)))))
          (≡⇒≈T (sym (pasteT-gt j (suc d) _ _ lt))))
      where d = dn s
            L0 = LT s D Z W
            dj = <-trans′ d (suc d) j (lt-suc d) lt
            j0 = <-trans′ 0 (suc d) j tt lt

------------------------------------------------------------------------
-- Parallel tables, bounded tables, and the faces of a tagged operation's
-- table whose boundary tables are parallel.

module _ {O K : Set} where
  record Par (A B : Tab O K) : Set where
    field
      p-lo : lo A ≡ lo B
      p-hi : hi A ≡ hi B
      p-s  : ∀ l → s A l ≈S s B l
      p-t  : ∀ l → t A l ≈S t B l

  record Bounded (D : Nat) (A : Tab O K) : Set where
    field
      b-dm : dm A ≡ D
      b-s  : ∀ l → inR l D ≡ false → s A l ≡ []
      b-t  : ∀ l → inR l D ≡ false → t A l ≡ []

  apply-bd : ∀ sh (ins : Nat → Tab O K) → Bounded (dmS sh) (apply sh ins)
  apply-bd sh ins = record { b-dm = refl ; b-s = λ l e → ifF e ; b-t = λ l e → ifF e }

open Par
open Bounded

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

  lt-suc-ne : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  lt-suc-ne zero    zero    _ ()
  lt-suc-ne zero    (suc b) _ _ = tt
  lt-suc-ne (suc a) (suc b) p e = lt-suc-ne a b p e

  inR-pred : ∀ l d → inR l (suc d) ≡ true → (l ==ℕ d) ≡ false → inR l d ≡ true
  inR-pred (suc l) d e q = T→≡ (lt-suc-ne (suc l) d (≡true→T e) q)

  inR-ne′ : ∀ l n → inR l n ≡ true → (l ==ℕ n) ≡ false
  inR-ne′ (suc l) n e = lt-ne (suc l) n (≡true→T e)

  inR-top′ : ∀ d → (d ==ℕ 0) ≡ false → inR d (suc d) ≡ true
  inR-top′ (suc d) _ = T→≡ (lt-suc d)

  par-≡ : ∀ {O K} {A A′ B B′ : Tab O K} → A ≡ A′ → B ≡ B′ → Par A B → Par A′ B′
  par-≡ refl refl p = p

  bd-≡ : ∀ {O K} {D D′} {A A′ : Tab O K} → D ≡ D′ → A ≡ A′ → Bounded D A → Bounded D′ A′
  bd-≡ refl refl b = b

module OpFace {O K : Set} (tg : Tag) (SS TT A1 A2 C1 C2 : Tab O K)
              (d0 : (tagBase tg ==ℕ 0) ≡ false) (b1 : Bounded (tagBase tg) C1) (b2 : Bounded (tagBase tg) C2)
              (pr : Par C1 C2) (hS : SS ≈T C1) (hT : TT ≈T C2) where
  d : Nat
  d = tagBase tg
  OP : Tab O K
  OP = apply (opSh tg) (in4 SS TT A1 A2)
  private
    ins = in4 SS TT A1 A2
    lvS : ∀ l → inR l d ≡ true → s (FT false d OP) l ≡ s SS l
    lvS l e = trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d))) (cong (evalLE ins) (ifF (inR-ne′ l d e))))
    lvT : ∀ l → inR l d ≡ true → t (FT false d OP) l ≡ t TT l
    lvT l e = trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d))) (cong (evalLE ins) (ifF (inR-ne′ l d e))))
    lvS′ : ∀ l → inR l d ≡ true → s (FT true d OP) l ≡ s SS l
    lvS′ l e = trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d))) (cong (evalLE ins) (ifF (inR-ne′ l d e))))
    lvT′ : ∀ l → inR l d ≡ true → t (FT true d OP) l ≡ t TT l
    lvT′ l e = trans (ifT e) (trans (ifT (inR-mono l d (suc d) e (lt-suc d))) (cong (evalLE ins) (ifF (inR-ne′ l d e))))

  faceS : FT false d OP ≈T C1
  faceS = sym (b-dm b1) , ≈T-lo hS , trans (ifF d0) (trans (≈T-hi hT) (sym (p-hi pr))) , sl , tl , tp
    where
    sl : ∀ l → s (FT false d OP) l ≈S s C1 l
    sl l = go (inR l d) refl
      where go : ∀ c → inR l d ≡ c → s (FT false d OP) l ≈S s C1 l
            go true  e = ≈S-trans (≡⇒≈S (lvS l e)) (≈T-s hS l)
            go false e = ≡⇒≈S (trans (ifF e) (sym (b-s b1 l e)))
    tl : ∀ l → t (FT false d OP) l ≈S t C1 l
    tl l = go (inR l d) refl
      where go : ∀ c → inR l d ≡ c → t (FT false d OP) l ≈S t C1 l
            go true  e = ≈S-trans (≡⇒≈S (lvT l e)) (≈S-trans (≈T-t hT l) (≈S-sym (p-t pr l)))
            go false e = ≡⇒≈S (trans (ifF e) (sym (b-t b1 l e)))
    tp : top (FT false d OP) ≈S top C1
    tp = ≈S-trans (≡⇒≈S (trans (ifF d0) (trans (ifT (inR-top′ d d0)) (cong (evalLE ins) (ifT (==-refl d)))))) (≈T-top hS)

  faceT : FT true d OP ≈T C2
  faceT = sym (b-dm b2) , trans (ifF d0) (trans (≈T-lo hS) (p-lo pr)) , trans (ifF d0) (≈T-hi hT) , sl , tl , tp
    where
    sl : ∀ l → s (FT true d OP) l ≈S s C2 l
    sl l = go (inR l d) refl
      where go : ∀ c → inR l d ≡ c → s (FT true d OP) l ≈S s C2 l
            go true  e = ≈S-trans (≡⇒≈S (lvS′ l e)) (≈S-trans (≈T-s hS l) (p-s pr l))
            go false e = ≡⇒≈S (trans (ifF e) (sym (b-s b2 l e)))
    tl : ∀ l → t (FT true d OP) l ≈S t C2 l
    tl l = go (inR l d) refl
      where go : ∀ c → inR l d ≡ c → t (FT true d OP) l ≈S t C2 l
            go true  e = ≈S-trans (≡⇒≈S (lvT′ l e)) (≈T-t hT l)
            go false e = ≡⇒≈S (trans (ifF e) (sym (b-t b2 l e)))
    tp : top (FT true d OP) ≈S top C2
    tp = ≈S-trans (≡⇒≈S (trans (ifF d0) (trans (ifT (inR-top′ d d0)) (cong (evalLE ins) (ifT (==-refl d)))))) (≈T-top hT)

------------------------------------------------------------------------
-- Comparing a level l with k: below, at, above k.

data V (k l : Nat) : Set where
  vlt : (l <ℕ k) ≡ true → (l ==ℕ k) ≡ false → (l <ℕ suc k) ≡ true → V k l
  veq : l ≡ k → (l <ℕ k) ≡ false → (l ==ℕ k) ≡ true → (l <ℕ suc k) ≡ true → V k l
  vgt : (l <ℕ k) ≡ false → (l ==ℕ k) ≡ false → (l <ℕ suc k) ≡ false → V k l

vw : ∀ k l → V k l
vw zero    zero    = veq refl refl refl refl
vw zero    (suc l) = vgt refl refl refl
vw (suc k) zero    = vlt refl refl refl
vw (suc k) (suc l) with vw k l
... | vlt a b c   = vlt a b c
... | veq e a b c = veq (cong suc e) a b c
... | vgt a b c   = vgt a b c

------------------------------------------------------------------------
-- The left family's stage tables are parallel at the stage's own
-- dimension, and bounded.

module ParL {O K : Set} (k : Nat) where
  open ClosedL {O} {K} k

  par0′ : ∀ (X W : Tab O K) →
          Par (compT K2 (lftT K1 K2 (FT false K1 X) W) (rgtT K1 K2 X (FT true K1 W)))
              (compT K2 (rgtT K1 K2 X (FT false K1 W)) (lftT K1 K2 (FT true K1 X) W))
  par0′ X W = record { p-lo = f-lo fXs ; p-hi = f-hi fWt ; p-s = sl ; p-t = tl }
    where
    fXs = ft-face false K1 X tt
    fXt = ft-face true K1 X tt
    fWs = ft-face false K1 W tt
    fWt = ft-face true K1 W tt
    sl : ∀ l → _ ≈S _
    sl zero = ≈S-refl
    sl (suc l) with vw k l
    ... | vlt a b c rewrite c | a | f-s fXs (suc l) | a = ≈S-refl
    ... | veq e a b c rewrite c | a | b with k ==ℕ 0
    ...   | true  rewrite f-top fXs | f-top fWs | e = ≈S-refl
    ...   | false rewrite f-top fXs | f-top fWs | e = ≈S-refl
    sl (suc l) | vgt a b c rewrite c = ≈S-refl
    tl : ∀ l → _ ≈S _
    tl zero = ≈S-refl
    tl (suc l) with vw k l
    ... | vlt a b c rewrite c | a | f-t fWt (suc l) | a = ≈S-refl
    ... | veq e a b c rewrite c | a | b with k ==ℕ 0
    ...   | true  rewrite f-top fWt | f-top fXt | e = ≈S-refl
    ...   | false rewrite f-top fWt | f-top fXt | e = ≈S-refl
    tl (suc l) | vgt a b c rewrite c = ≈S-refl

  parS : ∀ n (X W : Tab O K) →
         Par (compT (suc (dn n)) (HL n (FT false (dn n) X) W) (TT n (suc (dn n)) X W))
             (compT (suc (dn n)) (LT n (suc (dn n)) X W) (HL n (FT true (dn n) X) W))
  parS n X W = record { p-lo = plo ; p-hi = phi ; p-s = sl ; p-t = tl }
    where
    d = dn n
    d0 = dn-pos n
    L0 = LT n (suc d) X W
    T0 = TT n (suc d) X W
    F⁻ = FT false d X
    F⁺ = FT true d X
    fA = ft-face false d L0 d0
    fA′ = ft-face true d T0 d0
    FNa : FT false d L0 ≈T LT n d F⁻ W
    FNa = FN-L n (suc d) d false X W (FT false d L0) F⁻ (lt-suc d) (lt-suc d) fA (ft-face false d X d0)
    FNb : FT true d T0 ≈T TT n d F⁺ W
    FNb = FN-T n (suc d) d true X W (FT true d T0) F⁺ (lt-suc d) (lt-suc d) fA′ (ft-face true d X d0)
    insL = in4 (LT n d F⁻ W) (TT n d F⁻ W) F⁻ W
    insR = in4 (LT n d F⁺ W) (TT n d F⁺ W) F⁺ W
    plo : lo (LT n d F⁻ W) ≡ lo L0
    plo = trans (sym (≈T-lo FNa)) (f-lo fA)
    phi : hi T0 ≡ hi (TT n d F⁺ W)
    phi = trans (sym (f-hi fA′)) (≈T-hi FNb)
    sl : ∀ l → s (compT (suc d) (HL n F⁻ W) T0) l ≈S s (compT (suc d) L0 (HL n F⁺ W)) l
    sl l = go (inR l (suc d)) refl
      where
      go2 : inR l (suc d) ≡ true → ∀ c → (l ==ℕ d) ≡ c → s (HL n F⁻ W) l ≈S s L0 l
      go2 e true q = ≈S-trans (≡⇒≈S (trans (ifT e) (cong (evalLE insL) (ifT q))))
                       (≈S-trans (≈S-sym (≈T-top FNa))
                         (≡⇒≈S (trans (f-top fA) (cong (s L0) (sym (==-sound l d q))))))
      go2 e false q = ≈S-trans (≡⇒≈S (trans (ifT e) (cong (evalLE insL) (ifF q))))
                        (≈S-trans (≈S-sym (≈T-s FNa l))
                          (≡⇒≈S (trans (f-s fA l) (ifT (inR-pred l d e q)))))
      go : ∀ c → inR l (suc d) ≡ c → s (compT (suc d) (HL n F⁻ W) T0) l ≈S s (compT (suc d) L0 (HL n F⁺ W)) l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (≈S-trans (go2 e (l ==ℕ d) refl) (≡⇒≈S (sym (ifT e))))
      go false e = ≡⇒≈S (trans (ifF e) (sym (ifF e)))
    tl : ∀ l → t (compT (suc d) (HL n F⁻ W) T0) l ≈S t (compT (suc d) L0 (HL n F⁺ W)) l
    tl l = go (inR l (suc d)) refl
      where
      go2 : inR l (suc d) ≡ true → ∀ c → (l ==ℕ d) ≡ c → t T0 l ≈S t (HL n F⁺ W) l
      go2 e true q = ≈S-trans (≡⇒≈S (trans (cong (t T0) (==-sound l d q)) (sym (f-top fA′))))
                       (≈S-trans (≈T-top FNb)
                         (≡⇒≈S (sym (trans (ifT e) (cong (evalLE insR) (ifT q))))))
      go2 e false q = ≈S-trans (≡⇒≈S (sym (trans (f-t fA′ l) (ifT (inR-pred l d e q)))))
                        (≈S-trans (≈T-t FNb l)
                          (≡⇒≈S (sym (trans (ifT e) (cong (evalLE insR) (ifF q))))))
      go : ∀ c → inR l (suc d) ≡ c → t (compT (suc d) (HL n F⁻ W) T0) l ≈S t (compT (suc d) L0 (HL n F⁺ W)) l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (≈S-trans (go2 e (l ==ℕ d) refl) (≡⇒≈S (sym (ifT e))))
      go false e = ≡⇒≈S (trans (ifF e) (sym (ifF e)))

  par : ∀ s (X W : Tab O K) → Par (LT s (dn s) X W) (TT s (dn s) X W)
  par zero    X W = par-≡ (sym (pasteT-eq K2 _ _)) (sym (pasteT-eq K2 _ _)) (par0′ X W)
  par (suc s) X W =
    par-≡ (trans (sym (pasteT-eq (suc (dn s)) _ _)) (cong (λ D → LT (suc s) D X W) (sym (dn-suc s))))
          (trans (sym (pasteT-eq (suc (dn s)) _ _)) (cong (λ D → TT (suc s) D X W) (sym (dn-suc s))))
          (parS s X W)

  bnd-L : ∀ s (X W : Tab O K) → Bounded (dn s) (LT s (dn s) X W) × Bounded (dn s) (TT s (dn s) X W)
  bnd-L zero    X W =
    bd-≡ refl (sym (pasteT-eq K2 _ _)) (apply-bd (compSh K2) (in2 (lftT K1 K2 (FT false K1 X) W) (rgtT K1 K2 X (FT true K1 W)))) ,
    bd-≡ refl (sym (pasteT-eq K2 _ _)) (apply-bd (compSh K2) (in2 (rgtT K1 K2 X (FT false K1 W)) (lftT K1 K2 (FT true K1 X) W)))
  bnd-L (suc n) X W =
    bd-≡ (sym (dn-suc n)) (trans (sym (pasteT-eq (suc (dn n)) _ _)) (cong (λ D → LT (suc n) D X W) (sym (dn-suc n))))
         (apply-bd (compSh (suc (dn n))) (in2 (HL n (FT false (dn n) X) W) (TT n (suc (dn n)) X W))) ,
    bd-≡ (sym (dn-suc n)) (trans (sym (pasteT-eq (suc (dn n)) _ _)) (cong (λ D → TT (suc n) D X W) (sym (dn-suc n))))
         (apply-bd (compSh (suc (dn n))) (in2 (LT n (suc (dn n)) X W) (HL n (FT true (dn n) X) W)))

------------------------------------------------------------------------
-- From terms to the stage tables: under any reading of the tags that
-- agrees with HL on the heads, the stage-s boundaries at a variable of
-- dimension D ≥ dn s read as LT s D, TT s D.

open import CaTTExp.Uniform.UnaryRaiseChain using (module UTerms)
open UTerms (λ _ _ _ _ _ → 0) (λ _ _ _ _ → 0)
  using (face-dim; paste-eq; paste-lt; paste-gt; dim-paste-eq; dim-paste-lt; dim-paste-gt)

private
  dim-paste-le : ∀ x y p D → dim x ≡ p → dim y ≡ D → T (p <ℕ suc D) → dim (paste x y) ≡ D
  dim-paste-le x y p D ex ey pD with lt-suc-cases p D pD
  ... | inj₁ lt = dim-paste-lt x y p D ex ey lt
  ... | inj₂ eq = trans (dim-paste-eq x y p ex (trans ey (sym eq))) eq

  dim-paste-ge : ∀ x y p D → dim x ≡ D → dim y ≡ p → T (p <ℕ suc D) → dim (paste x y) ≡ D
  dim-paste-ge x y p D ex ey pD with lt-suc-cases p D pD
  ... | inj₁ lt = dim-paste-gt x y D p ex ey lt
  ... | inj₂ eq = dim-paste-eq x y D ex (trans ey eq)

module EvBase {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) where
  open GEv gen tg public

  ev-paste : ∀ x y → ev (paste x y) ≡ pasteT (dim x) (dim y) (ev x) (ev y)
  ev-paste x y with dim x | dim y
  ... | p | q with p ==ℕ q
  ...   | true = refl
  ...   | false with p <ℕ q
  ...     | true = refl
  ...     | false = refl

  ev-paste′ : ∀ x y p q → dim x ≡ p → dim y ≡ q → ev (paste x y) ≡ pasteT p q (ev x) (ev y)
  ev-paste′ x y p q ex ey = trans (ev-paste x y) (cong₂ (λ a b → pasteT a b (ev x) (ev y)) ex ey)

  faceT-ev : ∀ b j D x → T (0 <ℕ j) → T (j <ℕ D) → ev (face j b (v D x)) ≈T FT b j (gen D x)
  faceT-ev b (suc j) D x _ p = face-uniq (face-v b j D x p) (ft-face b (suc j) (gen D x) tt)

module EvL {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) (k : Nat) where
  open EvBase gen tg
  open ClosedL {O} {K} k

  G : Tm
  G = v K2 "G"
  W : Tab O K
  W = gen K2 "G"

  st : Nat → Stage
  st s = varStage false k s G

  E-eq : ∀ s x → Stage.E (st s) x ≡ opT (hTL k s) x G
  E-eq zero    x = refl
  E-eq (suc s) x = refl

  mdim-eq : ∀ s → Stage.mdim (st s) ≡ dn s
  mdim-eq zero    = refl
  mdim-eq (suc s) = trans (cong suc (mdim-eq s)) (sym (dn-suc s))

  HeadOK : Nat → Set
  HeadOK s = ∀ (F W′ : Tab O K) → tg (hTL k s) F W′ ≈T HL s F W′

  module AtD (D : Nat) where
    Z : Tab O K
    Z = gen D "X"
    z : Tm
    z = v D "X"

    record Ok (s : Nat) : Set where
      field
        L≈ : ev (Stage.Lf (st s) z) ≈T LT s D Z W
        T≈ : ev (Stage.Tf (st s) z) ≈T TT s D Z W
        Ld : dim (Stage.Lf (st s) z) ≡ D
        Td : dim (Stage.Tf (st s) z) ≡ D
    open Ok

    faceM : ∀ s b → T (dn s <ℕ D) → ev (face (Stage.mdim (st s)) b z) ≈T FT b (dn s) Z
    faceM s b p = subst (λ i → ev (face i b z) ≈T FT b (dn s) Z) (sym (mdim-eq s)) (faceT-ev b (dn s) D "X" (dn-pos s) p)

    step : ∀ s → HeadOK s → T (suc (dn s) <ℕ suc D) → Ok s → Ok (suc s)
    step s hok p ok = record
      { L≈ = ≈T-trans (≡⇒≈T (ev-paste′ e⁻ (Stage.Tf (st s) z) (suc (dn s)) D (dimE x⁻) (Td ok)))
               (pasteT-cong (suc (dn s)) D (headEv false) (T≈ ok))
      ; T≈ = ≈T-trans (≡⇒≈T (ev-paste′ (Stage.Lf (st s) z) e⁺ D (suc (dn s)) (Ld ok) (dimE x⁺)))
               (pasteT-cong D (suc (dn s)) (L≈ ok) (headEv true))
      ; Ld = dim-paste-le e⁻ (Stage.Tf (st s) z) (suc (dn s)) D (dimE x⁻) (Td ok) p
      ; Td = dim-paste-ge (Stage.Lf (st s) z) e⁺ (suc (dn s)) D (Ld ok) (dimE x⁺) p
      }
      where
      m = Stage.mdim (st s)
      x⁻ = face m false z
      x⁺ = face m true z
      e⁻ = Stage.E (st s) x⁻
      e⁺ = Stage.E (st s) x⁺
      dimE : ∀ x → dim (Stage.E (st s) x) ≡ suc (dn s)
      dimE x = cong dim (E-eq s x)
      dD : T (dn s <ℕ D)
      dD = p
      headEv : ∀ b → ev (Stage.E (st s) (face m b z)) ≈T HL s (FT b (dn s) Z) W
      headEv b = ≈T-trans (≡⇒≈T (cong ev (E-eq s (face m b z))))
                   (≈T-trans (hok (ev (face m b z)) W) (HL-cong s W (faceM s b dD)))

    base : T (K1 <ℕ D) → Ok zero
    base p = record
      { L≈ = ≈T-trans (≡⇒≈T (ev-paste′ A0 B0 K2 D dA dB))
               (pasteT-cong K2 D
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ (face K1 false z) G K1 K2 (face-dim K1 D false "X" p) refl) (pasteT-lt K1 K2 _ _ (lt-suc K1))))
                   (apply-cong (lftSh K1 K2) (in2-cong (faceT-ev false K1 D "X" tt p) ≈T-refl)))
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ z (face K1 true G) D K1 refl (face-dim K1 K2 true "G" (lt-suc K1))) (pasteT-gt D K1 _ _ p)))
                   (apply-cong (rgtSh K1 D) (in2-cong ≈T-refl (faceT-ev true K1 K2 "G" tt (lt-suc K1))))))
      ; T≈ = ≈T-trans (≡⇒≈T (ev-paste′ B1 A1 D K2 dB′ dA′))
               (pasteT-cong D K2
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ z (face K1 false G) D K1 refl (face-dim K1 K2 false "G" (lt-suc K1))) (pasteT-gt D K1 _ _ p)))
                   (apply-cong (rgtSh K1 D) (in2-cong ≈T-refl (faceT-ev false K1 K2 "G" tt (lt-suc K1)))))
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ (face K1 true z) G K1 K2 (face-dim K1 D true "X" p) refl) (pasteT-lt K1 K2 _ _ (lt-suc K1))))
                   (apply-cong (lftSh K1 K2) (in2-cong (faceT-ev true K1 D "X" tt p) ≈T-refl))))
      ; Ld = dim-paste-le A0 B0 K2 D dA dB p
      ; Td = dim-paste-ge B1 A1 K2 D dB′ dA′ p
      }
      where
      A0 = paste (face K1 false z) G
      B0 = paste z (face K1 true G)
      B1 = paste z (face K1 false G)
      A1 = paste (face K1 true z) G
      dA : dim A0 ≡ K2
      dA = dim-paste-lt (face K1 false z) G K1 K2 (face-dim K1 D false "X" p) refl (lt-suc K1)
      dB : dim B0 ≡ D
      dB = dim-paste-gt z (face K1 true G) D K1 refl (face-dim K1 K2 true "G" (lt-suc K1)) p
      dA′ : dim A1 ≡ K2
      dA′ = dim-paste-lt (face K1 true z) G K1 K2 (face-dim K1 D true "X" p) refl (lt-suc K1)
      dB′ : dim B1 ≡ D
      dB′ = dim-paste-gt z (face K1 false G) D K1 refl (face-dim K1 K2 false "G" (lt-suc K1)) p

  ok-all : ∀ s D → (∀ i → T (i <ℕ s) → HeadOK i) → T (dn s <ℕ suc D) → AtD.Ok D s
  ok-all zero    D hs p = AtD.base D p
  ok-all (suc s) D hs p =
    AtD.step D s (hs s (lt-suc s)) p′ (ok-all s D (λ i q → hs i (<-trans′ i s (suc s) q (lt-suc s)))
                                         (<-trans′ (dn s) (suc (dn s)) (suc D) (lt-suc (dn s)) p′))
    where p′ = subst (λ e → T (e <ℕ suc D)) (dn-suc s) p

------------------------------------------------------------------------
-- The fuelled reading agrees with HL on every head (left family).

module FuelL {O K : Set} (k : Nat) where
  open ClosedL {O} {K} k

  HeadOKf : (Tag → Tab O K → Tab O K → Tab O K) → Nat → Set
  HeadOKf tg s = ∀ (F W′ : Tab O K) → tg (hTL k s) F W′ ≈T HL s F W′

  sq-ok : ∀ f (F W′ : Tab O K) → tgF (suc f) (hTL k zero) F W′ ≈T HL zero F W′
  sq-ok f F W′ = apply-cong (opSh (sqT K2)) (in4-cong hS hT ≈T-refl ≈T-refl)
    where
    open EvBase (envO (sqT K2) F W′) (tgF f)
    fs : ∀ b x D′ → T (K1 <ℕ D′) → ev (face K1 b (v D′ x)) ≈T FT b K1 (envO (sqT K2) F W′ D′ x)
    fs b x D′ p = faceT-ev b K1 D′ x tt p
    hS = ≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (lftSh K1 K2) (in2-cong (fs false "F" K2 (lt-suc K1)) ≈T-refl))
                                                    (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (fs true "G" K2 (lt-suc K1))))))
                  (≡⇒≈T (sym (pasteT-eq K2 _ _)))
    hT = ≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (fs false "G" K2 (lt-suc K1))))
                                                    (apply-cong (lftSh K1 K2) (in2-cong (fs true "F" K2 (lt-suc K1)) ≈T-refl))))
                  (≡⇒≈T (sym (pasteT-eq K2 _ _)))

  Qb : ∀ N j f → T (j <ℕ suc N) → T (j <ℕ suc f) → HeadOKf (tgF (suc f)) j
  Qb N zero f _ _ F W′ = sq-ok f F W′
  Qb (suc N) (suc j) (suc f) pN pf F W′ =
    apply-cong (opSh (hTL k (suc j))) (in4-cong (AtD.Ok.L≈ ok) (AtD.Ok.T≈ ok) ≈T-refl ≈T-refl)
    where
    open EvL (envO (hTL k (suc j)) F W′) (tgF (suc f)) k using (module AtD; ok-all)
    ok = ok-all (suc j) (dn (suc j)) (λ i q → Qb N i f (le-lt i j (suc N) q pN) (le-lt i j (suc f) q pf))
                (lt-suc (dn (suc j)))

  Q : ∀ j f → T (j <ℕ suc f) → HeadOKf (tgF (suc f)) j
  Q j f p = Qb j j f (lt-suc j) p

  QAll : ∀ j → HeadOKf tgAll j
  QAll j = Q j (tagBase (hTL k j)) (tb j)
    where
    tb : ∀ j → T (j <ℕ suc (tagBase (hTL k j)))
    tb zero    = tt
    tb (suc j) = <-trans′ j (suc (k + suc j)) (suc (suc (k + suc j))) (lt-plus k (suc j)) (lt-suc (suc (k + suc j)))
      where
      lt-plus : ∀ k n → T (n <ℕ suc (suc (k + n)))
      lt-plus zero    n = <-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n))
      lt-plus (suc k) n = <-trans′ n (suc (suc (k + n))) (suc (suc (suc (k + n)))) (lt-plus k n) (lt-suc (suc (suc (k + n))))

------------------------------------------------------------------------
-- Result (left family), every cut k ≥ 0 and every n.

open import CaTTExp.Uniform.FreeP using (Sub; sub)
open import CaTTExp.Uniform.FreeGray using (sub-ev)

module VarL (k n : Nat) where
  private
    K2 d : Nat
    K2 = suc (suc k)
    d = suc (suc (k + n))
    tV : Tag
    tV = varT false k n
    Xv Gv : Tm
    Xv = v d "X"
    Gv = v K2 "G"

  module _ {O K : Set} (ρ : Nat → String → Tab O K) where
    private
      open ClosedL {O} {K} k using (LT; TT; dn; dn-eq)
      X W : Tab O K
      X = ρ d "X"
      W = ρ K2 "G"
      dnd : dn n ≡ d
      dnd = dn-eq n
      ple : T (dn n <ℕ suc d)
      ple = subst (λ e → T (e <ℕ suc d)) (sym dnd) (lt-suc d)
      module In = EvL (envO tV X W) (tgF d) k
      okIn : In.AtD.Ok d n
      okIn = In.ok-all n d (λ i q → FuelL.Q k i (suc (k + n)) (<-trans′ i n (suc (suc (k + n))) q (lt-n k n))) ple
        where
        lt-n : ∀ k n → T (n <ℕ suc (suc (k + n)))
        lt-n zero    n = <-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n))
        lt-n (suc k) n = <-trans′ n (suc (suc (k + n))) (suc (suc (suc (k + n)))) (lt-n k n) (lt-suc (suc (suc (k + n))))
      module Out = EvL ρ tgAll k
      okOut : Out.AtD.Ok d n
      okOut = Out.ok-all n d (λ i _ → FuelL.QAll k i) ple
      pr : Par (LT n d X W) (TT n d X W)
      pr = par-≡ (cong (λ D → LT n D X W) dnd) (cong (λ D → TT n D X W) dnd) (ParL.par k n X W)
      bL = bd-≡ dnd (cong (λ D → LT n D X W) dnd) (fst (ParL.bnd-L k n X W))
      bT = bd-≡ dnd (cong (λ D → TT n D X W) dnd) (snd (ParL.bnd-L k n X W))
      module OF = OpFace tV (Eval.ev (envO tV X W) cmAll (tgF d) (OpSpec.srcO (varOp false k n)))
                    (Eval.ev (envO tV X W) cmAll (tgF d) (OpSpec.tgtO (varOp false k n)))
                    X W (LT n d X W) (TT n d X W) refl bL bT pr (In.AtD.Ok.L≈ okIn) (In.AtD.Ok.T≈ okIn)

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

  varL-fields : (OpSpec.applied (varOp false k n) ≡ opT tV Xv Gv) × (dim (OpSpec.applied (varOp false k n)) ≡ suc d)
  varL-fields = refl , refl
