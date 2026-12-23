------------------------------------------------------------------------
-- The top-cut squares in every degree in the Gray reading (S50 (b);
-- notes/archive/uniform-checker.md §1.10).
--
-- FreeGray checks the squares squareOp m only for m = 2..6, by
-- computation (FreeGray.ops5-ok). Here, for every m = n + 3:
--
--   sq-s, sq-t   for arbitrary tables X, Y, the source and target faces
--                of the square's Gray table OP (GrayTab.opSh (sqT m),
--                levels below the top from the two boundary composites)
--                are exactly the tables SS, TT of the boundary composites
--                (s X ◁ Y)(X ▷ t Y) and (X ▷ s Y)(t X ◁ Y). No adjacency
--                hypothesis is needed.
--   square-src, square-tgt
--                the same for the terms: under any valuation, in the Gray
--                reading (cmAll, tgAll), s(sqT m (F, G)) and t(sqT m (F, G))
--                have the tables of sqSrcT m F G and sqTgtT m F G;
--   square-src-sub, square-tgt-sub
--                the same after any FreeP substitution: this is the
--                boundary condition (FreeP.Models sat-src / sat-tgt) of
--                squareOp m in the Gray reading, in every degree m ≥ 3.
--
-- Scope: FreeP's models take a finite list of operations, so no single
-- FreeP model here contains every square; these lemmas are what such a
-- model (or a Gray model of FreeAll's presP5ω) needs for the squares.
------------------------------------------------------------------------
module CaTTExp.Uniform.GraySquareAll where

open import CaTTExp.Prelude
open import CaTTExp.Uniform.SuppAlg
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.GrayTab
open import CaTTExp.Uniform.FreeP using (Sub; sub)
open import CaTTExp.Uniform.FreeGray using (sub-ev)
open import Agda.Builtin.String using (String)

private
  ==-refl : ∀ n → (n ==ℕ n) ≡ true
  ==-refl zero    = refl
  ==-refl (suc n) = ==-refl n

  <-irr : ∀ n → (n <ℕ n) ≡ false
  <-irr zero    = refl
  <-irr (suc n) = <-irr n

  ifT : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  ifT refl = refl
  ifF : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  ifF refl = refl

  inR-suc : ∀ l m → inR l m ≡ true → inR l (suc m) ≡ true
  inR-suc (suc l) (suc m) e = lt-suc l m e
    where lt-suc : ∀ l m → (l <ℕ m) ≡ true → (l <ℕ suc m) ≡ true
          lt-suc zero    (suc m) _ = refl
          lt-suc (suc l) (suc m) e = lt-suc l m e

  lt-s : ∀ k → (k <ℕ suc k) ≡ true
  lt-s zero    = refl
  lt-s (suc k) = lt-s k

  inR-lt : ∀ l m k → inR l m ≡ true → (l <ℕ k) ≡ true → inR l k ≡ true
  inR-lt (suc l) (suc m) k e p = p

  le-eq′ : ∀ l k → (l <ℕ suc k) ≡ true → (l <ℕ k) ≡ false → (l ==ℕ k) ≡ true
  le-eq′ zero    zero    _ _ = refl
  le-eq′ zero    (suc k) _ ()
  le-eq′ (suc l) zero    () _
  le-eq′ (suc l) (suc k) e p = le-eq′ l k e p

  le-eq : ∀ l k → inR l (suc k) ≡ true → (l <ℕ k) ≡ false → (l ==ℕ k) ≡ true
  le-eq (suc l) k e p = le-eq′ (suc l) k e p

  ==-sound : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==-sound zero    zero    _ = refl
  ==-sound (suc a) (suc b) e = cong suc (==-sound a b e)

  inR-ne : ∀ l m → inR l m ≡ true → (l ==ℕ m) ≡ false
  inR-ne (suc l) (suc m) e = lt-ne l m e
    where lt-ne : ∀ l m → (l <ℕ m) ≡ true → (l ==ℕ m) ≡ false
          lt-ne zero    (suc m) _ = refl
          lt-ne (suc l) (suc m) e = lt-ne l m e

module _ {O K : Set} (n : Nat) (X Y : Tab O K) where
  private
    k m : Nat
    k = suc (suc n)
    m = suc k

    sT tT : Tab O K → Tab O K
    sT A = apply (faceSh false m) (in1 A)
    tT A = apply (faceSh true m) (in1 A)

    L R : Tab O K → Tab O K → Tab O K
    L A B = apply (lftSh k m) (in2 A B)
    R A B = apply (rgtSh k m) (in2 A B)

  SS TT OP : Tab O K
  SS = apply (compSh m) (in2 (L (sT X) Y) (R X (tT Y)))
  TT = apply (compSh m) (in2 (R X (sT Y)) (L (tT X) Y))
  OP = apply (opSh (sqT m)) (in4 SS TT X Y)

  s-lvl : ∀ l → s (apply (faceSh false (suc m)) (in1 OP)) l ≡ s SS l
  s-lvl l = go (inR l m) refl
    where
    go : ∀ b → inR l m ≡ b → s (apply (faceSh false (suc m)) (in1 OP)) l ≡ s SS l
    go true  e = trans (ifT e) (trans (ifT (inR-suc l m e)) (cong (evalLE (in4 SS TT X Y)) (ifF (inR-ne l m e))))
    go false e = trans (ifF e) (sym (ifF e))

  private
    -- the k-level and lower levels of the two middle whiskered factors
    tLR : ∀ l → inR l m ≡ true → t (L (tT X) Y) l ≡ t (R X (tT Y)) l
    tLR l e = trans (ifT e) (trans (g (l <ℕ k) refl) (sym (ifT e)))
      where
      g : ∀ b → (l <ℕ k) ≡ b →
          evalLE (in2 (tT X) Y) (tL (lftSh k m) l) ≡ evalLE (in2 X (tT Y)) (tL (rgtSh k m) l)
      g true  p = trans (cong (evalLE (in2 (tT X) Y)) (ifT p))
                    (sym (trans (cong (evalLE (in2 X (tT Y))) (ifT p)) (ifT (inR-lt l m k e p))))
      g false p = trans (cong (evalLE (in2 (tT X) Y)) (trans (ifF p) (ifT q)))
                    (trans (cong₂ _++_ (cong (t X) (sym eq)) (cong (t Y) eq))
                      (sym (cong (evalLE (in2 X (tT Y))) (trans (ifF p) (ifT q)))))
        where q = le-eq l k e p
              eq = ==-sound l k q

    sLR : ∀ l → inR l m ≡ true → s (L (sT X) Y) l ≡ s (R X (sT Y)) l
    sLR l e = trans (ifT e) (trans (g (l <ℕ k) refl) (sym (ifT e)))
      where
      g : ∀ b → (l <ℕ k) ≡ b →
          evalLE (in2 (sT X) Y) (sL (lftSh k m) l) ≡ evalLE (in2 X (sT Y)) (sL (rgtSh k m) l)
      g true  p = trans (cong (evalLE (in2 (sT X) Y)) (ifT p))
                    (trans (ifT (inR-lt l m k e p)) (sym (cong (evalLE (in2 X (sT Y))) (ifT p))))
      g false p = trans (cong (evalLE (in2 (sT X) Y)) (trans (ifF p) (ifT q)))
                    (trans (cong₂ _++_ (cong (s X) (sym eq)) (cong (s Y) eq))
                      (sym (cong (evalLE (in2 X (sT Y))) (trans (ifF p) (ifT q)))))
        where q = le-eq l k e p
              eq = ==-sound l k q

  s-lvl′ : ∀ l → s (apply (faceSh true (suc m)) (in1 OP)) l ≡ s TT l
  s-lvl′ l = go (inR l m) refl
    where
    go : ∀ b → inR l m ≡ b → s (apply (faceSh true (suc m)) (in1 OP)) l ≡ s TT l
    go true  e = trans (ifT e) (trans (ifT (inR-suc l m e)) (trans (cong (evalLE (in4 SS TT X Y)) (ifF (inR-ne l m e)))
                   (trans (ifT e) (trans (sLR l e) (sym (ifT e))))))
    go false e = trans (ifF e) (sym (ifF e))

  t-lvl : ∀ l → t (apply (faceSh false (suc m)) (in1 OP)) l ≡ t SS l
  t-lvl l = go (inR l m) refl
    where
    go : ∀ b → inR l m ≡ b → t (apply (faceSh false (suc m)) (in1 OP)) l ≡ t SS l
    go true  e = trans (ifT e) (trans (ifT (inR-suc l m e)) (trans (cong (evalLE (in4 SS TT X Y)) (ifF (inR-ne l m e)))
                   (trans (ifT e) (trans (tLR l e) (sym (ifT e))))))
    go false e = trans (ifF e) (sym (ifF e))

  t-lvl′ : ∀ l → t (apply (faceSh true (suc m)) (in1 OP)) l ≡ t TT l
  t-lvl′ l = go (inR l m) refl
    where
    go : ∀ b → inR l m ≡ b → t (apply (faceSh true (suc m)) (in1 OP)) l ≡ t TT l
    go true  e = trans (ifT e) (trans (ifT (inR-suc l m e)) (cong (evalLE (in4 SS TT X Y)) (ifF (inR-ne l m e))))
    go false e = trans (ifF e) (sym (ifF e))

  top-s : top (apply (faceSh false (suc m)) (in1 OP)) ≡ top SS
  top-s = trans (ifT (lt-s k)) (cong (evalLE (in4 SS TT X Y)) (ifT (==-refl m)))

  top-t : top (apply (faceSh true (suc m)) (in1 OP)) ≡ top TT
  top-t = trans (ifT (lt-s k)) (cong (evalLE (in4 SS TT X Y)) (ifT (==-refl m)))

  -- the two faces of the square's table are the tables of its two
  -- boundary composites, for arbitrary tables X, Y (every degree m ≥ 3)
  sq-s : apply (faceSh false (suc m)) (in1 OP) ≈T SS
  sq-s = refl , refl , refl , (λ l → ≡⇒≈S (s-lvl l)) , (λ l → ≡⇒≈S (t-lvl l)) , ≡⇒≈S top-s

  sq-t : apply (faceSh true (suc m)) (in1 OP) ≈T TT
  sq-t = refl , refl , refl , (λ l → ≡⇒≈S (s-lvl′ l)) , (λ l → ≡⇒≈S (t-lvl′ l)) , ≡⇒≈S top-t

------------------------------------------------------------------------
-- The square's boundary terms, read in GrayTab.

private
  sk∸k : ∀ k → suc k ∸ k ≡ 1
  sk∸k zero    = refl
  sk∸k (suc k) = sk∸k k

  ≡⇒≈T : ∀ {O K} {A B : Tab O K} → A ≡ B → A ≈T B
  ≡⇒≈T refl = ≈T-refl

module _ (n : Nat) where
  private
    k m : Nat
    k = suc (suc n)
    m = suc k

  Fv Gv : Tm
  Fv = v m "F"
  Gv = v m "G"

  private
    src-v : ∀ x → src (v m x) ≡ sF m (v m x)
    src-v x rewrite sk∸k (suc n) = refl
    tgt-v : ∀ x → tgt (v m x) ≡ tF m (v m x)
    tgt-v x rewrite sk∸k (suc n) = refl

  module _ {O K : Set} (ρ : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) where
    ev-sqSrc : Eval.ev ρ cmAll tg (sqSrcT m Fv Gv) ≡ SS n (ρ m "F") (ρ m "G")
    ev-sqSrc rewrite src-v "F" | tgt-v "G" = refl

    ev-sqTgt : Eval.ev ρ cmAll tg (sqTgtT m Fv Gv) ≡ TT n (ρ m "F") (ρ m "G")
    ev-sqTgt rewrite src-v "G" | tgt-v "F" = refl

  module _ {O K : Set} (X Y : Tab O K) where
    tgAll-sq : tgAll (sqT m) X Y ≡ OP n X Y
    tgAll-sq = cong₂ (λ S′ T′ → apply (opSh (sqT m)) (in4 S′ T′ X Y))
                     (ev-sqSrc (envO (sqT m) X Y) (tgF m)) (ev-sqTgt (envO (sqT m) X Y) (tgF m))

  -- In the Gray reading (cmAll, tgAll), under any valuation, the source
  -- and target faces of the square on Fv, Gv are its two boundary terms.
  module _ {O K : Set} (ρ : Nat → String → Tab O K) where
    square-src : Eval.ev ρ cmAll tgAll (sF (suc m) (opT (sqT m) Fv Gv)) ≈T Eval.ev ρ cmAll tgAll (sqSrcT m Fv Gv)
    square-src = ≈T-trans (≡⇒≈T (cong (λ Z → apply (faceSh false (suc m)) (in1 Z)) (tgAll-sq (ρ m "F") (ρ m "G"))))
                   (≈T-trans (sq-s n (ρ m "F") (ρ m "G")) (≡⇒≈T (sym (ev-sqSrc ρ tgAll))))

    square-tgt : Eval.ev ρ cmAll tgAll (tF (suc m) (opT (sqT m) Fv Gv)) ≈T Eval.ev ρ cmAll tgAll (sqTgtT m Fv Gv)
    square-tgt = ≈T-trans (≡⇒≈T (cong (λ Z → apply (faceSh true (suc m)) (in1 Z)) (tgAll-sq (ρ m "F") (ρ m "G"))))
                   (≈T-trans (sq-t n (ρ m "F") (ρ m "G")) (≡⇒≈T (sym (ev-sqTgt ρ tgAll))))

  -- after a FreeP substitution: the Gray boundary conditions of squareOp m
  module _ {O K : Set} (gt : Nat → String → Tab O K) (σ : Sub) where
    square-src-sub : Eval.ev gt cmAll tgAll (sF (suc m) (sub σ (opT (sqT m) Fv Gv)))
                     ≈T Eval.ev gt cmAll tgAll (sub σ (sqSrcT m Fv Gv))
    square-src-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (sF (suc m) (opT (sqT m) Fv Gv))))
        (≈T-trans (square-src (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (sqSrcT m Fv Gv)))))

    square-tgt-sub : Eval.ev gt cmAll tgAll (tF (suc m) (sub σ (opT (sqT m) Fv Gv)))
                     ≈T Eval.ev gt cmAll tgAll (sub σ (sqTgtT m Fv Gv))
    square-tgt-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (tF (suc m) (opT (sqT m) Fv Gv))))
        (≈T-trans (square-tgt (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (sqTgtT m Fv Gv)))))

  -- these are the operation's own fields
  squareOp-fields : (OpSpec.applied (squareOp m) ≡ opT (sqT m) Fv Gv) ×
                    (OpSpec.srcO (squareOp m) ≡ sqSrcT m Fv Gv) × (OpSpec.tgtO (squareOp m) ≡ sqTgtT m Fv Gv) ×
                    (dim (OpSpec.applied (squareOp m)) ≡ suc m)
  squareOp-fields = refl , refl , refl , refl
