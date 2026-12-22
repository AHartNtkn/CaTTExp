------------------------------------------------------------------------
-- S52(b4), uni_y item (iii): typing of BrepUniYGenG's chain rewriting
-- `rwr` in any context, over BREP with BrepCoh, for any side condition
-- accepting pure CaTT's (SidePure).
--
-- rwr x y ls i (k+1) Φ ns rewrites the block of k+1 2-cells after the
-- first i of a chain ls by a 3-cell Φ into the chain ns: a reshaping
-- coherence, Φ whiskered into place, a reshaping coherence.
--
-- Part 1 (`Repl`/`whisk-repl`, `ReplS`/`whisk-src`): the target and
--   source of Φ whiskered into a tree along a path.
-- Part 2: lookups through ++, takeL, dropL; composites along lnest
--   depend only on the leaves they use (`ev-lnest`).
-- Part 3: composable chains split and joined (`ch-take`, `ch-drop`,
--   `ch-++`), with `mid` the 1-cell after the first i 2-cells; the
--   trees lnest and shapeB over a chain, their leaves in range, and
--   the path to shapeB's block (`shapeB-SB`).
-- Part 4: both sides of the whiskering step at shapeB's path
--   (`replS-B`, `repl-B`) for the new chain `lsB`.
-- Part 5: `rwr-ok`: for a composable chain ls (from g to h), a
--   non-empty block of it, and a non-empty chain ns composable between
--   the block's end 1-cells, given Φ typed from the block's composite to
--   ns's (with those end 1-cells as boundaries) and the two reshaping
--   coherences' certificates (BrepInitTPAuto.autoB; computed to tt at
--   the shape checked here, S6's first step; not proved for every
--   length), rwr is a well-typed 3-cell between 2-cells g ⇒ h and the
--   new chain is composable. Its source and target are, by definition,
--   the composites of ls and of the new chain (`rwr-cs`, `rwr-cu`).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)

import CaTTExp.Binder.BrepUniYMemoG as MG

import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPRwr (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  (Δ : Signature.Ctx (cohSig b shape)) (yE : Nat) (Γ₀ : Signature.Ctx (cohSig b shape)) (M : MG.Memo b shape)
  where

open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
import CaTTExp.Binder.Paste3 (cohSig b shape) as P3
open P3 using (E; lf; vR; vL; Leaf; leaf; ev; trm; C3; c3; ct; cs; cu; h0; h1; ty3; whisk; Dir′; L′; R′)
import CaTTExp.Binder.Cyl (cohSig b shape) K₁ as Cy
import CaTTExp.Binder.BrepUniYGenG b shape Δ yE Γ₀ M as GG
open GG using (lnest; shapeB; pathB; takeL; dropL; lenA; rwr)
open P3 using (nthL; lenL)

src tgt : Tm × Tm × Tm → Tm
src r = fst (snd r)
tgt r = snd (snd r)

module _ (x y : Tm) (ls ls₂ : List Leaf) (Φ : C3) where

  -- e₂ is e with the hole at path p replaced, the rest kept.
  data Repl : E → List Dir′ → E → Set where
    rHere : ∀ {e e₂} → trm (ev x y ls₂ e₂) ≡ cu Φ → src (ev x y ls₂ e₂) ≡ h0 Φ → tgt (ev x y ls₂ e₂) ≡ h1 Φ →
            Repl e [] e₂
    rR : ∀ {e₁ e₂ p e₁′ e₂′} → Repl e₁ p e₁′ → ev x y ls e₂ ≡ ev x y ls₂ e₂′ → Repl (vR e₁ e₂) (L′ ∷ p) (vR e₁′ e₂′)
    rL : ∀ {e₁ e₂ p e₁′ e₂′} → ev x y ls e₁ ≡ ev x y ls₂ e₁′ → src (ev x y ls₂ e₂′) ≡ tgt (ev x y ls₂ e₁′) →
         Repl e₂ p e₂′ → Repl (vL e₁ e₂) (R′ ∷ p) (vL e₁′ e₂′)

  record WR (c : C3) (e₂ : E) : Set where
    field
      wu : cu c ≡ trm (ev x y ls₂ e₂)
      w0 : h0 c ≡ src (ev x y ls₂ e₂)
      w1 : h1 c ≡ tgt (ev x y ls₂ e₂)

  private
    r≡ : ∀ {a a′ s s′ m m′ t t′ c c′} → a ≡ a′ → s ≡ s′ → m ≡ m′ → t ≡ t′ → c ≡ c′ →
         Cy.rwT 1 0 a (arr (arr ⋆ x y) s m) t c ≡ Cy.rwT 1 0 a′ (arr (arr ⋆ x y) s′ m′) t′ c′
    r≡ refl refl refl refl refl = refl
    l≡ : ∀ {a a′ s s′ c c′ m m′ t t′} → a ≡ a′ → s ≡ s′ → c ≡ c′ → m ≡ m′ → t ≡ t′ →
         Cy.lwT 1 0 a s c (arr (arr ⋆ x y) m t) ≡ Cy.lwT 1 0 a′ s′ c′ (arr (arr ⋆ x y) m′ t′)
    l≡ refl refl refl refl refl = refl

  whisk-repl : ∀ {e p e₂} → Repl e p e₂ → WR (whisk x y ls e p Φ) e₂
  whisk-repl {lf _}   (rHere u s t) = record { wu = sym u ; w0 = sym s ; w1 = sym t }
  whisk-repl {vR _ _} (rHere u s t) = record { wu = sym u ; w0 = sym s ; w1 = sym t }
  whisk-repl {vL _ _} (rHere u s t) = record { wu = sym u ; w0 = sym s ; w1 = sym t }
  whisk-repl (rR r q) =
    record { wu = r≡ (WR.wu w) (WR.w0 w) (WR.w1 w) (cong tgt q) (cong trm q) ; w0 = WR.w0 w ; w1 = cong tgt q }
    where w = whisk-repl r
  whisk-repl (rL q m r) =
    record { wu = l≡ (cong trm q) (cong src q) (WR.wu w) (trans (WR.w0 w) m) (WR.w1 w) ; w0 = cong src q ; w1 = WR.w1 w }
    where w = whisk-repl r

  -- The source side, over the first chain.
  data ReplS : E → List Dir′ → Set where
    sHere : ∀ {e} → trm (ev x y ls e) ≡ cs Φ → src (ev x y ls e) ≡ h0 Φ → tgt (ev x y ls e) ≡ h1 Φ → ReplS e []
    sR : ∀ {e₁ e₂ p} → ReplS e₁ p → ReplS (vR e₁ e₂) (L′ ∷ p)
    sL : ∀ {e₁ e₂ p} → src (ev x y ls e₂) ≡ tgt (ev x y ls e₁) → ReplS e₂ p → ReplS (vL e₁ e₂) (R′ ∷ p)

  record WS (c : C3) (e : E) : Set where
    field
      ws : cs c ≡ trm (ev x y ls e)
      s0 : h0 c ≡ src (ev x y ls e)
      s1 : h1 c ≡ tgt (ev x y ls e)

  whisk-src : ∀ {e p} → ReplS e p → WS (whisk x y ls e p Φ) e
  whisk-src {lf _}   (sHere u s t) = record { ws = sym u ; s0 = sym s ; s1 = sym t }
  whisk-src {vR _ _} (sHere u s t) = record { ws = sym u ; s0 = sym s ; s1 = sym t }
  whisk-src {vL _ _} (sHere u s t) = record { ws = sym u ; s0 = sym s ; s1 = sym t }
  whisk-src (sR r) = record { ws = r≡ (WS.ws w) (WS.s0 w) (WS.s1 w) refl refl ; s0 = WS.s0 w ; s1 = refl }
    where w = whisk-src r
  whisk-src (sL m r) = record { ws = l≡ refl refl (WS.ws w) (trans (WS.s0 w) m) (WS.s1 w) ; s0 = refl ; s1 = WS.s1 w }
    where w = whisk-src r

------------------------------------------------------------------------
-- Part 2: lists of leaves: lookup through ++, takeL, dropL; composites
-- along left-nested trees depend only on the leaves they use.

lenA≡ : ∀ (ls : List Leaf) → lenA ls ≡ lenL ls
lenA≡ []       = refl
lenA≡ (_ ∷ ls) = cong suc (lenA≡ ls)

nth-++l : ∀ a c j → T (j <ℕ lenL a) → nthL (a ++ c) j ≡ nthL a j
nth-++l (l ∷ a) c zero    _ = refl
nth-++l (l ∷ a) c (suc j) p = nth-++l a c j p

nth-++r : ∀ a c j → nthL (a ++ c) (lenL a + j) ≡ nthL c j
nth-++r []      c j = refl
nth-++r (l ∷ a) c j = nth-++r a c j

nth-take : ∀ i ls j → T (j <ℕ i) → nthL (takeL i ls) j ≡ nthL ls j
nth-take zero    _        zero    ()
nth-take zero    _        (suc j) ()
nth-take (suc i) []       j       _ = refl
nth-take (suc i) (l ∷ ls) zero    _ = refl
nth-take (suc i) (l ∷ ls) (suc j) p = nth-take i ls j p

nth-drop : ∀ i ls j → nthL (dropL i ls) j ≡ nthL ls (i + j)
nth-drop zero    ls       j = refl
nth-drop (suc i) []       j = refl
nth-drop (suc i) (l ∷ ls) j = nth-drop i ls j

len-take : ∀ i (ls : List Leaf) → T (i <ℕ suc (lenL ls)) → lenL (takeL i ls) ≡ i
len-take zero    ls       _ = refl
len-take (suc i) (l ∷ ls) p = cong suc (len-take i ls p)

module _ (x y : Tm) where

  ev-lf : ∀ ls ls₂ i i₂ → nthL ls i ≡ nthL ls₂ i₂ → ev x y ls (lf i) ≡ ev x y ls₂ (lf i₂)
  ev-lf ls ls₂ i i₂ q = cong (λ l → P3.lt l , Leaf.ls l , P3.lu l) q

  -- lnest a (suc k) uses leaves a .. a + k.
  ev-lnest : ∀ ls ls₂ a c k → (∀ j → T (j <ℕ suc k) → nthL ls (a + j) ≡ nthL ls₂ (c + j)) →
             ev x y ls (lnest a (suc k)) ≡ ev x y ls₂ (lnest c (suc k))
  ev-lnest ls ls₂ a c zero q = ev-lf ls ls₂ a c (trans (cong (nthL ls) (sym (+0 a))) (trans (q 0 tt) (cong (nthL ls₂) (+0 c))))
    where
    +0 : ∀ m → m + 0 ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)
  ev-lnest ls ls₂ a c (suc k) q =
    cong₂ (λ (r₁ r₂ : Tm × Tm × Tm) →
             Cy.rwT 1 0 (trm r₁) (arr (arr ⋆ x y) (src r₁) (tgt r₁)) (tgt r₂) (trm r₂) , src r₁ , tgt r₂)
          (ev-lnest ls ls₂ a c k (λ j p → q j (lt-s j k p)))
          (ev-lf ls ls₂ (a + suc k) (c + suc k) (q (suc k) (self k)))
    where
    lt-s : ∀ j k → T (j <ℕ suc k) → T (j <ℕ suc (suc k))
    lt-s zero    k       _ = tt
    lt-s (suc j) (suc k) p = lt-s j k p
    self : ∀ k → T (k <ℕ suc k)
    self zero    = tt
    self (suc k) = self k

------------------------------------------------------------------------
-- Part 3: composable chains: splitting, joining, and the trees lnest
-- over them.

open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTPPaste3 b shape side mark using (Tree; tlf; tR; tL; EvOK; ev-ok; C3OK; WP; hereF; hereR; hereL; goR; goL; WOK; gstep-ok; VCh; vnil; vcons; vcs-ok)
open import CaTTExp.Binder.BrepInitTPPaste3C b shape side mark using (LCh; lnil; lcons; inR; stmt; cstep-auto)
open import CaTTExp.Binder.BrepInitTPAuto b shape side mark using (autoB)
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)

-- The 1-cell after the first i 2-cells of a chain starting at g.
mid : Tm → List Leaf → Nat → Tm
mid g ls       zero    = g
mid g []       (suc i) = g
mid g (l ∷ ls) (suc i) = mid (lu′ l) ls i
  where lu′ = P3.lu

module _ {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy

  ch-++ : ∀ {g a m c h} → LC g a m → LC m c h → LC g (a ++ c) h
  ch-++ lnil q = q
  ch-++ (lcons e d t r) q = lcons e d t (ch-++ r q)

  ch-take : ∀ {g ls h} → LC g ls h → ∀ i → LC g (takeL i ls) (mid g ls i)
  ch-take ch zero = lnil
  ch-take lnil (suc i) = lnil
  ch-take (lcons e d t r) (suc i) = lcons e d t (ch-take r i)

  ch-drop : ∀ {g ls h} → LC g ls h → ∀ i → LC (mid g ls i) (dropL i ls) h
  ch-drop ch zero = ch
  ch-drop lnil (suc i) = lnil
  ch-drop (lcons e d t r) (suc i) = ch-drop r i

  -- Leaf a of a chain: it runs from mid a to mid (a + 1), typed.
  record At (g : Tm) (ls : List Leaf) (a : Nat) : Set where
    field
      es : Leaf.ls (nthL ls a) ≡ mid g ls a
      eu : P3.lu (nthL ls a) ≡ mid g ls (suc a)
      ds : Γ ⊢tm mid g ls a ∶ H
      du : Γ ⊢tm mid g ls (suc a) ∶ H
      dt : Γ ⊢tm P3.lt (nthL ls a) ∶ arr H (mid g ls a) (mid g ls (suc a))

  ch-at : ∀ {g ls h} → Γ ⊢tm g ∶ H → LC g ls h → ∀ a → T (a <ℕ lenL ls) → At g ls a
  ch-at dg (lcons e d t r) zero _ = record { es = e ; eu = refl ; ds = dg ; du = d ; dt = t }
  ch-at dg (lcons e d t r) (suc a) p =
    record { es = At.es A ; eu = At.eu A ; ds = At.ds A ; du = At.du A ; dt = At.dt A }
    where A = ch-at d r a p

  ch-end : ∀ {g ls h} → LC g ls h → mid g ls (lenL ls) ≡ h
  ch-end lnil = refl
  ch-end (lcons e d t r) = ch-end r

  tsub : ∀ {ls e s s′ t t′} → s ≡ s′ → t ≡ t′ → Tree Γ x y ls e s t → Tree Γ x y ls e s′ t′
  tsub refl refl T′ = T′

  -- lnest a (k + 1) over leaves a .. a + k runs from mid a to mid (a + k + 1).
  lnest-T : ∀ {g ls h} → Γ ⊢tm g ∶ H → LC g ls h → ∀ a k → T ((a + k) <ℕ lenL ls) →
            Tree Γ x y ls (lnest a (suc k)) (mid g ls a) (mid g ls (suc (a + k)))
  lnest-T {g} {ls} dg ch a zero p = tsub (At.es A) (trans (At.eu A) (cong (λ n → mid g ls (suc n)) (sym (+0 a))))
                             (tlf a (subst (λ z → Γ ⊢tm z ∶ H) (sym (At.es A)) (At.ds A))
                                    (subst (λ z → Γ ⊢tm z ∶ H) (sym (At.eu A)) (At.du A))
                                    (subst₂′ (sym (At.es A)) (sym (At.eu A)) (At.dt A)))
    where
    +0 : ∀ m → m + 0 ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)
    A = ch-at dg ch a (subst (λ n → T (n <ℕ lenL ls)) (+0 a) p)
    subst₂′ : ∀ {s s′ u u′ t} → s ≡ s′ → u ≡ u′ → Γ ⊢tm t ∶ arr H s u → Γ ⊢tm t ∶ arr H s′ u′
    subst₂′ refl refl d = d
  lnest-T {g} {ls} dg ch a (suc k) p =
    tR (lnest-T dg ch a k (lt-s (a + k) (lenL ls) (subst (λ n → T (n <ℕ lenL ls)) (+-s a k) p)))
       (tsub (trans (At.es A) (cong (mid g ls) (+-s a k))) (trans (At.eu A) (cong (λ n → mid g ls (suc n)) refl))
             (tlf (a + suc k) (subst (λ z → Γ ⊢tm z ∶ H) (sym (At.es A)) (At.ds A))
                              (subst (λ z → Γ ⊢tm z ∶ H) (sym (At.eu A)) (At.du A))
                              (subst₂′ (sym (At.es A)) (sym (At.eu A)) (At.dt A))))
    where
    +-s : ∀ m n → m + suc n ≡ suc (m + n)
    +-s zero    n = refl
    +-s (suc m) n = cong suc (+-s m n)
    lt-s : ∀ j n → T (suc j <ℕ n) → T (j <ℕ n)
    lt-s zero    (suc n) _ = tt
    lt-s (suc j) (suc n) p = lt-s j n p
    A = ch-at dg ch (a + suc k) p
    subst₂′ : ∀ {s s′ u u′ t} → s ≡ s′ → u ≡ u′ → Γ ⊢tm t ∶ arr H s u → Γ ⊢tm t ∶ arr H s′ u′
    subst₂′ refl refl d = d

------------------------------------------------------------------------
-- Arithmetic.

+0 : ∀ m → m + 0 ≡ m
+0 zero    = refl
+0 (suc m) = cong suc (+0 m)

+s : ∀ m n → m + suc n ≡ suc (m + n)
+s zero    n = refl
+s (suc m) n = cong suc (+s m n)

+a : ∀ m n p → (m + n) + p ≡ m + (n + p)
+a zero    n p = refl
+a (suc m) n p = cong suc (+a m n p)

-- a + b < n from a + b + 1 + c ≡ n.
lt-of : ∀ a c n → n ≡ suc (a + c) → T (a <ℕ n)
lt-of zero    c (suc n) _ = tt
lt-of (suc a) c (suc n) e = lt-of a c n (cong pred e)
  where pred : Nat → Nat
        pred zero = zero
        pred (suc m) = m

module _ {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy
    tsub′ : ∀ {ls e s s′ t t′} → s ≡ s′ → t ≡ t′ → Tree Γ x y ls e s t → Tree Γ x y ls e s′ t′
    tsub′ refl refl T′ = T′

  inR-lnest : ∀ n a k → T ((a + k) <ℕ n) → T (inR n (lnest a (suc k)))
  inR-lnest n a zero p = subst (λ m → T (m <ℕ n)) (+0 a) p
  inR-lnest n a (suc k) p = ∧I (inR-lnest n a k (lt-1 (a + k) n (subst (λ m → T (m <ℕ n)) (+s a k) p))) p
    where
    lt-1 : ∀ j n → T (suc j <ℕ n) → T (j <ℕ n)
    lt-1 zero    (suc n) _ = tt
    lt-1 (suc j) (suc n) p = lt-1 j n p
    ∧I : ∀ {u v} → T u → T v → T (u ∧ v)
    ∧I {true} _ q = q

  here-lnest : ∀ {ls a k s t} → WP Γ x y ls (lnest a (suc k)) [] s t s t
  here-lnest {k = zero}  = hereF
  here-lnest {k = suc k} = hereR

  -- shapeB i (k + 1) r over a chain of length i + (k + 1) + r: its
  -- tree, its leaves in range, and the path to its block.
  record SB (g : Tm) (ls : List Leaf) (i k r : Nat) : Set where
    field
      tr : Tree Γ x y ls (shapeB i (suc k) r) g (mid g ls (i + suc k + r))
      ir : T (inR (lenL ls) (shapeB i (suc k) r))
      wp : WP Γ x y ls (shapeB i (suc k) r) (pathB i r) (mid g ls i) (mid g ls (suc (i + k))) g (mid g ls (i + suc k + r))

  shapeB-SB : ∀ {g ls h} → Γ ⊢tm g ∶ H → LC g ls h → ∀ i k r → lenL ls ≡ i + suc k + r → SB g ls i k r
  shapeB-SB {g} {ls} dg ch zero k zero e = record
    { tr = tsub′ refl q (lnest-T dx dy dg ch 0 k p) ; ir = inR-lnest _ 0 k p ; wp = tsubW q here-lnest }
    where
    p = lt-of k 0 _ e
    q = cong (λ n → mid g ls (suc n)) (sym (+0 k))
    tsubW : ∀ {t t′} → t ≡ t′ → WP Γ x y ls (lnest 0 (suc k)) [] g (mid g ls (suc k)) g t → WP Γ x y ls (lnest 0 (suc k)) [] g (mid g ls (suc k)) g t′
    tsubW refl w = w
  shapeB-SB {g} {ls} dg ch zero k (suc r) e = record
    { tr = tR (lnest-T dx dy dg ch 0 k p₁) T₂
    ; ir = ∧I (inR-lnest _ 0 k p₁) (inR-lnest _ (suc k) r p₂)
    ; wp = goR here-lnest T₂ }
    where
    p₁ = lt-of k (suc r) _ e
    p₂ = lt-of (suc (k + r)) 0 _ (trans e (cong suc (trans (+s k r) (sym (+0 (suc (k + r)))))))
    T₂ = tsub′ refl (cong (λ n → mid g ls (suc n)) (sym (+s k r))) (lnest-T dx dy dg ch (suc k) r p₂)
    ∧I : ∀ {u v} → T u → T v → T (u ∧ v)
    ∧I {true} _ q = q
  shapeB-SB {g} {ls} dg ch (suc i) k zero e = record
    { tr = tL (lnest-T dx dy dg ch 0 i p₁) (tsub′ refl q (lnest-T dx dy dg ch (suc i) k p₂))
    ; ir = ∧I (inR-lnest _ 0 i p₁) (inR-lnest _ (suc i) k p₂)
    ; wp = goL (lnest-T dx dy dg ch 0 i p₁) (tsubW q here-lnest) }
    where
    p₁ = lt-of i (suc k + 0) _ (trans e (cong suc (+a i (suc k) 0)))
    p₂ = lt-of (suc (i + k)) 0 _ (trans e (cong suc (trans (+0 (i + suc k)) (trans (+s i k) (sym (+0 (suc (i + k))))))))
    q = cong (λ n → mid g ls (suc n)) (sym (trans (+0 (i + suc k)) (+s i k)))
    ∧I : ∀ {u v} → T u → T v → T (u ∧ v)
    ∧I {true} _ q = q
    tsubW : ∀ {t t′} → t ≡ t′ → WP Γ x y ls (lnest (suc i) (suc k)) [] (mid g ls (suc i)) (mid g ls (suc (suc i + k))) (mid g ls (suc i)) t →
            WP Γ x y ls (lnest (suc i) (suc k)) [] (mid g ls (suc i)) (mid g ls (suc (suc i + k))) (mid g ls (suc i)) t′
    tsubW refl w = w
  shapeB-SB {g} {ls} dg ch (suc i) k (suc r) e = record
    { tr = tL (lnest-T dx dy dg ch 0 i p₁) (tR (lnest-T dx dy dg ch (suc i) k p₂) T₃)
    ; ir = ∧I (inR-lnest _ 0 i p₁) (∧I (inR-lnest _ (suc i) k p₂) (inR-lnest _ (suc i + suc k) r p₃))
    ; wp = goL (lnest-T dx dy dg ch 0 i p₁) (goR here-lnest T₃) }
    where
    e2 : i + suc k + suc r ≡ suc (i + k) + suc r
    e2 = cong (_+ suc r) (+s i k)
    e3 : i + suc k + suc r ≡ suc (i + suc k + r)
    e3 = trans (+a i (suc k) (suc r)) (trans (cong (i +_) (cong suc (+s k r))) (trans (+s i (suc (k + r)))
           (cong suc (sym (+a i (suc k) r)))))
    e4 : i + suc k + suc r ≡ suc (i + suc k + r) + 0
    e4 = trans e3 (sym (+0 _))
    p₁ = lt-of i (suc k + suc r) _ (trans e (cong suc (+a i (suc k) (suc r))))
    p₂ = lt-of (suc (i + k)) (suc r) _ (trans e (cong suc e2))
    p₃ = lt-of (suc i + suc k + r) 0 _ (trans e (cong suc e4))
    T₃ = tsub′ (cong (λ n → mid g ls (suc n)) (+s i k)) (cong (λ n → mid g ls (suc n)) (sym e3))
           (lnest-T dx dy dg ch (suc i + suc k) r p₃)
    ∧I : ∀ {u v} → T u → T v → T (u ∧ v)
    ∧I {true} _ q = q

------------------------------------------------------------------------
-- Part 4: the whiskering step of rwr: source and target.

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy

  meetL : ∀ {ls e₁ e₂ s t} → Tree Γ x y ls (vL e₁ e₂) s t → src (ev x y ls e₂) ≡ tgt (ev x y ls e₁)
  meetL (tL T₁ T₂) = trans (EvOK.src (ev-ok sp dx dy T₂)) (sym (EvOK.tgt (ev-ok sp dx dy T₁)))

  meetR : ∀ {ls e₁ e₂ s t} → Tree Γ x y ls (vR e₁ e₂) s t → src (ev x y ls e₂) ≡ tgt (ev x y ls e₁)
  meetR (tR T₁ T₂) = trans (EvOK.src (ev-ok sp dx dy T₂)) (sym (EvOK.tgt (ev-ok sp dx dy T₁)))

  subL : ∀ {ls e₁ e₂ s t} → Tree Γ x y ls (vL e₁ e₂) s t → Σ Tm (λ m → Tree Γ x y ls e₂ m t)
  subL (tL {m = m} T₁ T₂) = m , T₂

  -- The block lnest i (k + 1) as the hole of the source side.
  holeS : ∀ {g ls h Φ} → Γ ⊢tm g ∶ H → LC g ls h → ∀ i k r → lenL ls ≡ i + suc k + r →
          trm (ev x y ls (lnest i (suc k))) ≡ cs Φ → mid g ls i ≡ h0 Φ → mid g ls (suc (i + k)) ≡ h1 Φ →
          ReplS x y ls ls Φ (lnest i (suc k)) []
  holeS dg ch i k r e c₀ c₁ c₂ = sHere c₀ (trans (EvOK.src o) c₁) (trans (EvOK.tgt o) c₂)
    where o = ev-ok sp dx dy (lnest-T dx dy dg ch i k (lt-of (i + k) r _ (trans e (cong (_+ r) (+s i k)))))

  -- The source side of the whiskering step, at shapeB's path.
  replS-B : ∀ {g ls h Φ} → Γ ⊢tm g ∶ H → LC g ls h → ∀ i k r → lenL ls ≡ i + suc k + r →
            trm (ev x y ls (lnest i (suc k))) ≡ cs Φ → mid g ls i ≡ h0 Φ → mid g ls (suc (i + k)) ≡ h1 Φ →
            ReplS x y ls ls Φ (shapeB i (suc k) r) (pathB i r)
  replS-B dg ch zero    k zero    e c₀ c₁ c₂ = holeS dg ch 0 k 0 e c₀ c₁ c₂
  replS-B dg ch zero    k (suc r) e c₀ c₁ c₂ = sR (holeS dg ch 0 k (suc r) e c₀ c₁ c₂)
  replS-B dg ch (suc i) k zero    e c₀ c₁ c₂ =
    sL (meetL (SB.tr (shapeB-SB dx dy dg ch (suc i) k 0 e))) (holeS dg ch (suc i) k 0 e c₀ c₁ c₂)
  replS-B dg ch (suc i) k (suc r) e c₀ c₁ c₂ =
    sL (meetL (SB.tr (shapeB-SB dx dy dg ch (suc i) k (suc r) e))) (sR (holeS dg ch (suc i) k (suc r) e c₀ c₁ c₂))

len-++ : ∀ (a c : List Leaf) → lenL (a ++ c) ≡ lenL a + lenL c
len-++ []      c = refl
len-++ (_ ∷ a) c = cong suc (len-++ a c)

len-take′ : ∀ i (ls : List Leaf) c → lenL ls ≡ i + c → lenL (takeL i ls) ≡ i
len-take′ zero    ls       c e = refl
len-take′ (suc i) (l ∷ ls) c e = cong suc (len-take′ i ls c (cong pr e))
  where pr : Nat → Nat
        pr zero = zero
        pr (suc m) = m

len-drop′ : ∀ m (ls : List Leaf) c → lenL ls ≡ m + c → lenL (dropL m ls) ≡ c
len-drop′ zero    ls       c e = e
len-drop′ (suc m) (l ∷ ls) c e = len-drop′ m ls c (cong pr e)
  where pr : Nat → Nat
        pr zero = zero
        pr (suc m) = m

-- The chain after rewriting: takeL i ls ++ ns ++ dropL (i + k + 1) ls.
lsB : List Leaf → Nat → Nat → List Leaf → List Leaf
lsB ls i k ns = takeL i ls ++ ns ++ dropL (i + suc k) ls

module _ {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where
  private
    LC = LCh dx dy

  ch-B : ∀ {g ls h ns} i k → LC g ls h → LC (mid g ls i) ns (mid g ls (i + suc k)) → LC g (lsB ls i k ns) h
  ch-B i k ch chN = ch-++ dx dy (ch-take dx dy ch i) (ch-++ dx dy chN (ch-drop dx dy ch (i + suc k)))

len-B : ∀ ls i k r ns kB → lenL ls ≡ i + suc k + r → lenL ns ≡ suc kB → lenL (lsB ls i k ns) ≡ i + suc kB + r
len-B ls i k r ns kB e eN =
  trans (len-++ (takeL i ls) _)
    (trans (cong₂ _+_ (len-take′ i ls (suc k + r) e′) (trans (len-++ ns _) (cong₂ _+_ eN (len-drop′ (i + suc k) ls r e))))
           (sym (+a i (suc kB) r)))
  where e′ = trans e (+a i (suc k) r)

-- Lookups in lsB: the prefix, the new block, the suffix.
nthB-pre : ∀ ls i k ns c j → lenL ls ≡ i + c → T (j <ℕ i) → nthL (lsB ls i k ns) j ≡ nthL ls j
nthB-pre ls i k ns c j e p =
  trans (nth-++l (takeL i ls) _ j (subst (λ m → T (j <ℕ m)) (sym (len-take′ i ls c e)) p)) (nth-take i ls j p)

nthB-blk : ∀ ls i k ns c j → lenL ls ≡ i + c → T (j <ℕ lenL ns) → nthL (lsB ls i k ns) (i + j) ≡ nthL ns j
nthB-blk ls i k ns c j e p =
  trans (cong (λ m → nthL (lsB ls i k ns) (m + j)) (sym (len-take′ i ls c e)))
        (trans (nth-++r (takeL i ls) _ j) (nth-++l ns _ j p))

nthB-post : ∀ ls i k ns c j → lenL ls ≡ i + c →
            nthL (lsB ls i k ns) (i + lenL ns + j) ≡ nthL ls (i + suc k + j)
nthB-post ls i k ns c j e =
  trans (cong (λ m → nthL (lsB ls i k ns) m)
          (trans (+a i (lenL ns) j) (cong (_+ (lenL ns + j)) (sym (len-take′ i ls c e)))))
        (trans (nth-++r (takeL i ls) _ (lenL ns + j))
               (trans (nth-++r ns _ j) (nth-drop (i + suc k) ls j)))

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy

  -- The pieces of the target side.
  record RB (g : Tm) (ls : List Leaf) (Φ : C3) (ns : List Leaf) (i k r kB : Nat) : Set where
    field
      hole : Repl x y ls (lsB ls i k ns) Φ (lnest i (suc k)) [] (lnest i (suc kB))
      pre  : ∀ i′ → suc i′ ≡ i → ev x y ls (lnest 0 (suc i′)) ≡ ev x y (lsB ls i k ns) (lnest 0 (suc i′))
      post : ∀ r′ → ev x y ls (lnest (i + suc k) (suc r′)) ≡ ev x y (lsB ls i k ns) (lnest (i + suc kB) (suc r′))
      sbB  : SB dx dy g (lsB ls i k ns) i kB r

  rb : ∀ {g ls h Φ ns} i k r kB → Γ ⊢tm g ∶ H → LC g ls h → LC (mid g ls i) ns (mid g ls (i + suc k)) →
       lenL ls ≡ i + suc k + r → lenL ns ≡ suc kB →
       trm (ev x y ns (lnest 0 (suc kB))) ≡ cu Φ → mid g ls i ≡ h0 Φ → mid g ls (suc (i + k)) ≡ h1 Φ →
       RB g ls Φ ns i k r kB
  rb {g} {ls} {h} {Φ} {ns} i k r kB dg ch chN e eN hc c₁ c₂ = record
    { hole = rHere (trans (cong trm evB) hc) (trans (cong src evB) (trans (EvOK.src oN) c₁))
                   (trans (cong tgt evB) (trans (EvOK.tgt oN) (trans tN c₂)))
    ; pre = pre′ ; post = post′
    ; sbB = shapeB-SB dx dy dg (ch-B dx dy i k ch chN) i kB r (len-B ls i k r ns kB e eN) }
    where
    e′ = trans e (+a i (suc k) r)
    Bl = lsB ls i k ns
    evB : ev x y Bl (lnest i (suc kB)) ≡ ev x y ns (lnest 0 (suc kB))
    evB = ev-lnest x y Bl ns i 0 kB (λ j p → nthB-blk ls i k ns (suc k + r) j e′ (subst (λ m → T (j <ℕ m)) (sym eN) p))
    self : ∀ n → T (n <ℕ suc n)
    self zero = tt
    self (suc n) = self n
    dm = At.ds (ch-at dx dy dg ch i (lt-of i (k + r) _ (trans e′ (+s i (k + r)))))
    oN = ev-ok sp dx dy (lnest-T dx dy dm chN 0 kB (subst (λ m → T (kB <ℕ m)) (sym eN) (self kB)))
    tN : mid (mid g ls i) ns (suc kB) ≡ mid g ls (suc (i + k))
    tN = trans (cong (mid _ ns) (sym eN)) (trans (ch-end dx dy chN) (cong (mid g ls) (+s i k)))
    pre′ : ∀ i′ → suc i′ ≡ i → ev x y ls (lnest 0 (suc i′)) ≡ ev x y Bl (lnest 0 (suc i′))
    pre′ i′ refl = ev-lnest x y ls Bl 0 0 i′ (λ j p → sym (nthB-pre ls (suc i′) k ns (suc k + r) j e′ p))
    post′ : ∀ r′ → ev x y ls (lnest (i + suc k) (suc r′)) ≡ ev x y Bl (lnest (i + suc kB) (suc r′))
    post′ r′ = ev-lnest x y ls Bl (i + suc k) (i + suc kB) r′
      (λ j p → sym (trans (cong (λ m → nthL Bl (i + m + j)) (sym eN)) (nthB-post ls i k ns (suc k + r) j e′)))

  -- The target side of the whiskering step: shapeB over lsB.
  repl-B : ∀ {g ls h Φ ns} i k r kB → Γ ⊢tm g ∶ H → LC g ls h → LC (mid g ls i) ns (mid g ls (i + suc k)) →
           lenL ls ≡ i + suc k + r → lenL ns ≡ suc kB →
           trm (ev x y ns (lnest 0 (suc kB))) ≡ cu Φ → mid g ls i ≡ h0 Φ → mid g ls (suc (i + k)) ≡ h1 Φ →
           Repl x y ls (lsB ls i k ns) Φ (shapeB i (suc k) r) (pathB i r) (shapeB i (suc kB) r)
  repl-B zero k zero kB dg ch chN e eN hc c₁ c₂ = RB.hole (rb 0 k 0 kB dg ch chN e eN hc c₁ c₂)
  repl-B zero k (suc r) kB dg ch chN e eN hc c₁ c₂ = rR (RB.hole P) (RB.post P r)
    where P = rb 0 k (suc r) kB dg ch chN e eN hc c₁ c₂
  repl-B (suc i) k zero kB dg ch chN e eN hc c₁ c₂ =
    rL (RB.pre P i refl) (meetL sp dx dy (SB.tr (RB.sbB P))) (RB.hole P)
    where P = rb (suc i) k 0 kB dg ch chN e eN hc c₁ c₂
  repl-B (suc i) k (suc r) kB dg ch chN e eN hc c₁ c₂ =
    rL (RB.pre P i refl) (meetL sp dx dy (SB.tr (RB.sbB P))) (rR (RB.hole P) (RB.post P r))
    where P = rb (suc i) k (suc r) kB dg ch chN e eN hc c₁ c₂

------------------------------------------------------------------------
-- Part 5: rwr typed.

open P3 using (cstep; gstep; vcs; Qn)

-- rwr with its lengths and new chain as arguments.
rwrY : Tm → Tm → List Leaf → Nat → Nat → C3 → List Leaf → Nat → Nat → Nat → Nat → C3
rwrY x y ls i k Φ B nA rA kB nB =
  vcs x y (cstep x y ls (lnest 0 nA) (shapeB i k rA))
    (gstep x y ls (shapeB i k rA) (pathB i rA) Φ B (shapeB i kB rA) ∷ cstep x y B (shapeB i kB rA) (lnest 0 nB) ∷ [])

rwr-unf : ∀ x y ls i k Φ ns →
  fst (rwr x y ls i k Φ ns) ≡
  rwrY x y ls i k Φ (takeL i ls ++ ns ++ dropL (i + k) ls) (lenA ls) (lenA ls ∸ (i + k)) (lenA ns)
       (lenA (takeL i ls ++ ns ++ dropL (i + k) ls))
rwr-unf x y ls i k Φ ns = refl

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy

  -- A coherence step over a chain from g to h.
  cstepG : ∀ {g l ls h e₁ e₂} → T (autoB (Qn (lenL (l ∷ ls))) (stmt sp dx dy (lenL (l ∷ ls)) e₁ e₂)) →
           Γ ⊢tm g ∶ H → LC g (l ∷ ls) h →
           T (inR (lenL (l ∷ ls)) e₁) → T (inR (lenL (l ∷ ls)) e₂) →
           Tree Γ x y (l ∷ ls) e₁ g h → Tree Γ x y (l ∷ ls) e₂ g h →
           C3OK Γ x y (cstep x y (l ∷ ls) e₁ e₂) × (h0 (cstep x y (l ∷ ls) e₁ e₂) ≡ g) × (h1 (cstep x y (l ∷ ls) e₁ e₂) ≡ h)
  cstepG c dg (lcons refl d t r) i₁ i₂ T₁ T₂ =
    fst q , refl , snd q
    where q = cstep-auto sp dx dy c dg (lcons refl d t r) i₁ i₂ T₁ T₂

  record RW (c : C3) (g h : Tm) : Set where
    field
      ok : C3OK Γ x y c
      e0 : h0 c ≡ g
      e1 : h1 c ≡ h

  private
    tsub″ : ∀ {ls e s s′ t t′} → s ≡ s′ → t ≡ t′ → Tree Γ x y ls e s t → Tree Γ x y ls e s′ t′
    tsub″ refl refl T′ = T′
    wsub : ∀ {ls e p a a′ b′ b″ s t} → a ≡ a′ → b′ ≡ b″ → WP Γ x y ls e p a b′ s t → WP Γ x y ls e p a′ b″ s t
    wsub refl refl w = w
    self : ∀ n → T (n <ℕ suc n)
    self zero = tt
    self (suc n) = self n

  rwrY-ok : ∀ {g l ls₀ h Φ b bs} i k r kB → Γ ⊢tm g ∶ H →
            LC g (l ∷ ls₀) h → LC g (b ∷ bs) h →
            lenL (l ∷ ls₀) ≡ i + suc k + r → lenL (b ∷ bs) ≡ i + suc kB + r →
            C3OK Γ x y Φ → h0 Φ ≡ mid g (l ∷ ls₀) i → h1 Φ ≡ mid g (l ∷ ls₀) (suc (i + k)) →
            ReplS x y (l ∷ ls₀) (l ∷ ls₀) Φ (shapeB i (suc k) r) (pathB i r) →
            Repl x y (l ∷ ls₀) (b ∷ bs) Φ (shapeB i (suc k) r) (pathB i r) (shapeB i (suc kB) r) →
            T (autoB (Qn (lenL (l ∷ ls₀))) (stmt sp dx dy (lenL (l ∷ ls₀)) (lnest 0 (lenL (l ∷ ls₀))) (shapeB i (suc k) r))) →
            T (autoB (Qn (lenL (b ∷ bs))) (stmt sp dx dy (lenL (b ∷ bs)) (shapeB i (suc kB) r) (lnest 0 (lenL (b ∷ bs))))) →
            RW (rwrY x y (l ∷ ls₀) i (suc k) Φ (b ∷ bs) (lenL (l ∷ ls₀)) r (suc kB) (lenL (b ∷ bs))) g h
  rwrY-ok {g} {l} {ls₀} {h} {Φ} {b} {bs} i k r kB dg ch chB e eB oΦ q₀ q₁ rs rp c₁ c₂ =
    record { ok = fst v ; e0 = trans (fst (snd v)) (fst (snd o₁)) ; e1 = trans (snd (snd v)) (snd (snd o₁)) }
    where
    ls = l ∷ ls₀
    Bc = b ∷ bs
    sb = shapeB-SB dx dy dg ch i k r e
    sbB = shapeB-SB dx dy dg chB i kB r eB
    endA : mid g ls (i + suc k + r) ≡ h
    endA = trans (cong (mid g ls) (sym e)) (ch-end dx dy ch)
    endB : mid g Bc (i + suc kB + r) ≡ h
    endB = trans (cong (mid g Bc) (sym eB)) (ch-end dx dy chB)
    TA = tsub″ refl endA (SB.tr sb)
    TB = tsub″ refl endB (SB.tr sbB)
    LA = tsub″ refl (ch-end dx dy ch) (lnest-T dx dy dg ch 0 (lenL ls₀) (self (lenL ls₀)))
    LB = tsub″ refl (ch-end dx dy chB) (lnest-T dx dy dg chB 0 (lenL bs) (self (lenL bs)))
    o₁ = cstepG c₁ dg ch (inR-lnest dx dy (lenL ls) 0 (lenL ls₀) (self (lenL ls₀))) (SB.ir sb) LA TA
    o₃ = cstepG c₂ dg chB (SB.ir sbB) (inR-lnest dx dy (lenL Bc) 0 (lenL bs) (self (lenL bs))) TB LB
    w = gstep-ok sp dx dy {ls′ = Bc} {e′ = shapeB i (suc kB) r} oΦ (wsub (sym q₀) (sym q₁) (SB.wp sb)) (WR.wu (whisk-repl x y ls Bc Φ rp))
    ws = whisk-src x y ls ls Φ rs
    C₁ = cstep x y ls (lnest 0 (lenL ls)) (shapeB i (suc k) r)
    vch = vcons (WOK.ok w) (WS.ws ws) (trans (WOK.e0 w) (sym (fst (snd o₁)))) (trans (WOK.e1 w) (trans endA (sym (snd (snd o₁)))))
            (vcons (fst o₃) refl (trans (fst (snd o₃)) (sym (fst (snd o₁)))) (trans (snd (snd o₃)) (sym (snd (snd o₁)))) vnil)
    v = vcs-ok sp dx dy (fst o₁) vch

∸-eq : ∀ n m r → n ≡ m + r → n ∸ m ≡ r
∸-eq n zero r e = e
∸-eq (suc n) (suc m) r e = ∸-eq n m r (cong pr e)
  where pr : Nat → Nat
        pr zero = zero
        pr (suc a) = a

rwrY≡ : ∀ x y ls i k Φ B {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} → a₁ ≡ b₁ → a₂ ≡ b₂ → a₃ ≡ b₃ → a₄ ≡ b₄ →
        rwrY x y ls i k Φ B a₁ a₂ a₃ a₄ ≡ rwrY x y ls i k Φ B b₁ b₂ b₃ b₄
rwrY≡ x y ls i k Φ B refl refl refl refl = refl

-- lsB is non-empty when the block is.
consB : ∀ l ls₀ i k ns kB → lenL ns ≡ suc kB → Σ Leaf (λ b → Σ (List Leaf) (λ bs → lsB (l ∷ ls₀) i k ns ≡ b ∷ bs))
consB l ls₀ zero    k (n ∷ ns) kB _ = n , (ns ++ dropL (suc k) (l ∷ ls₀)) , refl
consB l ls₀ (suc i) k ns       kB _ = l , (takeL i ls₀ ++ ns ++ dropL (i + suc k) ls₀) , refl

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  private
    H = arr ⋆ x y
    LC = LCh dx dy

  -- rwr x y ls i (k + 1) Φ ns: Φ rewrites the block of k + 1 2-cells
  -- after the first i of a composable chain ls (r more after it) into
  -- the chain ns of kB + 1 2-cells. It is a well-typed 3-cell from the
  -- composite of ls to that of the new chain, given the two reshaping
  -- coherences' certificates (tt at concrete lengths).
  rwr-ok : ∀ {g l ls₀ h Φ ns} i k r kB → Γ ⊢tm g ∶ H →
           LC g (l ∷ ls₀) h → LC (mid g (l ∷ ls₀) i) ns (mid g (l ∷ ls₀) (i + suc k)) →
           lenL (l ∷ ls₀) ≡ i + suc k + r → lenL ns ≡ suc kB →
           C3OK Γ x y Φ →
           trm (ev x y (l ∷ ls₀) (lnest i (suc k))) ≡ cs Φ → trm (ev x y ns (lnest 0 (suc kB))) ≡ cu Φ →
           mid g (l ∷ ls₀) i ≡ h0 Φ → mid g (l ∷ ls₀) (suc (i + k)) ≡ h1 Φ →
           T (autoB (Qn (lenL (l ∷ ls₀))) (stmt sp dx dy (lenL (l ∷ ls₀)) (lnest 0 (lenL (l ∷ ls₀))) (shapeB i (suc k) r))) →
           T (autoB (Qn (lenL (lsB (l ∷ ls₀) i k ns)))
                    (stmt sp dx dy (lenL (lsB (l ∷ ls₀) i k ns)) (shapeB i (suc kB) r) (lnest 0 (lenL (lsB (l ∷ ls₀) i k ns))))) →
           RW sp dx dy (fst (rwr x y (l ∷ ls₀) i (suc k) Φ ns)) g h ×
           (snd (rwr x y (l ∷ ls₀) i (suc k) Φ ns) ≡ lsB (l ∷ ls₀) i k ns) × LC g (lsB (l ∷ ls₀) i k ns) h
  rwr-ok {g} {l} {ls₀} {h} {Φ} {ns} i k r kB dg ch chN e eN oΦ hs hu q₀ q₁ c₁ c₂ =
    subst (λ c → RW sp dx dy c g h) (sym (rwr-unf x y ls i (suc k) Φ ns))
      (subst (λ c → RW sp dx dy c g h)
        (sym (rwrY≡ x y ls i (suc k) Φ Bl (lenA≡ ls) (∸-eq (lenA ls) (i + suc k) r (trans (lenA≡ ls) e))
                    (trans (lenA≡ ns) eN) (lenA≡ Bl)))
        (main (consB l ls₀ i k ns kB eN))) ,
    refl , chB
    where
    ls = l ∷ ls₀
    Bl = lsB ls i k ns
    chB = ch-B dx dy i k ch chN
    eB = len-B ls i k r ns kB e eN
    rs = replS-B sp dx dy dg ch i k r e hs q₀ q₁
    rp = repl-B sp dx dy i k r kB dg ch chN e eN hu q₀ q₁
    main : Σ Leaf (λ b → Σ (List Leaf) (λ bs → Bl ≡ b ∷ bs)) →
           RW sp dx dy (rwrY x y ls i (suc k) Φ Bl (lenL ls) r (suc kB) (lenL Bl)) g h
    main (b , bs , eq) =
      subst (λ L → RW sp dx dy (rwrY x y ls i (suc k) Φ L (lenL ls) r (suc kB) (lenL L)) g h) (sym eq)
        (rwrY-ok sp dx dy i k r kB dg ch (subst (λ L → LC g L h) eq chB) e
           (subst (λ L → lenL L ≡ i + suc kB + r) eq eB) oΦ (sym q₀) (sym q₁) rs
           (subst (λ L → Repl x y ls L Φ (shapeB i (suc k) r) (pathB i r) (shapeB i (suc kB) r)) eq rp)
           c₁ (subst (λ L → T (autoB (Qn (lenL L)) (stmt sp dx dy (lenL L) (shapeB i (suc kB) r) (lnest 0 (lenL L))))) eq c₂))

-- rwr's source and target 2-cells, by definition.
rwr-cs : ∀ x y ls i k Φ ns → cs (fst (rwr x y ls i k Φ ns)) ≡ trm (ev x y ls (lnest 0 (lenA ls)))
rwr-cs x y ls i k Φ ns = refl

rwr-cu : ∀ x y ls i k Φ ns →
         cu (fst (rwr x y ls i k Φ ns)) ≡ trm (ev x y (snd (rwr x y ls i k Φ ns)) (lnest 0 (lenA (snd (rwr x y ls i k Φ ns)))))
rwr-cu x y ls i k Φ ns = refl

------------------------------------------------------------------------
-- Check: the certificates at the shape of BrepUniYGenG's S6 first step
-- (four 2-cells, the last two rewritten into one) compute to tt, for
-- any leaves.

private
  module Test (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) (a₁ a₂ a₃ a₄ n₁ : Leaf) where
    ls = a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ []
    c₁ : T (autoB (Qn (lenL ls)) (stmt sp dx dy (lenL ls) (lnest 0 (lenL ls)) (shapeB 2 2 0)))
    c₁ = tt
    c₂ : T (autoB (Qn (lenL (lsB ls 2 1 (n₁ ∷ []))))
              (stmt sp dx dy (lenL (lsB ls 2 1 (n₁ ∷ []))) (shapeB 2 1 0) (lnest 0 (lenL (lsB ls 2 1 (n₁ ∷ []))))))
    c₂ = tt
