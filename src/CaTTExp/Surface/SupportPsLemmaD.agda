------------------------------------------------------------------------
-- Step 4 of Prop. 5.2, second piece (S19, notes/conjectures/
-- notes/archive/conjectures/support-pasting.md): Lemma D. Plain CaTT over ∅.
--
-- Let Γ ⊢ps x ∶ A, n = len Γ and Γ′ = Γ, y : A, f : x → y (the pse
-- step, y = n, f = n + 1). Then no typed term of Γ′ has both x and y
-- in its support Var(t : B) = FV(t) ∪ FV(B) without f:
--
--   lemmaD : Γ′ ⊢tm t ∶ B → x ∈ Var(t : B) → y ∈ Var(t : B) →
--            f ∉ Var(t : B) → ⊥
--
-- Proof, by induction on dim B (k), with n = dim A:
--  * k < n: every variable of Var(t : B) has dimension ≤ k.
--  * k = n: x and y are then free in t itself, which the doubling
--    lemma (Surface/SupportPsCount) forbids.
--  * k > n, B = s → s′ over B₁: y occurs in no type but f's, so by
--    Lemma L (L) and (T) y ∈ Var(s : B₁), and then y ∈ Var(s′ : B₁)
--    (through FV(B₁) when k − 1 > n; by the chain equation at y when
--    k − 1 = n, since only f has y as a face). For x: if x is in
--    Var(s : B₁) the induction hypothesis at s applies. Otherwise, by
--    (L), x lies below a top variable v of t. Every variable after x in
--    Γ has x as an iterated target (`after-tg`, from the pasting
--    derivation), so v does, and a flow argument on the chain equation
--    of t (follow targets, which strictly increase, until one is in
--    the top chain of s′: `Flow.flow`) gives a variable of s′ with x
--    as an iterated target. So x, y ∈ Var(s′ : B₁) and the induction
--    hypothesis at s′ applies.
--
-- This replaces the disc-reduction route of the working notes: no
-- pruning of other peaks is needed.
------------------------------------------------------------------------
module CaTTExp.Surface.SupportPsLemmaD where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Strict.Bag using (Tuple; Bag; count; _≈_; at; cm; count-++; eqT; eqT-refl; eqT-sound)
open import CaTTExp.Strict.PsFacts ∅ using (tup; dimv; dimM; ps-facts; PsFacts; ArrOrd; PsCtx; ∂λ; ∂T)
open import CaTTExp.PastingCheck ∅ using (PsTy; ⋆ₚ; arrₚ)
open import CaTTExp.Surface.LemmaL using (InCl; base; step; bind; mono; Top; lemL; closedCl)
open import CaTTExp.Strict.Bag using (≈-refl; All)
open import CaTTExp.Strict.Cell using (Tower; top; ≈w-top; module Cells)
import CaTTExp.Strict.Cell as SC
open import CaTTExp.Strict.Lambda ∅ using (Ordered; Basλ; _≤_; z≤n; s≤s)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η; Bd)
open import CaTTExp.Strict.CaTT ∅ D.closed (λ ()) using (support; sound-tm; η-valid; ind₀; count-cm-zero)
open import CaTTExp.Strict.Dim ∅ D.closed using (dim-tmty; dim-tyof)
open import CaTTExp.Surface.SupportPsCount using (module Prune; module Double; Γ′of)
open import CaTTExp.Surface.InsertionRename using (elem-++l; elem-++r)
open import CaTTExp.Surface.InsertionClosure using (_⊆_; module Clo; elem-++; All-elem; lookup-sc; support-cl; ctx-cl)
open import CaTTExp.Strict.ConstFree ∅ using (CFTm; CFTy; CFSub)

------------------------------------------------------------------------
-- Small facts.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  n<sn : ∀ n → T (n <ℕ suc n)
  n<sn zero    = tt
  n<sn (suc n) = n<sn n

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  <-trans′ : ∀ a b c → T (a <ℕ b) → T (b <ℕ c) → T (a <ℕ c)
  <-trans′ zero    (suc b) (suc c) _ _ = tt
  <-trans′ (suc a) (suc b) (suc c) p q = <-trans′ a b c p q

  <→≢′ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢′ zero    (suc n) _ = refl
  <→≢′ (suc i) (suc n) p = <→≢′ i n p

  <-irr : ∀ n → T (n <ℕ n) → ⊥
  <-irr zero    ()
  <-irr (suc n) p = <-irr n p

  <-asym : ∀ a b → T (a <ℕ b) → T (b <ℕ a) → ⊥
  <-asym a b p q = <-irr a (<-trans′ a b a p q)

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

  -- trichotomy-style split of a < suc b
  <s-split : ∀ a b → T (a <ℕ suc b) → T (a <ℕ b) ⊎ (a ≡ b)
  <s-split a b p with a ==ℕ b in e
  ... | true  = inj₂ (==ℕ-sound a b (≡→T e))
  ... | false = inj₁ (<suc-≢ a b p e)

  lookup-wk′ : ∀ Γ X i → T (i <ℕ len Γ) → lookup (Γ ▸ X) i ≡ lookup Γ i
  lookup-wk′ Γ X i p rewrite <→≢′ i (len Γ) p = refl

  lookup-<′ : ∀ Γ i {B} → lookup Γ i ≡ just B → T (i <ℕ len Γ)
  lookup-<′ ε       i ()
  lookup-<′ (Γ ▸ X) i e with i ==ℕ len Γ in q
  ... | true rewrite ==ℕ-sound i (len Γ) (≡→T q) = n<sn (len Γ)
  ... | false = <-suc′ i (len Γ) (lookup-<′ Γ i e)

------------------------------------------------------------------------
-- Iterated targets, and the spine of a pasting derivation.

data Tg (Γ : Ctx) : Nat → Nat → Set where
  tg-here : ∀ {v} → Tg Γ v v
  tg-step : ∀ {v B s u w} → lookup Γ v ≡ just (arr B s (var u)) → Tg Γ u w → Tg Γ v w

data Down : Nat → Ty → Nat → Ty → Set where
  dn-here : ∀ {z C} → Down z C z C
  dn-step : ∀ {f B a y z′ C′} → Down y B z′ C′ → Down f (arr B (var a) (var y)) z′ C′

private
  hd : ∀ x xs → elem x (x ∷ xs) ≡ true
  hd x xs rewrite ==-refl′ x = refl

  tgt-in : ∀ B s u → elem u (fvTy (arr B s (var u))) ≡ true
  tgt-in B s u = elem-++r u (fvTy B) (fvTm s ++ (u ∷ [])) (elem-++r u (fvTm s) (u ∷ []) (hd u []))

  src-in : ∀ B a t → elem a (fvTy (arr B (var a) t)) ≡ true
  src-in B a t = elem-++r a (fvTy B) ((a ∷ []) ++ fvTm t) (elem-++l a (a ∷ []) (fvTm t) (hd a []))

  tgt-< : ∀ {Γ v B s u} → Γ ⊢ctx → lookup Γ v ≡ just (arr B s (var u)) → T (u <ℕ v)
  tgt-< {B = B} {s} {u} w e = All-elem (lookup-sc w e) (tgt-in B s u)

  src-< : ∀ {Γ v B a t} → Γ ⊢ctx → lookup Γ v ≡ just (arr B (var a) t) → T (a <ℕ v)
  src-< {B = B} {a} {t} w e = All-elem (lookup-sc w e) (src-in B a t)

tg-wk : ∀ {Γ X v w} → Γ ⊢ctx → T (v <ℕ len Γ) → Tg Γ v w → Tg (Γ ▸ X) v w
tg-wk wΓ p tg-here = tg-here
tg-wk {Γ} {X} {v} wΓ p (tg-step {u = u} e t) =
  tg-step (trans (lookup-wk′ Γ X v p) e) (tg-wk wΓ (<-trans′ u v (len Γ) (tgt-< wΓ e) p) t)

-- iterated targets come earlier
tg-≤ : ∀ {Γ v w} → Γ ⊢ctx → Tg Γ v w → (w ≡ v) ⊎ T (w <ℕ v)
tg-≤ wΓ tg-here = inj₁ refl
tg-≤ {v = v} {w} wΓ (tg-step {u = u} e t) with tg-≤ wΓ t
... | inj₁ refl = inj₂ (tgt-< wΓ e)
... | inj₂ q    = inj₂ (<-trans′ w u v q (tgt-< wΓ e))

-- the spine is made of iterated targets
down-tg : ∀ {Γ z C z′ C′} → ArrOrd Γ → lookup Γ z ≡ just C → Down z C z′ C′ →
          Tg Γ z z′ × (lookup Γ z′ ≡ just C′)
down-tg ao e dn-here = tg-here , e
down-tg {z = z} ao e (dn-step {B = B} {a} {y} p) =
  let (t , e′) = down-tg ao (fst (snd (ao z B a y e))) p in tg-step e t , e′

------------------------------------------------------------------------
-- Every variable after a spine variable has it as an iterated target.

private
  no-between : ∀ n v → T (suc n <ℕ v) → T (v <ℕ suc (suc n)) → ⊥
  no-between n v p q with <s-split v (suc n) q
  ... | inj₁ r    = <-asym (suc n) v p r
  ... | inj₂ refl = <-irr (suc n) p

  lk-ps : ∀ {Γ z C} → Γ ⊢ps z ∶ C → lookup Γ z ≡ just C
  lk-ps d = lk (snd (D.ps-wf d))
    where
    lk : ∀ {Γ i B} → Γ ⊢tm var i ∶ B → lookup Γ i ≡ just B
    lk (var-wf _ e) = e

after-tg : ∀ {Γ z C} → Γ ⊢ps z ∶ C → ∀ {z′ C′} → Down z C z′ C′ →
           ∀ v → T (z′ <ℕ v) → T (v <ℕ len Γ) → Tg Γ v z′
after-tg pss dn-here zero    () _
after-tg pss dn-here (suc v) _ ()
after-tg (psd d) p v q r = after-tg d (dn-step p) v q r
after-tg {Γ ▸ _ ▸ _} (pse {Γ} {x} {A} d) dn-here v q r = ⊥-elim (no-between (len Γ) v q r)
after-tg {Γ ▸ _ ▸ _} (pse {Γ} {x} {A} d) (dn-step dn-here) v q r with <s-split v (suc (len Γ)) r
... | inj₂ refl = tg-step (lk-f Γ A x) tg-here
  where
  lk-f : ∀ Γ A x → lookup (Γ ▸ A ▸ arr A (var x) (var (len Γ))) (suc (len Γ)) ≡ just (arr A (var x) (var (len Γ)))
  lk-f Γ A x rewrite ==-refl′ (len Γ) = refl
... | inj₁ r′ with <s-split v (len Γ) r′
...   | inj₁ r″ = ⊥-elim (<-asym (len Γ) v q r″)
...   | inj₂ refl = ⊥-elim (<-irr (len Γ) q)
after-tg {Γ ▸ _ ▸ _} (pse {Γ} {x} {arr A₁ (var a′) (var t₁)} d) (dn-step (dn-step q)) v p r =
  split (<s-split v (suc n) r)
  where
  n = len Γ
  A = arr A₁ (var a′) (var t₁)
  Γ′ = Γ ▸ A ▸ arr A (var x) (var n)
  wΓ = fst (D.ps-wf d)
  wΓA : (Γ ▸ A) ⊢ctx
  wΓA = D.ctx-init (fst (D.ps-wf (pse d)))
  ao = PsFacts.ord (ps-facts d)
  ex : lookup Γ x ≡ just A
  ex = lk-ps d
  et : lookup Γ t₁ ≡ just A₁
  et = fst (snd (ao x A₁ a′ t₁ ex))
  tΓ : Tg Γ t₁ _
  tΓ = fst (down-tg ao et q)
  t1n : T (t₁ <ℕ n)
  t1n = lookup-<′ Γ t₁ et
  lk-y : lookup Γ′ n ≡ just A
  lk-y rewrite <→≢′ n (suc n) (n<sn n) | ==-refl′ n = refl
  lk-f : lookup Γ′ (suc n) ≡ just (arr A (var x) (var n))
  lk-f rewrite ==-refl′ n = refl
  tyy : Tg Γ′ n _
  tyy = tg-step lk-y (tg-wk wΓA (<-suc′ t₁ n t1n) (tg-wk wΓ t1n tΓ))
  split : T (v <ℕ suc n) ⊎ (v ≡ suc n) → Tg Γ′ v _
  split (inj₂ refl) = tg-step lk-f tyy
  split (inj₁ r′) with <s-split v n r′
  ... | inj₂ refl = tyy
  ... | inj₁ r″ = tg-wk wΓA (<-suc′ v n r″) (tg-wk wΓ r″ (after-tg d (dn-step q) v p r″))

------------------------------------------------------------------------
-- Closures.

incl-base : ∀ {Γ} {Y : Nat → Set} {i} → InCl Γ Y i → Σ Nat λ j → Y j × InCl Γ (λ k → k ≡ j) i
incl-base (base y) = _ , y , base refl
incl-base (step c e m) = let (j , y , c′) = incl-base c in j , y , step c′ e m

incl-< : ∀ {Γ j i} → Γ ⊢ctx → InCl Γ (λ k → k ≡ j) i → (i ≡ j) ⊎ T (i <ℕ j)
incl-< w (base refl) = inj₁ refl
incl-< {j = j} {i} w (step {n = k} c e m) with incl-< w c
... | inj₁ refl = inj₂ (All-elem (lookup-sc w e) m)
... | inj₂ q    = inj₂ (<-trans′ i k j (All-elem (lookup-sc w e) m) q)

tg-incl : ∀ {Γ v w} → Tg Γ v w → InCl Γ (λ k → k ≡ v) w
tg-incl tg-here = base refl
tg-incl {Γ} {v} (tg-step {B = B} {s} {u} e t) =
  bind (λ { refl → step (base refl) e (tgt-in B s u) }) (tg-incl t)

------------------------------------------------------------------------
-- The flow argument on a chain equation.

Pos : Nat → Set
Pos n = T (0 <ℕ n)

private
  pos-+l : ∀ a b → Pos a → Pos (a + b)
  pos-+l (suc a) b _ = tt

  pos-+r : ∀ a b → Pos b → Pos (a + b)
  pos-+r zero    b p = p
  pos-+r (suc a) b _ = tt

  pos-+ : ∀ a b → Pos (a + b) → Pos a ⊎ Pos b
  pos-+ zero    b p = inj₂ p
  pos-+ (suc a) b _ = inj₁ tt

  cm-out : ∀ (G : Tuple → Bag) a W → Pos (count a (cm G W)) →
           Σ Tuple λ x → Pos (count x W) × Pos (count a (G x))
  cm-out G a (x ∷ W) p with pos-+ (count a (G x)) (count a (cm G W))
                              (subst Pos (count-++ a (G x) (cm G W)) p)
  ... | inj₁ q = x , head x W , q
    where
    head : ∀ x W → Pos (count x (x ∷ W))
    head x W rewrite eqT-refl x = tt
  ... | inj₂ q with cm-out G a W q
  ...   | (y , py , qy) = y , tail x y W py , qy
    where
    tail : ∀ x y W → Pos (count y W) → Pos (count y (x ∷ W))
    tail x y W p with eqT y x
    ... | true  = tt
    ... | false = p

  cm-in : ∀ (G : Tuple → Bag) a x W → Pos (count x W) → Pos (count a (G x)) →
          Pos (count a (cm G W))
  cm-in G a x (y ∷ W) px pa with eqT x y in e
  ... | true rewrite eqT-sound x y (≡→T e) =
    subst Pos (sym (count-++ a (G y) (cm G W))) (pos-+l (count a (G y)) _ pa)
  ... | false =
    subst Pos (sym (count-++ a (G y) (cm G W))) (pos-+r (count a (G y)) _ (cm-in G a x W px pa))

  one-tup : ∀ v → Pos (count (tup v) (tup v ∷ []))
  one-tup v rewrite eqT-refl (tup v) = tt

  tup-eq : ∀ u v → Pos (count (tup u) (tup v ∷ [])) → u ≡ v
  tup-eq u v p with u ==ℕ v in e
  ... | true  = ==ℕ-sound u v (≡→T e)
  tup-eq u v () | false

  -- len ≤ b + suc f and b < b′ give len ≤ b′ + f
  bound-step : ∀ L b b′ f → T (L <ℕ suc (b + suc f)) → T (b <ℕ b′) → T (L <ℕ suc (b′ + f))
  bound-step L b b′ f p q = le-tr L (suc (b + f)) (b′ + f) (subst (λ k → T (L <ℕ suc k)) (+suc b f) p) (le-+ b b′ f q)
    where
    +suc : ∀ b f → b + suc f ≡ suc (b + f)
    +suc zero    f = refl
    +suc (suc b) f = cong suc (+suc b f)
    le-tr : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
    le-tr zero    b       c       _ _ = tt
    le-tr (suc a) (suc b) (suc c) p q = le-tr a b c p q
    le-+ : ∀ b b′ f → T (b <ℕ b′) → T (suc (b + f) <ℕ suc (b′ + f))
    le-+ zero    (suc b′) f _ = le0 f b′
      where
      le0 : ∀ f m → T (f <ℕ suc (m + f))
      le0 zero    m = tt
      le0 (suc f) m = subst (λ k → T (f <ℕ k)) (sym (+suc m f)) (le0 f m)
    le-+ (suc b) (suc b′) f q = le-+ b b′ f q

  no-room : ∀ L b → T (b <ℕ L) → T (L <ℕ suc (b + 0)) → ⊥
  no-room L b p q = le-lt L b (subst (λ k → T (L <ℕ suc k)) (+0 b) q) p
    where
    +0 : ∀ b → b + 0 ≡ b
    +0 zero    = refl
    +0 (suc b) = cong suc (+0 b)
    le-lt : ∀ L b → T (L <ℕ suc b) → T (b <ℕ L) → ⊥
    le-lt zero    b       _ ()
    le-lt (suc L) zero    () _
    le-lt (suc L) (suc b) p q = le-lt L b p q

  start : ∀ L b → T (L <ℕ suc (b + L))
  start zero    b = tt
  start (suc L) b = subst (λ k → T (L <ℕ k)) (sym (+suc b L)) (start L b)
    where
    +suc : ∀ b f → b + suc f ≡ suc (b + f)
    +suc zero    f = refl
    +suc (suc b) f = cong suc (+suc b f)

-- Follow targets through the top chain c of a cell, from a member w
-- satisfying Q, until a member of the target's top chain sU satisfying
-- Q is reached. Q must pass from a member to its target (up) and from a
-- source to a member with that source (into). Targets strictly
-- increase (ArrOrd), so the walk ends.
module Flow (G : Ctx) (ao : ArrOrd G) (c sS sU : Bag) (Q : Nat → Set)
  (ch : cm (∂λ G true) c ++ sS ≈ cm (∂λ G false) c ++ sU)
  (shape : ∀ e → Pos (count e c) →
           Σ Nat λ w → (e ≡ tup w) × Σ Ty λ B → Σ Nat λ a → Σ Nat λ b → lookup G w ≡ just (arr B (var a) (var b)))
  (up : ∀ {w B a b} → Pos (count (tup w) c) → lookup G w ≡ just (arr B (var a) (var b)) → Q w → Q b)
  (into : ∀ {w B a b} → Pos (count (tup w) c) → lookup G w ≡ just (arr B (var a) (var b)) → Q a → Q w)
  where

  private
    go : ∀ fuel {w B a b} → Pos (count (tup w) c) → lookup G w ≡ just (arr B (var a) (var b)) → Q w →
         T (len G <ℕ suc (b + fuel)) → Σ Nat λ u → Pos (count (tup u) sU) × Q u
    go zero {w} {B} {a} {b} cw e q bd = ⊥-elim (no-room (len G) b (lookup-<′ G b (fst (snd (ao w B a b e)))) bd)
    go (suc fuel) {w} {B} {a} {b} cw e q bd with pos-+ (count (tup b) (cm (∂λ G false) c)) (count (tup b) sU) p-rhs
      where
      p-tgt : Pos (count (tup b) (∂λ G true (tup w)))
      p-tgt rewrite e = one-tup b
      p-lhs : Pos (count (tup b) (cm (∂λ G true) c ++ sS))
      p-lhs = subst Pos (sym (count-++ (tup b) (cm (∂λ G true) c) sS))
                (pos-+l (count (tup b) (cm (∂λ G true) c)) (count (tup b) sS) (cm-in (∂λ G true) (tup b) (tup w) c cw p-tgt))
      p-rhs : Pos (count (tup b) (cm (∂λ G false) c) + count (tup b) sU)
      p-rhs = subst Pos (trans (at ch (tup b)) (count-++ (tup b) (cm (∂λ G false) c) sU)) p-lhs
    ... | inj₂ pu = b , pu , up cw e q
    ... | inj₁ pd with cm-out (∂λ G false) (tup b) c pd
    ...   | (e′ , pe′ , pb′) with shape e′ pe′
    ...     | (w′ , refl , B′ , a′ , b′ , e″) =
      go fuel (pe′) e″ (into pe′ e″ (subst Q ba′ (up cw e q)))
         (bound-step (len G) b b′ fuel bd (subst (λ k → T (k <ℕ b′)) (sym ba′) (snd (snd (ao w′ B′ a′ b′ e″)))))
      where
      src-is : Pos (count (tup b) (∂λ G false (tup w′))) → b ≡ a′
      src-is p rewrite e″ = tup-eq b a′ p
      ba′ : b ≡ a′
      ba′ = src-is pb′

  flow : ∀ {w B a b} → Pos (count (tup w) c) → lookup G w ≡ just (arr B (var a) (var b)) → Q w →
         Σ Nat λ u → Pos (count (tup u) sU) × Q u
  flow {b = b} cw e q = go (len G) cw e q (start (len G) b)

------------------------------------------------------------------------
-- Lemma D.

private
  mutual
    cf-ty : ∀ B → CFTy B
    cf-ty ⋆           = tt
    cf-ty (arr B t u) = cf-ty B , cf-tm t , cf-tm u

    cf-tm : ∀ t → CFTm t
    cf-tm (var _)     = tt
    cf-tm (coh _ B τ) = cf-ty B , cf-sub τ
    cf-tm (cst ())

    cf-sub : ∀ τ → CFSub τ
    cf-sub ⟨⟩       = tt
    cf-sub (τ ,ₛ t) = cf-sub τ , cf-tm t

  ind-pos : ∀ a b → Pos (ind₀ (a ∧ b)) → (a ≡ true) × (b ≡ true)
  ind-pos true true _ = refl , refl

  ind-one : ∀ a b → a ≡ true → b ≡ true → ind₀ (a ∧ b) ≡ 1
  ind-one true true _ _ = refl

  ≤→T : ∀ {a b} → a ≤ b → T (a <ℕ suc b)
  ≤→T z≤n     = tt
  ≤→T (s≤s p) = ≤→T p

  sT : ∀ {a b} → suc a ≤ b → T (a <ℕ b)
  sT (s≤s p) = ≤→T p

  le-lt : ∀ a b → T (a <ℕ suc b) → T (b <ℕ a) → ⊥
  le-lt zero    b       _ ()
  le-lt (suc a) zero    () _
  le-lt (suc a) (suc b) p q = le-lt a b p q

  ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡ a b e = ==ℕ-sound a b (≡→T e)

  elem-split3 : ∀ i xs ys zs → elem i (xs ++ ys ++ zs) ≡ true →
                (elem i xs ≡ true) ⊎ ((elem i ys ≡ true) ⊎ (elem i zs ≡ true))
  elem-split3 i xs ys zs m with elem-++ i xs (ys ++ zs) m
  ... | inj₁ a = inj₁ a
  ... | inj₂ b = inj₂ (elem-++ i ys zs b)

  t≢f : true ≡ false → ⊥
  t≢f ()

  all-pos : ∀ X → All (λ e → Pos (count e X)) X
  all-pos []      = tt
  all-pos (e ∷ X) = here e X , All-mono X (λ e′ p → there e′ e X p) (all-pos X)
    where
    here : ∀ e X → Pos (count e (e ∷ X))
    here e X rewrite eqT-refl e = tt
    there : ∀ e′ e X → Pos (count e′ X) → Pos (count e′ (e ∷ X))
    there e′ e X p with eqT e′ e
    ... | true  = tt
    ... | false = p
    All-mono : ∀ {P R : Tuple → Set} X → (∀ e → P e → R e) → All P X → All R X
    All-mono []      f _       = tt
    All-mono (e ∷ X) f (p , q) = f e p , All-mono X f q

  pos-all : ∀ {P : Tuple → Set} X → All P X → ∀ e → Pos (count e X) → P e
  pos-all (x ∷ X) (p , q) e c with eqT e x in r
  ... | true rewrite eqT-sound e x (≡→T r) = p
  ... | false = pos-all X q e c

module LemmaD {Γ x A} (d : Γ ⊢ps x ∶ A) where
  open Prune d using (n; Γ′; wΓ; dx; xn)
  open Double d using (double)

  private
    d′ = pse d
    wΓ′ : Γ′ ⊢ctx
    wΓ′ = fst (D.ps-wf d′)
    wΓA : (Γ ▸ A) ⊢ctx
    wΓA = D.ctx-init wΓ′
    F′ = ps-facts d′
    ao′ : ArrOrd Γ′
    ao′ = PsFacts.ord F′
    sh′ : PsCtx Γ′
    sh′ = PsFacts.shape F′
    oΓ′ : Ordered Γ′
    oΓ′ = ao′ , sh′

    lk-x : lookup Γ x ≡ just A
    lk-x = lk dx
      where
      lk : ∀ {i B} → Γ ⊢tm var i ∶ B → lookup Γ i ≡ just B
      lk (var-wf _ e) = e

    dimv-x : dimv Γ′ x ≡ dim A
    dimv-x rewrite <→≢′ x (suc n) (<-suc′ x n xn) | <→≢′ x n xn | lk-x = refl

    dimv-y : dimv Γ′ n ≡ dim A
    dimv-y rewrite <→≢′ n (suc n) (n<sn n) | ==-refl′ n = refl

    len′ : len Γ′ ≡ suc (suc n)
    len′ = refl

    -- the only variable whose type mentions f is none, and y only f's
    f-only : ∀ {j} → InCl Γ′ (λ k → k ≡ j) (suc n) → j ≡ suc n
    f-only (base refl) = refl
    f-only (step {n = k} c e m) =
      ⊥-elim (le-lt k (suc n) (lookup-<′ Γ′ k e) (All-elem (lookup-sc {Γ′} {k} wΓ′ e) m))

    y-only : ∀ {j} → InCl Γ′ (λ k → k ≡ j) n → (j ≡ n) ⊎ (j ≡ suc n)
    y-only (base refl) = inj₁ refl
    y-only (step {n = k} c e m) with <s-split k (suc n) (lookup-<′ Γ′ k e)
    ... | inj₂ refl = inj₂ (f-only c)
    ... | inj₁ r = ⊥-elim (le-lt k n r (All-elem (lookup-sc {Γ′} {k} wΓ′ e) m))

    face-y : ∀ {w B a b} → lookup Γ′ w ≡ just (arr B (var a) (var b)) → (a ≡ n) ⊎ (b ≡ n) → w ≡ suc n
    face-y {w} {B} {a} {b} e h with <s-split w (suc n) (lookup-<′ Γ′ w e)
    ... | inj₂ refl = refl
    ... | inj₁ r = ⊥-elim (le-lt w n r (lt h))
      where
      lt : (a ≡ n) ⊎ (b ≡ n) → T (n <ℕ w)
      lt (inj₁ refl) = src-< {Γ′} {w} wΓ′ e
      lt (inj₂ refl) = tgt-< {Γ′} {w} wΓ′ e

    -- variables after x and before y have x as an iterated target
    tg-after : ∀ v → T (x <ℕ v) → T (v <ℕ n) → Tg Γ′ v x
    tg-after v p q = tg-wk wΓA (<-suc′ v n q) (tg-wk wΓ q (after-tg d dn-here v p q))

    -- the support of a term: Var(t : B)
    S : Tm → Ty → List Nat
    S t B = fvTmTy t B

    -- the parts of the support of t : s → s′ over B₁
    inv-arr : ∀ {t B₁ s s′} → Γ′ ⊢tm t ∶ arr B₁ s s′ → (Γ′ ⊢tm s ∶ B₁) × (Γ′ ⊢tm s′ ∶ B₁)
    inv-arr dt = go (D.tm-ty dt)
      where
      go : ∀ {B₁ s s′} → Γ′ ⊢ty arr B₁ s s′ → (Γ′ ⊢tm s ∶ B₁) × (Γ′ ⊢tm s′ ∶ B₁)
      go (arr-wf a b) = a , b

    sub-s : ∀ t B₁ s s′ {i} → elem i (fvTmTy s B₁) ≡ true → elem i (fvTmTy t (arr B₁ s s′)) ≡ true
    sub-s t B₁ s s′ {i} m with elem-++ i (fvTm s) (fvTy B₁) m
    ... | inj₁ a = elem-++r i (fvTm t) _ (elem-++r i (fvTy B₁) _ (elem-++l i (fvTm s) (fvTm s′) a))
    ... | inj₂ b = elem-++r i (fvTm t) _ (elem-++l i (fvTy B₁) _ b)

    sub-s′ : ∀ t B₁ s s′ {i} → elem i (fvTmTy s′ B₁) ≡ true → elem i (fvTmTy t (arr B₁ s s′)) ≡ true
    sub-s′ t B₁ s s′ {i} m with elem-++ i (fvTm s′) (fvTy B₁) m
    ... | inj₁ a = elem-++r i (fvTm t) _ (elem-++r i (fvTy B₁) _ (elem-++r i (fvTm s) (fvTm s′) a))
    ... | inj₂ b = elem-++r i (fvTm t) _ (elem-++l i (fvTy B₁) _ b)

    notIn : ∀ {X : List Nat} {i} → elem i X ≡ false → elem i X ≡ true → ⊥
    notIn p q = t≢f (trans (sym q) p)

    -- the semantic data of t : s → s′ in the generic environment
    module Cell {t B₁ s s′} (dt : Γ′ ⊢tm t ∶ arr B₁ s s′) where
      c  = top (⟦ t ⟧ (η Γ′))
      sS = top (⟦ s ⟧ (η Γ′))
      sU = top (⟦ s′ ⟧ (η Γ′))
      k  = suc (dim B₁)

      private
        parts : ∀ X → Cells.IsCell (∂λ Γ′) (Basλ Γ′) k X → Bd X (arr B₁ s s′) (η Γ′) →
                (cm (∂λ Γ′ true) (top X) ++ sS ≈ cm (∂λ Γ′ false) (top X) ++ sU) × All (Basλ Γ′ k) (top X)
        parts (SC.step S U c₀) (cS , cU , par , ch , a) (bS , bU) =
          Cells.ChainEq-≈ (∂λ Γ′) (Basλ Γ′) (≈-refl {c₀}) (≈w-top S _ bS) (≈w-top U _ bU) ch , a

        snd-tm = sound-tm (∂λ Γ′) (Basλ Γ′) dt (cf-tm t) (η-valid oΓ′ wΓ′)

      ch : cm (∂λ Γ′ true) c ++ sS ≈ cm (∂λ Γ′ false) c ++ sU
      ch = fst (parts (⟦ t ⟧ (η Γ′)) (fst snd-tm) (snd snd-tm))

      bas : All (Basλ Γ′ k) c
      bas = snd (parts (⟦ t ⟧ (η Γ′)) (fst snd-tm) (snd snd-tm))

      in-c : ∀ w → Pos (count (tup w) c) → (elem w (fvTm t) ≡ true) × (dimv Γ′ w ≡ k)
      in-c w p =
        let (a , b) = ind-pos (elem w (fvTm t)) (dimv Γ′ w ==ℕ k)
                        (subst Pos (support oΓ′ wΓ′ dt (cf-tm t) w) p)
        in a , ==→≡ _ _ b

      c-in : ∀ w → elem w (fvTm t) ≡ true → dimv Γ′ w ≡ k → Pos (count (tup w) c)
      c-in w m e = subst Pos (sym (support oΓ′ wΓ′ dt (cf-tm t) w))
                     (subst (λ b → Pos (ind₀ b)) (sym (cong₂ _∧_ m (trans (cong (_==ℕ k) e) (==-refl′ k)))) tt)

      count-s : ∀ v → count (tup v) sS ≡ ind₀ (elem v (fvTm s) ∧ (dimv Γ′ v ==ℕ dim B₁))
      count-s v = support oΓ′ wΓ′ (fst (inv-arr dt)) (cf-tm s) v

      count-s′ : ∀ v → count (tup v) sU ≡ ind₀ (elem v (fvTm s′) ∧ (dimv Γ′ v ==ℕ dim B₁))
      count-s′ v = support oΓ′ wΓ′ (snd (inv-arr dt)) (cf-tm s′) v

      shape : ∀ e → Pos (count e c) →
              Σ Nat λ w → (e ≡ tup w) × Σ Ty λ B → Σ Nat λ a → Σ Nat λ b → lookup Γ′ w ≡ just (arr B (var a) (var b))
      shape e p with pos-all c bas e p
      ... | (w , refl , Aw , ew , dw) = w , refl , arrOf (sh′ w Aw ew) dw ew
        where
        arrOf : ∀ {Aw} → PsTy Aw → dim Aw ≡ k → lookup Γ′ w ≡ just Aw →
                Σ Ty λ B → Σ Nat λ a → Σ Nat λ b → lookup Γ′ w ≡ just (arr B (var a) (var b))
        arrOf (arrₚ {A = B} {a} {b} _) _ e′ = B , a , b , e′

    notS : ∀ {X Y : List Nat} {j} → (∀ {i} → elem i X ≡ true → elem i Y ≡ true) →
           elem j Y ≡ false → elem j X ≡ false
    notS {X} {Y} {j} h p with elem j X in e
    ... | true  = ⊥-elim (t≢f (trans (sym (h e)) p))
    ... | false = refl

    dim-lt : ∀ {w m} → dimv Γ′ w ≡ suc m → T (w <ℕ len Γ′)
    dim-lt {w} e with lookup Γ′ w in q
    ... | just _  = lookup-<′ Γ′ w q
    dim-lt {w} () | nothing

    All-mono′ : ∀ {P R : Tuple → Set} X → (∀ e → P e → R e) → All P X → All R X
    All-mono′ []      f _       = tt
    All-mono′ (e ∷ X) f (p , q) = f e p , All-mono′ X f q

    one-or-zero : ∀ u v → (u ≡ v → ⊥) → count (tup u) (tup v ∷ []) ≡ 0
    one-or-zero u v ne with u ==ℕ v in e
    ... | true  = ⊥-elim (ne (==→≡ u v e))
    ... | false = refl

    -- a variable of t of dimension other than dim A lies before y
    below-n : ∀ {t B w m} → elem (suc n) (S t B) ≡ false → elem w (fvTm t) ≡ true →
              dimv Γ′ w ≡ suc m → (suc m ≡ dim A → ⊥) → T (w <ℕ n)
    below-n {t} {B} {w} {m} mf mw dw ne with <s-split w (suc n) (dim-lt {w} dw)
    ... | inj₂ refl = ⊥-elim (t≢f (trans (sym (elem-++l (suc n) (fvTm t) (fvTy B) mw)) mf))
    ... | inj₁ r with <s-split w n r
    ...   | inj₂ refl = ⊥-elim (ne (trans (sym dw) dimv-y))
    ...   | inj₁ r′ = r′

  -- the case dim B = dim A
  equal : ∀ {t B} → Γ′ ⊢tm t ∶ B → dim B ≡ dim A →
          elem x (S t B) ≡ true → elem n (S t B) ≡ true → ⊥
  equal {t} {B} dt e mx my = double dt e (inTm x dimv-x mx) (inTm n dimv-y my)
    where
    inTm : ∀ v → dimv Γ′ v ≡ dim A → elem v (S t B) ≡ true → elem v (fvTm t) ≡ true
    inTm v dv m with elem-++ v (fvTm t) (fvTy B) m
    ... | inj₁ a = a
    ... | inj₂ b = ⊥-elim (le-lt (dim B) (dimv Γ′ v) (subst (λ k → T (k <ℕ suc (dimv Γ′ v))) (sym (trans e (sym dv))) (n<sn′ (dimv Γ′ v))) (sT (dim-tyof dt v b)))
      where
      n<sn′ : ∀ n → T (n <ℕ suc n)
      n<sn′ zero    = tt
      n<sn′ (suc n) = n<sn′ n

  lemmaD : ∀ B {t} → Γ′ ⊢tm t ∶ B → elem x (S t B) ≡ true → elem n (S t B) ≡ true →
           elem (suc n) (S t B) ≡ false → ⊥
  lemmaD ⋆ {t} dt mx my mf =
    equal dt (zero-le (dim A) (subst (λ k → T (k <ℕ 1)) dimv-x (≤→T (dim-tmty dt x mx)))) mx my
    where
    zero-le : ∀ a → T (a <ℕ 1) → 0 ≡ a
    zero-le zero _ = refl
    zero-le (suc a) ()
  lemmaD (arr B₁ s s′) {t} dt mx my mf
    with <s-split (dim A) (suc (dim B₁)) (subst (λ k → T (k <ℕ suc (suc (dim B₁)))) dimv-x (≤→T (dim-tmty dt x mx)))
  ... | inj₂ e = equal dt (sym e) mx my
  ... | inj₁ lt = lemmaD B₁ ds′ X Y2 (notS {S s′ B₁} {S t (arr B₁ s s′)} {suc n} (sub-s′ t B₁ s s′) mf)
    where
    B = arr B₁ s s′
    k = suc (dim B₁)
    ds = fst (inv-arr dt)
    ds′ = snd (inv-arr dt)
    open Cell dt using (c; sS; sU; ch; shape; in-c; c-in; count-s; count-s′)
    LTt = lemL dt

    mfB : elem (suc n) (fvTy B) ≡ true → ⊥
    mfB m = t≢f (trans (sym (elem-++r (suc n) (fvTm t) (fvTy B) m)) mf)

    mft : elem (suc n) (fvTm t) ≡ true → ⊥
    mft m = t≢f (trans (sym (elem-++l (suc n) (fvTm t) (fvTy B) m)) mf)

    ne-k : k ≡ dim A → ⊥
    ne-k e = le-lt (dim A) (dim B₁) lt (subst (λ m → T (dim B₁ <ℕ m)) e (n<sn (dim B₁)))

    -- y lies in FV(B)
    yB : elem n (fvTy B) ≡ true
    yB with elem-++ n (fvTm t) (fvTy B) my
    ... | inj₂ b = b
    ... | inj₁ a with incl-base (fst LTt a)
    ...   | (j , h , cl) with y-only cl | h
    ...     | inj₂ refl | inj₁ (jt , _) = ⊥-elim (mft jt)
    ...     | inj₂ refl | inj₂ jB = ⊥-elim (mfB jB)
    ...     | inj₁ refl | inj₁ (_ , jd) = ⊥-elim (ne-k (trans (sym jd) dimv-y))
    ...     | inj₁ refl | inj₂ jB = jB

    -- Y1: y ∈ Var(s : B₁)
    Y1 : elem n (S s B₁) ≡ true
    Y1 with elem-split3 n (fvTy B₁) (fvTm s) (fvTm s′) yB
    ... | inj₁ a = elem-++r n (fvTm s) (fvTy B₁) a
    ... | inj₂ (inj₁ b) = elem-++l n (fvTm s) (fvTy B₁) b
    ... | inj₂ (inj₂ c₀) with incl-base (snd LTt c₀)
    ...   | (j , h , cl) with y-only cl | h
    ...     | inj₂ refl | inj₁ (jt , _) = ⊥-elim (mft jt)
    ...     | inj₂ refl | inj₂ (inj₁ js) = ⊥-elim (mfB (elem-++r (suc n) (fvTy B₁) _ (elem-++l (suc n) (fvTm s) (fvTm s′) js)))
    ...     | inj₂ refl | inj₂ (inj₂ jB) = ⊥-elim (mfB (elem-++l (suc n) (fvTy B₁) _ jB))
    ...     | inj₁ refl | inj₁ (_ , jd) = ⊥-elim (ne-k (trans (sym jd) dimv-y))
    ...     | inj₁ refl | inj₂ (inj₁ js) = elem-++l n (fvTm s) (fvTy B₁) js
    ...     | inj₁ refl | inj₂ (inj₂ jB) = elem-++r n (fvTm s) (fvTy B₁) jB

    mfs : elem (suc n) (S s B₁) ≡ false
    mfs = notS {S s B₁} {S t B} {suc n} (sub-s t B₁ s s′) mf

    -- Y2: y ∈ Var(s′ : B₁)
    Y2 : elem n (S s′ B₁) ≡ true
    Y2 with elem-++ n (fvTm s) (fvTy B₁) Y1
    ... | inj₂ b = elem-++r n (fvTm s′) (fvTy B₁) b
    ... | inj₁ a with <s-split (dim A) (dim B₁) lt
    ...   | inj₁ lt′ with incl-base (fst (lemL ds) a)
    ...     | (j , h , cl) with y-only cl | h
    ...       | inj₂ refl | inj₁ (js , _) = ⊥-elim (t≢f (trans (sym (elem-++l (suc n) (fvTm s) (fvTy B₁) js)) mfs))
    ...       | inj₂ refl | inj₂ jB = ⊥-elim (t≢f (trans (sym (elem-++r (suc n) (fvTm s) (fvTy B₁) jB)) mfs))
    ...       | inj₁ refl | inj₁ (_ , jd) = ⊥-elim (<-irr (dim A) (subst (λ m → T (dim A <ℕ m)) (trans (sym jd) dimv-y) lt′))
    ...       | inj₁ refl | inj₂ jB = elem-++r n (fvTm s′) (fvTy B₁) jB
    Y2 | inj₁ a | inj₂ eA = elem-++l n (fvTm s′) (fvTy B₁) (fst (ind-pos _ _ (subst Pos (count-s′ n) pU)))
      where
      dn : (dimv Γ′ n ==ℕ dim B₁) ≡ true
      dn = trans (cong (_==ℕ dim B₁) (trans dimv-y eA)) (==-refl′ (dim B₁))
      zero-at : ∀ bo e → Pos (count e c) → count (tup n) (∂λ Γ′ bo e) ≡ 0
      zero-at bo e p with shape e p
      ... | (w , refl , Bw , a′ , b′ , ew) with in-c w p
      ...   | (wt , _) rewrite ew = one-or-zero n (if bo then b′ else a′) (ne bo)
        where
        ne : ∀ bo → n ≡ (if bo then b′ else a′) → ⊥
        ne true  q = mft (subst (λ v → elem v (fvTm t) ≡ true) (face-y ew (inj₂ (sym q))) wt)
        ne false q = mft (subst (λ v → elem v (fvTm t) ≡ true) (face-y ew (inj₁ (sym q))) wt)
      z : ∀ bo → count (tup n) (cm (∂λ Γ′ bo) c) ≡ 0
      z bo = count-cm-zero (tup n) (∂λ Γ′ bo) c (All-mono′ c (zero-at bo) (all-pos c))
      cS : count (tup n) sS ≡ 1
      cS = trans (count-s n) (ind-one _ _ a dn)
      eqn : count (tup n) sS ≡ count (tup n) sU
      eqn = trans (sym (cong (_+ count (tup n) sS) (z true)))
              (trans (sym (count-++ (tup n) (cm (∂λ Γ′ true) c) sS))
                (trans (at ch (tup n))
                  (trans (count-++ (tup n) (cm (∂λ Γ′ false) c) sU) (cong (_+ count (tup n) sU) (z false)))))
      pU : Pos (count (tup n) sU)
      pU = subst Pos (trans (sym cS) eqn) tt

    -- X: x ∈ Var(s′ : B₁)
    xB : elem x (fvTy B) ≡ true → elem x (S s′ B₁) ≡ true
    xB m with elem-split3 x (fvTy B₁) (fvTm s) (fvTm s′) m
    ... | inj₁ a = elem-++r x (fvTm s′) (fvTy B₁) a
    ... | inj₂ (inj₁ b) = ⊥-elim (lemmaD B₁ ds (elem-++l x (fvTm s) (fvTy B₁) b) Y1 mfs)
    ... | inj₂ (inj₂ c₀) = elem-++l x (fvTm s′) (fvTy B₁) c₀

    Q : Nat → Set
    Q w = Tg Γ′ w x

    up : ∀ {w B a b} → Pos (count (tup w) c) → lookup Γ′ w ≡ just (arr B (var a) (var b)) → Q w → Q b
    up {w} cw e tg-here = ⊥-elim (ne-k (trans (sym (snd (in-c w cw))) dimv-x))
    up {w} cw e (tg-step e′ t′) = subst (λ v → Tg Γ′ v x) (sym (tgt-eq (trans (sym e) e′))) t′
      where
      tgt-eq : ∀ {B a b B′ s″ u} → just (arr B (var a) (var b)) ≡ just (arr B′ s″ (var u)) → b ≡ u
      tgt-eq refl = refl

    into : ∀ {w B a b} → Pos (count (tup w) c) → lookup Γ′ w ≡ just (arr B (var a) (var b)) → Q a → Q w
    into {w} {a = a} cw e qa = tg-after w xw (below-n {t} {B} mf (fst (in-c w cw)) (snd (in-c w cw)) ne-k)
      where
      aw : T (a <ℕ w)
      aw = src-< {Γ′} {w} wΓ′ e
      xw : T (x <ℕ w)
      xw with tg-≤ wΓ′ qa
      ... | inj₁ refl = aw
      ... | inj₂ q = <-trans′ x a w q aw

    X : elem x (S s′ B₁) ≡ true
    X with elem-++ x (fvTm t) (fvTy B) mx
    ... | inj₂ b = xB b
    ... | inj₁ a with incl-base (fst LTt a)
    ...   | (j , inj₂ jB , cl) =
      xB (closedCl {X = fvTy B} (Clo.cl-ty Γ′ (λ {m} {Bm} → ctx-cl wΓ′ {m} {Bm}) (D.tm-ty dt)) (mono (λ { refl → jB }) cl))
    ...   | (j , inj₁ (jt , jd) , cl) with incl-< wΓ′ cl
    ...     | inj₁ refl = ⊥-elim (ne-k (trans (sym jd) dimv-x))
    ...     | inj₂ xj with shape (tup j) (c-in j jt jd)
    ...       | (.j , refl , Bj , aj , bj , ej) with Flow.flow Γ′ ao′ c sS sU Q ch shape up into
                                                   (c-in j jt jd) ej
                                                   (tg-after j xj (below-n {t} {B} mf jt jd ne-k))
    ...         | (u , pu , qu) =
      closedCl {X = S s′ B₁} (support-cl wΓ′ ds′)
        (mono (λ { refl → elem-++l u (fvTm s′) (fvTy B₁) (fst (ind-pos _ _ (subst Pos (count-s′ u) pu))) })
              (tg-incl qu))
