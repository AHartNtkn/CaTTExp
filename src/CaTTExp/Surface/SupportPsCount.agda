------------------------------------------------------------------------
-- Step 4 of Prop. 5.2, first piece (S19, notes/conjectures/
-- notes/archive/conjectures/support-pasting.md): pruning the last peak, and the doubling lemma.
-- Plain CaTT over ∅.
--
-- Let Γ ⊢ps x ∶ A, n = len Γ and Γ′ = Γ, y : A, f : x → y (the pse
-- step, y = n, f = n + 1). Then:
--
--   idT-wf : Γ ⊢tm c ∶ C → Γ ⊢tm idT C c ∶ arr C c c
--            (the identity coherence over the disc Dᵈⁱᵐ ᶜ)
--   πL-wf  : Γ ⊢sub πL Γ x A ∶ Γ′
--            (πL sends y ↦ x and f ↦ idT A x and fixes Γ: the pruning
--             of the last peak f)
--   double : Γ′ ⊢tm t ∶ B → dim B ≡ dim A →
--            x and y both free in t → ⊥
--
-- So no term of dimension dim A over Γ′ uses both x and y. Proof: under
-- the generic environment the top chain of t counts x and y once each
-- (Strict.CaTT.support at Γ′). Pushing it along πL, which sends y to x,
-- gives the top chain of t[πL] (naturality, Strict.Interp.nat-tm), in
-- which x is counted at least twice. Strict.CaTT.support at Γ says that
-- count is at most one. Both contexts are pasting, hence ordered
-- (Strict.PsFacts.ps-facts).
------------------------------------------------------------------------
module CaTTExp.Surface.SupportPsCount where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.GrayCtx.Natural using (aL; dbl)
open import CaTTExp.GrayCtx.NaturalWF using (sc-aL; dim-aL)
open import CaTTExp.Strict.Bag using (Tuple; Bag; count; _≈_; at; cm; count-++; eqT; eqT-refl; eqT-sound)
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.PsFacts ∅ using (tup; dimv; dimM; ps-facts; PsFacts)
open import CaTTExp.Strict.Lambda ∅ using (Ordered; _≤_; z≤n; s≤s)
open import CaTTExp.Strict.Interp ∅ (λ ())
  using (⟦_⟧; ⟦_⟧ₛ; η; Fv; nat-tm; η-nat; ⟦⟧-[]; lenₑ-⟦⟧ₛ; lookup-⟦⟧ₛ; lookupₑ; η-top)
open import CaTTExp.Strict.ConstFree ∅ using (CFTm; CFTy; CFSub)
open import CaTTExp.Strict.CaTT ∅ D.closed (λ ()) using (support; ind₀; count-cm-≥)
open import CaTTExp.Strict.Dim ∅ D.closed using (elem-downFrom)
open import CaTTExp.Surface.InsertionClosure using (elem-upTo-<)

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

  n<sn : ∀ n → T (n <ℕ suc n)
  n<sn zero    = tt
  n<sn (suc n) = n<sn n

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  <→≢′ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢′ zero    (suc n) _ = refl
  <→≢′ (suc i) (suc n) p = <→≢′ i n p

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

  -- membership in upTo, the complete direction
  elem-snoc-r : ∀ i xs → elem i xs ≡ true → ∀ p → elem i (snoc xs p) ≡ true
  elem-snoc-r i (x ∷ xs) e p with i ==ℕ x
  ... | true  = refl
  ... | false = elem-snoc-r i xs e p

  elem-snoc-l : ∀ i xs → elem i (snoc xs i) ≡ true
  elem-snoc-l i []       rewrite ==-refl′ i = refl
  elem-snoc-l i (x ∷ xs) with i ==ℕ x
  ... | true  = refl
  ... | false = elem-snoc-l i xs

  upTo-elem : ∀ i n → T (i <ℕ n) → elem i (D.upTo n) ≡ true
  upTo-elem i (suc n) p with i ==ℕ n in e
  ... | true rewrite ==ℕ-sound i n (≡→T e) = elem-snoc-l n (D.upTo n)
  ... | false = elem-snoc-r i (D.upTo n) (upTo-elem i n (<suc-≢ i n p e)) n

  downFrom-< : ∀ i n → elem i (downFrom n) ≡ true → T (i <ℕ n)
  downFrom-< i (suc n) m with i ==ℕ n in e
  ... | true rewrite ==ℕ-sound i n (≡→T e) = n<sn n
  ... | false = <-suc′ i n (downFrom-< i n m)

  hd : ∀ x xs → elem x (x ∷ xs) ≡ true
  hd x xs rewrite ==-refl′ x = refl

  tl : ∀ i x xs → elem i xs ≡ true → elem i (x ∷ xs) ≡ true
  tl i x xs m with i ==ℕ x
  ... | true  = refl
  ... | false = m

  ⊆?-intro : ∀ xs ys → (∀ i → elem i xs ≡ true → elem i ys ≡ true) → ⊆? xs ys ≡ true
  ⊆?-intro []       ys h = refl
  ⊆?-intro (x ∷ xs) ys h rewrite h x (hd x xs) = ⊆?-intro xs ys (λ i m → h i (tl i x xs m))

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

------------------------------------------------------------------------
-- The identity coherence.

idT : Ty → Tm → Tm
idT C c = coh (D.Dsk (dim C)) (arr (aL (dim C)) (var (dbl (dim C))) (var (dbl (dim C)))) (D.dskSub c C)

private
  -- the disc's top variable uses every variable of the disc
  full-top : ∀ m → ≈? (fvTmTy (var (dbl m)) (aL m)) (varsCtx (D.Dsk m)) ≡ true
  ft-to : ∀ m i → elem i (dbl m ∷ D.upTo (dbl m)) ≡ true → elem i (downFrom (suc (dbl m))) ≡ true
  ft-to m i e with i ==ℕ dbl m in q
  ... | true  = refl
  ... | false = elem-downFrom (dbl m) i (elem-upTo-< i (dbl m) e)

  ft-from : ∀ m i → elem i (downFrom (suc (dbl m))) ≡ true → elem i (dbl m ∷ D.upTo (dbl m)) ≡ true
  ft-from m i e with i ==ℕ dbl m in q
  ... | true  = refl
  ... | false = upTo-elem i (dbl m) (downFrom-< i (dbl m) e)

  full-top m rewrite D.fvTy-aL m | D.len-Sph m
    | ⊆?-intro (dbl m ∷ D.upTo (dbl m)) (downFrom (suc (dbl m))) (ft-to m)
    | ⊆?-intro (downFrom (suc (dbl m))) (dbl m ∷ D.upTo (dbl m)) (ft-from m) = refl

  side-id : ∀ m → T (cattSide (D.Dsk m) (aL m) (var (dbl m)) (var (dbl m)))
  side-id m rewrite full-top m = tt

  lk-top : ∀ σ (c : Tm) n → lenₛ σ ≡ n → lookupₛ (σ ,ₛ c) n ≡ c
  lk-top σ c n refl rewrite ==-refl′ (lenₛ σ) = refl

idT-wf : ∀ {Γ c C} → Γ ⊢tm c ∶ C → Γ ⊢tm idT C c ∶ arr C c c
idT-wf {Γ} {c} {C} dc =
  subst (Γ ⊢tm idT C c ∶_) ty-eq
    (coh-wf pΔ (D.ps-ctx pΔ) (arr-wf dv dv) (side-id m) (D.dsk-wf dc))
  where
  m = dim C
  pΔ : D.Dsk m ⊢ps
  pΔ = ps (snd (D.toStar m (dbl m) (D.dsk-ps m)))
  dv : D.Dsk m ⊢tm var (dbl m) ∶ aL m
  dv = snd (D.ps-wf (D.dsk-ps m))
  σ = D.sphSub C
  lσ : lenₛ σ ≡ dbl m
  lσ = D.lenₛ-sph C
  ty-eq : arr (aL m) (var (dbl m)) (var (dbl m)) [ σ ,ₛ c ]ty ≡ arr C c c
  ty-eq rewrite Sb.ext-ty (aL m) σ c (D.sc-aL' C) | D.aL-sph C | lk-top σ c (dbl m) lσ = refl

------------------------------------------------------------------------
-- Pruning the last peak.

Γ′of : Ctx → Nat → Ty → Ctx
Γ′of Γ x A = Γ ▸ A ▸ arr A (var x) (var (len Γ))

πL : Ctx → Nat → Ty → Sub
πL Γ x A = D.idS (len Γ) ,ₛ var x ,ₛ idT A (var x)

module Prune {Γ x A} (d : Γ ⊢ps x ∶ A) where
  n = len Γ
  Γ′ = Γ′of Γ x A
  π = πL Γ x A

  wΓ : Γ ⊢ctx
  wΓ = fst (D.ps-wf d)
  dx : Γ ⊢tm var x ∶ A
  dx = snd (D.ps-wf d)

  scA : Sb.ScTy n A
  scA = Sb.tm-ty-sc D.closed dx

  xn : T (x <ℕ n)
  xn = fst (Sb.ctx-lookup D.closed wΓ (lk dx))
    where
    lk : ∀ {i B} → Γ ⊢tm var i ∶ B → lookup Γ i ≡ just B
    lk (var-wf _ e) = e

  lenπ : lenₛ π ≡ len Γ′
  lenπ = cong (λ k → suc (suc k)) (D.lenₛ-renS n (λ i → i))

  πx : lookupₛ π x ≡ var x
  πx rewrite D.lenₛ-renS n (λ i → i) | <→≢′ x (suc n) (<-suc′ x n xn) | <→≢′ x n xn =
    D.lookup-renS n (λ i → i) x xn

  πy : lookupₛ π n ≡ var x
  πy rewrite D.lenₛ-renS n (λ i → i) | <→≢′ n (suc n) (n<sn n) | ==-refl′ n = refl

  πL-wf : Γ ⊢sub π ∶ Γ′
  πL-wf = ,-wf (,-wf (D.id-wf wΓ) dx′) df′
    where
    idA : A [ D.idS n ]ty ≡ A
    idA = D.id-ty n A scA
    dx′ : Γ ⊢tm var x ∶ A [ D.idS n ]ty
    dx′ = subst (Γ ⊢tm var x ∶_) (sym idA) dx
    lid : lenₛ (D.idS n) ≡ n
    lid = D.lenₛ-renS n (λ i → i)
    ty-eq : arr A (var x) (var n) [ D.idS n ,ₛ var x ]ty ≡ arr A (var x) (var x)
    ty-eq rewrite Sb.ext-ty A (D.idS n) (var x) (subst (λ k → Sb.ScTy k A) (sym lid) scA)
                | idA | lid | <→≢′ x n xn | ==-refl′ n | D.lookup-renS n (λ i → i) x xn = refl
    df′ : Γ ⊢tm idT A (var x) ∶ arr A (var x) (var n) [ D.idS n ,ₛ var x ]ty
    df′ = subst (Γ ⊢tm idT A (var x) ∶_) (sym ty-eq) (idT-wf dx)

------------------------------------------------------------------------
-- Counting.

private
  ≤-trans′ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans′ z≤n     _       = z≤n
  ≤-trans′ (s≤s p) (s≤s q) = s≤s (≤-trans′ p q)

  ≤-refl′ : ∀ n → n ≤ n
  ≤-refl′ zero    = z≤n
  ≤-refl′ (suc n) = s≤s (≤-refl′ n)

  ≤-+ : ∀ {a b c d} → a ≤ c → b ≤ d → a + b ≤ c + d
  ≤-+ {c = c} z≤n q = ≤-trans′ q (+l c _)
    where
    +l : ∀ c d → d ≤ c + d
    +l zero    d = ≤-refl′ d
    +l (suc c) d = ≤-trans′ (+l c d) (≤s (c + d))
      where
      ≤s : ∀ n → n ≤ suc n
      ≤s zero    = z≤n
      ≤s (suc n) = s≤s (≤s n)
  ≤-+ (s≤s p) q = s≤s (≤-+ p q)

  +-comm′ : ∀ a b → a + b ≡ b + a
  +-comm′ zero    zero    = refl
  +-comm′ zero    (suc b) = cong suc (+-comm′ zero b)
  +-comm′ (suc a) b       = trans (cong suc (+-comm′ a b)) (sym (+suc b a))
    where
    +suc : ∀ b a → b + suc a ≡ suc (b + a)
    +suc zero    a = refl
    +suc (suc b) a = cong suc (+suc b a)

  2≰1 : 2 ≤ 1 → ⊥
  2≰1 (s≤s ())

  ind≤1 : ∀ b → ind₀ b ≤ 1
  ind≤1 true  = s≤s z≤n
  ind≤1 false = z≤n

  ≤+l : ∀ c {b d} → b ≤ d → b ≤ c + d
  ≤+l c {b} {d} p = subst (b ≤_) refl (≤-+ {a = 0} {c = c} z≤n p)

  -- two distinct members of X contribute separately to cm g X
  count-cm-2 : ∀ a (g : Tuple → Bag) X p q → eqT p q ≡ false → 1 ≤ count p X → 1 ≤ count q X →
               count a (g p) + count a (g q) ≤ count a (cm g X)
  count-cm-2 a g (y ∷ Y) p q ne cp cq
    rewrite count-++ a (g y) (cm g Y) with eqT p y in ep | eqT q y in eq
  ... | true | true rewrite eqT-sound p y (≡→T ep) | eqT-sound q y (≡→T eq) | eqT-refl y = case ne
    where
    case : true ≡ false → _
    case ()
  ... | true | false rewrite eqT-sound p y (≡→T ep) =
    ≤-+ (≤-refl′ (count a (g y))) (count-cm-≥ a g Y q cq)
  ... | false | true rewrite eqT-sound q y (≡→T eq) =
    subst (_≤ count a (g y) + count a (cm g Y)) (+-comm′ (count a (g y)) (count a (g p)))
      (≤-+ (≤-refl′ (count a (g y))) (count-cm-≥ a g Y p cp))
  ... | false | false = ≤+l (count a (g y)) (count-cm-2 a g Y p q ne cp cq)

------------------------------------------------------------------------
-- The doubling lemma.

module Double {Γ x A} (d : Γ ⊢ps x ∶ A) where
  open Prune d

  private
    lk-x : lookup Γ x ≡ just A
    lk-x = lk dx
      where
      lk : ∀ {i B} → Γ ⊢tm var i ∶ B → lookup Γ i ≡ just B
      lk (var-wf _ e) = e

    dimv-x : dimv Γ′ x ≡ dim A
    dimv-x rewrite <→≢′ x (suc n) (<-suc′ x n xn) | <→≢′ x n xn | lk-x = refl

    dimv-y : dimv Γ′ n ≡ dim A
    dimv-y rewrite <→≢′ n (suc n) (n<sn n) | ==-refl′ n = refl

    one-x : count (tup x) (tup x ∷ []) ≡ 1
    one-x rewrite eqT-refl (tup x) = refl

    ne-xy : eqT (tup x) (tup n) ≡ false
    ne-xy rewrite <→≢′ x n xn = refl

  double : ∀ {t B} → Γ′ ⊢tm t ∶ B → dim B ≡ dim A →
           elem x (fvTm t) ≡ true → elem n (fvTm t) ≡ true → ⊥
  double {t} {B} dt dB mx my = 2≰1 (≤-trans′ lower upper)
    where
    F = ps-facts d
    oΓ : Ordered Γ
    oΓ = PsFacts.ord F , PsFacts.shape F
    d′ = pse d
    F′ = ps-facts d′
    oΓ′ : Ordered Γ′
    oΓ′ = PsFacts.ord F′ , PsFacts.shape F′
    wΓ′ : Γ′ ⊢ctx
    wΓ′ = fst (D.ps-wf d′)
    ρ₂ = ⟦ π ⟧ₛ (η Γ)
    X = top (⟦ t ⟧ (η Γ′))
    sct : Sb.ScTm (lenₛ π) t
    sct = subst (λ k → Sb.ScTm k t) (sym lenπ) (Sb.tm-sc D.closed dt)
    eq₁ : ⟦ t [ π ]tm ⟧ (η Γ) ≡ ⟦ t ⟧ ρ₂
    eq₁ = ⟦⟧-[] t π (η Γ) sct
    nat : top (⟦ t ⟧ ρ₂) ≈ cm (Fv ρ₂) X
    nat = nat-tm (Fv ρ₂) (η Γ′) ρ₂ t (cf-tm t) (η-nat Γ′ ρ₂ (trans (lenₑ-⟦⟧ₛ π (η Γ)) lenπ))

    upper : count (tup x) (cm (Fv ρ₂) X) ≤ 1
    upper = subst (_≤ 1) (trans (cong (λ Y → count (tup x) (top Y)) eq₁) (at nat (tup x)))
              (subst (_≤ 1) (sym (support oΓ wΓ (Sb.tm[] D.closed dt πL-wf) (cf-tm _) x)) (ind≤1 _))

    inX : ∀ v → elem v (fvTm t) ≡ true → dimv Γ′ v ≡ dim B → 1 ≤ count (tup v) X
    inX v m e = subst (1 ≤_) (sym (support oΓ′ wΓ′ dt (cf-tm t) v)) (pos (dimv Γ′ v ==ℕ dim B) (cong (_==ℕ dim B) e))
      where
      pos : ∀ b → b ≡ (dim B ==ℕ dim B) → 1 ≤ ind₀ (elem v (fvTm t) ∧ b)
      pos b q rewrite q | m | ==-refl′ (dim B) = s≤s z≤n

    Fv-at : ∀ v → T (v <ℕ lenₛ π) → lookupₛ π v ≡ var x → Fv ρ₂ (tup v) ≡ tup x ∷ []
    Fv-at v lv e rewrite lookup-⟦⟧ₛ π (η Γ) v lv | e | η-top Γ x | T→≡ xn = refl

    lower : 2 ≤ count (tup x) (cm (Fv ρ₂) X)
    lower = subst (_≤ count (tup x) (cm (Fv ρ₂) X)) two
              (count-cm-2 (tup x) (Fv ρ₂) X (tup x) (tup n) ne-xy
                 (inX x mx (trans dimv-x (sym dB))) (inX n my (trans dimv-y (sym dB))))
      where
      lπ : ∀ v → T (v <ℕ len Γ′) → T (v <ℕ lenₛ π)
      lπ v p = subst (λ k → T (v <ℕ k)) (sym lenπ) p
      two : count (tup x) (Fv ρ₂ (tup x)) + count (tup x) (Fv ρ₂ (tup n)) ≡ 2
      two rewrite Fv-at x (lπ x (<-suc′ x (suc n) (<-suc′ x n xn))) πx
                | Fv-at n (lπ n (<-suc′ n (suc n) (n<sn n))) πy | one-x = refl
