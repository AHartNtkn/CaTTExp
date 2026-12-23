------------------------------------------------------------------------
-- Step 4 of Prop. 5.2 (S19, notes/archive/conjectures/support-pasting.md):
-- in a pasting context, the support of every typed term is a pasting
-- context, so Prop. 5.2 holds at every pasting context. Plain CaTT
-- over ∅.
--
--   support-ps : Γ ⊢ps → Γ ⊢tm t ∶ B → supCtx Γ (support Γ B t) ⊢ps
--   supPs      : Γ ⊢ps → InsertionTop.SupPs Γ wΓ
--   complete-ps, kc-ps : gen_Var is a complete one-head generator at
--     every pasting context, hence kernel conversion there (Theorem B).
--   conservative-ps : with the side-condition hypothesis (SC), every
--     surface term t : B over a pasting context Γ, with B a kernel
--     type (Γ ⊢ty B), elaborates to a ≈-equal
--     kernel term of the same type (Surface/Conservativity's (KC)
--     hypothesis at pasting contexts is discharged); conservative-at
--     does the same at any Γ given kernel conversion at Γ itself.
--
-- Proof: induction on the pasting derivation Γ ⊢ps z ∶ C, with the
-- invariant that the restricted context Γ|S (S = Var(t : B)) is a
-- pasting context under construction, and that every variable of the
-- spine of z (z, its target, the target's target, …) which lies in S
-- is a current variable of Γ|S (`Main`). The pse step Γ′ = Γ, y : A,
-- f : x → y applies the induction hypothesis to t[πL] in Γ, where πL
-- prunes f (Surface/SupportPsCount), and splits on S:
--  * f ∈ S: Γ′|S is Γ|S₀ followed by the pse step on x;
--  * y, f ∉ S: Γ′|S = Γ|S;
--  * y ∈ S, x, f ∉ S: Γ′|S is Γ|S₀ with x renamed to y; this uses that
--    every variable after x has x as an iterated target, so no
--    variable of S lies between x and y (after-tg);
--  * x, y ∈ S, f ∉ S: impossible by Lemma D (Surface/SupportPsLemmaD).
------------------------------------------------------------------------
module CaTTExp.Surface.SupportPsMain where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.GrayCtx.Natural using (aL; dbl)
open import CaTTExp.Strict.PsFacts ∅ using (ps-facts; PsFacts; ArrOrd)
open import CaTTExp.PastingCheck ∅ using (PsTy; ⋆ₚ; arrₚ; ps-ty)
open import CaTTExp.Strict.Dim ∅ D.closed using (fv-[]tm; fv-[]ty; lookup-just; sc-elem-tm)
open import CaTTExp.Surface.LemmaL using (sup-tm; sup-ty)
open import CaTTExp.Surface.InsertionRename using (elem-++l; elem-++r)
open import CaTTExp.Surface.InsertionClosure
  using (_⊆_; elem-++; All-elem; lookup-sc; support-cl; filter-++; elem-filter-⊆; elem-upTo-<)
open import CaTTExp.Surface.InsertionSupport using (support; supCtx; supCtx′; ren; pos)
open import CaTTExp.Surface.InsertionSupCtx using (size; supCtx′-++; supCtx′-one; pos-++; pos-at)
open import CaTTExp.Surface.SupportPsCount using (idT; πL; Γ′of; module Prune)
open import CaTTExp.Surface.SupportPsLemmaD using (Tg; tg-here; tg-step; Down; dn-here; dn-step; after-tg; module LemmaD; tg-wk; tg-incl; down-tg; tg-≤)
open import CaTTExp.Surface.LemmaL using (mono; closedCl)
open import CaTTExp.Surface.InsertionSupport using (genVar)
open import CaTTExp.Surface.InsertionTop using (SupPs; complete-genVar; kc-genVar)
open import CaTTExp.Surface.InsertionUnit using (module FromGenerator)
open import CaTTExp.Surface.ImageCatt using (E)
open import CaTTExp.Surface.Conservativity ∅ cattSide D.closed using (KCAt; SideResp; module Conservative; _⊢ˢtm_∶_; module SurfaceEq)
open SurfaceEq E using (_∣_≈t_)

------------------------------------------------------------------------
-- Small facts.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  t≢f : true ≡ false → ⊥
  t≢f ()

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  ==→≡ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡ a b e = ==ℕ-sound a b (≡→T e)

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

  <suc-≢ : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc b) _ _ = tt
  <suc-≢ (suc a) (suc b) p q = <suc-≢ a b p q

  <s-split : ∀ a b → T (a <ℕ suc b) → T (a <ℕ b) ⊎ (a ≡ b)
  <s-split a b p with a ==ℕ b in e
  ... | true  = inj₂ (==→≡ a b e)
  ... | false = inj₁ (<suc-≢ a b p e)

  hd : ∀ x xs → elem x (x ∷ xs) ≡ true
  hd x xs rewrite ==-refl′ x = refl

  ++-[] : ∀ (xs : List Nat) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  ++-assoc′ : ∀ (xs ys zs : List Nat) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc′ []       ys zs = refl
  ++-assoc′ (x ∷ xs) ys zs = cong (x ∷_) (++-assoc′ xs ys zs)

------------------------------------------------------------------------
-- Filters over initial segments.

filter-cong : ∀ (g h : Nat → Bool) xs → (∀ i → elem i xs ≡ true → g i ≡ h i) → filter g xs ≡ filter h xs
filter-cong g h []       e = refl
filter-cong g h (x ∷ xs) e rewrite e x (hd x xs) with h x
... | true  = cong (x ∷_) (filter-cong g h xs (λ i m → e i (tl i x xs m)))
  where
  tl : ∀ i x xs → elem i xs ≡ true → elem i (x ∷ xs) ≡ true
  tl i x xs m with i ==ℕ x
  ... | true  = refl
  ... | false = m
... | false = filter-cong g h xs (λ i m → e i (tl i x xs m))
  where
  tl : ∀ i x xs → elem i xs ≡ true → elem i (x ∷ xs) ≡ true
  tl i x xs m with i ==ℕ x
  ... | true  = refl
  ... | false = m

-- the members of a filter of upTo N are below N
filt-< : ∀ (g : Nat → Bool) N i → elem i (filter g (D.upTo N)) ≡ true → T (i <ℕ N)
filt-< g N i m = elem-upTo-< i N (elem-filter-⊆ g i (D.upTo N) m)

-- membership in a filter of upTo N
filt-in : ∀ (g : Nat → Bool) N i → T (i <ℕ N) → g i ≡ true → elem i (filter g (D.upTo N)) ≡ true
filt-in g (suc N) i p gi rewrite filter-++ g (D.upTo N) (N ∷ []) with i ==ℕ N in e
... | true rewrite ==→≡ i N e | gi = elem-++r N (filter g (D.upTo N)) (N ∷ []) (hd N [])
... | false = elem-++l i (filter g (D.upTo N)) _ (filt-in g N i (<suc-≢ i N p e) gi)

private
  one-elem : ∀ i N → elem i (N ∷ []) ≡ true → (i ==ℕ N) ≡ true
  one-elem i N q with i ==ℕ N
  ... | true = refl
  one-elem i N () | false

filt-out : ∀ (g : Nat → Bool) N i → elem i (filter g (D.upTo N)) ≡ true → g i ≡ true
filt-out g (suc N) i m rewrite filter-++ g (D.upTo N) (N ∷ []) with elem-++ i (filter g (D.upTo N)) (filter g (N ∷ [])) m
... | inj₁ a = filt-out g N i a
... | inj₂ b with g N in e
...   | true rewrite ==→≡ i N (one-elem i N b) = e
filt-out g (suc N) i m | inj₂ () | false

-- split upTo n at x when g vanishes strictly between x and n
filt-split : ∀ (g : Nat → Bool) x n → T (x <ℕ n) → (∀ i → T (x <ℕ i) → T (i <ℕ n) → g i ≡ false) →
             filter g (D.upTo n) ≡ filter g (D.upTo x) ++ filter g (x ∷ [])
filt-split g x (suc k) p h with <s-split x k p
... | inj₂ refl = filter-++ g (D.upTo x) (x ∷ [])
... | inj₁ q rewrite filter-++ g (D.upTo k) (k ∷ []) | h k q (n<sn k) | ++-[] (filter g (D.upTo k)) =
  filt-split g x k q (λ i r s → h i r (<-suc′ i k s))

------------------------------------------------------------------------
-- Restricted contexts.

private
  ext′ : Sub → Ctx → Maybe Ty → Ctx
  ext′ ρ Δ (just B) = Δ ▸ (B [ ρ ]ty)
  ext′ ρ Δ nothing  = Δ

  unfold : ∀ Γ ρ p qs Δ → supCtx′ Γ ρ (p ∷ qs) Δ ≡ supCtx′ Γ ρ qs (ext′ ρ Δ (lookup Γ p))
  unfold Γ ρ p qs Δ with lookup Γ p
  ... | just B  = refl
  ... | nothing = refl

  tl : ∀ i x xs → elem i xs ≡ true → elem i (x ∷ xs) ≡ true
  tl i x xs m with i ==ℕ x
  ... | true  = refl
  ... | false = m

supCtx′-agree : ∀ Γ₁ Γ₂ ρ₁ ρ₂ qs Δ →
  (∀ p → elem p qs ≡ true → lookup Γ₁ p ≡ lookup Γ₂ p) →
  (∀ p B → elem p qs ≡ true → lookup Γ₂ p ≡ just B → B [ ρ₁ ]ty ≡ B [ ρ₂ ]ty) →
  supCtx′ Γ₁ ρ₁ qs Δ ≡ supCtx′ Γ₂ ρ₂ qs Δ
supCtx′-agree Γ₁ Γ₂ ρ₁ ρ₂ []       Δ e h = refl
supCtx′-agree Γ₁ Γ₂ ρ₁ ρ₂ (p ∷ qs) Δ e h
  rewrite unfold Γ₁ ρ₁ p qs Δ | unfold Γ₂ ρ₂ p qs Δ | e p (hd p qs) with lookup Γ₂ p in q
... | just B rewrite h p B (hd p qs) q =
  supCtx′-agree Γ₁ Γ₂ ρ₁ ρ₂ qs _ (λ r m → e r (tl r p qs m)) (λ r B′ m → h r B′ (tl r p qs m))
... | nothing =
  supCtx′-agree Γ₁ Γ₂ ρ₁ ρ₂ qs _ (λ r m → e r (tl r p qs m)) (λ r B′ m → h r B′ (tl r p qs m))

len-supCtx′ : ∀ Γ ρ qs Δ → (∀ p → elem p qs ≡ true → T (p <ℕ len Γ)) →
              len (supCtx′ Γ ρ qs Δ) ≡ size qs + len Δ
len-supCtx′ Γ ρ []       Δ h = refl
len-supCtx′ Γ ρ (p ∷ qs) Δ h rewrite unfold Γ ρ p qs Δ with lookup-just Γ p (h p (hd p qs))
... | (B , e) rewrite e =
  trans (len-supCtx′ Γ ρ qs (Δ ▸ (B [ ρ ]ty)) (λ r m → h r (tl r p qs m))) (+suc (size qs) (len Δ))
  where
  +suc : ∀ a b → a + suc b ≡ suc (a + b)
  +suc zero    b = refl
  +suc (suc a) b = cong suc (+suc a b)

size-++1 : ∀ ls p → size (ls ++ p ∷ []) ≡ suc (size ls)
size-++1 []       p = refl
size-++1 (q ∷ ls) p = cong suc (size-++1 ls p)

+0 : ∀ a → a + 0 ≡ a
+0 zero    = refl
+0 (suc a) = cong suc (+0 a)

-- renamings into a support context agree when the positions agree
ren-agree : ∀ B N₁ N₂ L₁ L₂ → (∀ w → elem w (fvTy B) ≡ true → T (w <ℕ N₁) × T (w <ℕ N₂) × (pos L₁ w ≡ pos L₂ w)) →
            B [ D.renS N₁ (pos L₁) ]ty ≡ B [ D.renS N₂ (pos L₂) ]ty
ren-agree B N₁ N₂ L₁ L₂ h = D.agree-ty B _ _ λ w m →
  let (a , b , c) = h w (T→≡ m) in
  trans (D.lookup-renS N₁ (pos L₁) w a) (trans (cong var c) (sym (D.lookup-renS N₂ (pos L₂) w b)))

-- descending the spine inside a restricted context
drops : ∀ {Δ L N z C z′ C′} → Down z C z′ C′ → Sb.ScTy N C →
        Δ ⊢ps pos L z ∶ C [ D.renS N (pos L) ]ty → Δ ⊢ps pos L z′ ∶ C′ [ D.renS N (pos L) ]ty
drops dn-here _ p = p
drops {Δ} {L} {N} (dn-step {B = B} {a} {y} q) (sB , sa , sy) p
  rewrite D.lookup-renS N (pos L) a sa | D.lookup-renS N (pos L) y sy = drops {Δ} {L} {N} q sB (psd p)

-- a pasting derivation ends at ⋆ by descending
to-⋆ : ∀ {Δ w E} → PsTy E → Δ ⊢ps w ∶ E → Δ ⊢ps
to-⋆ ⋆ₚ       p = ps p
to-⋆ (arrₚ q) p = to-⋆ q (psd p)

-- every typed term has a free variable
private
  ps-nonempty : ∀ {x A} → ε ⊢ps x ∶ A → ⊥
  ps-nonempty (psd d) = ps-nonempty d

ne-tm : ∀ {Γ t B} → Γ ⊢tm t ∶ B → Σ Nat λ i → elem i (fvTm t) ≡ true
ne-tm (var-wf {i = i} _ _) = i , hd i []
ne-tm (coh-wf (ps d) _ _ _ (⟨⟩-wf _)) = ⊥-elim (ps-nonempty d)
ne-tm (coh-wf _ _ _ _ (,-wf {σ = σ} {t = u} _ du)) =
  let (i , m) = ne-tm du in i , elem-++r i (fvSub σ) (fvTm u) m
ne-tm (cst-wf {()} _ _)

------------------------------------------------------------------------
-- The support of t[πL] (S₀) in terms of the support of t (S).

private
  sph-fv : ∀ A i → elem i (fvSub (D.sphSub A)) ≡ true → elem i (fvTy A) ≡ true
  sph-fv ⋆ i ()
  sph-fv (arr A s u) i m with elem-++ i (fvSub (D.sphSub A ,ₛ s)) (fvTm u) m
  ... | inj₂ c = elem-++r i (fvTy A) _ (elem-++r i (fvTm s) (fvTm u) c)
  ... | inj₁ ab with elem-++ i (fvSub (D.sphSub A)) (fvTm s) ab
  ...   | inj₁ a = elem-++l i (fvTy A) _ (sph-fv A i a)
  ...   | inj₂ b = elem-++r i (fvTy A) _ (elem-++l i (fvTm s) (fvTm u) b)

  one-var : ∀ i w → elem i (fvTm (var w)) ≡ true → i ≡ w
  one-var i w m with i ==ℕ w in e
  ... | true  = ==→≡ i w e
  one-var i w () | false

module Char {Γ x A} (d : Γ ⊢ps x ∶ A) {t B} (dt : Γ′of Γ x A ⊢tm t ∶ B) where
  open Prune d using (n; Γ′; π; wΓ; xn; lenπ; πy; πL-wf)

  S S₀ : List Nat
  S  = fvTmTy t B
  S₀ = fvTmTy (t [ π ]tm) (B [ π ]ty)

  wΓ′ : Γ′ ⊢ctx
  wΓ′ = fst (D.ps-wf (pse d))

  clS : ∀ {p C} → elem p S ≡ true → lookup Γ′ p ≡ just C → fvTy C ⊆ S
  clS = support-cl wΓ′ dt

  private
    sct : Sb.ScTm (lenₛ π) t
    sct = subst (λ k → Sb.ScTm k t) (sym lenπ) (Sb.tm-sc D.closed dt)
    scB : Sb.ScTy (lenₛ π) B
    scB = subst (λ k → Sb.ScTy k B) (sym lenπ) (Sb.tm-ty-sc D.closed dt)

  πw : ∀ w → T (w <ℕ n) → lookupₛ π w ≡ var w
  πw w p rewrite D.lenₛ-renS n (λ i → i) | <→≢′ w (suc n) (<-suc′ w n p) | <→≢′ w n p =
    D.lookup-renS n (λ i → i) w p

  πf : lookupₛ π (suc n) ≡ idT A (var x)
  πf rewrite D.lenₛ-renS n (λ i → i) | ==-refl′ n = refl

  lk-f : lookup Γ′ (suc n) ≡ just (arr A (var x) (var n))
  lk-f rewrite ==-refl′ n = refl

  lk-y : lookup Γ′ n ≡ just A
  lk-y rewrite <→≢′ n (suc n) (n<sn n) | ==-refl′ n = refl

  -- a variable i of π w for w ∈ S lies in S₀
  inS₀ : ∀ w i → elem w S ≡ true → elem i (fvTm (lookupₛ π w)) ≡ true → elem i S₀ ≡ true
  inS₀ w i mw mi with elem-++ w (fvTm t) (fvTy B) mw
  ... | inj₁ a = elem-++l i (fvTm (t [ π ]tm)) _ (sup-tm t π w a mi)
  ... | inj₂ b = elem-++r i (fvTm (t [ π ]tm)) _ (sup-ty B π w b mi)

  in₁ : ∀ i → T (i <ℕ n) → elem i S ≡ true → elem i S₀ ≡ true
  in₁ i p m = inS₀ i i m (subst (λ u → elem i (fvTm u) ≡ true) (sym (πw i p)) (hd i []))

  in-x : (elem n S ≡ true) ⊎ (elem (suc n) S ≡ true) → elem x S₀ ≡ true
  in-x (inj₁ my) = inS₀ n x my (subst (λ u → elem x (fvTm u) ≡ true) (sym πy) (hd x []))
  in-x (inj₂ mf) = inS₀ (suc n) x mf (subst (λ u → elem x (fvTm u) ≡ true) (sym πf)
                     (elem-++r x (fvSub (D.sphSub A)) (x ∷ []) (hd x [])))

  private
    classify : ∀ w i → elem w S ≡ true → T (w <ℕ lenₛ π) → elem i (fvTm (lookupₛ π w)) ≡ true →
               (elem i S ≡ true) ⊎ ((i ≡ x) × ((elem n S ≡ true) ⊎ (elem (suc n) S ≡ true)))
    classify w i mw lw mi with <s-split w (suc n) (subst (λ k → T (w <ℕ k)) lenπ lw)
    ... | inj₂ refl with elem-++ i (fvSub (D.sphSub A)) (x ∷ []) (subst (λ u → elem i (fvTm u) ≡ true) πf mi)
    ...   | inj₂ b = inj₂ (one-var i x b , inj₂ mw)
    ...   | inj₁ a = inj₁ (clS mw lk-f (elem-++l i (fvTy A) _ (sph-fv A i a)))
    classify w i mw lw mi | inj₁ r with <s-split w n r
    ...   | inj₂ refl = inj₂ (one-var i x (subst (λ u → elem i (fvTm u) ≡ true) πy mi) , inj₁ mw)
    ...   | inj₁ r′ = inj₁ (subst (λ v → elem v S ≡ true) (sym (one-var i w (subst (λ u → elem i (fvTm u) ≡ true) (πw w r′) mi))) mw)

  out : ∀ i → elem i S₀ ≡ true → (elem i S ≡ true) ⊎ ((i ≡ x) × ((elem n S ≡ true) ⊎ (elem (suc n) S ≡ true)))
  out i m with elem-++ i (fvTm (t [ π ]tm)) (fvTy (B [ π ]ty)) m
  ... | inj₁ a = let (w , mw , lw , mi) = fv-[]tm t π i sct a in classify w i (elem-++l w (fvTm t) (fvTy B) mw) lw mi
  ... | inj₂ b = let (w , mw , lw , mi) = fv-[]ty B π i scB b in classify w i (elem-++r w (fvTm t) (fvTy B) mw) lw mi

------------------------------------------------------------------------
-- The invariant.

Inv : Ctx → Nat → Ty → Tm → Ty → Set
Inv Γ z C t B =
  (Σ Nat λ w → Σ Ty λ E → supCtx Γ (support Γ B t) ⊢ps w ∶ E) ×
  (∀ {z′ C′} → Down z C z′ C′ → elem z′ (fvTmTy t B) ≡ true →
     supCtx Γ (support Γ B t) ⊢ps pos (support Γ B t) z′ ∶ C′ [ ren Γ (support Γ B t) ]ty)

private
  InvL : Ctx → Nat → Ty → List Nat → List Nat → Set
  InvL Γ z C S L =
    (Σ Nat λ w → Σ Ty λ E → supCtx Γ L ⊢ps w ∶ E) ×
    (∀ {z′ C′} → Down z C z′ C′ → elem z′ S ≡ true → supCtx Γ L ⊢ps pos L z′ ∶ C′ [ ren Γ L ]ty)

  toL : ∀ {Γ z C t B L} → support Γ B t ≡ L → Inv Γ z C t B → InvL Γ z C (fvTmTy t B) L
  toL refl i = i

  fromL : ∀ {Γ z C t B L} → support Γ B t ≡ L → InvL Γ z C (fvTmTy t B) L → Inv Γ z C t B
  fromL refl i = i

  ps-ctx-eq : ∀ {Δ Δ′ w E} → Δ ≡ Δ′ → Δ′ ⊢ps w ∶ E → Δ ⊢ps w ∶ E
  ps-ctx-eq refl p = p

  ps-eq : ∀ {Δ w w′ E E′} → w ≡ w′ → E ≡ E′ → Δ ⊢ps w ∶ E → Δ ⊢ps w′ ∶ E′
  ps-eq refl refl p = p

  lk-wk2 : ∀ Γ X Y p → T (p <ℕ len Γ) → lookup (Γ ▸ X ▸ Y) p ≡ lookup Γ p
  lk-wk2 Γ X Y p q rewrite <→≢′ p (suc (len Γ)) (<-suc′ p (len Γ) q) | <→≢′ p (len Γ) q = refl

  notElem : ∀ {xs : List Nat} {i} → (elem i xs ≡ true → ⊥) → elem i xs ≡ false
  notElem {xs} {i} h with elem i xs
  ... | true  = ⊥-elim (h refl)
  ... | false = refl

  down-head : ∀ {y E z′ C′} → Down y E z′ C′ → ((z′ ≡ y) × (C′ ≡ E)) ⊎ (∀ w → Down w E z′ C′)
  down-head dn-here     = inj₁ (refl , refl)
  down-head (dn-step q) = inj₂ (λ w → dn-step q)

  ctx-init : ∀ {Γ X} → (Γ ▸ X) ⊢ctx → Γ ⊢ctx
  ctx-init (▸-wf w _) = w

  cur-tr : ∀ {Δ Δ′} → Δ ≡ Δ′ → (Σ Nat λ w → Σ Ty λ E → Δ′ ⊢ps w ∶ E) → Σ Nat λ w → Σ Ty λ E → Δ ⊢ps w ∶ E
  cur-tr e (w , E , p) = w , E , ps-ctx-eq e p

------------------------------------------------------------------------
-- The pse step.

module PseCase {Γ x A} (d : Γ ⊢ps x ∶ A) {t B} (dt : Γ′of Γ x A ⊢tm t ∶ B) where
  open Prune d using (n; Γ′; π; wΓ; xn; lenπ; πL-wf)
  open Char d dt

  private
    g g₀ : Nat → Bool
    g  i = elem i S
    g₀ i = elem i S₀
    L₀ L₀′ : List Nat
    L₀  = filter g (D.upTo n)
    L₀′ = filter g₀ (D.upTo n)
    C : Ty
    C = arr A (var x) (var n)

    ao : ArrOrd Γ
    ao = PsFacts.ord (ps-facts d)
    lk-x : lookup Γ x ≡ just A
    lk-x = lk (snd (D.ps-wf d))
      where
      lk : ∀ {i B} → Γ ⊢tm var i ∶ B → lookup Γ i ≡ just B
      lk (var-wf _ e) = e
    lk-x′ : lookup Γ′ x ≡ just A
    lk-x′ = trans (lk-wk2 Γ A C x xn) lk-x

    Lshape : support Γ′ B t ≡ (L₀ ++ filter g (n ∷ [])) ++ filter g (suc n ∷ [])
    Lshape = trans (filter-++ g (D.upTo n ++ n ∷ []) (suc n ∷ [])) (cong (_++ filter g (suc n ∷ [])) (filter-++ g (D.upTo n) (n ∷ [])))

    L₀-lt : ∀ p → elem p L₀ ≡ true → T (p <ℕ n)
    L₀-lt = filt-< g n

    -- variables of types of S-variables below n lie in L₀
    fvL₀ : ∀ {p Bp w} → elem p S ≡ true → lookup Γ′ p ≡ just Bp → T (p <ℕ n) → elem w (fvTy Bp) ≡ true → elem w L₀ ≡ true
    fvL₀ {p} {Bp} {w} mp e pn mw = filt-in g n w (<-trans′ w p n (All-elem (lookup-sc {Γ′} {p} {Bp} wΓ′ e) mw) pn) (clS mp e mw)

    scC : Sb.ScTy (len Γ′) C
    scC = snd (Sb.ctx-lookup D.closed {Γ′} {suc n} wΓ′ lk-f)
    scA : Sb.ScTy (len Γ′) A
    scA = snd (Sb.ctx-lookup D.closed {Γ′} {n} wΓ′ lk-y)

    IH-at-x : InvL Γ x A S₀ L₀′ → elem x S₀ ≡ true → supCtx Γ L₀′ ⊢ps pos L₀′ x ∶ A [ ren Γ L₀′ ]ty
    IH-at-x (_ , sp) m = sp dn-here m

  -- case f ∈ S
  caseF : InvL Γ x A S₀ L₀′ → g (suc n) ≡ true → InvL Γ′ (suc n) C S (support Γ′ B t)
  caseF ih mf = subst (InvL Γ′ (suc n) C S) (sym Leq) (cur-ex , (λ q _ → drops {L = L} {N = len Γ′} q scC cur))
    where
    mx : g x ≡ true
    mx = clS mf lk-f (elem-++r x (fvTy A) (x ∷ n ∷ []) (hd x (n ∷ [])))
    my : g n ≡ true
    my = clS mf lk-f (elem-++r n (fvTy A) _ (elem-++r n (x ∷ []) (n ∷ []) (hd n [])))
    L = (L₀ ++ n ∷ []) ++ suc n ∷ []
    Leq : support Γ′ B t ≡ L
    Leq rewrite Lshape | my | mf = refl
    ρ′ = ren Γ′ L
    ρ₀ = ren Γ L₀
    Δ₀ = supCtx Γ L₀
    eq₀ : L₀′ ≡ L₀
    eq₀ = filter-cong g₀ g (D.upTo n) λ i m → b i (elem-upTo-< i n m)
      where
      b : ∀ i → T (i <ℕ n) → g₀ i ≡ g i
      b i p with g₀ i in e₀ | g i in e₁
      ... | true  | true  = refl
      ... | false | false = refl
      ... | false | true  = ⊥-elim (t≢f (trans (sym (in₁ i p e₁)) e₀))
      ... | true  | false with out i e₀
      ...   | inj₁ a = ⊥-elim (t≢f (trans (sym a) e₁))
      ...   | inj₂ (refl , _) = ⊥-elim (t≢f (trans (sym mx) e₁))
    posL : ∀ w → elem w L₀ ≡ true → pos L w ≡ pos L₀ w
    posL w m = trans (pos-++ (L₀ ++ n ∷ []) (suc n ∷ []) w (elem-++l w L₀ (n ∷ []) m)) (pos-++ L₀ (n ∷ []) w m)
    nL₀ : elem n L₀ ≡ false
    nL₀ = notElem {L₀} {n} (λ m → <-irr n (L₀-lt n m))
    snL : elem (suc n) (L₀ ++ n ∷ []) ≡ false
    snL = notElem {L₀ ++ n ∷ []} {suc n} λ m → case (elem-++ (suc n) L₀ (n ∷ []) m)
      where
      case : (elem (suc n) L₀ ≡ true) ⊎ (elem (suc n) (n ∷ []) ≡ true) → ⊥
      case (inj₁ a) = <-irr n (<-trans′ n (suc n) n (n<sn n) (L₀-lt (suc n) a))
      case (inj₂ b) = <-irr n (subst (λ k → T (n <ℕ k)) (==→≡ (suc n) n (one-elem (suc n) n b)) (n<sn n))
    posLn : pos L n ≡ size L₀
    posLn = trans (cong (λ M → pos M n) (++-assoc′ L₀ (n ∷ []) (suc n ∷ []))) (pos-at L₀ n (suc n ∷ []) nL₀)
    posLf : pos L (suc n) ≡ suc (size L₀)
    posLf = trans (pos-at (L₀ ++ n ∷ []) (suc n) [] snL) (size-++1 L₀ n)
    lenΔ₀ : len Δ₀ ≡ size L₀
    lenΔ₀ = trans (len-supCtx′ Γ ρ₀ L₀ ε (λ p m → L₀-lt p m)) (+0 (size L₀))
    agree₀ : supCtx′ Γ′ ρ′ L₀ ε ≡ Δ₀
    agree₀ = supCtx′-agree Γ′ Γ ρ′ ρ₀ L₀ ε
      (λ p m → lk-wk2 Γ A C p (L₀-lt p m))
      (λ p Bp m e → ren-agree Bp (len Γ′) n L ρL₀
         (λ w mw → let pn = L₀-lt p m
                       wp = All-elem (lookup-sc wΓ e) mw
                       wn = <-trans′ w p n wp pn
                       wL = fvL₀ (filt-out g n p m) (trans (lk-wk2 Γ A C p pn) e) pn mw
                   in <-suc′ w (suc n) (<-suc′ w n wn) , wn , posL w wL))
      where ρL₀ = L₀
    A-eq : A [ ρ′ ]ty ≡ A [ ρ₀ ]ty
    A-eq = ren-agree A (len Γ′) n L L₀ λ w mw →
      let wx = All-elem (lookup-sc wΓ lk-x) mw
          wn = <-trans′ w x n wx xn
      in <-suc′ w (suc n) (<-suc′ w n wn) , wn , posL w (fvL₀ mx lk-x′ xn mw)
    xL₀ : elem x L₀ ≡ true
    xL₀ = filt-in g n x xn mx
    ctx-eq : supCtx Γ′ L ≡ (Δ₀ ▸ A [ ρ₀ ]ty) ▸ arr (A [ ρ₀ ]ty) (var (pos L₀ x)) (var (len Δ₀))
    ctx-eq rewrite supCtx′-++ Γ′ ρ′ (L₀ ++ n ∷ []) (suc n ∷ []) ε
                 | supCtx′-++ Γ′ ρ′ L₀ (n ∷ []) ε
                 | supCtx′-one Γ′ ρ′ n (supCtx′ Γ′ ρ′ L₀ ε) lk-y
                 | supCtx′-one Γ′ ρ′ (suc n) (supCtx′ Γ′ ρ′ L₀ ε ▸ A [ ρ′ ]ty) lk-f
                 | agree₀ | A-eq
                 | D.lookup-renS (len Γ′) (pos L) x (<-suc′ x (suc n) (<-suc′ x n xn))
                 | D.lookup-renS (len Γ′) (pos L) n (<-suc′ n (suc n) (n<sn n))
                 | posL x xL₀ | posLn | lenΔ₀ = refl
    ihx : Δ₀ ⊢ps pos L₀ x ∶ A [ ρ₀ ]ty
    ihx = subst (λ M → supCtx Γ M ⊢ps pos M x ∶ A [ ren Γ M ]ty) eq₀ (IH-at-x ih (in₁ x xn mx))
    C-eq : C [ ρ′ ]ty ≡ arr (A [ ρ₀ ]ty) (var (pos L₀ x)) (var (len Δ₀))
    C-eq rewrite A-eq
               | D.lookup-renS (len Γ′) (pos L) x (<-suc′ x (suc n) (<-suc′ x n xn))
               | D.lookup-renS (len Γ′) (pos L) n (<-suc′ n (suc n) (n<sn n))
               | posL x xL₀ | posLn | lenΔ₀ = refl
    cur : supCtx Γ′ L ⊢ps pos L (suc n) ∶ C [ ρ′ ]ty
    cur = ps-ctx-eq ctx-eq (ps-eq (trans (cong suc lenΔ₀) (sym posLf)) (sym C-eq) (pse ihx))
    cur-ex : Σ Nat λ w → Σ Ty λ E → supCtx Γ′ L ⊢ps w ∶ E
    cur-ex = _ , _ , cur

  -- restricted contexts on variables below n are unchanged by Γ ↦ Γ′
  private
    lt-n : ∀ {p Bp} → lookup Γ p ≡ just Bp → T (p <ℕ n)
    lt-n e = fst (Sb.ctx-lookup D.closed wΓ e)

    wk-ty : ∀ T′ L → (∀ w → elem w (fvTy T′) ≡ true → T (w <ℕ n)) → T′ [ ren Γ′ L ]ty ≡ T′ [ ren Γ L ]ty
    wk-ty T′ L h = ren-agree T′ (len Γ′) n L L (λ w mw → <-suc′ w (suc n) (<-suc′ w n (h w mw)) , h w mw , refl)

    wk-ctx : ∀ L → (∀ p → elem p L ≡ true → T (p <ℕ n)) → supCtx Γ′ L ≡ supCtx Γ L
    wk-ctx L h = supCtx′-agree Γ′ Γ (ren Γ′ L) (ren Γ L) L ε (λ p m → lk-wk2 Γ A C p (h p m))
      (λ p Bp m e → wk-ty Bp L (λ w mw → <-trans′ w p n (All-elem (lookup-sc {Γ} {p} {Bp} wΓ e) mw) (h p m)))

  -- case y, f ∉ S
  caseY0 : InvL Γ x A S₀ L₀′ → g (suc n) ≡ false → g n ≡ false → InvL Γ′ (suc n) C S (support Γ′ B t)
  caseY0 (cur₀ , sp₀) nf ny =
    subst (InvL Γ′ (suc n) C S) (sym Leq) (cur-tr (trans ctx-eq (cong (supCtx Γ) (sym eq₀))) cur₀ , spine)
    where
    Leq : support Γ′ B t ≡ L₀
    Leq rewrite Lshape | ny | nf = trans (++-[] _) (++-[] L₀)
    eq₀ : L₀′ ≡ L₀
    eq₀ = filter-cong g₀ g (D.upTo n) λ i m → b i (elem-upTo-< i n m)
      where
      b : ∀ i → T (i <ℕ n) → g₀ i ≡ g i
      b i p with g₀ i in e₀ | g i in e₁
      ... | true  | true  = refl
      ... | false | false = refl
      ... | false | true  = ⊥-elim (t≢f (trans (sym (in₁ i p e₁)) e₀))
      ... | true  | false with out i e₀
      ...   | inj₁ a = ⊥-elim (t≢f (trans (sym a) e₁))
      ...   | inj₂ (refl , inj₁ my) = ⊥-elim (t≢f (trans (sym my) ny))
      ...   | inj₂ (refl , inj₂ mf) = ⊥-elim (t≢f (trans (sym mf) nf))
    ctx-eq : supCtx Γ′ L₀ ≡ supCtx Γ L₀
    ctx-eq = wk-ctx L₀ L₀-lt
    spine : ∀ {z′ C′} → Down (suc n) C z′ C′ → elem z′ S ≡ true →
            supCtx Γ′ L₀ ⊢ps pos L₀ z′ ∶ C′ [ ren Γ′ L₀ ]ty
    spine dn-here m = ⊥-elim (t≢f (trans (sym m) nf))
    spine (dn-step q) m with down-head q
    ... | inj₁ (refl , _) = ⊥-elim (t≢f (trans (sym m) ny))
    ... | inj₂ h = inner (h x) (snd (down-tg {Γ} ao lk-x (h x))) m
      where
      inner : ∀ {z′ C′} → Down x A z′ C′ → lookup Γ z′ ≡ just C′ → elem z′ S ≡ true →
              supCtx Γ′ L₀ ⊢ps pos L₀ z′ ∶ C′ [ ren Γ′ L₀ ]ty
      inner {z′} {C′} q′ e m′ =
        ps-ctx-eq ctx-eq (ps-eq refl (sym (wk-ty C′ L₀ (λ w mw → <-trans′ w z′ n (All-elem (lookup-sc {Γ} {z′} {C′} wΓ e) mw) zn)))
          (subst (λ M → supCtx Γ M ⊢ps pos M z′ ∶ C′ [ ren Γ M ]ty) eq₀ (sp₀ q′ (in₁ z′ zn m′))))
        where zn = lt-n e

  -- case y ∈ S, x, f ∉ S
  caseYX : InvL Γ x A S₀ L₀′ → g (suc n) ≡ false → g n ≡ true → g x ≡ false → InvL Γ′ (suc n) C S (support Γ′ B t)
  caseYX (cur₀ , sp₀) nf my nx =
    subst (InvL Γ′ (suc n) C S) (sym Leq) (cur-tr (trans ctx-eq (cong (supCtx Γ) (sym L′-eq))) cur₀ , spine)
    where
    Lx L L′ : List Nat
    Lx = filter g (D.upTo x)
    L  = Lx ++ n ∷ []
    L′ = Lx ++ x ∷ []
    Lx-lt : ∀ p → elem p Lx ≡ true → T (p <ℕ x)
    Lx-lt = filt-< g x
    wΓA : (Γ ▸ A) ⊢ctx
    wΓA = ctx-init wΓ′
    -- no variable of S lies strictly between x and y
    van : ∀ i → T (x <ℕ i) → T (i <ℕ n) → g i ≡ false
    van i p q = notElem {S} {i} λ mi → t≢f (trans (sym (closedCl {X = S} clS
      (mono (λ {j} e → subst (λ k → elem k S ≡ true) (sym e) mi)
        (tg-incl (tg-wk wΓA (<-suc′ i n q) (tg-wk wΓ q (after-tg d dn-here i p q))))))) nx)
    Lx-eq : L₀ ≡ Lx
    Lx-eq rewrite filt-split g x n xn van | nx = ++-[] Lx
    Leq : support Γ′ B t ≡ L
    Leq rewrite Lshape | my | nf = trans (++-[] _) (cong (_++ n ∷ []) Lx-eq)
    gx₀ : g₀ x ≡ true
    gx₀ = in-x (inj₁ my)
    g₀-agree : ∀ i → T (i <ℕ x) → g₀ i ≡ g i
    g₀-agree i p with g₀ i in e₀ | g i in e₁
    ... | true  | true  = refl
    ... | false | false = refl
    ... | false | true  = ⊥-elim (t≢f (trans (sym (in₁ i (<-trans′ i x n p xn) e₁)) e₀))
    ... | true  | false with out i e₀
    ...   | inj₁ a = ⊥-elim (t≢f (trans (sym a) e₁))
    ...   | inj₂ (refl , _) = ⊥-elim (<-irr x p)
    van₀ : ∀ i → T (x <ℕ i) → T (i <ℕ n) → g₀ i ≡ false
    van₀ i p q = notElem {S₀} {i} λ m → case (out i m)
      where
      case : (elem i S ≡ true) ⊎ ((i ≡ x) × ((elem n S ≡ true) ⊎ (elem (suc n) S ≡ true))) → ⊥
      case (inj₁ a) = t≢f (trans (sym a) (van i p q))
      case (inj₂ (refl , _)) = <-irr x p
    L′-eq : L₀′ ≡ L′
    L′-eq rewrite filt-split g₀ x n xn van₀ | gx₀ =
      cong (_++ x ∷ []) (filter-cong g₀ g (D.upTo x) (λ i m → g₀-agree i (elem-upTo-< i x m)))
    nLx : ∀ w → (T (w <ℕ x) → ⊥) → elem w Lx ≡ false
    nLx w h = notElem {Lx} {w} λ m → h (Lx-lt w m)
    pos-Lx : ∀ w → elem w Lx ≡ true → pos L w ≡ pos L′ w
    pos-Lx w m = trans (pos-++ Lx (n ∷ []) w m) (sym (pos-++ Lx (x ∷ []) w m))
    pos-n : pos L n ≡ size Lx
    pos-n = pos-at Lx n [] (nLx n (λ q → <-irr n (<-trans′ n x n q xn)))
    pos-x : pos L′ x ≡ size Lx
    pos-x = pos-at Lx x [] (nLx x (<-irr x))
    inLx : ∀ w → T (w <ℕ x) → elem w S ≡ true → elem w Lx ≡ true
    inLx w p m = filt-in g x w p m
    ty-agree : ∀ T′ → (∀ w → elem w (fvTy T′) ≡ true → T (w <ℕ x) × (elem w S ≡ true)) →
               T′ [ ren Γ′ L ]ty ≡ T′ [ ren Γ L′ ]ty
    ty-agree T′ h = ren-agree T′ (len Γ′) n L L′ λ w mw →
      let (wx , ws) = h w mw
          wn = <-trans′ w x n wx xn
      in <-suc′ w (suc n) (<-suc′ w n wn) , wn , pos-Lx w (inLx w wx ws)
    fvA : ∀ w → elem w (fvTy A) ≡ true → T (w <ℕ x) × (elem w S ≡ true)
    fvA w m = All-elem (lookup-sc {Γ} {x} {A} wΓ lk-x) m , clS my lk-y m
    fvP : ∀ {p Bp} → T (p <ℕ x) → elem p S ≡ true → lookup Γ p ≡ just Bp →
          ∀ w → elem w (fvTy Bp) ≡ true → T (w <ℕ x) × (elem w S ≡ true)
    fvP {p} {Bp} px mp e w m =
      <-trans′ w p x (All-elem (lookup-sc {Γ} {p} {Bp} wΓ e) m) px ,
      clS mp (trans (lk-wk2 Γ A C p (<-trans′ p x n px xn)) e) m
    pre : supCtx′ Γ′ (ren Γ′ L) Lx ε ≡ supCtx′ Γ (ren Γ L′) Lx ε
    pre = supCtx′-agree Γ′ Γ (ren Γ′ L) (ren Γ L′) Lx ε
      (λ p m → lk-wk2 Γ A C p (<-trans′ p x n (Lx-lt p m) xn))
      (λ p Bp m e → ty-agree Bp (fvP (Lx-lt p m) (filt-out g x p m) e))
    ctx-eq : supCtx Γ′ L ≡ supCtx Γ L′
    ctx-eq rewrite supCtx′-++ Γ′ (ren Γ′ L) Lx (n ∷ []) ε
                 | supCtx′-++ Γ (ren Γ L′) Lx (x ∷ []) ε
                 | supCtx′-one Γ′ (ren Γ′ L) n (supCtx′ Γ′ (ren Γ′ L) Lx ε) lk-y
                 | supCtx′-one Γ (ren Γ L′) x (supCtx′ Γ (ren Γ L′) Lx ε) lk-x
                 | ty-agree A fvA | pre = refl
    IH′ : ∀ {z′ C′} → Down x A z′ C′ → elem z′ S₀ ≡ true → supCtx Γ L′ ⊢ps pos L′ z′ ∶ C′ [ ren Γ L′ ]ty
    IH′ {z′} {C′} q m = subst (λ M → supCtx Γ M ⊢ps pos M z′ ∶ C′ [ ren Γ M ]ty) L′-eq (sp₀ q m)
    spine : ∀ {z′ C′} → Down (suc n) C z′ C′ → elem z′ S ≡ true →
            supCtx Γ′ L ⊢ps pos L z′ ∶ C′ [ ren Γ′ L ]ty
    spine dn-here m = ⊥-elim (t≢f (trans (sym m) nf))
    spine (dn-step q) m with down-head q
    ... | inj₁ (refl , refl) =
      ps-ctx-eq ctx-eq (ps-eq (trans pos-x (sym pos-n)) (sym (ty-agree A fvA)) (IH′ dn-here gx₀))
    ... | inj₂ h = inner (h x) (down-tg ao lk-x (h x)) m
      where
      inner : ∀ {z′ C′} → Down x A z′ C′ → Tg Γ x z′ × (lookup Γ z′ ≡ just C′) → elem z′ S ≡ true →
              supCtx Γ′ L ⊢ps pos L z′ ∶ C′ [ ren Γ′ L ]ty
      inner q′ (tg , e) m′ with tg-≤ wΓ tg
      ... | inj₁ refl = ⊥-elim (t≢f (trans (sym m′) nx))
      ... | inj₂ zx = ps-ctx-eq ctx-eq
            (ps-eq (sym (pos-Lx _ (inLx _ zx m′))) (sym (ty-agree _ (fvP zx m′ e)))
              (IH′ q′ (in₁ _ (<-trans′ _ x n zx xn) m′)))

  -- the step
  pseCase : InvL Γ x A S₀ L₀′ → InvL Γ′ (suc n) C S (support Γ′ B t)
  pseCase ih = split (g (suc n)) (g n) (g x) refl refl refl
    where
    split : ∀ a b c → g (suc n) ≡ a → g n ≡ b → g x ≡ c → InvL Γ′ (suc n) C S (support Γ′ B t)
    split true  _     _     ef _  _  = caseF ih ef
    split false false _     ef ey _  = caseY0 ih ef ey
    split false true  false ef ey ex = caseYX ih ef ey ex
    split false true  true  ef ey ex = ⊥-elim (LemmaD.lemmaD d B dt ex ey ef)

------------------------------------------------------------------------
-- The main induction.

main : ∀ {Γ z C t B} → Γ ⊢ps z ∶ C → Γ ⊢tm t ∶ B → Inv Γ z C t B
main {t = t} {B} pss dt = fromL {ε ▸ ⋆} {zero} {⋆} {t} {B} Leq ((zero , ⋆ , pss) , λ { dn-here _ → pss })
  where
  i0 : elem zero (fvTmTy t B) ≡ true
  i0 with ne-tm dt
  ... | (i , mi) with sc-elem-tm 1 t i (Sb.tm-sc D.closed dt) mi
  ...   | p with i
  ...     | zero = elem-++l zero (fvTm t) (fvTy B) mi
  i0 | (i , mi) | () | suc j
  Leq : support (ε ▸ ⋆) B t ≡ zero ∷ []
  Leq rewrite i0 = refl
main (psd d) dt with main d dt
... | (c , sp) = c , λ q m → sp (dn-step q) m
main {t = t} {B} (pse {Γ} {x} {A} d) dt =
  fromL {Γ′of Γ x A} {suc (len Γ)} {arr A (var x) (var (len Γ))} {t} {B} refl
    (PseCase.pseCase d dt (toL {Γ} {x} {A} {t [ π ]tm} {B [ π ]ty} refl (main d (Sb.tm[] D.closed dt (Prune.πL-wf d)))))
  where π = πL Γ x A

------------------------------------------------------------------------
-- Step 4: the support of every typed term of a pasting context is a
-- pasting context.

support-ps : ∀ {Γ t B} → Γ ⊢ps → Γ ⊢tm t ∶ B → supCtx Γ (support Γ B t) ⊢ps
support-ps (ps d) dt with main d dt
... | ((w , E , p) , _) = to-⋆ (ps-ty p) p

ps-ctx : ∀ {Γ} → Γ ⊢ps → Γ ⊢ctx
ps-ctx (ps d) = fst (D.ps-wf d)

-- Prop. 5.2 at every pasting context: gen_Var is complete there, and
-- kernel conversion holds there (Theorem B).
supPs : ∀ {Γ} (dΓ : Γ ⊢ps) → SupPs Γ (ps-ctx dΓ)
supPs dΓ du _ _ = support-ps dΓ du

complete-ps : ∀ {Γ} (dΓ : Γ ⊢ps) → FromGenerator.Complete Γ (ps-ctx dΓ) (λ C u u′ → genVar Γ C u u′ ∷ [])
complete-ps {Γ} dΓ = complete-genVar Γ (ps-ctx dΓ) (supPs dΓ)

kc-ps : ∀ {Δ} → Δ ⊢ps → KCAt E Δ
kc-ps {Δ} dΔ = kc-genVar Δ (ps-ctx dΔ) (supPs dΔ)

-- Consequently the (KC) hypothesis of the conservativity theorem
-- (Surface/Conservativity) is discharged at pasting contexts: given
-- the side-condition hypothesis (SC), kernel conversion at Γ alone
-- gives conservativity at Γ, and at a pasting context Γ nothing more
-- is needed.
conservative-at : SideResp E → ∀ {Γ t B} → KCAt E Γ → Γ ⊢ty B → _⊢ˢtm_∶_ E Γ t B →
                  Σ Tm λ t′ → (Γ ⊢tm t′ ∶ B) × (Γ ∣ t′ ≈t t)
conservative-at sc = Conservative.conservative E sc kc-ps

conservative-ps : SideResp E → ∀ {Γ t B} → Γ ⊢ps → Γ ⊢ty B → _⊢ˢtm_∶_ E Γ t B →
                  Σ Tm λ t′ → (Γ ⊢tm t′ ∶ B) × (Γ ∣ t′ ≈t t)
conservative-ps sc dΓ = conservative-at sc (kc-ps dΓ)
