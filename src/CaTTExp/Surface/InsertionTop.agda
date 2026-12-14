------------------------------------------------------------------------
-- ≈-equal terms have the same top variables, and Prop. 5.2 in Agda
-- modulo step 4 (S19, notes/surface-conservativity.md §5.5, Prop. 5.2
-- step 1(i) and (iii)). Plain CaTT over ∅, ≈ = ImageCatt's ≈g.
--
--   top-key : Γ ⊢tm u ∶ C → the tuple (v) has positive count in
--             μ f₀ u (f₀ v = (v)) iff v ∈ Top Γ u (dim C)       (step 1(i))
--   top-eq  : Γ ⊢tm u, u′ ∶ C → Γ ∣ u ≈g u′ →
--             Top Γ u′ (dim C) ⊆ Top Γ u (dim C)       (step 1(iii), by
--             ImageCatt.sound-top at the valuation f₀)
--
--   complete-genVar : Γ ⊢ctx →
--     (every gap u ⇝ u′ with u, u′ : C typed and Γ ∣ u ≈t u′ has
--      supCtx Γ (support Γ C u) ⊢ps) →
--     InsertionUnit.FromGenerator.Complete Γ wΓ (gen_Var as a
--     one-candidate generator)
--   kc-genVar : the same hypotheses → kernel conversion KCAt E Γ
--               (by kc-from-gen, i.e. Theorem B).
--
-- This is Prop. 5.2 as stated (completeness at every Γ in which the
-- support of every gap is a pasting context). NOT proved here: step 4,
-- that every pasting context Γ is such a Γ (so SupPs, hence Complete,
-- is not discharged at any concrete nontrivial Γ); conservativity
-- (which needs EL at every pasting context and (SC) for ≈g).
-- ImageCatt's caveat applies: ≈g is generated from equality in ν(λΓ).
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionTop where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Strict.Bag using (Tuple; Bag; count; _≈_; at; cm; count-++; eqT; eqT-refl; eqT-sound)
open import CaTTExp.Strict.PsFacts ∅ using (dimv; dimM; tup; sel; Wb; count-sel)
open import CaTTExp.Strict.Dim ∅ D.closed
  using (dim-[]; side-dim; dim-sub; dim-sub-at; fvSub-split; fvSub-at; nodup-downFrom; elem-downFrom)
open import CaTTExp.Strict.Lambda ∅ using (_≤_; z≤n; s≤s)
open import CaTTExp.Strict.PsCover ∅ using (dimv-≤)
open import CaTTExp.Surface.ImageCatt using (μ; μsub; sound-top; _∣_≈g_; E)
open import CaTTExp.Surface.Generated using (g-sym)
open import CaTTExp.Surface.LemmaL using (Top; genVar-gap-top)
open import CaTTExp.Surface.InsertionSupport using (support; supCtx; genVar)
open import CaTTExp.Surface.InsertionComplete using (just-of)
open import CaTTExp.Surface.InsertionUnit using (module FromGenerator)
open import CaTTExp.Surface.Conservativity ∅ cattSide D.closed using (KCAt)

------------------------------------------------------------------------
-- Small facts.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  self : ∀ x → elem x (x ∷ []) ≡ true
  self x rewrite ==-refl′ x = refl

  one : ∀ i x → elem i (x ∷ []) ≡ true → i ≡ x
  one i x m with i ==ℕ x in e
  ... | true  = ==ℕ-sound i x (≡→T e)
  one i x () | false

  ≤→T : ∀ {a b} → a ≤ b → T (a <ℕ suc b)
  ≤→T z≤n     = tt
  ≤→T (s≤s p) = ≤→T p

  ≤-tr : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
  ≤-tr zero    b       c       _ _ = tt
  ≤-tr (suc a) (suc b) (suc c) p q = ≤-tr a b c p q

  ≤-antisym : ∀ a b → T (a <ℕ suc b) → T (b <ℕ suc a) → a ≡ b
  ≤-antisym zero    zero    _ _ = refl
  ≤-antisym zero    (suc b) _ ()
  ≤-antisym (suc a) zero    () _
  ≤-antisym (suc a) (suc b) p q = cong suc (≤-antisym a b p q)

  -- a ≤ c, c ≠ b, c ≤ b ⇒ a ≠ b
  lt-not : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  lt-not zero    zero    _ ()
  lt-not zero    (suc b) _ _ = tt
  lt-not (suc a) (suc b) p e = lt-not a b p e

  <-irr : ∀ n → T (n <ℕ n) → ⊥
  <-irr zero    ()
  <-irr (suc n) p = <-irr n p

  ≤<-irr : ∀ a b → T (a <ℕ suc b) → T (b <ℕ a) → ⊥
  ≤<-irr zero    zero    _ ()
  ≤<-irr zero    (suc b) _ ()
  ≤<-irr (suc a) zero    () _
  ≤<-irr (suc a) (suc b) p q = ≤<-irr a b p q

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

  -- positive count in a concatMap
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

  -- the elements of sel are variables of the right dimension
  sel-out : ∀ Γ k x xs → Pos (count x (sel Γ k xs)) →
            Σ Nat λ α → (x ≡ tup α) × (elem α xs ≡ true) × (dimv Γ α ≡ k)
  sel-out Γ k x (y ∷ xs) p with dimv Γ y ==ℕ k in ed
  ... | false with sel-out Γ k x xs p
  ...   | (α , ex , mα , dα) = α , ex , ∨-r (α ==ℕ y) mα , dα
    where
    ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
    ∨-r true  _ = refl
    ∨-r false q = q
  sel-out Γ k x (y ∷ xs) p | true with eqT x (tup y) in ex
  ... | true  = y , sound x y ex , self′ y , ==ℕ-sound (dimv Γ y) k (≡→T ed)
    where
    sound : ∀ x y → eqT x (tup y) ≡ true → x ≡ tup y
    sound (u ∷ []) y p with u ==ℕ y in e₁
    ... | true = cong (_∷ []) (==ℕ-sound u y (≡→T e₁))
    sound (u ∷ []) y () | false
    sound [] y ()
    sound (u ∷ v ∷ w) y p with u ==ℕ y
    sound (u ∷ v ∷ w) y () | true
    sound (u ∷ v ∷ w) y () | false
    self′ : ∀ y → ((y ==ℕ y) ∨ elem y xs) ≡ true
    self′ y rewrite ==-refl′ y = refl
  ... | false with sel-out Γ k x xs p
  ...   | (α , eα , mα , dα) = α , eα , ∨-r (α ==ℕ y) mα , dα
    where
    ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
    ∨-r true  _ = refl
    ∨-r false q = q

  μsub-at : ∀ f σ x → T (x <ℕ lenₛ σ) → μsub f σ x ≡ μ f (lookupₛ σ x)
  μsub-at f (σ ,ₛ t) x p with x ==ℕ lenₛ σ in e
  ... | true  = refl
  ... | false = μsub-at f σ x (lt-not x (lenₛ σ) p e)

------------------------------------------------------------------------
-- Step 1(i): under the generic valuation f₀ v = (v), the top chain
-- μ f₀ u (ImageCatt's semantics, ≈ the singleton part of top ⟦u⟧ by
-- μ-img) is supported exactly on the top variables of u.

f₀ : Nat → Bag
f₀ v = tup v ∷ []

Key : Ctx → Tm → Ty → Set
Key Γ u C = ∀ v → (Pos (count (tup v) (μ f₀ u)) → Top Γ u (dim C) v) ×
                  (Top Γ u (dim C) v → Pos (count (tup v) (μ f₀ u)))

mutual
  top-key : ∀ {Γ u C} → Γ ⊢tm u ∶ C → Key Γ u C
  top-key {Γ} (var-wf {i = x} {A} w eq) v = to , from
    where
    to : Pos (count (tup v) (tup x ∷ [])) → Top Γ (var x) (dim A) v
    to p with v ==ℕ x in e
    ... | true rewrite ==ℕ-sound v x (≡→T e) = refl , cong dimM eq
    to () | false
    from : Top Γ (var x) (dim A) v → Pos (count (tup v) (tup x ∷ []))
    from (m , _) rewrite one v x m | ==-refl′ x = tt
  top-key (cst-wf {()} _ _)
  top-key {Γ} (coh-wf {Δ = Δ} {A = B0} {t = w} {u = w′} {σ = σ} pΔ wΔ (arr-wf dw dw′) side sσ) v =
    split (suc (dim B0) ==ℕ dimCtx Δ) refl
    where
    t = coh Δ (arr B0 w w′) σ
    dA : dim (arr B0 w w′ [ σ ]ty) ≡ suc (dim B0)
    dA = cong suc (dim-[] B0 σ)
    lσ : lenₛ σ ≡ len Δ
    lσ = snd (Sb.sub-sc D.closed sσ)
    sd : T (dimCtx Δ <ℕ suc (suc (dim B0)))
    sd = ≤→T (side-dim {u = w′} pΔ wΔ dw side)

    split : ∀ b → (suc (dim B0) ==ℕ dimCtx Δ) ≡ b →
            (Pos (count (tup v) (μ f₀ t)) → Top Γ t (dim (arr B0 w w′ [ σ ]ty)) v) ×
            (Top Γ t (dim (arr B0 w w′ [ σ ]ty)) v → Pos (count (tup v) (μ f₀ t)))
    split false eg rewrite eg = (λ ()) , no
      where
      no : Top Γ t (dim (arr B0 w w′ [ σ ]ty)) v → ⊥
      no (m , d) =
        ≤<-irr (suc (dim B0)) (dimCtx Δ)
          (subst (λ k → T (k <ℕ suc (dimCtx Δ))) (trans d dA) (≤→T (dim-sub sσ v m)))
          (lt-not (dimCtx Δ) (suc (dim B0)) sd (ne {suc (dim B0)} {dimCtx Δ} eg))
        where
        ne : ∀ {a b} → (a ==ℕ b) ≡ false → (b ==ℕ a) ≡ false
        ne {zero}  {zero}  ()
        ne {zero}  {suc b} _ = refl
        ne {suc a} {zero}  _ = refl
        ne {suc a} {suc b} p = ne {a} {b} p
    split true eg rewrite eg = to , from
      where
      d = dimCtx Δ
      dd : suc (dim B0) ≡ d
      dd = ==ℕ-sound (suc (dim B0)) d (≡→T eg)
      W = Wb Δ d
      Kσ = keysub wΔ sσ

      to : Pos (count (tup v) (cm _ W)) → Top Γ t (dim (arr B0 w w′ [ σ ]ty)) v
      to p with cm-out _ (tup v) W p
      ... | (x , px , qx) with sel-out Δ d x (varsCtx Δ) px
      ...   | (α , refl , mα , dα) =
        let lα  = lt α (len Δ) mα
            lα′ = subst (λ n → T (α <ℕ n)) (sym lσ) lα
            (Bα , eqα) = lookup-just′ Δ α lα
            q = subst (λ X → Pos (count (tup v) X)) (μsub-at f₀ σ α lα′) qx
            (mv , dv) = fst (Kσ α Bα eqα v) q
        in fvSub-at σ α v lα′ mv ,
           trans dv (trans (dim-[] Bα σ) (trans (sym (cong dimM eqα)) (trans dα (trans (sym dd) (sym dA)))))
        where
        lt : ∀ α n → elem α (downFrom n) ≡ true → T (α <ℕ n)
        lt α (suc n) m with α ==ℕ n in e
        ... | true rewrite ==ℕ-sound α n (≡→T e) = n<s n
          where
          n<s : ∀ n → T (n <ℕ suc n)
          n<s zero    = tt
          n<s (suc n) = n<s n
        ... | false = <s α n (lt α n m)
          where
          <s : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
          <s zero    n       _ = tt
          <s (suc i) (suc n) p = <s i n p
        lookup-just′ : ∀ Γ w → T (w <ℕ len Γ) → Σ Ty λ A → lookup Γ w ≡ just A
        lookup-just′ (Γ ▸ B) w p with w ==ℕ len Γ in e
        ... | true  = B , refl
        ... | false = lookup-just′ Γ w (lt-not w (len Γ) p e)

      from : Top Γ t (dim (arr B0 w w′ [ σ ]ty)) v → Pos (count (tup v) (cm _ W))
      from (m , dv) =
        let (x , lx , mx) = fvSub-split σ v m
            lx′ = subst (λ n → T (x <ℕ n)) lσ lx
            dvd : dimv Γ v ≡ d
            dvd = trans dv (trans dA dd)
            dx : dimv Δ x ≡ d
            dx = ≤-antisym (dimv Δ x) d (dimv-≤ Δ x lx′)
                   (subst (λ k → T (k <ℕ suc (dimv Δ x))) dvd (≤→T (dim-sub-at sσ x lx′ v mx)))
            (Bx , eqx) = lookup-just′ Δ x lx′
            q = snd (Kσ x Bx eqx v)
                  (mx , trans dvd (trans (sym dx) (trans (cong dimM eqx) (sym (dim-[] Bx σ)))))
        in cm-in _ (tup v) (tup x) W (inW x lx′ dx)
             (subst (λ X → Pos (count (tup v) X)) (sym (μsub-at f₀ σ x lx)) q)
        where
        lookup-just′ : ∀ Γ w → T (w <ℕ len Γ) → Σ Ty λ A → lookup Γ w ≡ just A
        lookup-just′ (Γ ▸ B) w p with w ==ℕ len Γ in e
        ... | true  = B , refl
        ... | false = lookup-just′ Γ w (lt-not w (len Γ) p e)
        inW : ∀ x → T (x <ℕ len Δ) → dimv Δ x ≡ d → Pos (count (tup x) W)
        inW x lx dx
          rewrite count-sel Δ d x (varsCtx Δ) (nodup-downFrom (len Δ))
                | elem-downFrom (len Δ) x lx | dx | ==-refl′ d = tt

  keysub : ∀ {Γ σ Δ} → Δ ⊢ctx → Γ ⊢sub σ ∶ Δ → ∀ x B → lookup Δ x ≡ just B →
           Key Γ (lookupₛ σ x) (B [ σ ]ty)
  keysub _ (⟨⟩-wf _) x B ()
  keysub {Γ} (▸-wf wΔ a) (,-wf {σ = σ} {Δ = Δ} {t = t} {A = A} sσ dt) x B eq
    with x ==ℕ len Δ in e
  ... | true =
    subst₂′ (Key Γ) (sym look) (trans (sym (Sb.ext-ty A σ t scA)) (cong (_[ σ ,ₛ t ]ty) (just-inj eq)))
      (top-key dt)
    where
    lσ = snd (Sb.sub-sc D.closed sσ)
    scA : Sb.ScTy (lenₛ σ) A
    scA = subst (λ n → Sb.ScTy n A) (sym lσ) (Sb.ty-sc D.closed a)
    look : lookupₛ (σ ,ₛ t) x ≡ t
    look rewrite lσ | e = refl
    just-inj : ∀ {X : Set} {p q : X} → just p ≡ just q → p ≡ q
    just-inj refl = refl
    subst₂′ : ∀ {X Y : Set} (P : X → Y → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂′ P refl refl p = p
  ... | false =
    subst₂′ (Key Γ) (sym look) (sym (Sb.ext-ty B σ t scB)) (keysub wΔ sσ x B eq)
    where
    lσ = snd (Sb.sub-sc D.closed sσ)
    scB : Sb.ScTy (lenₛ σ) B
    scB = subst (λ n → Sb.ScTy n B) (sym lσ) (snd (Sb.ctx-lookup D.closed wΔ eq))
    look : lookupₛ (σ ,ₛ t) x ≡ lookupₛ σ x
    look rewrite lσ | e = refl
    subst₂′ : ∀ {X Y : Set} (P : X → Y → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂′ P refl refl p = p

------------------------------------------------------------------------
-- Step 1(iii).

top-eq : ∀ {Γ C u u′} → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C → Γ ∣ u ≈g u′ →
         ∀ {j} → Top Γ u′ (dim C) j → Top Γ u (dim C) j
top-eq {u = u} {u′} du du′ p {j} tp =
  fst (top-key du j)
    (subst Pos (sym (at (sound-top p f₀) (tup j))) (snd (top-key du′ j) tp))

------------------------------------------------------------------------
-- Prop. 5.2: gen_Var is complete wherever gap supports are pasting.

module _ (Γ : Ctx) (wΓ : Γ ⊢ctx) where
  open FromGenerator Γ wΓ (λ C u u′ → genVar Γ C u u′ ∷ [])

  SupPs : Set
  SupPs = ∀ {C u u′} → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C → Γ ∣ u ≈g u′ →
          supCtx Γ (support Γ C u) ⊢ps

  complete-genVar : SupPs → Complete
  complete-genVar sp du du′ e =
    just-of _ (genVar-gap-top wΓ du du′ (top-eq du du′ e) (top-eq du′ du (g-sym e)) (sp du du′ e))

  kc-genVar : SupPs → KCAt E Γ
  kc-genVar sp = kc-from-gen (complete-genVar sp)
