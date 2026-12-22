------------------------------------------------------------------------
-- Edge paths of 1-cells, and walks that only go forward (ledger C1d,
-- Theorem A piece A1, step R3 of notes/rc-generator.md stage 3c).
--
--   path-fv : the edges on path u are free in u;
--   fv-path : a 1-dimensional variable free in a typed 1-cell u lies
--             on path u (the vertices of a composite are objects);
--   walk-eq : in a context where every edge x → y has x < y, two walks
--             with the same set of edges are equal (their starts too).
--
-- The bounds `srcVars-bd`, `tgtVars-bd`: the boundary variables of Γ
-- are variables of Γ.
------------------------------------------------------------------------
module CaTTExp.RCProc.PsChain where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.GraphFillerTotal using (Walk; nil; cons; path; pathCh; coh-view; cohV; ⋆-var; walk-++)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<; lookup-cases) renaming (lookup-wk to lk-wk)
open import CaTTExp.GraphFillerTotal.Chains
  using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-step; ≤-trans; _∈_; ∈-here; ∈-there; ∈-++; ∈-++l; ∈-++r;
         ∨-elim; inj₁; inj₂; _⊎_; chainC; vtx)

Edge : Ctx → Nat → Nat → Nat → Set
Edge Γ e a b = lookup Γ e ≡ just (arr ⋆ (var a) (var b))

Incr : Ctx → Set
Incr Γ = ∀ {e a b} → Edge Γ e a b → a < b

------------------------------------------------------------------------
-- Small facts.

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s p) = <-irrefl p

<→≤ : ∀ {m n} → m < n → m ≤ n
<→≤ p = ≤-trans (≤-step ≤-refl) p

≤-<-trans : ∀ {a b c} → a ≤ b → b < c → a < c
≤-<-trans p q = ≤-trans (s≤s p) q

<-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
<-≤-trans p q = ≤-trans p q

edge-inj : ∀ {Γ e a b a′ b′} → Edge Γ e a b → Edge Γ e a′ b′ → (a ≡ a′) × (b ≡ b′)
edge-inj p q with trans (sym p) q
... | refl = refl , refl

∈-[] : ∀ {e} → e ∈ [] → ⊥
∈-[] ()

∈-∷ : ∀ {e x xs} → e ∈ (x ∷ xs) → (e ≡ x) ⊎ (e ∈ xs)
∈-∷ {e} {x} h with ∨-elim (e ==ℕ x) h
... | inj₁ q = inj₁ (==ℕ-sound e x q)
... | inj₂ q = inj₂ q

------------------------------------------------------------------------
-- Paths and free variables.

mutual
  path-fv : ∀ u {e} → e ∈ path u → e ∈ fvTm u
  path-fv (var i)     h = h
  path-fv (coh _ _ τ) h = pathCh-fv τ h
  path-fv (cst ())    h

  pathCh-fv : ∀ τ {e} → e ∈ pathCh τ → e ∈ fvSub τ
  pathCh-fv ⟨⟩               ()
  pathCh-fv (⟨⟩ ,ₛ _)        ()
  pathCh-fv (τ ,ₛ a ,ₛ e) {m} h with ∈-++ (pathCh τ) (path e) h
  ... | inj₁ q = ∈-++l {m} (fvSub τ ++ fvTm a) (fvTm e) (∈-++l {m} (fvSub τ) (fvTm a) (pathCh-fv τ q))
  ... | inj₂ q = ∈-++r {m} (fvSub τ ++ fvTm a) (fvTm e) (path-fv e q)

private
  obj-not-edge : ∀ {Γ t e c d} → Γ ⊢tm t ∶ ⋆ → Edge Γ e c d → e ∈ fvTm t → ⊥
  obj-not-edge {Γ} {e = e} dt le h with ⋆-var dt refl
  ... | j , refl = go dt
    where
    go : Γ ⊢tm var j ∶ ⋆ → ⊥
    go (var-wf _ lj) with ∈-∷ {e} {j} {[]} h
    ... | inj₂ ()
    ... | inj₁ refl with trans (sym lj) le
    ...   | ()

mutual
  fv-path : ∀ {Γ a b e c d} u → Γ ⊢tm u ∶ arr ⋆ a b → Edge Γ e c d → e ∈ fvTm u → e ∈ path u
  fv-path (var i)     _ _  h = h
  fv-path (coh Θ A τ) du le h with coh-view du refl
  ... | cohV k _ _ _ _ sτ _ _ = fvCh k τ sτ le h
  fv-path (cst ())    _ _  h

  fvCh : ∀ {Γ e c d} k τ → Γ ⊢sub τ ∶ chainC k → Edge Γ e c d → e ∈ fvSub τ → e ∈ pathCh τ
  fvCh zero    (⟨⟩ ,ₛ x₀)       (,-wf _ dx) le h = ⊥-elim (obj-not-edge dx le h)
  fvCh zero    (_ ,ₛ _ ,ₛ _)    (,-wf () _) le h
  fvCh (suc k) (τ ,ₛ x′ ,ₛ e₀) (,-wf (,-wf sτ dx′) de₀) le h with ∈-++ (fvSub τ ++ fvTm x′) (fvTm e₀) h
  ... | inj₂ q = ∈-++r (pathCh τ) (path e₀) (fv-path e₀ de₀ le q)
  ... | inj₁ q with ∈-++ (fvSub τ) (fvTm x′) q
  ...   | inj₁ r = ∈-++l (pathCh τ) (path e₀) (fvCh k τ sτ le r)
  ...   | inj₂ r = ⊥-elim (obj-not-edge dx′ le r)

------------------------------------------------------------------------
-- Forward walks.

module Forward {Γ : Ctx} (inc : Incr Γ) where
  walk-≤ : ∀ {s p t} → Walk Γ s p t → s ≤ t
  walk-≤ nil         = ≤-refl
  walk-≤ (cons le w) = ≤-trans (<→≤ (inc le)) (walk-≤ w)

  -- Every edge on a walk from s starts at or after s.
  walk-src : ∀ {s p t e a b} → Walk Γ s p t → e ∈ p → Edge Γ e a b → s ≤ a
  walk-src nil () _
  walk-src {e = e} (cons {e = e₀} {p = p₀} le w) h le′ with ∈-∷ {e} {e₀} {p₀} h
  ... | inj₁ refl = subst (_≤ _) (fst (edge-inj {Γ} {e} le′ le)) ≤-refl
  ... | inj₂ q    = ≤-trans (<→≤ (inc le)) (walk-src w q le′)

  private
    no-back : ∀ {s z p t e} → Edge Γ e s z → Walk Γ z p t → e ∈ p → ⊥
    no-back le w h = <-irrefl (≤-<-trans (walk-src w h le) (inc le))

  mutual
    walk-eq : ∀ {s s′ p q t t′} → Walk Γ s p t → Walk Γ s′ q t′ →
              (∀ {e} → e ∈ p → e ∈ q) → (∀ {e} → e ∈ q → e ∈ p) → p ≡ q
    walk-eq nil nil _ _ = refl
    walk-eq nil (cons {e = e} {p = q} _ _) _ qp = ⊥-elim (∈-[] {e} (qp (∈-here e q)))
    walk-eq (cons {e = e} {p = p} _ _) nil pq _ = ⊥-elim (∈-[] {e} (pq (∈-here e p)))
    walk-eq (cons {e = e} {p = p} le w) (cons {e = e′} {p = q} le′ w′) pq qp
      with ∈-∷ {e} {e′} {q} (pq (∈-here e p)) | ∈-∷ {e′} {e} {p} (qp (∈-here e′ q))
    ... | inj₁ refl | _         = same le w le′ w′ pq qp
    ... | inj₂ _    | inj₁ refl = same le w le′ w′ pq qp
    ... | inj₂ eq   | inj₂ ep   =
      ⊥-elim (<-irrefl (<-≤-trans (<-≤-trans (inc le) (walk-src w ep le′))
                                  (<→≤ (<-≤-trans (inc le′) (walk-src w′ eq le)))))

    same : ∀ {s s′ z z′ p q t t′ e} → Edge Γ e s z → Walk Γ z p t → Edge Γ e s′ z′ → Walk Γ z′ q t′ →
           (∀ {x} → x ∈ (e ∷ p) → x ∈ (e ∷ q)) → (∀ {x} → x ∈ (e ∷ q) → x ∈ (e ∷ p)) → e ∷ p ≡ e ∷ q
    same {p = p} {q = q} {e = e} le w le′ w′ pq qp with edge-inj {Γ} {e} le le′
    ... | refl , refl = cong (e ∷_) (walk-eq w w′ pq′ qp′)
      where
      pq′ : ∀ {x} → x ∈ p → x ∈ q
      pq′ {x} h with ∈-∷ {x} {e} {q} (pq (∈-there e p h))
      ... | inj₁ refl = ⊥-elim (no-back le w h)
      ... | inj₂ r    = r
      qp′ : ∀ {x} → x ∈ q → x ∈ p
      qp′ {x} h with ∈-∷ {x} {e} {p} (qp (∈-there e q h))
      ... | inj₁ refl = ⊥-elim (no-back le′ w′ h)
      ... | inj₂ r    = r

  walk-tgt : ∀ {s p t e a b} → Walk Γ s p t → e ∈ p → Edge Γ e a b → b ≤ t
  walk-tgt nil () _
  walk-tgt {e = e} (cons {e = e₀} {p = p₀} le w) h le′ with ∈-∷ {e} {e₀} {p₀} h
  ... | inj₁ refl = subst (_≤ _) (sym (snd (edge-inj {Γ} {e} le′ le))) (walk-≤ w)
  ... | inj₂ q    = walk-tgt w q le′

  walk-start : ∀ {s s′ e p q t t′} → Walk Γ s (e ∷ p) t → Walk Γ s′ (e ∷ q) t′ → s ≡ s′
  walk-start {e = e} (cons le _) (cons le′ _) = fst (edge-inj {Γ} {e} le le′)

------------------------------------------------------------------------
-- Lookups in two-step extensions, and bounds.

walk-wk : ∀ {Γ B s p t} → Walk Γ s p t → Walk (Γ ▸ B) s p t
walk-wk nil         = nil
walk-wk {Γ} {B} (cons {e = e} le w) = cons (lk-wk {Γ} {B} {e} le) (walk-wk w)

walk-wk2 : ∀ {Γ A B s p t} → Walk Γ s p t → Walk (Γ ▸ A ▸ B) s p t
walk-wk2 w = walk-wk (walk-wk w)

data Lk2 (Γ : Ctx) (A B : Ty) (i : Nat) (C : Ty) : Set where
  top : i ≡ suc (len Γ) → B ≡ C → Lk2 Γ A B i C
  mid : i ≡ len Γ → A ≡ C → Lk2 Γ A B i C
  old : i < len Γ → lookup Γ i ≡ just C → Lk2 Γ A B i C

lk2 : ∀ Γ A B i {C} → lookup (Γ ▸ A ▸ B) i ≡ just C → Lk2 Γ A B i C
lk2 Γ A B i eq with lookup-cases (Γ ▸ A) B i eq
... | inj₁ (e , b) = top e b
... | inj₂ (_ , eq′) with lookup-cases Γ A i eq′
...   | inj₁ (e , a) = mid e a
...   | inj₂ (l , q) = old l q

lk-old : ∀ {Γ A B i C} → i < len Γ → lookup (Γ ▸ A ▸ B) i ≡ just C → lookup Γ i ≡ just C
lk-old {Γ} {A} {B} {i} l eq with lk2 Γ A B i eq
... | top refl _ = ⊥-elim (<-irrefl (<-≤-trans l (≤-step ≤-refl)))
... | mid refl _ = ⊥-elim (<-irrefl l)
... | old _ q    = q

private
  bd-++ : ∀ {e n} xs ys → (∀ {m} → m ∈ xs → m < n) → (∀ {m} → m ∈ ys → m < n) → e ∈ xs ++ ys → e < n
  bd-++ {e} xs ys h k q with ∈-++ {e} xs ys q
  ... | inj₁ r = h r
  ... | inj₂ r = k r

  bd-1 : ∀ {e a n} → a < n → e ∈ (a ∷ []) → e < n
  bd-1 {e} {a} l q with ∈-∷ {e} {a} {[]} q
  ... | inj₁ refl = l
  ... | inj₂ ()

  bd-up : ∀ {e n} k → e < n → e < k + n
  bd-up zero    l = l
  bd-up (suc k) l = ≤-step (bd-up k l)

  dl-⊆ : ∀ {e} xs → e ∈ dropLastᴸ xs → e ∈ xs
  dl-⊆ []           ()
  dl-⊆ (x ∷ [])     ()
  dl-⊆ {e} (x ∷ y ∷ xs) q = go (∈-∷ {e} {x} {dropLastᴸ (y ∷ xs)} q) (dl-⊆ (y ∷ xs))
    where
    go : (e ≡ x) ⊎ (e ∈ dropLastᴸ (y ∷ xs)) → (e ∈ dropLastᴸ (y ∷ xs) → e ∈ (y ∷ xs)) → e ∈ (x ∷ y ∷ xs)
    go (inj₁ refl) _ = ∈-here x (y ∷ xs)
    go (inj₂ r)    k = ∈-there x (y ∷ xs) (k r)

srcVars-bd : ∀ i Γ {e} → e ∈ srcVars i Γ → e < len Γ
srcVars-bd i ε ()
srcVars-bd i (ε ▸ _) q = bd-1 (s≤s z≤n) q
srcVars-bd i (Γ ▸ A ▸ B) {e} q with i <ℕ suc (dim A)
... | true  = bd-up 2 (srcVars-bd i Γ q)
... | false = bd-++ (srcVars i Γ ++ (len Γ ∷ [])) (suc (len Γ) ∷ [])
                (bd-++ (srcVars i Γ) (len Γ ∷ []) (λ r → bd-up 2 (srcVars-bd i Γ r)) (bd-1 (≤-step ≤-refl)))
                (bd-1 ≤-refl) q

tgtVars-bd : ∀ i Γ {e} → e ∈ tgtVars i Γ → e < len Γ
tgtVars-bd i ε ()
tgtVars-bd i (ε ▸ _) q = bd-1 (s≤s z≤n) q
tgtVars-bd i (Γ ▸ A ▸ B) {e} q with i <ℕ dim A
... | true  = bd-up 2 (tgtVars-bd i Γ q)
... | false with dim A ==ℕ i
...   | true  = bd-++ (dropLastᴸ (tgtVars i Γ)) (len Γ ∷ [])
                  (λ r → bd-up 2 (tgtVars-bd i Γ (dl-⊆ (tgtVars i Γ) r))) (bd-1 (≤-step ≤-refl)) q
...   | false = bd-++ (tgtVars i Γ ++ (len Γ ∷ [])) (suc (len Γ) ∷ [])
                  (bd-++ (tgtVars i Γ) (len Γ ∷ []) (λ r → bd-up 2 (tgtVars-bd i Γ r)) (bd-1 (≤-step ≤-refl)))
                  (bd-1 ≤-refl) q

dropLast-snoc : ∀ xs a → dropLastᴸ (snoc xs a) ≡ xs
dropLast-snoc []           a = refl
dropLast-snoc (x ∷ [])     a = refl
dropLast-snoc (x ∷ y ∷ xs) a = cong (x ∷_) (dropLast-snoc (y ∷ xs) a)
