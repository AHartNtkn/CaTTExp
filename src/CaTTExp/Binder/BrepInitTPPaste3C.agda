------------------------------------------------------------------------
-- S52(b4), uni_y item (iii): typing of Paste3's coherence step
-- `cstep` in any context (completing CaTTExp.Binder.BrepInitTPPaste3).
--
-- cstep x y ls e₁ e₂ is one coherence over the chain's pasting
-- context Qn n (n = lenL ls) at the substitution actSub x y ls, from
-- the composite of the variable chain along e₁ to that along e₂.
--
-- Part 1: actSub is typed at Qn n whenever ls is a composable chain of
--   2-cells (`LCh`).
-- Part 2–3: substituting actSub into the composite of the variable
--   chain along a tree gives the composite of ls along it (`ev-sub`).
-- Part 4: `cstep-ok`: cstep is a well-typed 3-cell between the two
--   composites, given the pure coherence certificate of its statement
--   (a pure Q, A, t, u embedding to Qn n and the 3-cell type over the
--   variable chain, with the pure checker's evidence). The certificate
--   does not depend on Γ, x, y or ls; at a concrete shape one writes the
--   pure Q, A, t, u, and the equations are then refl and the evidence tt.
--   It exists only when the two trees give a genuine pure coherence.
-- Part 5: every hypothesis instantiated at the associator of three
--   2-cells, for any typed chain (the only shape checked here).
------------------------------------------------------------------------

open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPPaste3C
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.SyntaxLemmas K CF using (<→≢; ==-refl; <-suc; +-suc)
open import CaTTExp.Binder.BrepInitTPCoh b shape side mark using (tm-ctx)
import CaTTExp.Binder.Paste3 (cohSig b shape) as P3
open P3 using (Leaf; leaf; lt; lu; nthL; lenL; gIx; Qn; actGo; actSub)

------------------------------------------------------------------------
-- Lookup in a growing substitution.

lookup-ext : ∀ σ t i → T (i <ℕ lenₛ σ) → lookupₛ (σ ,ₛ t) i ≡ lookupₛ σ i
lookup-ext σ t i p rewrite <→≢ i (lenₛ σ) p = refl

lookup-top : ∀ σ t → lookupₛ (σ ,ₛ t) (lenₛ σ) ≡ t
lookup-top σ t rewrite ==-refl (lenₛ σ) = refl

lookup-go : ∀ σ ls i → T (i <ℕ lenₛ σ) → lookupₛ (actGo σ ls) i ≡ lookupₛ σ i
lookup-go σ []       i p = refl
lookup-go σ (l ∷ ls) i p =
  trans (lookup-go (σ ,ₛ lu l ,ₛ lt l) ls i (<-suc i (suc (lenₛ σ)) (<-suc i (lenₛ σ) p)))
        (trans (lookup-ext (σ ,ₛ lu l) (lt l) i (<-suc i (lenₛ σ) p)) (lookup-ext σ (lu l) i p))

gIx-lt : ∀ k → T (gIx k <ℕ gIx (suc k))
gIx-lt zero    = tt
gIx-lt (suc k) = lt3 (k + k) (k + suc k) (sub (k + k) (k + suc k) (eq k))
  where
  lt3 : ∀ i n → T (i <ℕ n) → T (suc (suc (suc i)) <ℕ suc (suc (suc (suc n))))
  lt3 zero    (suc n) _ = tt
  lt3 (suc i) (suc n) p = lt3 i n p
  sub : ∀ i j → j ≡ suc i → T (i <ℕ j)
  sub zero    _ refl = tt
  sub (suc i) _ refl = sub i (suc i) refl
  eq : ∀ k → k + suc k ≡ suc (k + k)
  eq k = +-suc k k

------------------------------------------------------------------------
-- Composable chains and the typing of actSub.

-- The number of 2-cells after k already placed.
addL : Nat → List Leaf → Nat
addL k []       = k
addL k (_ ∷ ls) = addL (suc k) ls

addL-len : ∀ ls → addL 0 ls ≡ lenL ls
addL-len ls = go 0 ls
  where
  go : ∀ k ls → addL k ls ≡ k + lenL ls
  go k []       = sym (+-zero′ k)
    where
    +-zero′ : ∀ k → k + 0 ≡ k
    +-zero′ zero    = refl
    +-zero′ (suc k) = cong suc (+-zero′ k)
  go k (_ ∷ ls) = trans (go (suc k) ls) (sym (+-suc k (lenL ls)))

module _ {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  -- A chain of 2-cells g ⇒ … ⇒ h in the hom x → y.
  data LCh (g : Tm) : List Leaf → Tm → Set where
    lnil  : LCh g [] g
    lcons : ∀ {l rest h} → Leaf.ls l ≡ g → Γ ⊢tm lu l ∶ arr ⋆ x y →
            Γ ⊢tm lt l ∶ arr (arr ⋆ x y) g (lu l) → LCh (lu l) rest h → LCh g (l ∷ rest) h

  private
    sx : ∀ {σ} → lookupₛ σ 0 ≡ x → lookupₛ σ 1 ≡ y → arr ⋆ x y ≡ arr ⋆ (lookupₛ σ 0) (lookupₛ σ 1)
    sx p q = sym (cong₂ (arr ⋆) p q)

  go-wf : ∀ {k σ g ls h} → Γ ⊢sub σ ∶ Qn k → lenₛ σ ≡ gIx (suc k) →
          lookupₛ σ 0 ≡ x → lookupₛ σ 1 ≡ y → lookupₛ σ (gIx k) ≡ g →
          LCh g ls h → Γ ⊢sub actGo σ ls ∶ Qn (addL k ls)
  go-wf s _ _ _ _ lnil = s
  go-wf {k} {σ} {g} {l ∷ ls} s len e0 e1 eg (lcons _ dl dt ch) =
    go-wf s″ len″ e0″ e1″ eg″ ch
    where
    σ′ = σ ,ₛ lu l
    σ″ = σ′ ,ₛ lt l
    lt0 : T (0 <ℕ lenₛ σ)
    lt0 rewrite len = tt
    lt1 : T (1 <ℕ lenₛ σ)
    lt1 rewrite len = tt
    ltg : T (gIx k <ℕ lenₛ σ)
    ltg rewrite len = gIx-lt k
    e0′ : lookupₛ σ′ 0 ≡ x
    e0′ = trans (lookup-ext σ (lu l) 0 lt0) e0
    e1′ : lookupₛ σ′ 1 ≡ y
    e1′ = trans (lookup-ext σ (lu l) 1 lt1) e1
    eg′ : lookupₛ σ′ (gIx k) ≡ g
    eg′ = trans (lookup-ext σ (lu l) (gIx k) ltg) eg
    etop : lookupₛ σ′ (gIx (suc k)) ≡ lu l
    etop = trans (cong (lookupₛ σ′) (sym len)) (lookup-top σ (lu l))
    s′ : Γ ⊢sub σ′ ∶ Qn k ▸ arr ⋆ (var 0) (var 1)
    s′ = ,-wf s (subst (λ A → Γ ⊢tm lu l ∶ A) (sx {σ} e0 e1) dl) tt
    tyu : arr (arr ⋆ x y) g (lu l) ≡ arr (arr ⋆ (lookupₛ σ′ 0) (lookupₛ σ′ 1)) (lookupₛ σ′ (gIx k)) (lookupₛ σ′ (gIx (suc k)))
    tyu = sym (cong₂ (λ A t → arr A t (lookupₛ σ′ (gIx (suc k)))) (cong₂ (arr ⋆) e0′ e1′) eg′
               ∙ cong (arr (arr ⋆ x y) g) etop)
      where
      _∙_ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
      _∙_ = trans
    s″ : Γ ⊢sub σ″ ∶ Qn (suc k)
    s″ = ,-wf s′ (subst (λ A → Γ ⊢tm lt l ∶ A) tyu dt) tt
    lt0′ : T (0 <ℕ lenₛ σ′)
    lt0′ = tt
    lt1′ : T (1 <ℕ lenₛ σ′)
    lt1′ rewrite len = tt
    e0″ : lookupₛ σ″ 0 ≡ x
    e0″ = trans (lookup-ext σ′ (lt l) 0 lt0′) e0′
    e1″ : lookupₛ σ″ 1 ≡ y
    e1″ = trans (lookup-ext σ′ (lt l) 1 lt1′) e1′
    ltt : T (gIx (suc k) <ℕ lenₛ σ′)
    ltt rewrite len = <-self′ (gIx (suc k))
      where
      <-self′ : ∀ n → T (n <ℕ suc n)
      <-self′ zero    = tt
      <-self′ (suc n) = <-self′ n
    eg″ : lookupₛ σ″ (gIx (suc k)) ≡ lu l
    eg″ = trans (lookup-ext σ′ (lt l) (gIx (suc k)) ltt) etop
    len″ : lenₛ σ″ ≡ gIx (suc (suc k))
    len″ = cong (λ n → suc (suc n)) len ∙′ cong (λ n → suc (suc (suc (suc n)))) (sym (+-suc k k))
      where
      _∙′_ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
      _∙′_ = trans

  -- actSub at a non-empty composable chain.
  actSub-wf : ∀ {l ls h} → Γ ⊢tm Leaf.ls l ∶ arr ⋆ x y → LCh (Leaf.ls l) (l ∷ ls) h →
              Γ ⊢sub actSub x y (l ∷ ls) ∶ Qn (lenL (l ∷ ls))
  actSub-wf {l} {ls} dg ch =
    subst (λ n → Γ ⊢sub actSub x y (l ∷ ls) ∶ Qn n) (addL-len (l ∷ ls))
      (go-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) dg tt) refl refl refl refl ch)

------------------------------------------------------------------------
-- Part 2: the new entries of actGo, and the variable chain.

private
  arith : ∀ m j → m + (suc j + suc j) ≡ suc (suc m) + (j + j)
  arith m j = trans (+-suc m (j + suc j)) (cong suc (trans (cong (m +_) (+-suc j j)) (+-suc m (j + j))))

  +0 : ∀ m → m + 0 ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  <-self″ : ∀ n → T (n <ℕ suc n)
  <-self″ zero    = tt
  <-self″ (suc n) = <-self″ n

go-new : ∀ σ ls j → T (j <ℕ lenL ls) →
         (lookupₛ (actGo σ ls) (lenₛ σ + (j + j)) ≡ lu (nthL ls j)) ×
         (lookupₛ (actGo σ ls) (suc (lenₛ σ + (j + j))) ≡ lt (nthL ls j))
go-new σ (l ∷ ls) zero _ =
  trans (cong (lookupₛ (actGo (σ ,ₛ lu l ,ₛ lt l) ls)) (+0 (lenₛ σ)))
        (trans (lookup-go (σ ,ₛ lu l ,ₛ lt l) ls (lenₛ σ) (<-suc (lenₛ σ) (suc (lenₛ σ)) (<-self″ (lenₛ σ))))
               (trans (lookup-ext (σ ,ₛ lu l) (lt l) (lenₛ σ) (<-self″ (lenₛ σ))) (lookup-top σ (lu l)))) ,
  trans (cong (λ i → lookupₛ (actGo (σ ,ₛ lu l ,ₛ lt l) ls) (suc i)) (+0 (lenₛ σ)))
        (trans (lookup-go (σ ,ₛ lu l ,ₛ lt l) ls (suc (lenₛ σ)) (<-self″ (suc (lenₛ σ))))
               (lookup-top (σ ,ₛ lu l) (lt l)))
go-new σ (l ∷ ls) (suc j) p =
  trans (cong (lookupₛ (actGo (σ ,ₛ lu l ,ₛ lt l) ls)) (arith (lenₛ σ) j)) (fst r) ,
  trans (cong (λ i → lookupₛ (actGo (σ ,ₛ lu l ,ₛ lt l) ls) (suc i)) (arith (lenₛ σ) j)) (snd r)
  where r = go-new (σ ,ₛ lu l ,ₛ lt l) ls j p

-- Entry j of the variable chain.
nthL-vl : ∀ i n j → T (j <ℕ n) →
          nthL (P3.vlGo i n) j ≡ leaf (var (suc (gIx (suc (i + j))))) (var (gIx (i + j))) (var (gIx (suc (i + j))))
nthL-vl i (suc n) zero    _ rewrite +0 i = refl
nthL-vl i (suc n) (suc j) p rewrite +-suc i j = nthL-vl (suc i) n j p

------------------------------------------------------------------------
-- Part 3: substituting actSub into the variable chain's composites.

open P3 using (E; lf; vR; vL; ev; trm; varLeaves)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl (cohSig b shape) K₁ as Cy

-- Every leaf index of the tree is below n.
inR : Nat → E → Bool
inR n (lf i)     = i <ℕ n
inR n (vR e₁ e₂) = inR n e₁ ∧ inR n e₂
inR n (vL e₁ e₂) = inR n e₁ ∧ inR n e₂

-- What actSub's lookups give, for indices below n.
record Look (σ : Sub) (n : Nat) (ls : List Leaf) (x y : Tm) : Set where
  field
    l0 : lookupₛ σ 0 ≡ x
    l1 : lookupₛ σ 1 ≡ y
    lg : ∀ j → T (j <ℕ n) → lookupₛ σ (gIx j) ≡ Leaf.ls (nthL ls j)
    lu′ : ∀ j → T (j <ℕ n) → lookupₛ σ (gIx (suc j)) ≡ lu (nthL ls j)
    lt′ : ∀ j → T (j <ℕ n) → lookupₛ σ (suc (gIx (suc j))) ≡ lt (nthL ls j)

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

  rw-≡ : ∀ {x x′ y y′ s s′ m m′ a a′ t t′ b′ b″} → x ≡ x′ → y ≡ y′ → s ≡ s′ → m ≡ m′ → a ≡ a′ → t ≡ t′ → b′ ≡ b″ →
         Cy.rwT 1 0 a (arr (arr ⋆ x y) s m) t b′ ≡ Cy.rwT 1 0 a′ (arr (arr ⋆ x′ y′) s′ m′) t′ b″
  rw-≡ refl refl refl refl refl refl refl = refl

  lw-≡ : ∀ {x x′ y y′ s s′ m m′ a a′ t t′ b′ b″} → x ≡ x′ → y ≡ y′ → s ≡ s′ → m ≡ m′ → a ≡ a′ → t ≡ t′ → b′ ≡ b″ →
         Cy.lwT 1 0 a s b′ (arr (arr ⋆ x y) m t) ≡ Cy.lwT 1 0 a′ s′ b″ (arr (arr ⋆ x′ y′) m′ t′)
  lw-≡ refl refl refl refl refl refl refl = refl

module _ {σ n ls x y} (L : Look σ n ls x y) where
  private
    vl = varLeaves n
    v0 = var 0
    v1 = var 1

  record Sub3 (e : E) : Set where
    field
      st : trm (ev v0 v1 vl e) [ σ ]tm ≡ trm (ev x y ls e)
      ss : fst (snd (ev v0 v1 vl e)) [ σ ]tm ≡ fst (snd (ev x y ls e))
      su : snd (snd (ev v0 v1 vl e)) [ σ ]tm ≡ snd (snd (ev x y ls e))

  ev-sub : ∀ e → T (inR n e) → Sub3 e
  ev-sub (lf i) p =
    record { st = trans (cong (λ l → lt l [ σ ]tm) q) (Look.lt′ L i p)
           ; ss = trans (cong (λ l → Leaf.ls l [ σ ]tm) q) (Look.lg L i p)
           ; su = trans (cong (λ l → lu l [ σ ]tm) q) (Look.lu′ L i p) }
    where q = nthL-vl 0 n i p
  ev-sub (vR e₁ e₂) p =
    record { st = rw-≡ (Look.l0 L) (Look.l1 L) (Sub3.ss r₁) (Sub3.su r₁) (Sub3.st r₁) (Sub3.su r₂) (Sub3.st r₂)
           ; ss = Sub3.ss r₁ ; su = Sub3.su r₂ }
    where r₁ = ev-sub e₁ (∧-l p) ; r₂ = ev-sub e₂ (∧-r {inR n e₁} p)
  ev-sub (vL e₁ e₂) p =
    record { st = lw-≡ (Look.l0 L) (Look.l1 L) (Sub3.ss r₁) (Sub3.su r₁) (Sub3.st r₁) (Sub3.su r₂) (Sub3.st r₂)
           ; ss = Sub3.ss r₁ ; su = Sub3.su r₂ }
    where r₁ = ev-sub e₁ (∧-l p) ; r₂ = ev-sub e₂ (∧-r {inR n e₁} p)

------------------------------------------------------------------------
-- Part 4: actSub's lookups along a composable chain, and cstep typed.

open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
open import CaTTExp.Binder.BrepInitTPCoh b shape side mark using (cohP; fromJust)
open import CaTTExp.Binder.BrepInitTPAuto b shape side mark using (autoB; coh-auto)
open import CaTTExp.Binder.BrepInitTPPaste3 b shape side mark using (Tree; EvOK; ev-ok; C3OK)
open P3 using (C3; c3; ct; cs; cu; h0; h1; ty3; cstep)

module _ {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  -- Consecutive 2-cells of a chain meet.
  ch-nth : ∀ {g ls h} → LCh dx dy g ls h → ∀ j → T (suc j <ℕ lenL ls) →
           Leaf.ls (nthL ls (suc j)) ≡ lu (nthL ls j)
  ch-nth (lcons _ _ _ lnil) zero ()
  ch-nth (lcons _ _ _ lnil) (suc j) ()
  ch-nth (lcons _ _ _ (lcons e _ _ _)) zero _ = e
  ch-nth (lcons _ _ _ ch) (suc j) p = ch-nth ch j p

  -- The chain ends at its last 2-cell's target.
  ch-last : ∀ {g l ls h} → LCh dx dy g (l ∷ ls) h → lu (nthL (l ∷ ls) (lenL ls)) ≡ h
  ch-last (lcons _ _ _ lnil) = refl
  ch-last (lcons _ _ _ (lcons e a c ch)) = ch-last (lcons e a c ch)

  look-act : ∀ {l ls h} → LCh dx dy (Leaf.ls l) (l ∷ ls) h →
             Look (actSub x y (l ∷ ls)) (lenL (l ∷ ls)) (l ∷ ls) x y
  look-act {l} {ls} ch = record
    { l0 = lookup-go σ₀ (l ∷ ls) 0 tt
    ; l1 = lookup-go σ₀ (l ∷ ls) 1 tt
    ; lg = lg
    ; lu′ = λ j p → fst (go-new σ₀ (l ∷ ls) j p)
    ; lt′ = λ j p → snd (go-new σ₀ (l ∷ ls) j p) }
    where
    σ₀ = ⟨⟩ ,ₛ x ,ₛ y ,ₛ Leaf.ls l
    lg : ∀ j → T (j <ℕ lenL (l ∷ ls)) → lookupₛ (actSub x y (l ∷ ls)) (gIx j) ≡ Leaf.ls (nthL (l ∷ ls) j)
    lg zero    _ = lookup-go σ₀ (l ∷ ls) 2 tt
    lg (suc j) p = trans (fst (go-new σ₀ (l ∷ ls) j (<-suc j (lenL ls) p))) (sym (ch-nth ch j p))

private
  ty-≡ : ∀ {a a′ c c′ s s′ m m′ e e′ f f′ : Tm} → a ≡ a′ → c ≡ c′ → s ≡ s′ → m ≡ m′ → e ≡ e′ → f ≡ f′ →
         arr (arr (arr ⋆ a c) s m) e f ≡ arr (arr (arr ⋆ a′ c′) s′ m′) e′ f′
  ty-≡ refl refl refl refl refl refl = refl

-- cstep x y ls e₁ e₂ is a well-typed 3-cell from the composite along e₁
-- to that along e₂, for a composable chain ls (from g to h) and trees
-- e₁, e₂ over it that both run from g to h, given the pure coherence
-- certificate of its (variable-chain) statement: a pure Q, A, t, u
-- embedding to the pasting context Qn n and to the 3-cell type (both
-- refl at any concrete n, e₁, e₂), with the pure checker's evidence.
module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  -- The statement of the step over the variable chain of length n.
  stmt : Nat → E → E → Ty
  stmt n e₁ e₂ = arr (arr (arr ⋆ (var 0) (var 1)) (var 2) (var (gIx n)))
                     (trm (ev (var 0) (var 1) (varLeaves n) e₁)) (trm (ev (var 0) (var 1) (varLeaves n) e₂))

  -- The step is typed once its coherence is typed at every σ into Qn n.
  cstep-okW : ∀ {l ls h e₁ e₂} →
             (∀ {σ} → Γ ⊢sub σ ∶ Qn (lenL (l ∷ ls)) →
                Γ ⊢tm coh (Qn (lenL (l ∷ ls))) (stmt (lenL (l ∷ ls)) e₁ e₂) σ ∶ stmt (lenL (l ∷ ls)) e₁ e₂ [ σ ]ty) →
             Γ ⊢tm Leaf.ls l ∶ arr ⋆ x y → LCh dx dy (Leaf.ls l) (l ∷ ls) h →
             T (inR (lenL (l ∷ ls)) e₁) → T (inR (lenL (l ∷ ls)) e₂) →
             Tree Γ x y (l ∷ ls) e₁ (Leaf.ls l) h → Tree Γ x y (l ∷ ls) e₂ (Leaf.ls l) h →
             C3OK Γ x y (cstep x y (l ∷ ls) e₁ e₂) × (h1 (cstep x y (l ∷ ls) e₁ e₂) ≡ h)
  cstep-okW {l} {ls} {h} {e₁} {e₂} hc dg ch i₁ i₂ T₁ T₂ =
    record { d0 = dg ; d1 = d1′ ; dcs = dcs′ ; dcu = dcu′ ; dct = dct′ } , tg₁
    where
    n  = lenL (l ∷ ls)
    σ  = actSub x y (l ∷ ls)
    o₁ = ev-ok sp dx dy T₁
    o₂ = ev-ok sp dx dy T₂
    tg₁ = EvOK.tgt o₁
    h′ = snd (snd (ev x y (l ∷ ls) e₁))
    L  = look-act dx dy ch
    r₁ = ev-sub L e₁ i₁
    r₂ = ev-sub L e₂ i₂
    An = stmt n e₁ e₂
    d1′ : Γ ⊢tm h′ ∶ arr ⋆ x y
    d1′ = subst (λ z → Γ ⊢tm z ∶ arr ⋆ x y) (sym tg₁) (EvOK.dt o₁)
    dcs′ : Γ ⊢tm trm (ev x y (l ∷ ls) e₁) ∶ arr (arr ⋆ x y) (Leaf.ls l) h′
    dcs′ = subst (λ z → Γ ⊢tm trm (ev x y (l ∷ ls) e₁) ∶ arr (arr ⋆ x y) (Leaf.ls l) z) (sym tg₁) (EvOK.dc o₁)
    dcu′ : Γ ⊢tm trm (ev x y (l ∷ ls) e₂) ∶ arr (arr ⋆ x y) (Leaf.ls l) h′
    dcu′ = subst (λ z → Γ ⊢tm trm (ev x y (l ∷ ls) e₂) ∶ arr (arr ⋆ x y) (Leaf.ls l) z) (sym tg₁) (EvOK.dc o₂)
    dc : Γ ⊢tm coh (Qn n) An σ ∶ An [ σ ]ty
    dc = hc (actSub-wf dx dy dg ch)
    eh : lookupₛ σ (gIx n) ≡ h′
    eh = trans (Look.lu′ L (lenL ls) (<-self″ (lenL ls))) (trans (ch-last dx dy ch) (sym tg₁))
    dct′ : Γ ⊢tm coh (Qn n) An σ ∶ ty3 x y (cstep x y (l ∷ ls) e₁ e₂)
    dct′ = subst (λ B → Γ ⊢tm coh (Qn n) An σ ∶ B)
             (ty-≡ (Look.l0 L) (Look.l1 L) (Look.lg L 0 tt) eh (Sub3.st r₁) (Sub3.st r₂)) dc

  -- With a hand-written pure preimage of the statement.
  cstep-ok : ∀ {l ls h e₁ e₂} (Q : P.Ctx) (A : P.Ty) (t u : P.Tm) →
             (p : T (is-just (P.checkPs Q))) (w : T (is-just (P.checkCtx Q))) →
             (a : T (is-just (P.checkTy Q (fromJust (P.checkCtx Q) w) (P.arr A t u)))) →
             T (P.cattSide Q A t u) →
             embCtx Q ≡ Qn (lenL (l ∷ ls)) →
             embTy (P.arr A t u) ≡ stmt (lenL (l ∷ ls)) e₁ e₂ →
             Γ ⊢tm Leaf.ls l ∶ arr ⋆ x y → LCh dx dy (Leaf.ls l) (l ∷ ls) h →
             T (inR (lenL (l ∷ ls)) e₁) → T (inR (lenL (l ∷ ls)) e₂) →
             Tree Γ x y (l ∷ ls) e₁ (Leaf.ls l) h → Tree Γ x y (l ∷ ls) e₂ (Leaf.ls l) h →
             C3OK Γ x y (cstep x y (l ∷ ls) e₁ e₂) × (h1 (cstep x y (l ∷ ls) e₁ e₂) ≡ h)
  cstep-ok {l} {ls} {h} {e₁} {e₂} Q A t u p w a s eQ eA = cstep-okW hc
    where
    An = stmt (lenL (l ∷ ls)) e₁ e₂
    hc : ∀ {σ} → Γ ⊢sub σ ∶ Qn (lenL (l ∷ ls)) → Γ ⊢tm coh (Qn (lenL (l ∷ ls))) An σ ∶ An [ σ ]ty
    hc {σ} dσ = subst (λ C → Γ ⊢tm coh C An σ ∶ An [ σ ]ty) eQ
                  (subst (λ B → Γ ⊢tm coh (embCtx Q) B σ ∶ B [ σ ]ty) eA
                    (cohP sp Q A t u p w a s (subst (λ C → Γ ⊢sub σ ∶ C) (sym eQ) dσ)))

  -- With the statement checked by computation (BrepInitTPAuto): at a
  -- concrete n, e₁, e₂ the certificate is tt.
  cstep-auto : ∀ {l ls h e₁ e₂} → T (autoB (Qn (lenL (l ∷ ls))) (stmt (lenL (l ∷ ls)) e₁ e₂)) →
             Γ ⊢tm Leaf.ls l ∶ arr ⋆ x y → LCh dx dy (Leaf.ls l) (l ∷ ls) h →
             T (inR (lenL (l ∷ ls)) e₁) → T (inR (lenL (l ∷ ls)) e₂) →
             Tree Γ x y (l ∷ ls) e₁ (Leaf.ls l) h → Tree Γ x y (l ∷ ls) e₂ (Leaf.ls l) h →
             C3OK Γ x y (cstep x y (l ∷ ls) e₁ e₂) × (h1 (cstep x y (l ∷ ls) e₁ e₂) ≡ h)
  cstep-auto {l} {ls} {h} {e₁} {e₂} c = cstep-okW (coh-auto sp (Qn (lenL (l ∷ ls))) (stmt (lenL (l ∷ ls)) e₁ e₂) c)

------------------------------------------------------------------------
-- Part 5: the certificate hypotheses of cstep-ok are met at a concrete
-- shape (the associator of a chain of three 2-cells), by refl and tt.

private
  module Sanity where
    pv = P.var
    pH = P.arr P.⋆ (pv 0) (pv 1)
    prw : P.Tm → P.Ty → P.Tm → P.Tm → P.Tm
    prw c C z h = P.coh (Dv.BK 1 0) (Dv.wK 1 0) (Dv.dskSub c C P.,ₛ z P.,ₛ h)
    Q3 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ pH P.▸ pH P.▸ P.arr pH (pv 2) (pv 3) P.▸ pH P.▸ P.arr pH (pv 3) (pv 5)
           P.▸ pH P.▸ P.arr pH (pv 5) (pv 7)
    A3 = P.arr pH (pv 2) (pv 7)
    t3 = prw (prw (pv 4) (P.arr pH (pv 2) (pv 3)) (pv 5) (pv 6)) (P.arr pH (pv 2) (pv 5)) (pv 7) (pv 8)
    u3 = prw (pv 4) (P.arr pH (pv 2) (pv 3)) (pv 7) (prw (pv 6) (P.arr pH (pv 3) (pv 5)) (pv 7) (pv 8))
    e₁ = vR (vR (lf 0) (lf 1)) (lf 2)
    e₂ = vR (lf 0) (vR (lf 1) (lf 2))
    open import CaTTExp.Binder.BrepInitTPPaste3 b shape side mark using (tlf; tR)

    -- Every hypothesis instantiated, at any typed chain g ⇒ m₁ ⇒ m₂ ⇒ h.
    full : ∀ (sp : SidePure) {Γ x y g m₁ m₂ h a₁ a₂ a₃} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆)
           (dg : Γ ⊢tm g ∶ arr ⋆ x y) (d₁ : Γ ⊢tm m₁ ∶ arr ⋆ x y) (d₂ : Γ ⊢tm m₂ ∶ arr ⋆ x y) (dh : Γ ⊢tm h ∶ arr ⋆ x y)
           (c₁ : Γ ⊢tm a₁ ∶ arr (arr ⋆ x y) g m₁) (c₂ : Γ ⊢tm a₂ ∶ arr (arr ⋆ x y) m₁ m₂) (c₃ : Γ ⊢tm a₃ ∶ arr (arr ⋆ x y) m₂ h) →
           C3OK Γ x y (cstep x y (leaf a₁ g m₁ ∷ leaf a₂ m₁ m₂ ∷ leaf a₃ m₂ h ∷ []) e₁ e₂)
    full sp dx dy dg d₁ d₂ dh c₁ c₂ c₃ =
      fst (cstep-ok sp dx dy Q3 A3 t3 u3 tt tt tt tt refl refl dg
            (lcons refl d₁ c₁ (lcons refl d₂ c₂ (lcons refl dh c₃ lnil))) tt tt
            (tR (tR (tlf 0 dg d₁ c₁) (tlf 1 d₁ d₂ c₂)) (tlf 2 d₂ dh c₃))
            (tR (tlf 0 dg d₁ c₁) (tR (tlf 1 d₁ d₂ c₂) (tlf 2 d₂ dh c₃))))

    -- The same with the certificate computed: no pure syntax written.
    fullA : ∀ (sp : SidePure) {Γ x y g m₁ m₂ h a₁ a₂ a₃} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆)
            (dg : Γ ⊢tm g ∶ arr ⋆ x y) (d₁ : Γ ⊢tm m₁ ∶ arr ⋆ x y) (d₂ : Γ ⊢tm m₂ ∶ arr ⋆ x y) (dh : Γ ⊢tm h ∶ arr ⋆ x y)
            (c₁ : Γ ⊢tm a₁ ∶ arr (arr ⋆ x y) g m₁) (c₂ : Γ ⊢tm a₂ ∶ arr (arr ⋆ x y) m₁ m₂) (c₃ : Γ ⊢tm a₃ ∶ arr (arr ⋆ x y) m₂ h) →
            C3OK Γ x y (cstep x y (leaf a₁ g m₁ ∷ leaf a₂ m₁ m₂ ∷ leaf a₃ m₂ h ∷ []) e₁ e₂)
    fullA sp dx dy dg d₁ d₂ dh c₁ c₂ c₃ =
      fst (cstep-auto sp dx dy tt dg
            (lcons refl d₁ c₁ (lcons refl d₂ c₂ (lcons refl dh c₃ lnil))) tt tt
            (tR (tR (tlf 0 dg d₁ c₁) (tlf 1 d₁ d₂ c₂)) (tlf 2 d₂ dh c₃))
            (tR (tlf 0 dg d₁ c₁) (tR (tlf 1 d₁ d₂ c₂) (tlf 2 d₂ dh c₃))))
