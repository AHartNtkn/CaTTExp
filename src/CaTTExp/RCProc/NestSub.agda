------------------------------------------------------------------------
-- A whiskered column cell, whiskered again: the substitution and its
-- factorisation (ledger C1d, Theorem A piece A1, move (c′) of
-- notes/rc-generator.md stage 3c; the analogue of RCProc.LemmaGSub).
--
-- Data in Γ: chains τ₁ : a ⇝ v₁, τ₀ : v₁ ⇝ v (outer and inner prefix),
-- x : s ⇒ t over v → w, chains τs₀ : w ⇝ w₁, τs₁ : w₁ ⇝ b (inner and
-- outer suffix), all of 1-cells (composites allowed). The inner cell is
--
--   H₀ = H_{m₀,n₀}[θ₀],  θ₀ = colSub τ₀ w s t x τs₀ : c⁻₀ ⇒ c⁺₀ over v₁ → w₁,
--
-- and the nested cell is H_{m₁,n₁}[θ₁], θ₁ = appCh (τ₁, w₁, c⁻₀, c⁺₀, H₀) τs₁.
-- With λ = pathCh τ₁ ++ pathCh τ₀, ρ = pathCh τs₀ ++ pathCh τs₁,
-- M = ∣λ∣, N = ∣ρ∣ and θ = θg Γ a λ w s t x ρ (the flat column
-- substitution, all whiskers single edges), the substitution
--
--   ρN = appCh (P₁, W₁, c⁻[ι], c⁺[ι], H_{m₀,n₀}[ι]) T₁ : colCtx M N → colCtx m₁ n₁,
--   ι  = appCh (P₀, L, L+1, L+2, L+3) T₀              : colCtx M N → colCtx m₀ n₀
--
-- re-reads τ₁, τ₀, τs₀, τs₁ inside the two chains of colCtx M N at
-- their offsets (P₁, P₀, T₀, T₁ by LiftF), and θ₁ = ρN ∘ θ (`factor`).
-- ρN and ι are typed (`ρN-wf`, `ι-wf`), with their end points.
------------------------------------------------------------------------
module CaTTExp.RCProc.NestSub where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (lk-ext; lk-top; tm-ty)
open import CaTTExp.Weakening ∅ cattSide using (lookup-top; lookup-wk)
open import CaTTExp.PsRaise using (Raised)
open import CaTTExp.PsRaiseCongr using (c⁻; c⁺)
open import CaTTExp.GraphFillerTotal
  using (path; pathCh; ∣_∣; ∣++∣; wgo; wsub; Walk; walkCh; walk-end; endOf; sub-len; zero<)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx; T→<; _≤_; _<_; ≤-refl; z≤n; s≤s; +-zero; +-comm; +-assoc; ≤-+l; ≤-trans)
open import CaTTExp.RCProc.Column using (C₀; e₀; colCtx; colEnd; flagAt; leaves; chainFrom; C₀-chainC; e₀-vtx)
open import CaTTExp.RCProc.ColSub
open import CaTTExp.RCProc.LiftF using (ChainIn; liftF; liftChF; liftF-lk; module Typed; SegF; liftChF-sub; segF-split; segF-end)
open import CaTTExp.RCProc.Walk using (θg)
open import CaTTExp.RCProc.Edges using (bd; wgo-len)
open import CaTTExp.RCProc.LemmaGSub using (wgo-segF; blk; lk4-0)
open import CaTTExp.RCProc.LemmaGCoh using (appCh-keep)
open import CaTTExp.RCProc.LemmaG using (c⁻-sc; c⁺-sc)
import CaTTExp.RCProc.Whisker as W

private
  self : ∀ n → T (n <ℕ suc n)
  self zero    = tt
  self (suc n) = self n

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    (suc n) _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  l2 : ∀ N → T (N <ℕ suc (suc N))
  l2 N = <-suc′ N (suc N) (self N)
  l3 : ∀ N → T (N <ℕ suc (suc (suc N)))
  l3 N = <-suc′ N (suc (suc N)) (l2 N)
  l4 : ∀ N → T (N <ℕ suc (suc (suc (suc N))))
  l4 N = <-suc′ N (suc (suc (suc N))) (l3 N)

  lk-at : ∀ σ a n → lenₛ σ ≡ n → lookupₛ (σ ,ₛ a) n ≡ a
  lk-at σ a .(lenₛ σ) refl = lk-top σ a

  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a' b b' c c'} →
          a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
  cong₃ f refl refl refl = refl

  len-chainFrom : ∀ Γ x n → len (chainFrom Γ x n) ≡ bd (len Γ) n
  len-chainFrom Γ x zero    = refl
  len-chainFrom Γ x (suc n) = len-chainFrom (Γ ▸ ⋆ ▸ arr ⋆ (var x) (var (len Γ))) (len Γ) n

-- The column boundaries.
cmC cpC : Nat → Nat → Tm
cmC m n = c⁻ (flagAt m) (node []) (leaves (m + n)) ⋆ (var 0) (var (vtx (suc (m + n))))
cpC m n = c⁺ (flagAt m) (node []) (leaves (m + n)) ⋆ (var 0) (var (vtx (suc (m + n))))

------------------------------------------------------------------------
-- A raised substitution whose top cell is any term.

raisedT-wf : ∀ {Γ σ Θ y v w s t X} → Γ ⊢sub σ ∶ Θ → T (y <ℕ len Θ) → lookupₛ σ y ≡ var v →
             Γ ⊢tm X ∶ arr (arr ⋆ (var v) (var w)) s t →
             Γ ⊢sub σ ,ₛ var w ,ₛ s ,ₛ t ,ₛ X ∶ Raised Θ y ⋆
raisedT-wf {Γ} {σ} {Θ} {y} {v} {w} {s} {t} {X} sσ py ly dX with tm-ty dX
... | arr-wf ds dt with tm-ty ds
...   | arr-wf _ dw =
  ,-wf (,-wf (,-wf (,-wf sσ dw) (subst (Γ ⊢tm s ∶_) (sym F₁) ds))
             (subst (Γ ⊢tm t ∶_) (sym F₂) dt))
       (subst (Γ ⊢tm X ∶_) (sym (cong₃ arr F₃ ls lt)) dX)
  where
  L = len Θ
  l : lenₛ σ ≡ L
  l = snd (S.sub-sc closed sσ)
  yσ : T (y <ℕ lenₛ σ)
  yσ = subst (λ n → T (y <ℕ n)) (sym l) py
  F = arr ⋆ (var y) (var L)
  σ₁ = σ ,ₛ var w
  σ₂ = σ₁ ,ₛ s
  σ₃ = σ₂ ,ₛ t
  F₁ : F [ σ₁ ]ty ≡ arr ⋆ (var v) (var w)
  F₁ = cong₂ (arr ⋆) (trans (lk-ext σ (var w) y yσ) ly) (lk-at σ (var w) L l)
  scF₀ : S.ScTy (suc (lenₛ σ)) F
  scF₀ = tt , <-suc′ y (lenₛ σ) yσ , subst (λ k → T (L <ℕ suc k)) (sym l) (self L)
  F₂ : F [ σ₂ ]ty ≡ arr ⋆ (var v) (var w)
  F₂ = trans (S.ext-ty F σ₁ s scF₀) F₁
  F₃ : F [ σ₃ ]ty ≡ arr ⋆ (var v) (var w)
  F₃ = trans (S.ext-ty F σ₂ t (S.scTy-suc F scF₀)) F₂
  ls : lookupₛ σ₃ (suc L) ≡ s
  ls = trans (lk-ext σ₂ t (suc L) (subst (λ n → T (suc L <ℕ suc (suc n))) (sym l) (self (suc L))))
             (lk-at σ₁ s (suc L) (cong suc l))
  lt : lookupₛ σ₃ (suc (suc L)) ≡ t
  lt = lk-at σ₂ t (suc (suc L)) (cong (λ n → suc (suc n)) l)

------------------------------------------------------------------------
-- The substitutions, from the four chains alone.

module DefsL (τ₁ τ₀ τs₀ τs₁ : Sub) (m₀ n₀ : Nat) (L : Nat) where
  k₁ j₀ : Nat
  k₁ = ∣ pathCh τ₁ ∣
  j₀ = ∣ pathCh τs₀ ∣

  vp ep vs es : Nat → Nat
  vp = vfF 1 0
  ep = efF 1 0
  vs = vfF (suc (suc (suc (suc L)))) L
  es = efF (suc (suc (suc (suc L)))) L

  P₁ P₀ T₀ T₁ Bι ι : Sub
  P₁ = liftChF vp ep τ₁ 0
  P₀ = liftChF vp ep τ₀ (k₁ + 0)
  T₀ = liftChF vs es τs₀ 0
  T₁ = liftChF vs es τs₁ (j₀ + 0)
  Bι = P₀ ,ₛ var L ,ₛ var (suc L) ,ₛ var (suc (suc L)) ,ₛ var (suc (suc (suc L)))
  ι  = appCh Bι T₀

  V₁ W₁ : Nat
  V₁ = vp (k₁ + 0)
  W₁ = vs (j₀ + 0)

  Hι : Tm
  Hι = W.Col.H m₀ n₀ ι

  Bρ ρN : Sub
  Bρ = P₁ ,ₛ var W₁ ,ₛ cmC m₀ n₀ [ ι ]tm ,ₛ cpC m₀ n₀ [ ι ]tm ,ₛ Hι
  ρN = appCh Bρ T₁

module Defs (τ₁ τ₀ τs₀ τs₁ : Sub) (m₀ n₀ : Nat) where
  k₀ j₁ M N : Nat
  k₀ = ∣ pathCh τ₀ ∣
  j₁ = ∣ pathCh τs₁ ∣
  M  = ∣ pathCh τ₁ ++ pathCh τ₀ ∣
  N  = ∣ pathCh τs₀ ++ pathCh τs₁ ∣

  open ColCtx M N public using (L; Ra; col-ps; col-wf; pre; suf)
  open DefsL τ₁ τ₀ τs₀ τs₁ m₀ n₀ L public

------------------------------------------------------------------------
-- Typing.

module Typing {Γ m₁ m₀ n₀ n₁ τ₁ τ₀ τs₀ τs₁}
              (sτ₁ : Γ ⊢sub τ₁ ∶ chainC m₁) (sτ₀ : Γ ⊢sub τ₀ ∶ chainC m₀)
              (sτs₀ : Γ ⊢sub τs₀ ∶ chainC n₀) (sτs₁ : Γ ⊢sub τs₁ ∶ chainC n₁) where
  open Defs τ₁ τ₀ τs₀ τs₁ m₀ n₀

  Π : Ctx
  Π = colCtx M N

  -- (Public: used by RCProc.NestCoh.)
  module _ where

    eM : M ≡ k₁ + k₀
    eM = ∣++∣ (pathCh τ₁) (pathCh τ₀)
    eN : N ≡ j₀ + j₁
    eN = ∣++∣ (pathCh τs₀) (pathCh τs₁)

    -- k₀ + (k₁ + 0) ≡ M, and the other offsets.
    o₀ : k₀ + (k₁ + 0) ≡ M
    o₀ = trans (cong (k₀ +_) (+-zero k₁)) (trans (+-comm k₀ k₁) (sym eM))
    o₁ : k₁ + 0 ≤ M
    o₁ = subst (_≤ M) (sym (+-zero k₁)) (subst (k₁ ≤_) (sym eM) (≤-+l′ k₁ k₀))
      where
      ≤-+l′ : ∀ a b → a ≤ a + b
      ≤-+l′ zero    b = z≤n
      ≤-+l′ (suc a) b = s≤s (≤-+l′ a b)
    q₀ : j₀ + 0 ≤ N
    q₀ = subst (_≤ N) (sym (+-zero j₀)) (subst (j₀ ≤_) (sym eN) (≤-+l″ j₀ j₁))
      where
      ≤-+l″ : ∀ a b → a ≤ a + b
      ≤-+l″ zero    b = z≤n
      ≤-+l″ (suc a) b = s≤s (≤-+l″ a b)
    q₁ : j₁ + (j₀ + 0) ≡ N
    q₁ = trans (cong (j₁ +_) (+-zero j₀)) (trans (+-comm j₁ j₀) (sym eN))

    ≡→≤ : ∀ {a b} → a ≡ b → a ≤ b
    ≡→≤ refl = ≤-refl

    sP₁ : Π ⊢sub P₁ ∶ chainC m₁
    sP₁ = Typed.liftChF-ty vp ep pre m₁ τ₁ 0 sτ₁ o₁
    sP₀ : Π ⊢sub P₀ ∶ chainC m₀
    sP₀ = Typed.liftChF-ty vp ep pre m₀ τ₀ (k₁ + 0) sτ₀ (≡→≤ o₀)
    sT₀ : Π ⊢sub T₀ ∶ chainC n₀
    sT₀ = Typed.liftChF-ty vs es suf n₀ τs₀ 0 sτs₀ q₀
    sT₁ : Π ⊢sub T₁ ∶ chainC n₁
    sT₁ = Typed.liftChF-ty vs es suf n₁ τs₁ (j₀ + 0) sτs₁ (≡→≤ q₁)

    lvP₀ : lookupₛ P₀ (vtx m₀) ≡ var (e₀ M)
    lvP₀ = trans (snd (snd (liftF-lk vp ep m₀ τ₀ (k₁ + 0) sτ₀)))
                 (cong var (trans (cong vp o₀) (sym (endFrom-vf (ε ▸ ⋆) 0 M))))

    dXΠ : Π ⊢tm var (suc (suc (suc L))) ∶ arr (arr ⋆ (var (e₀ M)) (var L)) (var (suc L)) (var (suc (suc L)))
    dXΠ = var-wf col-wf (ext-from Ra L N (suc (suc (suc L))) (lookup-top (C₀ M ▸ ⋆ ▸ F ▸ F) _))
      where F = arr ⋆ (var (e₀ M)) (var L)

    wfι = colSub-wf′ m₀ n₀ sP₀ lvP₀ dXΠ sT₀ (fst (snd (liftF-lk vs es n₀ τs₀ 0 sτs₀)))

  -- Below the 2-disc block of an appended column substitution.
  keepB : ∀ {k} Q a b c d Tc → Π ⊢sub Tc ∶ chainC k → ∀ i → T (i <ℕ lenₛ Q) →
          lookupₛ (appCh (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) Tc) i ≡ lookupₛ Q i
  keepB {k} Q a b c d Tc sT i p =
    trans (appCh-keep (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) k Tc sT i u₄)
          (trans (lk-ext (Q ,ₛ a ,ₛ b ,ₛ c) d i u₃) (trans (lk-ext (Q ,ₛ a ,ₛ b) c i u₂)
          (trans (lk-ext (Q ,ₛ a) b i u₁) (lk-ext Q a i p))))
    where
    u₁ = <-suc′ i (lenₛ Q) p
    u₂ = <-suc′ i (suc (lenₛ Q)) u₁
    u₃ = <-suc′ i (suc (suc (lenₛ Q))) u₂
    u₄ = <-suc′ i (suc (suc (suc (lenₛ Q)))) u₃

  ι-wf : Π ⊢sub ι ∶ colCtx m₀ n₀
  ι-wf = fst wfι

  ι-0 : lookupₛ ι 0 ≡ var V₁
  ι-0 = trans (appCh-keep Bι n₀ T₀ sT₀ 0 (up 0 (lenₛ P₀) z))
              (trans (lk-ext (P₀ ,ₛ var L ,ₛ var (suc L) ,ₛ var (suc (suc L))) (var (suc (suc (suc L)))) 0 (up3 0 (lenₛ P₀) z))
              (trans (lk-ext (P₀ ,ₛ var L ,ₛ var (suc L)) (var (suc (suc L))) 0 (up2 0 (lenₛ P₀) z))
              (trans (lk-ext (P₀ ,ₛ var L) (var (suc L)) 0 (<-suc′ 0 (lenₛ P₀) z))
              (trans (lk-ext P₀ (var L) 0 z) (fst (snd (liftF-lk vp ep m₀ τ₀ (k₁ + 0) sτ₀)))))))
    where
    z : T (0 <ℕ lenₛ P₀)
    z = subst (λ n → T (0 <ℕ n)) (sym (fst (liftF-lk vp ep m₀ τ₀ (k₁ + 0) sτ₀))) (T0 (zero< sτ₀))
      where
      T0 : ∀ {n} → 0 < n → T (0 <ℕ n)
      T0 (s≤s _) = tt
    up2 : ∀ i n → T (i <ℕ n) → T (i <ℕ suc (suc n))
    up2 i n p = <-suc′ i (suc n) (<-suc′ i n p)
    up3 : ∀ i n → T (i <ℕ n) → T (i <ℕ suc (suc (suc n)))
    up3 i n p = <-suc′ i (suc (suc n)) (up2 i n p)
    up : ∀ i n → T (i <ℕ n) → T (i <ℕ suc (suc (suc (suc n))))
    up i n p = <-suc′ i (suc (suc (suc n))) (up3 i n p)

  ι-end : lookupₛ ι (colEnd m₀ n₀) ≡ var W₁
  ι-end = trans (snd wfι) (snd (snd (liftF-lk vs es n₀ τs₀ 0 sτs₀)))

  dHι : Π ⊢tm Hι ∶ arr (arr ⋆ (var V₁) (var W₁)) (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm)
  dHι = subst (λ Z → Π ⊢tm Hι ∶ arr Z (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm))
              (trans (cong (_[ ι ]ty) (W.Col.A^-eq m₀ n₀)) (cong₂ (arr ⋆) ι-0 ι-end))
              (W.Col.H-wf m₀ n₀ ι-wf)

  private
    sP₁′ : Π ⊢sub P₁ ∶ C₀ m₁
    sP₁′ = subst (Π ⊢sub P₁ ∶_) (sym (C₀-chainC m₁)) sP₁

    e<m₁ : T (e₀ m₁ <ℕ len (C₀ m₁))
    e<m₁ = subst₂′ (CaTTExp.GraphFillerTotal.Chains.lookup-vtx m₁ m₁ CaTTExp.GraphFillerTotal.Chains.≤-refl)
      where
      subst₂′ : lookup (chainC m₁) (vtx m₁) ≡ just ⋆ → T (e₀ m₁ <ℕ len (C₀ m₁))
      subst₂′ h = lk-lt (C₀ m₁) (e₀ m₁) (subst₂ (λ Δ i → lookup Δ i ≡ just ⋆) (sym (C₀-chainC m₁)) (sym (e₀-vtx m₁)) h)
        where
        lk-lt : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
        lk-lt ε       i ()
        lk-lt (Γ ▸ B) i h with i ==ℕ len Γ in eq
        ... | true  = subst (λ b → T b) (sym (lt-of-eq i (len Γ) eq)) tt
          where
          lt-of-eq : ∀ i n → (i ==ℕ n) ≡ true → (i <ℕ suc n) ≡ true
          lt-of-eq zero    zero    _ = refl
          lt-of-eq (suc i) (suc n) e = lt-of-eq i n e
        ... | false = <-suc′ i (len Γ) (lk-lt Γ i h)
        subst₂ : ∀ {A B : Set} (P : A → B → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
        subst₂ P refl refl p = p

    lP₁ : lookupₛ P₁ (e₀ m₁) ≡ var V₁
    lP₁ = trans (cong (lookupₛ P₁) (e₀-vtx m₁)) (snd (snd (liftF-lk vp ep m₁ τ₁ 0 sτ₁)))

    sBρ : Π ⊢sub Bρ ∶ Raised (C₀ m₁) (e₀ m₁) ⋆
    sBρ = raisedT-wf sP₁′ e<m₁ lP₁ dHι

    lC₁ : lenₛ P₁ ≡ len (C₀ m₁)
    lC₁ = snd (S.sub-sc closed sP₁′)

    lkB : lookupₛ Bρ (len (C₀ m₁)) ≡ var W₁
    lkB = trans (lk-ext (P₁ ,ₛ var W₁ ,ₛ cmC m₀ n₀ [ ι ]tm ,ₛ cpC m₀ n₀ [ ι ]tm) Hι (len (C₀ m₁)) (subst (λ n → T (len (C₀ m₁) <ℕ suc (suc (suc n)))) (sym lC₁) (l3 (len (C₀ m₁)))))
          (trans (lk-ext (P₁ ,ₛ var W₁ ,ₛ cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm) (len (C₀ m₁)) (subst (λ n → T (len (C₀ m₁) <ℕ suc (suc n))) (sym lC₁) (l2 (len (C₀ m₁)))))
          (trans (lk-ext (P₁ ,ₛ var W₁) (cmC m₀ n₀ [ ι ]tm) (len (C₀ m₁)) (subst (λ n → T (len (C₀ m₁) <ℕ suc n)) (sym lC₁) (self (len (C₀ m₁)))))
                 (lk-at P₁ (var W₁) _ lC₁)))

    wfρ = appCh-wf {x′ = len (C₀ m₁)} n₁ (<-suc′ (len (C₀ m₁)) _ (l3 (len (C₀ m₁)))) sBρ sT₁
            (trans (fst (snd (liftF-lk vs es n₁ τs₁ (j₀ + 0) sτs₁))) (sym lkB))

  ρN-wf : Π ⊢sub ρN ∶ colCtx m₁ n₁
  ρN-wf = fst wfρ

  ρN-0 : lookupₛ ρN 0 ≡ var 0
  ρN-0 = trans (keepB P₁ (var W₁) (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm) Hι T₁ sT₁ 0 z)
               (fst (snd (liftF-lk vp ep m₁ τ₁ 0 sτ₁)))
    where
    z : T (0 <ℕ lenₛ P₁)
    z = subst (λ n → T (0 <ℕ n)) (sym (fst (liftF-lk vp ep m₁ τ₁ 0 sτ₁))) (T0 (zero< sτ₁))
      where
      T0 : ∀ {n} → 0 < n → T (0 <ℕ n)
      T0 (s≤s _) = tt

  ρN-end : lookupₛ ρN (colEnd m₁ n₁) ≡ var (colEnd M N)
  ρN-end = trans (snd wfρ)
           (trans (snd (snd (liftF-lk vs es n₁ τs₁ (j₀ + 0) sτs₁)))
                  (cong var (trans (cong vs q₁) (sym (endFrom-vf Ra L N)))))

------------------------------------------------------------------------
-- The factorisation θ₁ = ρN ∘ θ.

module Factor {Γ a v₁ w w₁ s t x m₁ m₀ n₀ n₁ τ₁ τ₀ τs₀ τs₁}
              (sτ₁ : Γ ⊢sub τ₁ ∶ chainC m₁) (l1 : lookupₛ τ₁ 0 ≡ var a) (lv1 : lookupₛ τ₁ (vtx m₁) ≡ var v₁)
              (sτ₀ : Γ ⊢sub τ₀ ∶ chainC m₀) (l0 : lookupₛ τ₀ 0 ≡ var v₁)
              (sτs₀ : Γ ⊢sub τs₀ ∶ chainC n₀) (lw : lookupₛ τs₀ 0 ≡ var w) (lw1 : lookupₛ τs₀ (vtx n₀) ≡ var w₁)
              (sτs₁ : Γ ⊢sub τs₁ ∶ chainC n₁) (lw1′ : lookupₛ τs₁ 0 ≡ var w₁) where
  open Defs τ₁ τ₀ τs₀ τs₁ m₀ n₀
  open Typing sτ₁ sτ₀ sτs₀ sτs₁ using (ι-wf)

  λ′ ρ′ : List Nat
  λ′ = pathCh τ₁ ++ pathCh τ₀
  ρ′ = pathCh τs₀ ++ pathCh τs₁

  θ θ₀ : Sub
  θ  = θg Γ a λ′ w s t x ρ′
  θ₀ = colSub τ₀ w s t x τs₀

  -- The nested column substitution.
  θ₁ : Sub
  θ₁ = appCh (τ₁ ,ₛ var w₁ ,ₛ cmC m₀ n₀ [ θ₀ ]tm ,ₛ cpC m₀ n₀ [ θ₀ ]tm ,ₛ W.Col.H m₀ n₀ θ₀) τs₁

  private
    σλ σ₄ : Sub
    σλ = wsub Γ a λ′
    σ₄ = σλ ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x
    Nλ = lenₛ σλ

    lσ : Nλ ≡ L
    lσ = trans (wgo-len Γ (⟨⟩ ,ₛ var a) a λ′) (sym (len-chainFrom (ε ▸ ⋆) 0 M))

    -- The prefix walk, in two halves.
    sgP = segF-split (vfF 1 0) (efF 1 0) (pathCh τ₁) (pathCh τ₀) (wgo-segF Γ (⟨⟩ ,ₛ var a) 0 a λ′ tt refl)

    ev₁ : endOf Γ a (pathCh τ₁) ≡ v₁
    ev₁ = walk-end (walkCh m₁ τ₁ sτ₁ l1 lv1)

    -- The suffix walk, in two halves (indices from Nλ).
    sgS = segF-split (vfF (suc (suc (suc (suc Nλ)))) Nλ) (efF (suc (suc (suc (suc Nλ)))) Nλ) (pathCh τs₀) (pathCh τs₁)
            (wgo-segF Γ σ₄ Nλ w ρ′ (l4 Nλ) (lk4-0 σλ (var w) s t (var x)))

    ew₁ : endOf Γ w (pathCh τs₀) ≡ w₁
    ew₁ = walk-end (walkCh n₀ τs₀ sτs₀ lw lw1)

    scP : ∀ k τ o → Γ ⊢sub τ ∶ chainC k → S.ScSub Nλ (liftChF (vfF 1 0) (efF 1 0) τ o) →
          liftChF (vfF 1 0) (efF 1 0) τ o ∘ θ ≡ liftChF (vfF 1 0) (efF 1 0) τ o ∘ σλ
    scP k τ o _ sc =
      trans (ext-wgo′ σ₄ w ρ′ (S.scSub-suc _ (S.scSub-suc _ (S.scSub-suc _ (S.scSub-suc _ sc)))))
            (trans (S.ext-sub _ (σλ ,ₛ var w ,ₛ s ,ₛ t) (var x) (S.scSub-suc _ (S.scSub-suc _ (S.scSub-suc _ sc))))
            (trans (S.ext-sub _ (σλ ,ₛ var w ,ₛ s) t (S.scSub-suc _ (S.scSub-suc _ sc)))
            (trans (S.ext-sub _ (σλ ,ₛ var w) s (S.scSub-suc _ sc))
                   (S.ext-sub _ σλ (var w) sc))))
      where
      ext-wgo′ : ∀ σ y p → S.ScSub (lenₛ σ) (liftChF (vfF 1 0) (efF 1 0) τ o) →
                 liftChF (vfF 1 0) (efF 1 0) τ o ∘ wgo Γ σ y p ≡ liftChF (vfF 1 0) (efF 1 0) τ o ∘ σ
      ext-wgo′ σ y p sc′ = CaTTExp.RCProc.LemmaGSub.ext-wgo Γ _ σ y p sc′

    ctxC : C₀ M ⊢ctx
    ctxC = subst _⊢ctx (sym (C₀-chainC M)) (CaTTExp.GraphFillerTotal.Chains.chainC-wf M)

    preC = chainIn-from (ε ▸ ⋆) 0 M ctxC refl

    o₀ : k₀ + (k₁ + 0) ≡ M
    o₀ = trans (cong (k₀ +_) (+-zero k₁)) (trans (+-comm k₀ k₁) (sym (∣++∣ (pathCh τ₁) (pathCh τ₀))))
    o₁ : k₁ + 0 ≤ M
    o₁ = subst (_≤ M) (sym (+-zero k₁)) (subst (k₁ ≤_) (sym (∣++∣ (pathCh τ₁) (pathCh τ₀))) (≤-+l′ k₁ k₀))
      where
      ≤-+l′ : ∀ a b → a ≤ a + b
      ≤-+l′ zero    b = z≤n
      ≤-+l′ (suc a) b = s≤s (≤-+l′ a b)
    ≡→≤ : ∀ {a b} → a ≡ b → a ≤ b
    ≡→≤ refl = ≤-refl

    scP₁ : S.ScSub Nλ P₁
    scP₁ = subst (λ n → S.ScSub n P₁) (sym lσ)
             (fst (S.sub-sc closed (Typed.liftChF-ty (vfF 1 0) (efF 1 0) preC m₁ τ₁ 0 sτ₁ o₁)))
    scP₀ : S.ScSub Nλ P₀
    scP₀ = subst (λ n → S.ScSub n P₀) (sym lσ)
             (fst (S.sub-sc closed (Typed.liftChF-ty (vfF 1 0) (efF 1 0) preC m₀ τ₀ (k₁ + 0) sτ₀ (≡→≤ o₀))))

  fP₁ : P₁ ∘ θ ≡ τ₁
  fP₁ = trans (scP m₁ τ₁ 0 sτ₁ scP₁) (liftChF-sub (vfF 1 0) (efF 1 0) m₁ τ₁ 0 sτ₁ l1 (fst sgP))

  private
    fP₀ : P₀ ∘ σλ ≡ τ₀
    fP₀ = liftChF-sub (vfF 1 0) (efF 1 0) m₀ τ₀ (k₁ + 0) sτ₀ l0
            (subst (λ y → SegF (vfF 1 0) (efF 1 0) Γ σλ (k₁ + 0) y (pathCh τ₀)) ev₁ (snd sgP))

    eBι : Bι ∘ θ ≡ τ₀ ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x
    eBι = trans (subst (λ K → (P₀ ,ₛ var K ,ₛ var (suc K) ,ₛ var (suc (suc K)) ,ₛ var (suc (suc (suc K)))) ∘ θ
                              ≡ (P₀ ∘ σλ) ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x) lσ
                       (blk σλ (var w) s t (var x) Γ w ρ′ P₀ scP₀))
                (cong (λ X → X ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x) fP₀)

    eT₀ : T₀ ∘ θ ≡ τs₀
    eT₀ = subst (λ K → liftChF (vfF (suc (suc (suc (suc K)))) K) (efF (suc (suc (suc (suc K)))) K) τs₀ 0 ∘ θ ≡ τs₀) lσ
            (liftChF-sub (vfF (suc (suc (suc (suc Nλ)))) Nλ) (efF (suc (suc (suc (suc Nλ)))) Nλ) n₀ τs₀ 0 sτs₀ lw (fst sgS))

  fι : ι ∘ θ ≡ θ₀
  fι = trans (appCh-∘ Bι T₀ θ) (cong₂ appCh eBι eT₀)

  fT₁ : T₁ ∘ θ ≡ τs₁
  fT₁ = subst (λ K → liftChF (vfF (suc (suc (suc (suc K)))) K) (efF (suc (suc (suc (suc K)))) K) τs₁ (j₀ + 0) ∘ θ ≡ τs₁) lσ
          (liftChF-sub (vfF (suc (suc (suc (suc Nλ)))) Nλ) (efF (suc (suc (suc (suc Nλ)))) Nλ) n₁ τs₁ (j₀ + 0) sτs₁ lw1′
             (subst (λ y → SegF (vfF (suc (suc (suc (suc Nλ)))) Nλ) (efF (suc (suc (suc (suc Nλ)))) Nλ) Γ θ (j₀ + 0) y (pathCh τs₁))
                    ew₁ (snd sgS)))

  fW : lookupₛ θ W₁ ≡ var w₁
  fW = subst (λ K → lookupₛ θ (vfF (suc (suc (suc (suc K)))) K (j₀ + 0)) ≡ var w₁) lσ
         (trans (segF-end (vfF (suc (suc (suc (suc Nλ)))) Nλ) (efF (suc (suc (suc (suc Nλ)))) Nλ) (pathCh τs₀) (fst sgS))
                (cong var ew₁))

  private
    lι : lenₛ ι ≡ len (colCtx m₀ n₀)
    lι = snd (S.sub-sc closed ι-wf)
    eCm : cmC m₀ n₀ [ ι ]tm [ θ ]tm ≡ cmC m₀ n₀ [ θ₀ ]tm
    eCm = trans (S.assoc-tm (cmC m₀ n₀) ι θ (subst (λ n → S.ScTm n (cmC m₀ n₀)) (sym lι) (c⁻-sc m₀ n₀)))
                (cong (cmC m₀ n₀ [_]tm) fι)
    eCp : cpC m₀ n₀ [ ι ]tm [ θ ]tm ≡ cpC m₀ n₀ [ θ₀ ]tm
    eCp = trans (S.assoc-tm (cpC m₀ n₀) ι θ (subst (λ n → S.ScTm n (cpC m₀ n₀)) (sym lι) (c⁺-sc m₀ n₀)))
                (cong (cpC m₀ n₀ [_]tm) fι)

  factor : ρN ∘ θ ≡ θ₁
  factor = trans (appCh-∘ Bρ T₁ θ)
                 (cong₂ appCh (cong₂ _,ₛ_ (cong₂ _,ₛ_ (cong₂ _,ₛ_ (cong₂ _,ₛ_ fP₁ fW) eCm) eCp) (cong (W.Col.H m₀ n₀) fι)) fT₁)
