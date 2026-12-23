------------------------------------------------------------------------
-- Sequentialization of 2-cells (ledger C1d, Theorem A piece A1,
-- step R2 of notes/rc-generator.md stage 3c, revised (S3)).
--
--   seq2 : every 2-cell t : p ⇒ q over a → b, in any context Γ, is
--          Eqv (3-cells both ways) to the term of a generated spine:
--          a vertical composite of low cells and whiskered generators
--          H_{m,n}[θ] (RCProc.Spine, RCProc.WSpine).
--
-- By recursion on the size of t (`sequentialize`):
--   (S1) a 2-variable: RCProc.SeqVar.seqVar, κ ∗ (κ₁ ∗ H_{0,0}[θ] ∗ κ₂) ∗ κ;
--   (S2) a coherence over a context of dimension ≤ 1 (a graph): low;
--   (S3) a coherence over a pasting context Δ of dimension 2: it is an
--        operation (`no2`: a full coherence u ⇛ v would need the 1-cell
--        u to use a 2-variable), Eqv to its sequential form Y[σ]
--        (RCProc.OpSeq); Y is a whisker expression whose leaves are
--        variables of Δ, so the leaves of Y[σ] are entries of σ, smaller
--        than t; their spines are combined by RCProc.WTerm.eval;
--   a coherence over a context of dimension ≥ 3 is never a 2-cell
--   (`src2`, `no2`: ∂⁻Δ then has a variable of dimension ≥ 2, which
--   the 1-cell source u would have to use).
------------------------------------------------------------------------
module CaTTExp.RCProc.Seq where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (tm-ty)
open import CaTTExp.Weakening ∅ cattSide using (lookup-top; lookup-wk)
open import CaTTExp.GraphFillerTotal using (path; ∣_∣; nil; ⋆-var)
open import CaTTExp.GraphFillerTotal.Higher using (Graph)
open import CaTTExp.GraphFillerTotal.Chains
  using (_≤_; z≤n; s≤s; ≤-refl; ≤-step; ≤-trans; _∈_; ∈-++; ∈-++l; ∈-++r; ∈-here; inj₁; inj₂; _⊎_; elem-downFrom)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<; lookup-cases; good)
open import CaTTExp.RCProc.Eg using (vcomp; module EgTm; eg-κ₁-wf; eg-H-wf; eg-κ₂-wf)
open import CaTTExp.RCProc.NestSub using (cmC; cpC)
open import CaTTExp.RCProc.Glue3 using (LowT; LowL; Low; low-coh; low1; low⋆; graph-chain)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv; _⊙_; congRE)
open import CaTTExp.RCProc.Spine
open import CaTTExp.RCProc.WSpine using (Gen; gen; Gens; IsGen; θg-colSub)
open import CaTTExp.RCProc.WTerm
import CaTTExp.RCProc.SeqVar as SV
open import CaTTExp.RCProc.PsChain using (∈-∷)
open import CaTTExp.RCProc.OpSeq using (OpSeq; opSeq)
import CaTTExp.RCProc.Whisker as W

------------------------------------------------------------------------
-- Arithmetic, dimensions, booleans.

private
  ≤-+r : ∀ m k → m ≤ m + k
  ≤-+r zero    k = z≤n
  ≤-+r (suc m) k = s≤s (≤-+r m k)

  ≤-+l : ∀ m k → k ≤ m + k
  ≤-+l zero    k = ≤-refl
  ≤-+l (suc m) k = ≤-step (≤-+l m k)

  ≤-max-l : ∀ a b → a ≤ max a b
  ≤-max-l zero    b       = z≤n
  ≤-max-l (suc a) zero    = ≤-refl
  ≤-max-l (suc a) (suc b) = s≤s (≤-max-l a b)

  ≤-max-r : ∀ a b → b ≤ max a b
  ≤-max-r zero    b       = ≤-refl
  ≤-max-r (suc a) zero    = z≤n
  ≤-max-r (suc a) (suc b) = s≤s (≤-max-r a b)

  max-≤ : ∀ k a b → k ≤ max a b → (k ≤ a) ⊎ (k ≤ b)
  max-≤ zero    a       b       _       = inj₁ z≤n
  max-≤ (suc k) zero    b       h       = inj₂ h
  max-≤ (suc k) (suc a) zero    h       = inj₁ h
  max-≤ (suc k) (suc a) (suc b) (s≤s h) with max-≤ k a b h
  ... | inj₁ q = inj₁ (s≤s q)
  ... | inj₂ q = inj₂ (s≤s q)

  max-lub : ∀ {a b c} → a ≤ c → b ≤ c → max a b ≤ c
  max-lub {zero}  _       h       = h
  max-lub {suc a} {zero}  h _     = h
  max-lub {suc a} {suc b} (s≤s h) (s≤s h′) = s≤s (max-lub h h′)

  <ℕ-false : ∀ {m k} → m ≤ k → (k <ℕ m) ≡ false
  <ℕ-false {zero}  {k}     _       = refl
  <ℕ-false {suc m} {suc k} (s≤s h) = <ℕ-false h

  ¬2≤1 : 2 ≤ 1 → ⊥
  ¬2≤1 (s≤s ())

  ¬3≤1 : 3 ≤ 1 → ⊥
  ¬3≤1 (s≤s ())

  2≤3 : 2 ≤ 3
  2≤3 = s≤s (s≤s z≤n)

  pred-2 : ∀ {n} → 3 ≤ n → 2 ≤ n ∸ 1
  pred-2 (s≤s h) = h

  trich : ∀ n → (n ≤ 1) ⊎ ((n ≡ 2) ⊎ (3 ≤ n))
  trich zero                = inj₁ z≤n
  trich (suc zero)          = inj₁ (s≤s z≤n)
  trich (suc (suc zero))    = inj₂ (inj₁ refl)
  trich (suc (suc (suc n))) = inj₂ (inj₂ (s≤s (s≤s (s≤s z≤n))))

  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt

  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} h = h

  ∨-case : ∀ a {b} → T (a ∨ b) → T a ⊎ T b
  ∨-case true  _ = inj₁ tt
  ∨-case false h = inj₂ h

  ⊆-el : ∀ xs ys {m} → T (⊆? xs ys) → m ∈ xs → m ∈ ys
  ⊆-el []       ys _ ()
  ⊆-el (x ∷ xs) ys {m} h q with ∈-∷ {m} {x} {xs} q
  ... | inj₁ refl = ∧-l {elem x ys} h
  ... | inj₂ r    = ⊆-el xs ys (∧-r {elem x ys} h) r

lookup-dim : ∀ {Γ i A} → lookup Γ i ≡ just A → dim A ≤ dimCtx Γ
lookup-dim {Γ ▸ B} {i} {A} eq with lookup-cases Γ B i eq
... | inj₁ (_ , refl) = ≤-max-l (dim B) (dimCtx Γ)
... | inj₂ (_ , q)    = ≤-trans (lookup-dim {Γ} q) (≤-max-r (dim B) (dimCtx Γ))

-- A context of dimension ≤ 1 is a graph.
graph-dim : ∀ Δ → dimCtx Δ ≤ 1 → Graph Δ
graph-dim Δ h i e = ¬2≤1 (≤-trans (s≤s (s≤s z≤n)) (≤-trans (lookup-dim {Δ} e) h))

dim-shape : ∀ C → 2 ≤ dim C → Σ Ty λ C′ → Σ Tm λ s → Σ Tm λ t → Σ Tm λ u → Σ Tm λ v → C ≡ arr (arr C′ s t) u v
dim-shape ⋆                      ()
dim-shape (arr ⋆ _ _)            (s≤s ())
dim-shape (arr (arr C′ s t) u v) _ = C′ , s , t , u , v , refl

------------------------------------------------------------------------
-- Variables of dimension ≥ 2.

Var2 : Ctx → List Nat → Set
Var2 Δ bnd = Σ Nat λ i → Σ Ty λ C → (i ∈ bnd) × (lookup Δ i ≡ just C) × (2 ≤ dim C)

-- A context of dimension ≥ 2 has one.
var2 : ∀ Δ → 2 ≤ dimCtx Δ → Var2 Δ (varsCtx Δ)
var2 ε ()
var2 (Δ ▸ A) h with max-≤ 2 (dim A) (dimCtx Δ) h
... | inj₁ q = len Δ , A , ∈-here (len Δ) (downFrom (len Δ)) , lookup-top Δ A , q
... | inj₂ q with var2 Δ q
...   | i , C , m , l , d = i , C , elem-downFrom {i} {suc (len Δ)} (≤-step (lookup-< {Δ} l)) , lookup-wk Δ i A l , d

src-mono : ∀ k Γ A B {i} → i ∈ srcVars k Γ → i ∈ srcVars k (Γ ▸ A ▸ B)
src-mono k Γ A B {i} m with k <ℕ suc (dim A)
... | true  = m
... | false = ∈-++l {i} (srcVars k Γ ++ (len Γ ∷ [])) (suc (len Γ) ∷ []) (∈-++l {i} (srcVars k Γ) (len Γ ∷ []) m)

src-last : ∀ k Γ A B → (k <ℕ suc (dim A)) ≡ false → suc (len Γ) ∈ srcVars k (Γ ▸ A ▸ B)
src-last k Γ A B e rewrite e = ∈-++r (srcVars k Γ ++ (len Γ ∷ [])) (suc (len Γ) ∷ []) (∈-here (suc (len Γ)) [])

-- In a pasting context of dimension ≥ 2, the source boundary of each
-- dimension k ≥ 2 has one.
src2 : ∀ {Γ x A} → Γ ⊢ps x ∶ A → ∀ k → 2 ≤ k → (dimCtx Γ ≤ 1) ⊎ Var2 Γ (srcVars k Γ)
src2 pss k hk = inj₁ z≤n
src2 (psd D) k hk = src2 D k hk
src2 (pse {Γ} {x} {A} D) k hk with src2 D k hk
... | inj₂ (i , C , m , l , d) =
  inj₂ (i , C , src-mono k Γ A B m , lookup-wk (Γ ▸ A) i B (lookup-wk Γ i A l) , d)
  where B = arr A (var x) (var (len Γ))
... | inj₁ h = go A (≤-trans (lookup-dim {Γ} (snd (good D))) h)
  where
  go : ∀ A′ → dim A′ ≤ 1 → (dimCtx (Γ ▸ A′ ▸ arr A′ (var x) (var (len Γ))) ≤ 1) ⊎
                            Var2 (Γ ▸ A′ ▸ arr A′ (var x) (var (len Γ))) (srcVars k (Γ ▸ A′ ▸ arr A′ (var x) (var (len Γ))))
  go ⋆           _ = inj₁ (max-lub (s≤s z≤n) (max-lub z≤n h))
  go (arr ⋆ a b) _ = inj₂ (suc (len Γ) , _ , src-last k Γ (arr ⋆ a b) (arr (arr ⋆ a b) (var x) (var (len Γ))) (<ℕ-false hk) ,
                           lookup-top (Γ ▸ arr ⋆ a b) _ , s≤s (s≤s z≤n))
  go (arr (arr _ _ _) _ _) (s≤s ())

-- A 1-cell u : a₀ → b₀ cannot use all of a boundary that has a
-- variable of dimension ≥ 2.
no2 : ∀ {Δ u a₀ b₀ bnd} → Δ ⊢tm u ∶ arr ⋆ a₀ b₀ → T (≈? (fvTmTy u (arr ⋆ a₀ b₀)) bnd) → Var2 Δ bnd → ⊥
no2 {Δ} {u} {a₀} {b₀} {bnd} du eq (i , C , m , l , d) with dim-shape C d
... | C′ , s , t , u′ , v′ , refl =
  Low.unLow (lowL (⊆-el bnd (fvTmTy u A) (∧-r {⊆? (fvTmTy u A) bnd} eq) m)) l
  where
  A = arr ⋆ a₀ b₀
  lowL : LowL Δ (fvTmTy u A)
  lowL {j} h with ∈-++ {j} (fvTm u) (fvTy A) h
  ... | inj₁ r = low1 du refl r
  ... | inj₂ r with tm-ty du
  ...   | arr-wf da db with ∈-++ {j} (fvTm a₀) (fvTm b₀) r
  ...     | inj₁ r′ = low⋆ da refl r′
  ...     | inj₂ r′ = low⋆ db refl r′

------------------------------------------------------------------------
-- (S1) A 2-variable.

module VarSp {Γ a b p q i} (da : Γ ⊢tm var a ∶ ⋆) (dx : Γ ⊢tm var i ∶ arr (arr ⋆ (var a) (var b)) p q) where
  open EgTm Γ a [] b p q i [] b (path p) (path q) using (A; Bs; Bt; κ₁; κ₂; Hθ; c⁻θ; c⁺θ)

  private
    dκ₁ = eg-κ₁-wf da nil dx nil refl refl
    dH  = eg-H-wf  da nil dx nil refl refl
    dκ₂ = eg-κ₂-wf da nil dx nil refl refl
    κs = SV.κs da dx refl refl
    κt = SV.κt da dx refl refl
    dκs = SV.dκs da dx refl refl
    dκt = SV.dκt da dx refl refl

    g : Gen Γ a b
    g = gen da nil dx nil

    isG : IsGen Γ a b c⁻θ Hθ c⁺θ
    isG = g , cong (cmC 0 0 [_]tm) e′ , cong (W.Col.H 0 0) e′ , cong (cpC 0 0 [_]tm) e′
      where e′ = θg-colSub Γ a [] b p q i []

    Sg : Spine {Γ} {var a} {var b} Bs Bt
    Sg = step κ₁ dκ₁ (low-coh dκ₁ (graph-chain ∣ path Bs ∣)) Hθ dH
              (end κ₂ dκ₂ (low-coh dκ₂ (graph-chain ∣ path c⁺θ ∣)))

    Ss Sr : Spine {Γ} {var a} {var b} _ _
    Ss = end κs dκs (low-coh dκs (graph-chain ∣ path p ∣))
    Sr = app Sg (end κt dκt (low-coh dκt (graph-chain ∣ path Bt ∣)))

  varSp : SpOf Γ a b p q (var i)
  varSp = app Ss Sr ,
          app-gens Ss Sr tt (app-gens Sg (end κt dκt (low-coh dκt (graph-chain ∣ path Bt ∣))) (isG , tt) tt) ,
          (SV.seqVar da dx refl refl ⊙
           (congRE dκs (app-nf Sg (end κt dκt (low-coh dκt (graph-chain ∣ path Bt ∣)))) ⊙
            app-nf Ss Sr))

------------------------------------------------------------------------
-- The recursion.

size  : Tm → Nat
sizeS : Sub → Nat
size (var _)     = 0
size (coh _ _ σ) = suc (sizeS σ)
size (cst _)     = 0
sizeS ⟨⟩       = 0
sizeS (σ ,ₛ t) = size t + sizeS σ

size-lk : ∀ σ i → size (lookupₛ σ i) ≤ sizeS σ
size-lk ⟨⟩       i = z≤n
size-lk (σ ,ₛ t) i with i ==ℕ lenₛ σ
... | true  = ≤-+r (size t) (sizeS σ)
... | false = ≤-trans (size-lk σ i) (≤-+l (size t) (sizeS σ))

private
  reE : ∀ {Γ x y a b p q X Y} → x ≡ var a → y ≡ var b →
        Eqv Γ (arr (arr ⋆ x y) p q) X Y → Eqv Γ (arr (arr ⋆ (var a) (var b)) p q) X Y
  reE refl refl E = E

  obj : ∀ {Γ a b p q t} → Γ ⊢tm t ∶ arr (arr ⋆ (var a) (var b)) p q → Γ ⊢tm var a ∶ ⋆
  obj d with tm-ty d
  ... | arr-wf dp _ with tm-ty dp
  ...   | arr-wf da _ = da

sequentialize : ∀ n {Γ t B x y p q a b} → size t ≤ n → Γ ⊢tm t ∶ B →
                B ≡ arr (arr ⋆ x y) p q → x ≡ var a → y ≡ var b → SpOf Γ a b p q t
sequentialize n _ d@(var-wf _ _) refl refl refl = VarSp.varSp (obj d) d
sequentialize n _ (cst-wf {()} _ _) _ _ _
sequentialize zero () (coh-wf _ _ _ _ _) _ _ _
sequentialize (suc n) _ (coh-wf {A = ⋆} _ _ _ _ _) () _ _
sequentialize (suc n) _ (coh-wf {A = arr (arr _ _ _) _ _} _ _ _ _ _) () _ _
sequentialize (suc n) {Γ} {a = a} {b} (s≤s hs)
              d@(coh-wf {Δ} {arr ⋆ a₀ b₀} {u} {v} {σ} pΔ@(ps D) wΔ dB@(arr-wf du _) sd sσ) refl ex ey
  with trich (dimCtx Δ) | ∨-case (isCoh Δ (arr ⋆ a₀ b₀) u v) sd
... | inj₁ h          | _ = eval (kap d (graph-dim Δ h)) tt ex ey
... | inj₂ (inj₁ e2)  | inj₁ ch =
  ⊥-elim (no2 {bnd = varsCtx Δ} du (∧-l {≈? (fvTmTy u (arr ⋆ a₀ b₀)) (varsCtx Δ)} ch) (var2 Δ (subst (2 ≤_) (sym e2) ≤-refl)))
... | inj₂ (inj₂ h3)  | inj₁ ch =
  ⊥-elim (no2 {bnd = varsCtx Δ} du (∧-l {≈? (fvTmTy u (arr ⋆ a₀ b₀)) (varsCtx Δ)} ch) (var2 Δ (≤-trans 2≤3 h3)))
... | inj₂ (inj₂ h3)  | inj₂ op with src2 D (dimCtx Δ ∸ 1) (pred-2 h3)
...   | inj₁ h1 = ⊥-elim (¬3≤1 (≤-trans h3 h1))
...   | inj₂ v2 = ⊥-elim (no2 {bnd = ∂⁻ Δ} du (∧-l {≈? (fvTmTy u (arr ⋆ a₀ b₀)) (∂⁻ Δ)} op) v2)
sequentialize (suc n) {Γ} {a = a} {b} (s≤s hs)
              (coh-wf {Δ} {arr ⋆ a₀ b₀} {u} {v} {σ} pΔ wΔ dB sd sσ) refl ex ey
  | inj₂ (inj₁ e2)  | inj₂ op = opCase (opSeq pΔ wΔ dB op e2)
  where
  ih : ∀ {α x′ y′ p′ q′} → Δ ⊢tm var α ∶ arr (arr ⋆ x′ y′) p′ q′ →
       ∀ a′ b′ → x′ [ σ ]tm ≡ var a′ → y′ [ σ ]tm ≡ var b′ →
       SpOf Γ a′ b′ (p′ [ σ ]tm) (q′ [ σ ]tm) (lookupₛ σ α)
  ih {α} dα a′ b′ e₁ e₂ = sequentialize n (≤-trans (size-lk σ α) hs) (S.tm[] closed dα sσ) refl e₁ e₂

  opCase : OpSeq Δ a₀ b₀ u v → SpOf Γ a b (u [ σ ]tm) (v [ σ ]tm) (coh Δ (arr (arr ⋆ a₀ b₀) u v) σ)
  opCase O with eval (wt-sub (OpSeq.wY O) sσ) (leafOK-subV (OpSeq.wY O) (OpSeq.vY O) sσ ih) ex ey
  ... | S , gs , E = S , gs , (reE ex ey (OpSeq.eqv O sσ) ⊙ E)

-- Every 2-cell, its 0-cells being variables.
seq2 : ∀ {Γ t x y p q} → Γ ⊢tm t ∶ arr (arr ⋆ x y) p q →
       Σ Nat λ a → Σ Nat λ b → (x ≡ var a) × (y ≡ var b) × SpOf Γ a b p q t
seq2 {t = t} d with tm-ty d
... | arr-wf dp _ with tm-ty dp
...   | arr-wf dx dy with ⋆-var dx refl | ⋆-var dy refl
...     | a , refl | b , refl = a , b , refl , refl , sequentialize (size t) ≤-refl d refl refl refl
