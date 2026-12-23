------------------------------------------------------------------------
-- Strict top chains of generated spines (ledger C1d, Theorem A piece
-- A2).
--
--   hd-top    : a whiskered generator H_{m,n}[θ_g] has top chain the
--               single 2-variable x of g;
--   topT-low  : a low term of dimension ≥ 2 (all its free variables of
--               dimension ≤ 1) has empty top chain;
--   topNF     : so the top chain of nf S, for a generated spine S, is
--               the bag of the 2-variables of its generators (`xsOf`);
--   seq-top   : in a context with no 3-variables, a 2-cell t Eqv to
--               nf S has the same strict top chain as nf S
--               (RCProc.StrictFree.top3), hence that bag.
--
-- With RCProc.Seq.seq2 this computes, for every 2-cell t, a list of
-- whiskered generators whose 2-variables are exactly top ⟦t⟧ as a bag.
------------------------------------------------------------------------
module CaTTExp.RCProc.StrictGen where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Weakening ∅ cattSide using (lookup-top)
open import CaTTExp.GraphFillerTotal.Chains using (_≤_; z≤n; s≤s; ≤-refl; chainC; vtx; ∈-here; ∈-++l; ∈-++r)
open import CaTTExp.GraphFillerTotal using (∣_∣; Walk)
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.Dim ∅ closed using (dim-[])
open import CaTTExp.Strict.PsFacts ∅ using (tup; sel; Wb; dimv; dimM; Below-downFrom; sel-ext; ==-refl; <→≢; n<suc)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η)
open import CaTTExp.PsRaise using (Raised)
open import CaTTExp.RCProc.Column using (colCtx; chainFrom; C₀; e₀; C₀-chainC; leaves; flagAt)
open import CaTTExp.PsRaiseCongr using (A^; c⁻; c⁺)

open import CaTTExp.RCProc.ColSub using (colSub; appCh)
import CaTTExp.RCProc.Whisker as W
open import CaTTExp.RCProc.StrictTop using (topT; topAt; cmT; top-eq)
open import CaTTExp.RCProc.TwoPathCtx using (tups)
open import CaTTExp.RCProc.Glue3 using (LowT; LowL; Low)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv)
open import CaTTExp.RCProc.Spine
open import CaTTExp.RCProc.WSpine using (Gen; Gens; wsub-wf)
open import CaTTExp.RCProc.StrictFree using (module Cx)

------------------------------------------------------------------------
-- Arithmetic.

private
  lt-suc : ∀ v n → T (v <ℕ n) → T (v <ℕ suc n)
  lt-suc zero    (suc n) _ = tt
  lt-suc (suc v) (suc n) p = lt-suc v n p

  ==-sound′ : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
  ==-sound′ m n e = ==ℕ-sound m n (subst T (sym e) tt)

  true≢false : true ≡ false → ⊥
  true≢false ()

------------------------------------------------------------------------
-- The top-dimensional variables of the column context.

Wb-snoc : ∀ Γ B k → Wb (Γ ▸ B) k ≡ (if dim B ==ℕ k then tup (len Γ) ∷ [] else []) ++ Wb Γ k
Wb-snoc Γ B k rewrite ==-refl (len Γ) | sel-ext Γ B k (downFrom (len Γ)) (Below-downFrom (len Γ)) with dim B ==ℕ k
... | true  = refl
... | false = refl

chain-Wb : ∀ Γ x n → Wb (chainFrom Γ x n) 2 ≡ Wb Γ 2
chain-Wb Γ x zero    = refl
chain-Wb Γ x (suc n) =
  trans (chain-Wb (Γ ▸ ⋆ ▸ arr ⋆ (var x) (var (len Γ))) (len Γ) n)
        (trans (Wb-snoc (Γ ▸ ⋆) (arr ⋆ (var x) (var (len Γ))) 2) (Wb-snoc Γ ⋆ 2))

raised-Wb : ∀ Δ x → Wb (Raised Δ x ⋆) 2 ≡ tup (suc (suc (suc (len Δ)))) ∷ Wb Δ 2
raised-Wb Δ x =
  trans (Wb-snoc (Δ ▸ ⋆ ▸ F ▸ F) (arr F (var (suc (len Δ))) (var (suc (suc (len Δ))))) 2)
        (cong (tup (suc (suc (suc (len Δ)))) ∷_)
              (trans (Wb-snoc (Δ ▸ ⋆ ▸ F) F 2) (trans (Wb-snoc (Δ ▸ ⋆) F 2) (Wb-snoc Δ ⋆ 2))))
  where F = arr ⋆ (var x) (var (len Δ))

col-Wb : ∀ m n → Wb (colCtx m n) 2 ≡ tup (suc (suc (suc (len (C₀ m))))) ∷ []
col-Wb m n =
  trans (chain-Wb (Raised (C₀ m) (e₀ m) ⋆) (len (C₀ m)) n)
        (trans (raised-Wb (C₀ m) (e₀ m)) (cong (tup (suc (suc (suc (len (C₀ m))))) ∷_) (chain-Wb (ε ▸ ⋆) 0 m)))

private
  m1 : ∀ {d} → d ≤ 1 → max 1 (max 0 d) ≤ 1
  m1 z≤n       = s≤s z≤n
  m1 (s≤s z≤n) = s≤s z≤n

  m2 : ∀ {d} → d ≤ 1 → max 2 (max 1 (max 1 (max 0 d))) ≡ 2
  m2 z≤n       = refl
  m2 (s≤s z≤n) = refl

chain-dim1 : ∀ Γ x n → dimCtx Γ ≤ 1 → dimCtx (chainFrom Γ x n) ≤ 1
chain-dim1 Γ x zero    h = h
chain-dim1 Γ x (suc n) h = chain-dim1 _ _ n (m1 h)

chain-dim2 : ∀ Γ x n → dimCtx Γ ≡ 2 → dimCtx (chainFrom Γ x n) ≡ 2
chain-dim2 Γ x zero    e = e
chain-dim2 Γ x (suc n) e = chain-dim2 _ _ n (cong (λ d → max 1 (max 0 d)) e)

col-dim : ∀ m n → dimCtx (colCtx m n) ≡ 2
col-dim m n = chain-dim2 _ _ n (m2 (chain-dim1 (ε ▸ ⋆) 0 m z≤n))

------------------------------------------------------------------------
-- topAt along column substitutions.

topAt-skip : ∀ σ t v → T (v <ℕ lenₛ σ) → topAt (σ ,ₛ t) v ≡ topAt σ v
topAt-skip σ t v p rewrite <→≢ v (lenₛ σ) p = refl

private
  len-appCh : ∀ σ τ v → T (v <ℕ lenₛ σ) → T (v <ℕ lenₛ (appCh σ τ))
  len-appCh σ ⟨⟩              v p = p
  len-appCh σ (⟨⟩ ,ₛ _)       v p = p
  len-appCh σ (τ ,ₛ a ,ₛ b)   v p = lt-suc v _ (lt-suc v _ (len-appCh σ τ v p))

topAt-appCh : ∀ σ τ v → T (v <ℕ lenₛ σ) → topAt (appCh σ τ) v ≡ topAt σ v
topAt-appCh σ ⟨⟩            v p = refl
topAt-appCh σ (⟨⟩ ,ₛ _)     v p = refl
topAt-appCh σ (τ ,ₛ a ,ₛ b) v p =
  trans (topAt-skip (appCh σ τ ,ₛ a) b v (lt-suc v _ (len-appCh σ τ v p)))
        (trans (topAt-skip (appCh σ τ) a v (len-appCh σ τ v p)) (topAt-appCh σ τ v p))

top-x : ∀ τ w s t x τs → topAt (colSub τ w s t x τs) (suc (suc (suc (lenₛ τ)))) ≡ tup x ∷ []
top-x τ w s t x τs =
  trans (topAt-appCh (τ ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x) τs _ (n<suc (suc (suc (suc (lenₛ τ))))))
        hit
  where
  hit : topAt (τ ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x) (suc (suc (suc (lenₛ τ)))) ≡ tup x ∷ []
  hit rewrite ==-refl (lenₛ τ) = refl

------------------------------------------------------------------------
-- The top chain of a coherence of the top dimension.

topT-coh : ∀ Δ A a b σ → suc (dim A) ≡ dimCtx Δ → topT (coh Δ (arr A a b) σ) ≡ cmT σ (Wb Δ (dimCtx Δ))
topT-coh Δ A a b σ e with suc (dim A) ==ℕ dimCtx Δ in q
... | true  = refl
... | false = ⊥-elim (true≢false (trans (sym (subst (λ k → (suc (dim A) ==ℕ k) ≡ true) e (==-refl (suc (dim A))))) q))

-- A whiskered generator.
hd-top : ∀ {Γ a b} (g : Gen Γ a b) → topT (Gen.hd g) ≡ tup (Gen.x g) ∷ []
hd-top {Γ} {a} g =
  trans step1
  (trans (cong (λ Δ → cmT θ (Wb Δ (dimCtx Δ))) (W.Col.R≡ m n))
  (trans (cong (λ k → cmT θ (Wb (colCtx m n) k)) (col-dim m n))
  (trans (cong (cmT θ) (col-Wb m n))
  (trans (++-[]L (topAt θ (suc (suc (suc (len (C₀ m)))))))
  (trans (cong (λ k → topAt θ (suc (suc (suc k)))) (sym ℓ))
         (top-x wsub′ (Gen.w g) (Gen.s g) (Gen.t g) (Gen.x g) (CaTTExp.GraphFillerTotal.wsub Γ (Gen.w g) (Gen.rp g))))))))
  where
  open Gen g using (m; n; θ; da; wl)
  wsub′ = CaTTExp.GraphFillerTotal.wsub Γ a (Gen.lp g)
  step1 : topT (Gen.hd g) ≡ cmT θ (Wb (W.Col.R m n) (dimCtx (W.Col.R m n)))
  step1 = topT-coh (W.Col.R m n) (A^ (flagAt m) (node []) (leaves (m + n)) ⋆ (var 0) (var (vtx (suc (m + n)))))
            (c⁻ (flagAt m) (node []) (leaves (m + n)) ⋆ (var 0) (var (vtx (suc (m + n)))))
            (c⁺ (flagAt m) (node []) (leaves (m + n)) ⋆ (var 0) (var (vtx (suc (m + n))))) θ (sym (trans (cong dimCtx (W.Col.R≡ m n)) (col-dim m n)))
  ℓ : lenₛ wsub′ ≡ len (C₀ m)
  ℓ = trans (snd (Sb.sub-sc closed (wsub-wf da wl))) (sym (cong len (C₀-chainC m)))

------------------------------------------------------------------------
-- Low terms of dimension ≥ 2 have empty top chain.

private
  lk-skip : ∀ Δ A v → (v ==ℕ len Δ) ≡ false → lookup (Δ ▸ A) v ≡ lookup Δ v
  lk-skip Δ A v e rewrite e = refl

  lk-hit : ∀ Δ A → dimv (Δ ▸ A) (len Δ) ≡ dim A
  lk-hit Δ A = cong dimM (lookup-top Δ A)

  ≤-trans′ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans′ z≤n     _       = z≤n
  ≤-trans′ (s≤s p) (s≤s q) = s≤s (≤-trans′ p q)

  cmT-low : ∀ σ Δ k vs → 2 ≤ k → (∀ v → 2 ≤ dimv Δ v → topAt σ v ≡ []) → cmT σ (sel Δ k vs) ≡ []
  cmT-low σ Δ k []       hk h = refl
  cmT-low σ Δ k (v ∷ vs) hk h with dimv Δ v ==ℕ k in q
  ... | true  rewrite h v (subst (2 ≤_) (sym (==-sound′ _ _ q)) hk) = cmT-low σ Δ k vs hk h
  ... | false = cmT-low σ Δ k vs hk h

mutual
  topT-low : ∀ {Γ t B} → Γ ⊢tm t ∶ B → LowT Γ t → 2 ≤ dim B → topT t ≡ []
  topT-low {Γ} (var-wf {i} {B} _ l) lo hB = ⊥-elim (shape B hB (λ e → Low.unLow (lo (∈-here i [])) (trans l e)))
    where
    shape : ∀ B → 2 ≤ dim B → (∀ {A s t u v} → just B ≡ just (arr (arr A s t) u v) → ⊥) → ⊥
    shape (arr (arr A s t) u v) _ k = k refl
    shape ⋆ () _
    shape (arr ⋆ _ _) (s≤s ()) _
  topT-low (coh-wf {Δ} {A} {a} {b} {σ} _ _ _ _ s) lo hB with suc (dim A) ==ℕ dimCtx Δ in q
  ... | false = refl
  ... | true  = cmT-low σ Δ (dimCtx Δ) (downFrom (len Δ))
                  (subst (2 ≤_) (==-sound′ _ _ q) (subst (λ k → 2 ≤ suc k) (dim-[] A σ) hB))
                  (topAt-low s lo)
  topT-low (cst-wf {()} _ _) _ _

  topAt-low : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → LowL Γ (fvSub σ) → ∀ v → 2 ≤ dimv Δ v → topAt σ v ≡ []
  topAt-low (⟨⟩-wf _) lo v _ = refl
  topAt-low {Γ} {σ ,ₛ t} {Δ ▸ A} (,-wf s d) lo v hv with v ==ℕ lenₛ σ in q
  ... | true  = topT-low d (λ {j} m → lo (∈-++r {j} (fvSub σ) (fvTm t) m))
                  (subst (2 ≤_) (sym (dim-[] A σ)) (subst (2 ≤_) (lk-hit Δ A) (subst (λ k → 2 ≤ dimv (Δ ▸ A) k) ev hv)))
    where
    ev : v ≡ len Δ
    ev = trans (==-sound′ _ _ q) (snd (Sb.sub-sc closed s))
  ... | false = topAt-low s (λ {j} m → lo (∈-++l {j} (fvSub σ) (fvTm t) m)) v
                  (subst (2 ≤_) (cong dimM (lk-skip Δ A v (subst (λ n → (v ==ℕ n) ≡ false) (snd (Sb.sub-sc closed s)) q))) hv)

------------------------------------------------------------------------
-- Generated spines.

-- The generators of a generated spine, in order.
gensOf : ∀ {Γ a b p q} (S : Spine {Γ} {var a} {var b} p q) → Gens S → List (Gen Γ a b)
gensOf (end _ _ _)            _              = []
gensOf (step _ _ _ _ _ S) ((g , _) , gs) = g ∷ gensOf S gs

xsOf : ∀ {Γ a b} → List (Gen Γ a b) → List Nat
xsOf []       = []
xsOf (g ∷ gs) = Gen.x g ∷ xsOf gs

topNF : ∀ {Γ a b p q} (S : Spine {Γ} {var a} {var b} p q) (gs : Gens S) → topT (nf S) ≈ tups (xsOf (gensOf S gs))
topNF (end L dL lL) _ = ≡→≈ (topT-low dL lL (s≤s (s≤s z≤n)))
topNF (step L dL lL h dh S) ((g , _ , refl , _) , gs)
  rewrite topT-low dL lL (s≤s (s≤s z≤n)) | hd-top g | ++-[]L (topT (nf S) ++ (tup (Gen.x g) ∷ [])) =
  ≈-trans (++-comm (topT (nf S)) (tup (Gen.x g) ∷ [])) (++-cong (≈-refl {tup (Gen.x g) ∷ []}) (topNF S gs))

-- A 2-cell Eqv to nf S, in a context with no 3-variables.
seq-top : ∀ {Γ t a b p q} → Γ ⊢ctx → Cx.NoDim3 Γ →
          (S : Spine {Γ} {var a} {var b} p q) (gs : Gens S) →
          Eqv Γ (arr (arr ⋆ (var a) (var b)) p q) t (nf S) →
          top (⟦ t ⟧ (η Γ)) ≈ tups (xsOf (gensOf S gs))
seq-top {Γ} wΓ no S gs ((c , dc) , _) =
  ≈-trans (Cx.top3 Γ no wΓ dc refl) (≈-trans (≡→≈ (top-eq (nf-wf S))) (topNF S gs))
