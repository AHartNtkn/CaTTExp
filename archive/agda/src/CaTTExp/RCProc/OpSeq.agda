------------------------------------------------------------------------
-- A 2-dimensional operation is Eqv to its sequential form (ledger
-- C1d, Theorem A piece A1, step R3 of notes/rc-generator.md stage 3c).
--
-- Let Δ ⊢ps have dimension 2 and u ⇛ v : x₀ → x₁ be an operation over
-- Δ (u uses exactly ∂⁻Δ, v exactly ∂⁺Δ). Then x₀ is the first object
-- 0, x₁ the last object x, and with Z : P ⇒ Q the sequential whisker
-- expression of Δ (RCProc.SeqPs),
--
--   path u ≡ path P   and   path v ≡ path Q
--
-- (both are forward walks 0 ⇝ x through the same edges, RCProc.PsChain
-- `walk-eq`), so the chain fillers κ⁻ : u ⇒ P and κ⁺ : Q ⇒ v exist, and
-- Y = κ⁻ ∗₁ (Z ∗₁ κ⁺) : u ⇒ v is a whisker expression over Δ that uses
-- every variable of Δ. So is coh Δ (u ⇛ v) id, and RCProc.FullE gives
--
--   opSeq : coh Δ (u ⇛ v) σ ⇄ Y[σ]   along every Γ ⊢ σ : Δ.
------------------------------------------------------------------------
module CaTTExp.RCProc.OpSeq where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (tm-ty; idS; id-wf; id-ty; lookup-renS; lenₛ-renS)
open import CaTTExp.DerivedBoundary using (idS∘)
open import CaTTExp.GraphFillerTotal using (Walk; nil; cons; path; walk; walk-end; fill₁; total; ⋆-var; lookup-fv)
open import CaTTExp.GraphFillerTotal.Chains
  using (_≤_; z≤n; s≤s; _<_; ≤-refl; _∈_; ∈-++; ∈-++l; ∈-++r; inj₁; inj₂; _⊎_; <→T)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue3 using (graph-chain)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv)
open import CaTTExp.RCProc.FullE using (fullE)
open import CaTTExp.RCProc.LemmaGCoh using (full-intro)
open import CaTTExp.RCProc.WTerm
open import CaTTExp.RCProc.SeqPs
open import CaTTExp.RCProc.PsChain
open import CaTTExp.RCProc.PsChainSt using (C0; sv; tv)

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt

  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} h = h

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} h = h

  ⊆-el : ∀ xs ys {m} → T (⊆? xs ys) → m ∈ xs → m ∈ ys
  ⊆-el []       ys h ()
  ⊆-el (x ∷ xs) ys {m} h q with ∈-∷ {m} {x} {xs} q
  ... | inj₁ refl = ∧-l {elem x ys} h
  ... | inj₂ r    = ⊆-el xs ys (∧-r {elem x ys} h) r

  max-lt : ∀ a b k → T (max a b <ℕ k) → T (a <ℕ k) × T (b <ℕ k)
  max-lt a       b       zero    ()
  max-lt zero    b       (suc k) h = tt , h
  max-lt (suc a) zero    (suc k) h = h , tt
  max-lt (suc a) (suc b) (suc k) h = max-lt a b k h

  ≤0 : ∀ {n} → n ≤ 0 → n ≡ 0
  ≤0 z≤n = refl

  walk-edge : ∀ {Γ s p t e} → Walk Γ s p t → e ∈ p → Σ Nat λ a → Σ Nat λ b → Edge Γ e a b
  walk-edge nil ()
  walk-edge {e = e} (cons {x = x} {z = z} {e = e₀} {p = p} le w) h with ∈-∷ {e} {e₀} {p} h
  ... | inj₁ refl = x , z , le
  ... | inj₂ q    = walk-edge w q

  obj-lk : ∀ {Γ s} → Γ ⊢tm var s ∶ ⋆ → lookup Γ s ≡ just ⋆
  obj-lk (var-wf _ l) = l

  edge-not-obj : ∀ {Γ e a b} → Edge Γ e a b → lookup Γ e ≡ just ⋆ → ⊥
  edge-not-obj le l with trans (sym le) l
  ... | ()

  ends : ∀ {Γ s s′ t t′} p → Walk Γ s p t → Walk Γ s′ p t′ → ((s ≡ t) × (s′ ≡ t′)) ⊎ ((s ≡ s′) × (t ≡ t′))
  ends []      nil nil = inj₁ (refl , refl)
  ends {Γ} (e ∷ p) w@(cons le _) w′@(cons le′ _) =
    inj₂ (fst (edge-inj {Γ} {e} le le′) , trans (sym (walk-end w)) (walk-end w′))

dim2 : ∀ Γ → T (dimCtx Γ <ℕ 3) → Dim2 Γ
dim2 ε       _ = tt
dim2 (Γ ▸ A) h = fst (max-lt (dim A) (dimCtx Γ) 3 h) , dim2 Γ (snd (max-lt (dim A) (dimCtx Γ) 3 h))

------------------------------------------------------------------------
-- One side: a 1-cell using exactly the boundary entries bnd is the walk q.

side : ∀ {Δ x q bnd s t w} → Incr Δ → (∀ v → lookup Δ v ≡ just ⋆ → v ≤ x) → Walk Δ 0 q x →
       (∀ {e} → e ∈ q → e ∈ bnd) → (∀ {e a b} → e ∈ bnd → Edge Δ e a b → e ∈ q) →
       Δ ⊢tm w ∶ arr ⋆ (var s) (var t) → T (≈? (fvTmTy w (arr ⋆ (var s) (var t))) bnd) →
       (s ≡ 0) × (t ≡ x) × (path w ≡ q)
side {Δ} {x} {q} {bnd} {s} {t} {w} inc obj wq q⊆ ⊆q dw eqb = es , et , eqp
  where
  open Forward {Δ} inc
  A = arr ⋆ (var s) (var t)
  ww : Walk Δ s (path w) t
  ww = walk w dw refl

  objs : (lookup Δ s ≡ just ⋆) × (lookup Δ t ≡ just ⋆)
  objs with tm-ty dw
  ... | arr-wf ds dt = obj-lk ds , obj-lk dt

  inc₁ : ∀ {e} → e ∈ path w → e ∈ q
  inc₁ {e} h with walk-edge ww h
  ... | _ , _ , le = ⊆q (⊆-el (fvTmTy w A) bnd (∧-l {⊆? (fvTmTy w A) bnd} eqb)
                           (∈-++l {e} (fvTm w) (fvTy A) (path-fv w h))) le

  inc₂ : ∀ {e} → e ∈ q → e ∈ path w
  inc₂ {e} h with walk-edge wq h
  ... | _ , _ , le with ∈-++ {e} (fvTm w) (fvTy A) (⊆-el bnd (fvTmTy w A) (∧-r {⊆? (fvTmTy w A) bnd} eqb) (q⊆ h))
  ...   | inj₁ r = fv-path w dw le r
  ...   | inj₂ r with ∈-∷ {e} {s} {t ∷ []} r
  ...     | inj₁ refl = ⊥-elim (edge-not-obj {Δ} {e} le (fst objs))
  ...     | inj₂ r′ with ∈-∷ {e} {t} {[]} r′
  ...       | inj₁ refl = ⊥-elim (edge-not-obj {Δ} {e} le (snd objs))
  ...       | inj₂ ()

  eqp : path w ≡ q
  eqp = walk-eq ww wq inc₁ inc₂

  e₂ : ((s ≡ t) × (0 ≡ x)) ⊎ ((s ≡ 0) × (t ≡ x))
  e₂ = ends q (subst (λ r → Walk Δ s r t) eqp ww) wq

  es : s ≡ 0
  es with e₂
  ... | inj₂ (r , _)    = r
  ... | inj₁ (_ , refl) = ≤0 (obj s (fst objs))

  et : t ≡ x
  et with e₂
  ... | inj₂ (_ , r)    = r
  ... | inj₁ (r , refl) = trans (sym r) (≤0 (obj s (fst objs)))

------------------------------------------------------------------------
-- The theorem.

record OpSeq (Δ : Ctx) (a b u v : Tm) : Set where
  field
    {x} : Nat
    Y   : Tm
    ea  : a ≡ var 0
    eb  : b ≡ var x
    wY  : WT Δ a b u v Y
    vY  : VarLeaves wY
    eqv : ∀ {Γ σ} → Γ ⊢sub σ ∶ Δ →
          Eqv Γ ((arr (arr ⋆ a b) u v) [ σ ]ty) (coh Δ (arr (arr ⋆ a b) u v) σ) (Y [ σ ]tm)

opSeq : ∀ {Δ a b u v} → Δ ⊢ps → Δ ⊢ctx → Δ ⊢ty arr (arr ⋆ a b) u v → T (isOp Δ (arr ⋆ a b) u v) →
        dimCtx Δ ≡ 2 → OpSeq Δ a b u v
opSeq {Δ} {a} {b} {u} {v} pΔ@(ps {x = x} D) w dB@(arr-wf du dv) op d2 with tm-ty du
... | arr-wf da db with ⋆-var da refl | ⋆-var db refl
...   | s , refl | t , refl with st D w (dim2 Δ (subst (λ k → T (k <ℕ 3)) (sym d2) tt))
...     | s0 {P = P} {Q} {Z} tZ vZ cv C = go (side {bnd = sv Δ} C.inc C.obj C.wP C.P⊆ (λ {e} → C.⊆P {e}) du op⁻)
                                         (side {bnd = tv Δ} C.inc C.obj C.wQ C.Q⊆ (λ {e} → C.⊆Q {e}) dv op⁺)
  where
  module C = C0 C
  A = arr ⋆ (var s) (var t)

  op⁻ : T (≈? (fvTmTy u A) (sv Δ))
  op⁻ = subst (λ k → T (≈? (fvTmTy u A) (srcVars (k ∸ 1) Δ))) d2 (∧-l {≈? (fvTmTy u A) (∂⁻ Δ)} op)

  op⁺ : T (≈? (fvTmTy v A) (tv Δ))
  op⁺ = subst (λ k → T (≈? (fvTmTy v A) (tgtVars (k ∸ 1) Δ))) d2 (∧-r {≈? (fvTmTy u A) (∂⁻ Δ)} op)

  go : (s ≡ 0) × (t ≡ x) × (path u ≡ path P) → (s ≡ 0) × (t ≡ x) × (path v ≡ path Q) → OpSeq Δ (var s) (var t) u v
  go (refl , refl , pu) (_ , _ , pv) = record { Y = Y ; ea = refl ; eb = refl ; wY = wY ; vY = tt , vZ , tt ; eqv = eqv }
    where
    n = len Δ
    A′ = arr ⋆ (var 0) (var x)
    dPQ : (Δ ⊢tm P ∶ A′) × (Δ ⊢tm Q ∶ A′)
    dPQ with tm-ty (wt-wf tZ)
    ... | arr-wf d₁ d₂ = d₁ , d₂
    κ⁻ κ⁺ Y : Tm
    κ⁻ = fill₁ Δ u P A′
    κ⁺ = fill₁ Δ Q v A′
    Y  = vcomp A′ u P v κ⁻ (vcomp A′ P Q v Z κ⁺)
    dκ⁻ = total du (fst dPQ) pu
    dκ⁺ = total (snd dPQ) dv (sym pv)
    wY : WT Δ (var 0) (var x) u v Y
    wY = vc (kap dκ⁻ (graph-chain ∣ path u ∣)) (vc tZ (kap dκ⁺ (graph-chain ∣ path Q ∣)))
      where open import CaTTExp.GraphFillerTotal using (∣_∣)

    B = arr A′ u v
    c₀ = coh Δ B (idS n)

    dc₀ : Δ ⊢tm c₀ ∶ B
    dc₀ = subst (Δ ⊢tm c₀ ∶_) (id-ty n B (S.ty-sc closed dB))
                (coh-wf pΔ w dB (∨-r {isCoh Δ A′ u v} op) (id-wf w))

    full₀ = full-intro dc₀ λ i h →
      ∈-++l {i} (fvTm c₀) (fvTy B)
        (lookup-fv (idS n) i (subst (i <_) (sym (lenₛ-renS n (λ j → j))) h) (lookup-renS n (λ j → j) i (<→T h)))

    fullY = full-intro (wt-wf wY) λ i h →
      ∈-++l {i} (fvTm Y) (fvTy B)
        (in-vcY {A′} {u} {P} {v} {κ⁻} {vcomp A′ P Q v Z κ⁺} {i}
          (in-vcX {A′} {P} {Q} {v} {Z} {κ⁺} {i} (cv i h)))

    eqv : ∀ {Γ σ} → Γ ⊢sub σ ∶ Δ → Eqv Γ (B [ σ ]ty) (coh Δ B σ) (Y [ σ ]tm)
    eqv {Γ} {σ} sσ = subst (λ c → Eqv Γ (B [ σ ]ty) c (Y [ σ ]tm)) (cong (coh Δ B) idσ)
                           (fullE pΔ w dc₀ (wt-wf wY) full₀ fullY sσ)
      where
      idσ : idS n ∘ σ ≡ σ
      idσ = subst (λ k → idS k ∘ σ ≡ σ) (snd (S.sub-sc closed sσ)) (idS∘ σ σ (λ _ _ → refl))
