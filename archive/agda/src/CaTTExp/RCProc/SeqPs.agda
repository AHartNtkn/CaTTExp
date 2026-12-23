------------------------------------------------------------------------
-- The sequential form of a pasting context of dimension ≤ 2 (ledger
-- C1d, Theorem A piece A1, step R3 of notes/rc-generator.md stage 3c,
-- revised (S3)).
--
-- Running the derivation of Δ ⊢ps builds, alongside, a whisker
-- expression (RCProc.WTerm) Z : P ⇒ Q over 0 → x, x the last object:
-- the vertical composite of Δ's 2-variables in creation order, each
-- whiskered on the left by the composite of the tops of the earlier
-- columns and on the right by the later bottom edges, one edge at a
-- time. The invariant, by the kind of the dangling cell:
--
--   object x      : Z : P ⇒ Q over 0 → x;
--   1-cell c : x → y (the top of the current column, left whisker L) :
--                   Z : P ⇒ L ∗ c over 0 → y;
--   2-cell α : c ⇒ g (same column): Z : P ⇒ L ∗ g over 0 → y.
--
-- It starts with the identity on the identity of 0. A new bottom edge
-- f : x → y whiskers Z by f (and L := Q, c := f); a new 2-cell
-- α : c ⇒ g appends lw(L, α). Every variable of the context occurs in
-- Z (`Cov`), so Z is full once its type is (`seqPs`).
------------------------------------------------------------------------
module CaTTExp.RCProc.SeqPs where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (tm-ty; tm-ctx; idS; sphSub)
open import CaTTExp.Weakening ∅ cattSide using (lookup-top; lookup-wk; wk-tm)
open import CaTTExp.GraphFillerTotal.Chains using (_≤_; z≤n; s≤s; _<_; _∈_; ∈-++l; ∈-++r; ∈-here)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue3 using (retarget; graph-chain)
open import CaTTExp.RCProc.Glue3Eqv using (id₂; id₂-wf)
open import CaTTExp.RCProc.WhiskerOps
open import CaTTExp.RCProc.WTerm
open import CaTTExp.RCProc.PsChainSt using (C0; C1; c-pss; c-e0; c-e1; c-d1)
open import CaTTExp.GraphFillerTotal using (path)
open import CaTTExp.GraphFillerTotal.Range using (good)

------------------------------------------------------------------------
-- The identity 1-cell, composites, coverage.

id₁ : Tm → Tm
id₁ x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

private
  dI = snd (from-just (infer (ε ▸ ⋆) (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (idS 1))))

id₁-wf : ∀ {Γ x} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm id₁ x ∶ arr ⋆ x x
id₁-wf dx = retarget dI (,-wf (⟨⟩-wf (tm-ctx dx)) dx)

-- The binary composite T ∗ a, as WhiskerOps writes it.
cp : Tm → Tm → Tm → Tm → Tm → Tm
cp w x T y a = lw⁻ w x T y a a a

Cov : Ctx → Tm → Set
Cov Γ Z = ∀ i → i < len Γ → i ∈ fvTm Z

Dim2 : Ctx → Set
Dim2 ε       = ⊤
Dim2 (Γ ▸ A) = T (dim A <ℕ 3) × Dim2 Γ

in-vcX : ∀ {A p m q X Y i} → i ∈ fvTm X → i ∈ fvTm (vcomp A p m q X Y)
in-vcX {A} {p} {m} {q} {X} {Y} {i} h =
    ∈-++l {i} ((((fvSub (sphSub A) ++ fvTm p) ++ fvTm m) ++ fvTm X) ++ fvTm q) (fvTm Y)
      (∈-++l {i} (((fvSub (sphSub A) ++ fvTm p) ++ fvTm m) ++ fvTm X) (fvTm q)
        (∈-++r {i} ((fvSub (sphSub A) ++ fvTm p) ++ fvTm m) (fvTm X) h))

in-vcY : ∀ {A p m q X Y i} → i ∈ fvTm Y → i ∈ fvTm (vcomp A p m q X Y)
in-vcY {A} {p} {m} {q} {X} {Y} {i} h = ∈-++r {i} ((((fvSub (sphSub A) ++ fvTm p) ++ fvTm m) ++ fvTm X) ++ fvTm q) (fvTm Y) h

private
  -- i < suc n splits.
  data Split (i n : Nat) : Set where
    lt : i < n → Split i n
    eq : i ≡ n → Split i n

  split : ∀ i n → i < suc n → Split i n
  split zero    zero    _         = eq refl
  split zero    (suc n) _         = lt (s≤s z≤n)
  split (suc i) zero    (s≤s ())
  split (suc i) (suc n) (s≤s h) with split i n h
  ... | lt q    = lt (s≤s q)
  ... | eq refl = eq refl

  wk2 : ∀ {Γ A B t C} → Γ ⊢tm t ∶ C → (Γ ▸ A ▸ B) ⊢ctx → (Γ ▸ A ▸ B) ⊢tm t ∶ C
  wk2 d w@(▸-wf w₁ _) = wk-tm (wk-tm d w₁) w

wt-wk : ∀ {Γ B x y p q X} → WT Γ x y p q X → (Γ ▸ B) ⊢ctx → WT (Γ ▸ B) x y p q X
wt-wk (lf d)     w = lf (wk-tm d w)
wt-wk (kap d g)  w = kap (wk-tm d w) g
wt-wk (rw t de)  w = rw (wt-wk t w) (wk-tm de w)
wt-wk (lw dT t)  w = lw (wk-tm dT w) (wt-wk t w)
wt-wk (vc t₁ t₂) w = vc (wt-wk t₁ w) (wt-wk t₂ w)

vl-wk : ∀ {Γ B x y p q X} (t : WT Γ x y p q X) (w : (Γ ▸ B) ⊢ctx) → VarLeaves t → VarLeaves (wt-wk t w)
vl-wk (lf d)     w v = v
vl-wk (kap d g)  w v = v
vl-wk (rw t de)  w v = vl-wk t w v
vl-wk (lw dT t)  w v = vl-wk t w v
vl-wk (vc t₁ t₂) w (v₁ , v₂) = vl-wk t₁ w v₁ , vl-wk t₂ w v₂

private
  wt-wk2 : ∀ {Γ A B x y p q X} → WT Γ x y p q X → (Γ ▸ A ▸ B) ⊢ctx → WT (Γ ▸ A ▸ B) x y p q X
  wt-wk2 t w@(▸-wf w₁ _) = wt-wk (wt-wk t w₁) w

  vl-wk2 : ∀ {Γ A B x y p q X} (t : WT Γ x y p q X) (w : (Γ ▸ A ▸ B) ⊢ctx) → VarLeaves t → VarLeaves (wt-wk2 t w)
  vl-wk2 t w@(▸-wf w₁ _) v = vl-wk (wt-wk t w₁) w (vl-wk t w₁ v)

------------------------------------------------------------------------
-- The invariant.

data St (Γ : Ctx) : Nat → Ty → Set where
  s0 : ∀ {x P Q Z} (t : WT Γ (var 0) (var x) P Q Z) → VarLeaves t → Cov Γ Z → C0 Γ x (path P) (path Q) → St Γ x ⋆
  s1 : ∀ {x y c L P Z} → Γ ⊢tm L ∶ arr ⋆ (var 0) (var x) →
       (t : WT Γ (var 0) (var y) P (cp (var 0) (var x) L (var y) (var c)) Z) → VarLeaves t → Cov Γ Z →
       C1 Γ x y c (path P) (path L) → St Γ c (arr ⋆ (var x) (var y))
  s2 : ∀ {x y c g α L P Z} → Γ ⊢tm L ∶ arr ⋆ (var 0) (var x) →
       (t : WT Γ (var 0) (var y) P (cp (var 0) (var x) L (var y) (var g)) Z) → VarLeaves t → Cov Γ Z →
       C1 Γ x y g (path P) (path L) → St Γ α (arr (arr ⋆ (var x) (var y)) (var c) (var g))

st : ∀ {Γ x A} → Γ ⊢ps x ∶ A → Γ ⊢ctx → Dim2 Γ → St Γ x A
st pss w _ = s0 (kap (id₂-wf (id₁-wf d0)) (graph-chain 1)) tt cov c-pss
  where
  d0 : (ε ▸ ⋆) ⊢tm var 0 ∶ ⋆
  d0 = var-wf w refl
  cov : Cov (ε ▸ ⋆) (id₂ (var 0) (var 0) (id₁ (var 0)))
  cov zero    _              = tt
  cov (suc i) (s≤s ())
st (pse {Γ} {x} {A} D) w@(▸-wf w₁@(▸-wf w₀ _) _) (dB , _ , dm) with st D w₀ dm
... | s0 {P = P} {Q} {Z} t vl cv C = s1 (wk2 dQ w) (rw (wt-wk2 t w) df) (vl-wk2 t w vl) cov (c-e0 C (snd (good D)))
  where
  n = len Γ
  df : (Γ ▸ ⋆ ▸ arr ⋆ (var x) (var n)) ⊢tm var (suc n) ∶ arr ⋆ (var x) (var n)
  df = var-wf w (lookup-top (Γ ▸ ⋆) _)
  dQ : Γ ⊢tm Q ∶ arr ⋆ (var 0) (var x)
  dQ with tm-ty (wt-wf t)
  ... | arr-wf _ d = d
  pre = (((([] ++ (0 ∷ [])) ++ (x ∷ [])) ++ fvTm P) ++ fvTm Q)
  cov : Cov (Γ ▸ ⋆ ▸ arr ⋆ (var x) (var n)) (rwG (var 0) (var x) P Q Z (var n) (var (suc n)))
  cov i h with split i (suc n) h
  ... | eq refl = ∈-++r {suc n} ((pre ++ fvTm Z) ++ (n ∷ [])) (suc n ∷ []) (∈-here (suc n) [])
  ... | lt h′ with split i n h′
  ...   | eq refl = ∈-++l {n} ((pre ++ fvTm Z) ++ (n ∷ [])) (suc n ∷ []) (∈-++r {n} (pre ++ fvTm Z) (n ∷ []) (∈-here n []))
  ...   | lt h″ = ∈-++l {i} ((pre ++ fvTm Z) ++ (n ∷ [])) (suc n ∷ [])
                    (∈-++l {i} (pre ++ fvTm Z) (n ∷ []) (∈-++r {i} pre (fvTm Z) (cv i h″)))
... | s1 {x = x′} {y = y′} {c = c} {L = L} {P = P} {Z = Z} dL t vl cv C =
  s2 (wk2 dL w) (vc (wt-wk2 t w) (lw (wk2 dL w) (lf dα))) (vl-wk2 t w vl , tt) cov (c-e1 C)
  where
  n = len Γ
  dα : (Γ ▸ A ▸ arr A (var x) (var n)) ⊢tm var (suc n) ∶ arr (arr ⋆ (var x′) (var y′)) (var c) (var n)
  dα = var-wf w (lookup-top (Γ ▸ A) _)
  pre = (((([] ++ (0 ∷ [])) ++ (x′ ∷ [])) ++ fvTm L) ++ (y′ ∷ [])) ++ (c ∷ [])
  A₀ = arr ⋆ (var 0) (var y′)
  q₀ = cp (var 0) (var x′) L (var y′) (var c)
  Y₀ = lwG (var 0) (var x′) L (var y′) (var c) (var n) (var (suc n))
  cov : Cov (Γ ▸ A ▸ arr A (var x) (var n)) (vcomp A₀ P q₀ (cp (var 0) (var x′) L (var y′) (var n)) Z Y₀)
  cov i h with split i (suc n) h
  ... | eq refl = in-vcY {A₀} {P} {q₀} {cp (var 0) (var x′) L (var y′) (var n)} {Z} {Y₀} {suc n} (∈-++r {suc n} (pre ++ (n ∷ [])) (suc n ∷ []) (∈-here (suc n) []))
  ... | lt h′ with split i n h′
  ...   | eq refl = in-vcY {A₀} {P} {q₀} {cp (var 0) (var x′) L (var y′) (var n)} {Z} {Y₀} {n} (∈-++l {n} (pre ++ (n ∷ [])) (suc n ∷ []) (∈-++r {n} pre (n ∷ []) (∈-here n [])))
  ...   | lt h″ = in-vcX {A₀} {P} {q₀} {cp (var 0) (var x′) L (var y′) (var n)} {Z} {Y₀} {i} (cv i h″)
... | s2 _ _ _ _ _ = ⊥-elim dB
st (psd D) w dm with st D w dm
... | s1 dL t vl cv C = s0 t vl cv (c-d1 C)
... | s2 dL t vl cv C = s1 dL t vl cv C
