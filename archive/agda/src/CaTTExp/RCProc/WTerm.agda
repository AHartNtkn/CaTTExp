------------------------------------------------------------------------
-- Whisker expressions (ledger C1d, Theorem A piece A1, step R1 of
-- notes/rc-generator.md stage 3c, revised (S3)).
--
-- WT Γ x y p q X: X : p ⇒ q over x → y in Γ is built from leaves
-- (any typed 2-cell), connectors (coherences over graph contexts, such
-- as chain fillers), right and left whiskers by 1-cells (WhiskerOps)
-- and vertical composites.
--
--   wt-wf  : such an X is typed;
--   wt-sub : X[σ] is again one, along any Γ ⊢ σ : Δ (leaves go to
--            leaves);
--   eval   : given, for each leaf, a generated spine (RCProc.WSpine)
--            Eqv to it, X is Eqv to the term of a generated spine.
------------------------------------------------------------------------
module CaTTExp.RCProc.WTerm where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (tm-ty)
open import CaTTExp.GraphFillerTotal using (⋆-var)
open import CaTTExp.GraphFillerTotal.Higher using (Graph)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue3 using (LowT; low-coh)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv; symE; _⊙_; congLE; congRE; vc-wf; reflE)
open import CaTTExp.RCProc.Spine
open import CaTTExp.RCProc.WhiskerOps
open import CaTTExp.RCProc.WSpine

------------------------------------------------------------------------
-- The expressions.

data WT (Γ : Ctx) : Tm → Tm → Tm → Tm → Tm → Set where
  lf : ∀ {x y p q t} → Γ ⊢tm t ∶ arr (arr ⋆ x y) p q → WT Γ x y p q t
  kap  : ∀ {x y p q Θ A ρ} → Γ ⊢tm coh Θ A ρ ∶ arr (arr ⋆ x y) p q → Graph Θ → WT Γ x y p q (coh Θ A ρ)
  rw   : ∀ {x y p q X z e} → WT Γ x y p q X → Γ ⊢tm e ∶ arr ⋆ y z →
         WT Γ x z (rw⁻ x y p q X z e) (rw⁺ x y p q X z e) (rwG x y p q X z e)
  lw   : ∀ {w x y p q X T} → Γ ⊢tm T ∶ arr ⋆ w x → WT Γ x y p q X →
         WT Γ w y (lw⁻ w x T y p q X) (lw⁺ w x T y p q X) (lwG w x T y p q X)
  vc   : ∀ {x y p m q X Y} → WT Γ x y p m X → WT Γ x y m q Y →
         WT Γ x y p q (vcomp (arr ⋆ x y) p m q X Y)

wt-wf : ∀ {Γ x y p q X} → WT Γ x y p q X → Γ ⊢tm X ∶ arr (arr ⋆ x y) p q
wt-wf (lf d)     = d
wt-wf (kap d _)    = d
wt-wf (rw w de)    = rw-wf (wt-wf w) de
wt-wf (lw dT w)    = lw-wf dT (wt-wf w)
wt-wf (vc w₁ w₂)   = vc-wf (wt-wf w₁) (wt-wf w₂)

wt-sub : ∀ {Δ Γ σ x y p q X} → WT Δ x y p q X → Γ ⊢sub σ ∶ Δ →
         WT Γ (x [ σ ]tm) (y [ σ ]tm) (p [ σ ]tm) (q [ σ ]tm) (X [ σ ]tm)
wt-sub (lf d)   s = lf (S.tm[] closed d s)
wt-sub (kap d g)  s = kap (S.tm[] closed d s) g
wt-sub (rw w de)  s = rw (wt-sub w s) (S.tm[] closed de s)
wt-sub (lw dT w)  s = lw (S.tm[] closed dT s) (wt-sub w s)
wt-sub (vc w₁ w₂) s = vc (wt-sub w₁ s) (wt-sub w₂ s)

------------------------------------------------------------------------
-- Evaluation to a generated spine.

SpOf : Ctx → Nat → Nat → Tm → Tm → Tm → Set
SpOf Γ a b p q X = Σ (Spine {Γ} {var a} {var b} p q) λ S → Gens S × Eqv Γ (arr (arr ⋆ (var a) (var b)) p q) X (nf S)

-- A leaf is good when it has a generated spine, once its ends are read as variables.
LeafOK : ∀ {Γ x y p q X} → WT Γ x y p q X → Set
LeafOK {Γ} (lf {x} {y} {p} {q} {t} _) = ∀ a b → x ≡ var a → y ≡ var b → SpOf Γ a b p q t
LeafOK (kap _ _)  = ⊤
LeafOK (rw w _)   = LeafOK w
LeafOK (lw _ w)   = LeafOK w
LeafOK (vc w₁ w₂) = LeafOK w₁ × LeafOK w₂

app-gens : ∀ {Γ a b p m q} (S : Spine {Γ} {var a} {var b} p m) (S′ : Spine m q) → Gens S → Gens S′ → Gens (app S S′)
app-gens (end L dL lL)          S′ _          gs′ = prefix-gens L dL lL S′ gs′
app-gens (step L dL lL h dh S) S′ (ig , gs) gs′ = ig , app-gens S S′ gs gs′

eval : ∀ {Γ x y p q X} (w : WT Γ x y p q X) → LeafOK w → ∀ {a b} → x ≡ var a → y ≡ var b → SpOf Γ a b p q X
eval (lf d) h {a} {b} ea eb = h a b ea eb
eval (kap d g) _ refl refl = end _ d (low-coh d g) , tt , reflE d
eval (rw w de) h refl refl with tm-ty de
... | arr-wf dy _ with ⋆-var dy refl
...   | n , refl with eval w h refl refl
...     | S , gs , E with RwSp.rwSp de S gs
...       | S′ , gs′ , E′ = S′ , gs′ , (rw-congE E de ⊙ E′)
eval (lw dT w) h refl refl with tm-ty dT
... | arr-wf _ dx with ⋆-var dx refl
...   | n , refl with eval w h refl refl
...     | S , gs , E with LwSp.lwSp dT S gs
...       | S′ , gs′ , E′ = S′ , gs′ , (lw-congE dT E ⊙ E′)
eval (vc w₁ w₂) (h₁ , h₂) refl refl with eval w₁ h₁ refl refl | eval w₂ h₂ refl refl
... | S₁ , gs₁ , E₁ | S₂ , gs₂ , E₂ =
  app S₁ S₂ , app-gens S₁ S₂ gs₁ gs₂ ,
  (congLE (wt-wf w₂) E₁ ⊙ (congRE (nf-wf S₁) E₂ ⊙ app-nf S₁ S₂))

-- Leaves after substitution.
leafOK-sub : ∀ {Δ Γ σ x y p q X} (w : WT Δ x y p q X) (s : Γ ⊢sub σ ∶ Δ) →
             (∀ {x y p q t} → Δ ⊢tm t ∶ arr (arr ⋆ x y) p q →
                ∀ a b → x [ σ ]tm ≡ var a → y [ σ ]tm ≡ var b → SpOf Γ a b (p [ σ ]tm) (q [ σ ]tm) (t [ σ ]tm)) →
             LeafOK (wt-sub w s)
leafOK-sub (lf d)     s ih = ih d
leafOK-sub (kap _ _)  s ih = tt
leafOK-sub (rw w _)   s ih = leafOK-sub w s ih
leafOK-sub (lw _ w)   s ih = leafOK-sub w s ih
leafOK-sub (vc w₁ w₂) s ih = leafOK-sub w₁ s ih , leafOK-sub w₂ s ih

-- Expressions whose leaves are variables: after substitution, each leaf
-- is an entry of the substitution.
IsVar : Tm → Set
IsVar (var _)     = ⊤
IsVar (coh _ _ _) = ⊥
IsVar (cst _)     = ⊥

VarLeaves : ∀ {Γ x y p q X} → WT Γ x y p q X → Set
VarLeaves (lf {t = t} _) = IsVar t
VarLeaves (kap _ _)      = ⊤
VarLeaves (rw w _)       = VarLeaves w
VarLeaves (lw _ w)       = VarLeaves w
VarLeaves (vc w₁ w₂)     = VarLeaves w₁ × VarLeaves w₂

leafOK-subV : ∀ {Δ Γ σ x y p q X} (w : WT Δ x y p q X) → VarLeaves w → (s : Γ ⊢sub σ ∶ Δ) →
              (∀ {α x y p q} → Δ ⊢tm var α ∶ arr (arr ⋆ x y) p q →
                 ∀ a b → x [ σ ]tm ≡ var a → y [ σ ]tm ≡ var b → SpOf Γ a b (p [ σ ]tm) (q [ σ ]tm) (lookupₛ σ α)) →
              LeafOK (wt-sub w s)
leafOK-subV (lf {t = var α} d) _ s ih = ih d
leafOK-subV (lf {t = coh _ _ _} d) () s ih
leafOK-subV (lf {t = cst _} d) () s ih
leafOK-subV (kap _ _)  _ s ih = tt
leafOK-subV (rw w _)   v s ih = leafOK-subV w v s ih
leafOK-subV (lw _ w)   v s ih = leafOK-subV w v s ih
leafOK-subV (vc w₁ w₂) (v₁ , v₂) s ih = leafOK-subV w₁ v₁ s ih , leafOK-subV w₂ v₂ s ih
