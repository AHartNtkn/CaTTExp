{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- CaTTExp.Binder.CheckWith with its derivations erased at run time.
--
-- The functions below are CheckWith's checker clause for clause, with
-- each derivation wrapped in `Erased` (a record whose one field has
-- quantity @0). Agda still checks every derivation at type-checking
-- time, so a `just (A , [ d ])` returned here carries a derivation
-- d : Γ ⊢tm t ∶ A exactly as CheckWith's does; only the compiled code
-- drops it. That keeps a compiled run from holding the whole
-- derivation tree of a large term in memory (CheckWith's `checkSub`
-- keeps every entry's derivation alive until the term is done).
--
-- `inferE-sound` turns a result into an ordinary (erased) derivation;
-- `agreeE`-style uses only read the type.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.CheckErased
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (mark : Signature.Ctx 𝕊 → BM.Mark → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.Binder.TypingWith 𝕊 side mark

record Erased {a} (A : Set a) : Set a where
  constructor [_]
  field @0 erased : A
open Erased public

castWith : ∀ {Γ t A B} (b : Bool) → (T b → A ≡ B) → @0 Γ ⊢tm t ∶ A → Maybe (Erased (Γ ⊢tm t ∶ B))
castWith true  eq d = just [ subst (_ ⊢tm _ ∶_) (eq tt) d ]
castWith false _  _ = nothing

castTy : ∀ {Γ t} A B → @0 Γ ⊢tm t ∶ A → Maybe (Erased (Γ ⊢tm t ∶ B))
castTy A B d = castWith (A ==Ty B) (==Ty-sound A B) d

inferVar : ∀ Γ i → @0 Γ ⊢ctx → (m : Maybe Ty) → @0 lookup Γ i ≡ m →
           Maybe (Σ Ty (λ A → Erased (Γ ⊢tm var i ∶ A)))
inferVar Γ i w nothing  _  = nothing
inferVar Γ i w (just A) eq = just (A , [ var-wf w eq ])

psE : (Δ : Ctx) → Maybe (Erased (Δ ⊢ps))
psE Δ with checkPs Δ
... | nothing = nothing
... | just p  = just [ p ]

mutual
  checkCtx : Nat → (Γ : Ctx) → Maybe (Erased (Γ ⊢ctx))
  checkCtx zero    _       = nothing
  checkCtx (suc f) ε       = just [ ε-wf ]
  checkCtx (suc f) (Γ ▸[ _ ] A) =
    checkCtx f Γ >>= λ { [ w ] → checkTy f Γ w A >>= λ { [ a ] → just [ ▸-wf w a ] } }

  checkTy : Nat → (Γ : Ctx) → @0 Γ ⊢ctx → (A : Ty) → Maybe (Erased (Γ ⊢ty A))
  checkTy zero    Γ w _ = nothing
  checkTy (suc f) Γ w ⋆ = just [ ⋆-wf w ]
  checkTy (suc f) Γ w (arr A t u) =
    inferTm f Γ w t >>= λ { (A₁ , [ d₁ ]) →
    inferTm f Γ w u >>= λ { (A₂ , [ d₂ ]) →
    castTy A₁ A d₁ >>= λ { [ e₁ ] →
    castTy A₂ A d₂ >>= λ { [ e₂ ] →
    just [ arr-wf e₁ e₂ ] } } } }

  inferTm : Nat → (Γ : Ctx) → @0 Γ ⊢ctx → (t : Tm) → Maybe (Σ Ty (λ A → Erased (Γ ⊢tm t ∶ A)))
  inferTm zero    Γ w _ = nothing
  inferTm (suc f) Γ w (var i) = inferVar Γ i w (lookup Γ i) refl
  inferTm (suc f) Γ w (bvar _ _) = nothing
  inferTm (suc f) Γ w (coh Δ ⋆ σ) = nothing
  inferTm (suc f) Γ w (coh Δ (arr A t u) σ) =
    psE Δ >>= λ { [ p ] →
    checkCtx f Δ >>= λ { [ wΔ ] →
    checkTy f Δ wΔ (arr A t u) >>= λ { [ a ] →
    guard (side Δ A t u) λ ok →
    checkSub f Γ w σ Δ >>= λ { [ s ] →
    just (_ , [ coh-wf p wΔ a ok s ]) } } } }
  inferTm (suc f) Γ w (cst k) = valid? k >>= λ v → just (ty k , [ cst-wf w v ])
  inferTm (suc f) Γ w (bnd b y Δ ts) =
    guard (scTel? (len Γ) Δ) λ sc →
    guard (lcTel? 1 Δ) λ l →
    checkTel f Γ w Δ >>= λ { [ wt ] →
    guard (bside b y Δ) λ ok →
    checkArgs f Γ w ts (bargs b y Δ) >>= λ { [ as ] →
    just (_ , [ bnd-wf sc l wt ok as ]) } }

  checkTel : Nat → (Γ : Ctx) → @0 Γ ⊢ctx → (Δ : Ctx) → Maybe (Erased ((Γ ⧺ openTel (len Γ) Δ) ⊢ctx))
  checkTel zero    Γ w _       = nothing
  checkTel (suc f) Γ w ε       = just [ w ]
  checkTel (suc f) Γ w (Δ ▸[ _ ] A) =
    checkTel f Γ w Δ >>= λ { [ w′ ] →
    checkTy f (Γ ⧺ openTel (len Γ) Δ) w′ (opTy 0 (fresh (len Γ) (len Δ)) A) >>= λ { [ a ] →
    just [ ▸-wf w′ a ] } }

  checkSub : Nat → (Γ : Ctx) → @0 Γ ⊢ctx → (σ : Sub) (Δ : Ctx) → Maybe (Erased (Γ ⊢sub σ ∶ Δ))
  checkSub zero    Γ w _        _       = nothing
  checkSub (suc f) Γ w ⟨⟩       ε       = just [ ⟨⟩-wf w ]
  checkSub (suc f) Γ w (σ ,ₛ t) (Δ ▸[ ms ] A) =
    checkSub f Γ w σ Δ >>= λ { [ s ] →
    inferTm f Γ w t >>= λ { (B , [ d ]) →
    castTy B (A [ σ ]ty) d >>= λ { [ e ] →
    guard (marksOK Γ ms t) λ o →
    just [ ,-wf s e o ] } } }
  checkSub (suc f) Γ w _ _ = nothing

  checkArgs : Nat → (Γ : Ctx) → @0 Γ ⊢ctx → (ts : Sub) (Θ : Ctx) → Maybe (Erased (Γ ⊢args ts ∶ Θ))
  checkArgs zero    Γ w _         _       = nothing
  checkArgs (suc f) Γ w ⟨⟩        ε       = just [ ⟨⟩-a w ]
  checkArgs (suc f) Γ w (ts ,ₛ t) (Θ ▸[ ms ] A) =
    checkArgs f Γ w ts Θ >>= λ { [ s ] →
    inferTm f Γ w t >>= λ { (B , [ d ]) →
    castTy B (opTy 0 ts A) d >>= λ { [ e ] →
    guard (marksOK Γ ms t) λ o →
    just [ ,-a s e o ] } } }
  checkArgs (suc f) Γ w _ _ = nothing

-- Entry points, with fuel the size of the input (as in CheckWith).
ctx? : (Γ : Ctx) → Maybe (Erased (Γ ⊢ctx))
ctx? Γ = checkCtx (sizeTel Γ) Γ

infer : (Γ : Ctx) (t : Tm) → Maybe (Σ Ty (λ A → Erased (Γ ⊢tm t ∶ A)))
infer Γ t = ctx? Γ >>= λ { [ w ] → inferTm (sizeTm t) Γ w t }

-- The type read off a successful run.
tyE : Ctx → Tm → Maybe Ty
tyE Γ t = infer Γ t >>= λ r → just (fst r)

-- A `just A` from tyE comes with a derivation of Γ ⊢tm t ∶ A (erased:
-- usable in proofs, absent from compiled code).
tyE-sound : ∀ Γ t A → tyE Γ t ≡ just A → Erased (Γ ⊢tm t ∶ A)
tyE-sound Γ t A eq with infer Γ t
tyE-sound Γ t A refl | just (.A , d) = d
