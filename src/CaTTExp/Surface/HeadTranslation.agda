------------------------------------------------------------------------
-- Translation of one CaTT-style theory into another, head by head
-- (ledger S30; notes/lax-sc-completeness.md §6.1 Theorem 6.4, §6.2).
--
-- Two theories share the raw syntax and the signature 𝕊 and differ
-- only in the side condition of their coh rule: side₁ (the source,
-- e.g. uniform L with the (D-gen) operation clause) and side₂ (the
-- target, e.g. two-tier L^V). Theorem 6.4 interprets the source in
-- every model of the target by sending each accepted source head
-- coh_{Δ, t → u} to *some* derivable target term over Δ of the
-- translated type, and extending homomorphically:
--
--     T(var i)            = var i
--     T(coh Δ (t→u) σ)    = real Δ (T A) (T t) (T u) [ T σ ]
--     T(cst k)            = cst k,
--
-- and coh Δ ⋆ σ (ill-typed: coh-wf requires an arrow) homomorphically,
-- only so that T is total.
--
-- This module proves the syntactic half of that theorem, for every
-- pair of side conditions and every realizer `real`:
--
--   (Real)  if coh_{Δ, t →_A u} is a well-formed accepted source head
--           and its translated type is a target type over T Δ, then
--           real Δ (T A) (T t) (T u) is a target term of that type
--           over T Δ (the premise on the translated type is supplied by
--           the proof, by induction, so a realizer may assume it; on a
--           pasting context T Δ is Δ, since it contains no coh). `real`
--           receives no derivations, so building it from Theorem 1 uses
--           the checker's decision of head acceptance;
--   (Sc)    real Δ … is a term over Δ (scoped by len Δ);
--   (Cst)   T fixes the types of constants, which are arity-disciplined
--           (cst-fix, cst-ar), and both signatures have closed constant
--           types (closed₁, closed₂);
-- imply
--   * T commutes with substitution on arity-disciplined syntax
--     (`ArTm`/`ArTy`: every coh applies a substitution of its context's
--     length), which includes all well-typed source syntax (`ar-tm`,
--     `ar-ty`) (`tr-tm-sub`, `tr-ty-sub`), and
--   * every source judgment translates to a target judgment
--     (`tr-ctx`, `tr-ty`, `tr-tm`, `tr-sub`).
--
-- What this module does NOT prove: (Real) for the instance of
-- interest. There it is two-tier fullness (Theorem 1 of the note:
-- every cell of 𝔉(Δ) between term images is the image of an L^V term
-- of that type), applied to π(c) for the head's value c in F_{V+S}(Δ).
-- Theorem 1 is on paper. Nor does it prove the semantic statement
-- that the choice of `real` does not matter (equal 𝔉-images; the note
-- argues it from strict soundness and EL). No postulates.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
import CaTTExp.Subst as SubstM

module CaTTExp.Surface.HeadTranslation
  (𝕊 : Signature)
  (side₁ side₂ : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (closed₂ : SubstM.Closed 𝕊 side₂)
  where

open Signature 𝕊
import CaTTExp.TypingWith 𝕊 side₁ as S
import CaTTExp.TypingWith 𝕊 side₂ as L
import CaTTExp.Subst 𝕊 side₂ as LS

private
  just-inj : ∀ {a} {A : Set a} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  cong₃ : ∀ {a b c d} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
          (f : A → B → C → D) {x x′ y y′ z z′} →
          x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
  cong₃ f refl refl refl = refl

  if-cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) c x y →
            f (if c then x else y) ≡ (if c then f x else f y)
  if-cong f true  x y = refl
  if-cong f false x y = refl

------------------------------------------------------------------------
-- Arity discipline: every coh in the term applies a substitution of
-- the length of its pasting context. Well-typed syntax has it
-- (`ar-*` below); it is all that commutation with substitution needs.

mutual
  ArTy : Ty → Set
  ArTy ⋆           = ⊤
  ArTy (arr A t u) = ArTy A × ArTm t × ArTm u

  ArTm : Tm → Set
  ArTm (var _)     = ⊤
  ArTm (coh Θ _ τ) = (lenₛ τ ≡ len Θ) × ArSub τ
  ArTm (cst _)     = ⊤

  ArSub : Sub → Set
  ArSub ⟨⟩       = ⊤
  ArSub (σ ,ₛ t) = ArSub σ × ArTm t

ar-lookupₛ : ∀ σ i → ArSub σ → ArTm (lookupₛ σ i)
ar-lookupₛ ⟨⟩       i _       = tt
ar-lookupₛ (σ ,ₛ t) i (a , b) with i ==ℕ lenₛ σ
... | true  = b
... | false = ar-lookupₛ σ i a

mutual
  ar-ty[] : ∀ A σ → ArTy A → ArSub σ → ArTy (A [ σ ]ty)
  ar-ty[] ⋆           σ _           _ = tt
  ar-ty[] (arr A t u) σ (a , p , q) s = ar-ty[] A σ a s , ar-tm[] t σ p s , ar-tm[] u σ q s

  ar-tm[] : ∀ t σ → ArTm t → ArSub σ → ArTm (t [ σ ]tm)
  ar-tm[] (var i)     σ _       s = ar-lookupₛ σ i s
  ar-tm[] (coh Θ B τ) σ (l , a) s = trans (LS.lenₛ-∘ τ σ) l , ar-∘ τ σ a s
  ar-tm[] (cst k)     σ _       s = tt

  ar-∘ : ∀ τ σ → ArSub τ → ArSub σ → ArSub (τ ∘ σ)
  ar-∘ ⟨⟩       σ _       _ = tt
  ar-∘ (τ ,ₛ t) σ (a , b) s = ar-∘ τ σ a s , ar-tm[] t σ b s

module ArTyped
  (closed₁ : SubstM.Closed 𝕊 side₁)
  (cst-ar : ∀ k → ArTy (ty k))
  where
  import CaTTExp.Subst 𝕊 side₁ as SS

  mutual
    ar-lookup : ∀ {Γ i A} → Γ S.⊢ctx → lookup Γ i ≡ just A → ArTy A
    ar-lookup {Γ ▸ B} {i} (S.▸-wf w b) eq with i ==ℕ len Γ
    ... | true  = subst ArTy (just-inj eq) (ar-ty b)
    ... | false = ar-lookup w eq

    ar-ty : ∀ {Γ A} → Γ S.⊢ty A → ArTy A
    ar-ty (S.⋆-wf _)     = tt
    ar-ty (S.arr-wf d e) = ar-tmty d , ar-tm d , ar-tm e

    ar-tm : ∀ {Γ t A} → Γ S.⊢tm t ∶ A → ArTm t
    ar-tm (S.var-wf _ _)          = tt
    ar-tm (S.coh-wf _ _ _ _ s)    = snd (SS.sub-sc closed₁ s) , ar-sub s
    ar-tm (S.cst-wf _ _)          = tt

    ar-tmty : ∀ {Γ t A} → Γ S.⊢tm t ∶ A → ArTy A
    ar-tmty (S.var-wf w eq)                         = ar-lookup w eq
    ar-tmty (S.coh-wf {A = A} {t} {u} {σ} _ _ a _ s) = ar-ty[] (arr A t u) σ (ar-ty a) (ar-sub s)
    ar-tmty (S.cst-wf {k} _ _)                      = cst-ar k

    ar-sub : ∀ {Γ σ Δ} → Γ S.⊢sub σ ∶ Δ → ArSub σ
    ar-sub (S.⟨⟩-wf _)  = tt
    ar-sub (S.,-wf s d) = ar-sub s , ar-tm d

------------------------------------------------------------------------
-- The translation, for a given realizer.

module Translate (real : Ctx → Ty → Tm → Tm → Tm) where

  mutual
    trTy : Ty → Ty
    trTy ⋆           = ⋆
    trTy (arr A t u) = arr (trTy A) (tr t) (tr u)

    tr : Tm → Tm
    tr (var i)               = var i
    tr (coh Δ ⋆ σ)           = coh Δ ⋆ (trSub σ)
    tr (coh Δ (arr A t u) σ) = real Δ (trTy A) (tr t) (tr u) [ trSub σ ]tm
    tr (cst k)               = cst k

    trSub : Sub → Sub
    trSub ⟨⟩       = ⟨⟩
    trSub (σ ,ₛ t) = trSub σ ,ₛ tr t

  trCtx : Ctx → Ctx
  trCtx ε       = ε
  trCtx (Γ ▸ A) = trCtx Γ ▸ trTy A

  ----------------------------------------------------------------------
  -- Bookkeeping.

  len-tr : ∀ Γ → len (trCtx Γ) ≡ len Γ
  len-tr ε       = refl
  len-tr (Γ ▸ _) = cong suc (len-tr Γ)

  lenₛ-tr : ∀ σ → lenₛ (trSub σ) ≡ lenₛ σ
  lenₛ-tr ⟨⟩       = refl
  lenₛ-tr (σ ,ₛ _) = cong suc (lenₛ-tr σ)

  lookup-tr : ∀ {Γ i A} → lookup Γ i ≡ just A → lookup (trCtx Γ) i ≡ just (trTy A)
  lookup-tr {ε} ()
  lookup-tr {Γ ▸ B} {i} eq rewrite len-tr Γ with i ==ℕ len Γ
  ... | true  = cong (λ X → just (trTy X)) (just-inj eq)
  ... | false = lookup-tr {Γ} eq

  lookupₛ-tr : ∀ σ i → lookupₛ (trSub σ) i ≡ tr (lookupₛ σ i)
  lookupₛ-tr ⟨⟩       i = refl
  lookupₛ-tr (σ ,ₛ t) i rewrite lenₛ-tr σ with i ==ℕ lenₛ σ
  ... | true  = refl
  ... | false = lookupₛ-tr σ i

  ----------------------------------------------------------------------
  -- T commutes with substitution, given (Sc).

  module Commute
    -- (Sc) the realizer produces terms over its pasting context
    (real-sc : ∀ Δ B t u → LS.ScTm (len Δ) (real Δ B t u))
    where

    mutual
      tr-ty-sub : ∀ A σ → ArTy A → trTy (A [ σ ]ty) ≡ trTy A [ trSub σ ]ty
      tr-ty-sub ⋆           σ _           = refl
      tr-ty-sub (arr A t u) σ (a , p , q) =
        cong₃ arr (tr-ty-sub A σ a) (tr-tm-sub t σ p) (tr-tm-sub u σ q)

      tr-tm-sub : ∀ t σ → ArTm t → tr (t [ σ ]tm) ≡ tr t [ trSub σ ]tm
      tr-tm-sub (var i)               σ _       = sym (lookupₛ-tr σ i)
      tr-tm-sub (coh Θ ⋆ τ)           σ (l , a) = cong (coh Θ ⋆) (tr-∘ τ σ a)
      tr-tm-sub (coh Θ (arr A t u) τ) σ (l , a) =
        trans (cong (e [_]tm) (tr-∘ τ σ a))
              (sym (LS.assoc-tm e (trSub τ) (trSub σ)
                     (subst (λ n → LS.ScTm n e) (sym (trans (lenₛ-tr τ) l))
                            (real-sc Θ (trTy A) (tr t) (tr u)))))
        where e = real Θ (trTy A) (tr t) (tr u)
      tr-tm-sub (cst k)               σ _       = refl

      tr-∘ : ∀ τ σ → ArSub τ → trSub (τ ∘ σ) ≡ trSub τ ∘ trSub σ
      tr-∘ ⟨⟩       σ _       = refl
      tr-∘ (τ ,ₛ t) σ (a , b) = cong₂ _,ₛ_ (tr-∘ τ σ a) (tr-tm-sub t σ b)

  ----------------------------------------------------------------------
  -- The theorem.

  module Theorem
    (closed₁ : SubstM.Closed 𝕊 side₁)
    (real-sc : ∀ Δ B t u → LS.ScTm (len Δ) (real Δ B t u))
    -- (Cst) constants have arity-disciplined types fixed by T
    (cst-ar  : ∀ k → ArTy (ty k))
    (cst-fix : ∀ k → trTy (ty k) ≡ ty k)
    -- (Real) accepted source heads are realized in the target
    (Real : ∀ {Δ A t u} → Δ S.⊢ps → Δ S.⊢ctx → Δ S.⊢ty arr A t u → T (side₁ Δ A t u) →
            trCtx Δ L.⊢ty arr (trTy A) (tr t) (tr u) →
            trCtx Δ L.⊢tm real Δ (trTy A) (tr t) (tr u) ∶ arr (trTy A) (tr t) (tr u))
    where
    open Commute real-sc
    open ArTyped closed₁ cst-ar

    mutual
      tr-ctx : ∀ {Γ} → Γ S.⊢ctx → trCtx Γ L.⊢ctx
      tr-ctx S.ε-wf       = L.ε-wf
      tr-ctx (S.▸-wf w a) = L.▸-wf (tr-ctx w) (tr-ty a)

      tr-ty : ∀ {Γ A} → Γ S.⊢ty A → trCtx Γ L.⊢ty trTy A
      tr-ty (S.⋆-wf w)     = L.⋆-wf (tr-ctx w)
      tr-ty (S.arr-wf d e) = L.arr-wf (tr-tm d) (tr-tm e)

      tr-tm : ∀ {Γ t A} → Γ S.⊢tm t ∶ A → trCtx Γ L.⊢tm tr t ∶ trTy A
      tr-tm {Γ} (S.var-wf {i} w eq) = L.var-wf (tr-ctx w) (lookup-tr {Γ} {i} eq)
      tr-tm {Γ} (S.coh-wf {Δ} {A} {t} {u} {σ} p w a ok s) =
        subst (trCtx Γ L.⊢tm real Δ (trTy A) (tr t) (tr u) [ trSub σ ]tm ∶_)
          (sym (tr-ty-sub (arr A t u) σ (ar-ty a)))
          (LS.tm[] closed₂ (Real p w a ok (tr-ty a)) (tr-sub w s))
      tr-tm {Γ} (S.cst-wf {k} w v) =
        subst (trCtx Γ L.⊢tm cst k ∶_) (sym (cst-fix k)) (L.cst-wf (tr-ctx w) v)

      -- the context of the substitution's target is needed for the
      -- types of its entries
      tr-sub : ∀ {Γ σ Δ} → Δ S.⊢ctx → Γ S.⊢sub σ ∶ Δ → trCtx Γ L.⊢sub trSub σ ∶ trCtx Δ
      tr-sub _ (S.⟨⟩-wf w) = L.⟨⟩-wf (tr-ctx w)
      tr-sub {Γ} (S.▸-wf {A = A} w a) (S.,-wf {σ} {t = t} s d) =
        L.,-wf (tr-sub w s)
          (subst (trCtx Γ L.⊢tm tr t ∶_) (tr-ty-sub A σ (ar-ty a)) (tr-tm d))

    ----------------------------------------------------------------
    -- Consequence: every source-derivable type is inhabited in the
    -- target after translation (the INH transfer of Theorem 6.4).

    inhabit : ∀ {Γ t A} → Γ S.⊢tm t ∶ A →
              Σ Tm (λ t′ → trCtx Γ L.⊢tm t′ ∶ trTy A)
    inhabit {t = t} d = tr t , tr-tm d
