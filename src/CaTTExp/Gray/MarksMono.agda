------------------------------------------------------------------------
-- The whole mark judgment of CaTTExp.Gray.Marks is positive: it is
-- monotone in the variable marks (towards the ledger S37(c) remainder).
--
-- `Gray/MarksClauses.agda` shows that the two coherence rules (COH-inv/
-- OP-inv and OP-ps) are positive clause bodies. It leaves out the
-- parts of `judge` that are not coherence clauses:
--   (VAR)     a marked variable has its marks;
--   (OBJ-k)   `objRule`: the 0-target of t's type is marked grpd_k with
--             k ≤ hd(t), so t is inv (a rule on the type);
--   (INV⇒PS)  t inv and hd(t) ≥ 1, so t ps (a derived atom);
--   (PS*)     the recursive ps* check on the boundary terms.
-- This module proves that the full judgment, with all four, is monotone
-- in the marks: if every mark of ms is a mark of ms′ (`_≼_`, for every
-- mark predicate), then each of inv, ps, ps* judged under ms holds under
-- ms′ (`judge-mono` at fixed fuel, for any term, typed or not; and
-- `judgeT-mono` at the canonical fuel). This is the semantic content
-- (positivity) of the S37(c) remainder: adding marks, to a context or
-- by entailment, never removes a derived mark. It does NOT express
-- (OBJ-k), (INV⇒PS) and (PS*) as explicit clauses (of
-- `Binder/FreeModelMarkPos`'s clause type or any other), does not
-- translate MarksClauses' bodies into that type, and proves no
-- least-fixed-point characterization; those stay open.
--
-- For every signature 𝕊 (constants are handled by (OBJ-k) and
-- (INV⇒PS) on their declared type).
--
-- Not covered: the term-mark judgment's monotonicity in term marks is
-- `MarksTermClosure.judgeM-mono`; monotonicity of the uniform-L
-- judgment (`Uniform/MarksRepaired`) in the marks is
-- `MarksRepairedClauses.invU⁺-mono` for its positive form; neither is
-- restated here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksMono (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Gray.Support 𝕊
open import CaTTExp.Gray.Typing 𝕊
open import CaTTExp.Gray.Marks 𝕊
open import CaTTExp.Gray.MarksSubst 𝕊
  using (_⇒B_; IP≤; Pw; []; _∷_; invC-mono; psC-mono)

private
  ∨-m : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-m {true}  {c = true}  f g p = tt
  ∨-m {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-m {false} {c = true}  f g p = tt
  ∨-m {false} {c = false} f g p = g p

  ∧-m : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-m {true} {c = true}  f g p = g p
  ∧-m {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-m {false} f g ()

  id⇒ : ∀ {a} → a ⇒B a
  id⇒ p = p

  pw-snoc : ∀ {xs ys x y} → Pw IP≤ xs ys → IP≤ x y →
            Pw IP≤ (xs ++ (x ∷ [])) (ys ++ (y ∷ []))
  pw-snoc []       q = q ∷ []
  pw-snoc (r ∷ rs) q = r ∷ pw-snoc rs q

-- every mark of ms is a mark of ms′, for every predicate on marks
_≼_ : Marks → Marks → Set
ms ≼ ms′ = ∀ p x → hasMark p ms x ⇒B hasMark p ms′ x

objAt-mono : ∀ {ms ms′} → ms ≼ ms′ → ∀ n e → objAt ms n e ⇒B objAt ms′ n e
objAt-mono h n nothing ()
objAt-mono h n (just (_ , var C)) = ∧-m (h (grpdLe (n ∸ 1)) C) (id⇒ {1 <ℕ n})
objAt-mono h n (just (_ , coh _ _ _)) ()
objAt-mono h n (just (_ , cst _)) ()

objRule-mono : ∀ {ms ms′} → ms ≼ ms′ → ∀ m → objRule ms m ⇒B objRule ms′ m
objRule-mono h nothing ()
objRule-mono h (just A) = objAt-mono h (dim A) (endsTy A)

module _ {ms ms′ : Marks} (h : ms ≼ ms′) where
  mutual
    judge-mono : ∀ n Γ t → IP≤ (judge n ms Γ t) (judge n ms′ Γ t)
    judge-mono n Γ (var x) = i⇒ , p⇒ , star-mono n Γ (lookup Γ x) p⇒
      where
      i⇒ = ∨-m (h isInvM x) (objRule-mono h (lookup Γ x))
      p⇒ = ∨-m (h isPsM x) (∧-m i⇒ (id⇒ {hdAtLeast 1 (lookup Γ x)}))
    judge-mono n Γ (cst k) = i⇒ , p⇒ , star-mono n Γ (just (ty k)) p⇒
      where
      i⇒ = objRule-mono h (just (ty k))
      p⇒ = ∧-m i⇒ (id⇒ {hdAtLeast 1 (just (ty k))})
    judge-mono n Γ (coh Θ ⋆ γ) = id⇒ , id⇒ , id⇒
    judge-mono n Γ (coh Θ (arr A t u) γ) = i⇒ , p⇒ , star-mono n Γ ty′ p⇒
      where
      cm  = judgeSub-mono n Γ γ
      ty′ = just (arr A t u [ γ ]ty)
      i⇒  = ∨-m (invC-mono Θ A t u cm) (objRule-mono h ty′)
      p⇒  = ∨-m (psC-mono Θ A t u cm) (∧-m i⇒ (id⇒ {hdAtLeast 1 ty′}))

    judgeSub-mono : ∀ n Γ γ → Pw IP≤ (judgeSub n ms Γ γ) (judgeSub n ms′ Γ γ)
    judgeSub-mono n Γ ⟨⟩       = []
    judgeSub-mono n Γ (γ ,ₛ t) = pw-snoc (judgeSub-mono n Γ γ) (judge-mono n Γ t)

    star-mono : ∀ n Γ m {p p′} → p ⇒B p′ → star n ms Γ m p ⇒B star n ms′ Γ m p′
    star-mono n Γ nothing  pp ()
    star-mono n Γ (just A) pp = ∨-m id⇒ (∧-m pp (∨-m id⇒ (bdStar-mono n Γ A)))

    bdStar-mono : ∀ n Γ A → bdStar n ms Γ A ⇒B bdStar n ms′ Γ A
    bdStar-mono zero    Γ A ()
    bdStar-mono (suc n) Γ ⋆ ()
    bdStar-mono (suc n) Γ (arr A s u) =
      ∧-m (snd (snd (judge-mono n Γ s))) (snd (snd (judge-mono n Γ u)))

  judgeT-mono : ∀ Γ t → IP≤ (judgeT ms Γ t) (judgeT ms′ Γ t)
  judgeT-mono Γ t = judge-mono (fuelOf Γ t) Γ t

-- Example: adding a mark to the front of the list is an instance of ≼.
≼-cons : ∀ m ms → ms ≼ (m ∷ ms)
≼-cons m ms p x q with (fst m ==ℕ x) ∧ p (snd m)
... | true  = tt
... | false = q
