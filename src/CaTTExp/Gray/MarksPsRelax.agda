------------------------------------------------------------------------
-- Relaxing the ps* premises of (PS-fac) and (OP-ps) to top-only ps
-- (ledger S47; notes/invertibility-markings.md §2, Theorem 2.2′ and
-- Corollary 2.4).
--
-- CaTTExp.Gray.Marks now encodes (PS-fac) and (OP-ps) with ps
-- premises. This module keeps the earlier rule, with ps* premises, as
-- `judge*` (the same decision procedure with `psFac*`, `grayInv*`,
-- `grayPs*` in place of `psFac`, `grayInv`, `grayPs`; every other
-- clause is copied unchanged), and proves:
--
--   * premise containment: on any list of factors in which a positive
--     factor that is ps* is also ps, the old premises imply the new
--     ones                         (psFac*⇒psFac, grayInv*⇒grayInv,
--                                    grayPs*⇒grayPs)
--   * that side hypothesis holds for every term whose syntactic type
--     has dimension ≥ 2, i.e. hom-dimension ≥ 1, at every fuel and
--     with any marks                                      (pss⇒ps)
--
-- The examples separating the two rules (the new rule accepts, the old
-- one rejects) are in CaTTExp.Gray.MarksPsRelaxExamples.
--
-- Not proved here: containment of the whole old judgment in the new
-- one, term by term. That needs, for a derivable coh, that the image
-- under γ of a cell of positive hom-dimension in Θ has a type of
-- dimension ≥ 2 (typing of γ and dim-[]). This is argued on paper in
-- notes/invertibility-markings.md §2. The lemmas above are about the
-- rule premises only: `pss⇒ps` is stated for the new `judge`, and a
-- term-level proof would also need its analogue for `judge*` and a
-- simultaneous induction over the inv, ps and ps* components. Soundness of the relaxed rules is Theorem 2.2′
-- (paper, from the verified researcher answer), not encoded.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksPsRelax (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Gray.Support 𝕊
open import CaTTExp.Gray.Typing 𝕊
open import CaTTExp.Gray.Marks 𝕊
open import CaTTExp.Gray.MarksSubst 𝕊 using (judge-star)

------------------------------------------------------------------------
-- The earlier rule: (PS-fac) and (OP-ps) with ps* premises.

psFac* : Bool → List (Nat × IP) → Bool
psFac* seen []             = false
psFac* seen ((d , j) ∷ xs) = (seen ∧ pos d ∧ jpss j) ∨ psFac* (seen ∨ pos d) xs

grayInv* : List (Nat × IP) → Bool
grayInv* xs =
     any (λ x → pos (fst x) ∧ jinv (snd x)) xs                 -- INV-fac
  ∨ all (λ x → not (pos (fst x)) ∧ jinv (snd x)) xs            -- INV-obj
  ∨ psFac* false xs                                           -- PS-fac (ps*)

grayPs* : List (Nat × IP) → Bool
grayPs* xs = grayInv* xs ∨ any (λ x → pos (fst x) ∧ jpss (snd x)) xs

invC* psC* : Ctx → Ty → Tm → Tm → List IP → Bool
invC* Θ A t u comps =
  cohCase Θ A t u ∨ (opCase Θ A t u ∧ all (λ g → grayInv* (facOf (cells Θ) comps g)) (topT (homs Θ)))
psC* Θ A t u comps =
  opCase Θ A t u ∧ all (λ g → grayPs* (facOf (cells Θ) comps g)) (topT (homs Θ))

mutual
  judge* : Nat → Marks → Ctx → Tm → IP
  judge* n ms Γ (var x) =
    let i = hasMark isInvM ms x ∨ objRule ms (lookup Γ x)
        p = hasMark isPsM ms x ∨ (i ∧ hdAtLeast 1 (lookup Γ x))
    in ip i p (star* n ms Γ (lookup Γ x) p)
  judge* n ms Γ (cst k) =
    let i = objRule ms (just (ty k))
        p = i ∧ hdAtLeast 1 (just (ty k))
    in ip i p (star* n ms Γ (just (ty k)) p)
  judge* n ms Γ (coh Θ ⋆ γ) = ip false false false
  judge* n ms Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSub* n ms Γ γ
        ty'   = just (arr A t u [ γ ]ty)
        i     = invC* Θ A t u comps ∨ objRule ms ty'
        p     = psC* Θ A t u comps ∨ (i ∧ hdAtLeast 1 ty')
    in ip i p (star* n ms Γ ty' p)

  judgeSub* : Nat → Marks → Ctx → Sub → List IP
  judgeSub* n ms Γ ⟨⟩       = []
  judgeSub* n ms Γ (γ ,ₛ t) = judgeSub* n ms Γ γ ++ (judge* n ms Γ t ∷ [])

  star* : Nat → Marks → Ctx → Maybe Ty → Bool → Bool
  star* n ms Γ nothing  p = false
  star* n ms Γ (just A) p = (dim A ==ℕ 1) ∨ (p ∧ ((dim A ==ℕ 2) ∨ bdStar* n ms Γ A))

  bdStar* : Nat → Marks → Ctx → Ty → Bool
  bdStar* zero    ms Γ A           = false
  bdStar* (suc n) ms Γ ⋆           = false
  bdStar* (suc n) ms Γ (arr A s u) = jpss (judge* n ms Γ s) ∧ jpss (judge* n ms Γ u)

judgeT* : Marks → Ctx → Tm → IP
judgeT* ms Γ t = judge* (fuelOf Γ t) ms Γ t

------------------------------------------------------------------------
-- Premise containment.

private
  ∨-mono : ∀ {a b c d} → (T a → T c) → (T b → T d) → T (a ∨ b) → T (c ∨ d)
  ∨-mono {true}  {c = true}  f g p = tt
  ∨-mono {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-mono {false} {c = true}  f g p = tt
  ∨-mono {false} {c = false} f g p = g p

-- Every positive factor that is ps* is ps.
OK : Nat × IP → Set
OK (d , j) = T (pos d) → T (jpss j) → T (jps j)

data AllOK : List (Nat × IP) → Set where
  []  : AllOK []
  _∷_ : ∀ {x xs} → OK x → AllOK xs → AllOK (x ∷ xs)

private
  step : ∀ seen d j → OK (d , j) → T (seen ∧ pos d ∧ jpss j) → T (seen ∧ pos d ∧ jps j)
  step true (suc _) j h p = h tt p
  step true zero    j h ()
  step false d      j h ()

psFac*⇒psFac : ∀ seen xs → AllOK xs → T (psFac* seen xs) → T (psFac seen xs)
psFac*⇒psFac seen []             []      ()
psFac*⇒psFac seen ((d , j) ∷ xs) (h ∷ a) =
  ∨-mono {seen ∧ pos d ∧ jpss j} {_} {seen ∧ pos d ∧ jps j} (step seen d j h) (psFac*⇒psFac (seen ∨ pos d) xs a)

private
  anyPs : ∀ xs → AllOK xs →
          T (any (λ x → pos (fst x) ∧ jpss (snd x)) xs) → T (any (λ x → pos (fst x) ∧ jps (snd x)) xs)
  anyPs []             []      ()
  anyPs ((d , j) ∷ xs) (h ∷ a) = ∨-mono {pos d ∧ jpss j} {_} {pos d ∧ jps j} (step true d j h) (anyPs xs a)

grayInv*⇒grayInv : ∀ xs → AllOK xs → T (grayInv* xs) → T (grayInv xs)
grayInv*⇒grayInv xs a =
  ∨-mono {any (λ x → pos (fst x) ∧ jinv (snd x)) xs} {_}
         {any (λ x → pos (fst x) ∧ jinv (snd x)) xs} (λ p → p)
    (∨-mono {all (λ x → not (pos (fst x)) ∧ jinv (snd x)) xs} {_}
            {all (λ x → not (pos (fst x)) ∧ jinv (snd x)) xs} (λ p → p)
            (psFac*⇒psFac false xs a))

grayPs*⇒grayPs : ∀ xs → AllOK xs → T (grayPs* xs) → T (grayPs xs)
grayPs*⇒grayPs xs a = ∨-mono {grayInv* xs} {_} {grayInv xs} (grayInv*⇒grayInv xs a) (anyPs xs a)

------------------------------------------------------------------------
-- The side hypothesis holds at hom-dimension ≥ 1: for a term whose
-- syntactic type has dimension ≥ 2, ps* implies ps (any fuel, marks).

private
  star-ps : ∀ n ms Γ A p → T (1 <ℕ dim A) → T (star n ms Γ (just A) p) → T p
  star-ps n ms Γ (arr (arr A _ _) _ _) p _ s with p
  ... | true  = tt
  ... | false = s
  star-ps n ms Γ ⋆         p () s
  star-ps n ms Γ (arr ⋆ _ _) p () s

pss⇒ps : ∀ n ms Γ t A → typeOf Γ t ≡ just A → T (1 <ℕ dim A) →
         T (jpss (judge n ms Γ t)) → T (jps (judge n ms Γ t))
pss⇒ps n ms Γ t A e d p =
  star-ps n ms Γ A (jps (judge n ms Γ t)) d
    (subst (λ m → T (star n ms Γ m (jps (judge n ms Γ t)))) e
      (subst T (judge-star n ms Γ t) p))
