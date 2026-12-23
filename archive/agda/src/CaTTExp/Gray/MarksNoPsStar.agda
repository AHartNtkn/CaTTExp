------------------------------------------------------------------------
-- `ps*` is a definition over `ps`, not a judgment of its own
-- (notes/vestigial-review.md §3.1; ledger S49(a)).
--
-- CaTTExp.Gray.Marks computes three Booleans per term, `jinv`, `jps`
-- and `jpss` (inv, ps, ps*), in one mutual recursion `judge`. Since the
-- (PS-fac)/(OP-ps) premises were relaxed to top-only ps (ledger S47),
-- no rule other than (PS*) itself (whose boundary recursion reads ps*)
-- reads ps* any more. This module makes that precise:
--
--   * `judge₀` is the same decision procedure with the ps* component
--     dropped (it returns `ip i p false`), and it needs no fuel;
--   * `forget-judge`: for every fuel n, marks, context and term,
--     dropping the ps* component of `judge n` gives `judge₀`. So the inv
--     and ps judgments of the two-tier rule set are exactly those of the
--     rule set without ps* (`inv-same`, `ps-same`);
--   * `pss-def`: the ps* component of `judge` is the predicate `psStar`,
--     defined from the ps judgment of `judge₀` alone (the term is ps,
--     and recursively its boundary terms are ps*; at hom-dimension 1
--     ps* is ps, at hom-dimension 0 it holds trivially, and objects
--     are never ps*).
--
-- Together: removing ps* from the kernel's list of judgments changes no
-- inv or ps judgment, and ps* remains available as an abbreviation.
-- The mark list of CaTTExp.Gray.Marks never had a ps* mark, so no
-- declaration is affected in the encoding. (The spec's former
-- declaration form `(x : A)^{ps*}` is the ps mark on x together with ps
-- on the boundary variables of A, which are marks on their own
-- declarations.)
--
-- Scope: the two-tier rule set of CaTTExp.Gray.Marks (spec §3.3). The
-- uniform rules (CaTTExp.Uniform.MarksRepaired) never read the ps*
-- field of their `IP` records (`psV` has no ps* branch); only the
-- comparison definition `psBin*` does, so there is nothing to prove there.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksNoPsStar (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Gray.Support 𝕊
open import CaTTExp.Gray.Typing 𝕊
open import CaTTExp.Gray.Marks 𝕊

------------------------------------------------------------------------
-- Dropping the ps* component.

forget : IP → IP
forget (ip i p _) = ip i p false

forgetF : Nat × IP → Nat × IP
forgetF (d , j) = d , forget j

mapL : {A B : Set} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

------------------------------------------------------------------------
-- The rule premises read only the inv and ps components.

any-forget : (p : Nat × IP → Bool) → (∀ x → p (forgetF x) ≡ p x)
           → ∀ xs → any p (mapL forgetF xs) ≡ any p xs
any-forget p h []       = refl
any-forget p h (x ∷ xs) = cong₂ _∨_ (h x) (any-forget p h xs)

all-forget : (p : Nat × IP → Bool) → (∀ x → p (forgetF x) ≡ p x)
           → ∀ xs → all p (mapL forgetF xs) ≡ all p xs
all-forget p h []       = refl
all-forget p h (x ∷ xs) = cong₂ _∧_ (h x) (all-forget p h xs)

psFac-forget : ∀ seen xs → psFac seen (mapL forgetF xs) ≡ psFac seen xs
psFac-forget seen []                   = refl
psFac-forget seen ((d , ip i p s) ∷ xs) =
  cong ((seen ∧ pos d ∧ p) ∨_) (psFac-forget (seen ∨ pos d) xs)

grayInv-forget : ∀ xs → grayInv (mapL forgetF xs) ≡ grayInv xs
grayInv-forget xs =
  cong₂ _∨_ (any-forget (λ x → pos (fst x) ∧ jinv (snd x)) hInv xs)
    (cong₂ _∨_ (all-forget (λ x → not (pos (fst x)) ∧ jinv (snd x)) hObj xs)
               (psFac-forget false xs))
  where
  hInv : ∀ x → (pos (fst (forgetF x)) ∧ jinv (snd (forgetF x))) ≡ (pos (fst x) ∧ jinv (snd x))
  hInv (d , ip i p s) = refl
  hObj : ∀ x → (not (pos (fst (forgetF x))) ∧ jinv (snd (forgetF x))) ≡ (not (pos (fst x)) ∧ jinv (snd x))
  hObj (d , ip i p s) = refl

grayPs-forget : ∀ xs → grayPs (mapL forgetF xs) ≡ grayPs xs
grayPs-forget xs =
  cong₂ _∨_ (grayInv-forget xs) (any-forget (λ x → pos (fst x) ∧ jps (snd x)) h xs)
  where
  h : ∀ x → (pos (fst (forgetF x)) ∧ jps (snd (forgetF x))) ≡ (pos (fst x) ∧ jps (snd x))
  h (d , ip i p s) = refl

nthIP-forget : ∀ w cs → nthIP w (mapL forget cs) ≡ forget (nthIP w cs)
nthIP-forget w       []       = refl
nthIP-forget zero    (c ∷ cs) = refl
nthIP-forget (suc w) (c ∷ cs) = nthIP-forget w cs

facOf-forget : ∀ cells cs g → facOf cells (mapL forget cs) g ≡ mapL forgetF (facOf cells cs g)
facOf-forget cells cs []      = refl
facOf-forget cells cs (w ∷ g) =
  cong₂ _∷_ (cong (dimOf cells w ,_) (nthIP-forget w cs)) (facOf-forget cells cs g)

allT-ext : (p q : Tuple → Bool) → (∀ g → p g ≡ q g) → ∀ gs → all p gs ≡ all q gs
allT-ext p q h []       = refl
allT-ext p q h (g ∷ gs) = cong₂ _∧_ (h g) (allT-ext p q h gs)

invC-forget : ∀ Θ A t u cs → invC Θ A t u (mapL forget cs) ≡ invC Θ A t u cs
invC-forget Θ A t u cs =
  cong (λ b → cohCase Θ A t u ∨ (opCase Θ A t u ∧ b))
    (allT-ext _ _ (λ g → trans (cong grayInv (facOf-forget (cells Θ) cs g))
                               (grayInv-forget (facOf (cells Θ) cs g)))
              (topT (homs Θ)))

psC-forget : ∀ Θ A t u cs → psC Θ A t u (mapL forget cs) ≡ psC Θ A t u cs
psC-forget Θ A t u cs =
  cong (opCase Θ A t u ∧_)
    (allT-ext _ _ (λ g → trans (cong grayPs (facOf-forget (cells Θ) cs g))
                               (grayPs-forget (facOf (cells Θ) cs g)))
              (topT (homs Θ)))

------------------------------------------------------------------------
-- The rule set without ps*.

mutual
  judge₀ : Marks → Ctx → Tm → IP
  judge₀ ms Γ (var x) =
    let i = hasMark isInvM ms x ∨ objRule ms (lookup Γ x)
        p = hasMark isPsM ms x ∨ (i ∧ hdAtLeast 1 (lookup Γ x))
    in ip i p false
  judge₀ ms Γ (cst k) =
    let i = objRule ms (just (ty k))
        p = i ∧ hdAtLeast 1 (just (ty k))
    in ip i p false
  judge₀ ms Γ (coh Θ ⋆ γ) = ip false false false
  judge₀ ms Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSub₀ ms Γ γ
        ty'   = just (arr A t u [ γ ]ty)
        i     = invC Θ A t u comps ∨ objRule ms ty'
        p     = psC Θ A t u comps ∨ (i ∧ hdAtLeast 1 ty')
    in ip i p false

  judgeSub₀ : Marks → Ctx → Sub → List IP
  judgeSub₀ ms Γ ⟨⟩       = []
  judgeSub₀ ms Γ (γ ,ₛ t) = judgeSub₀ ms Γ γ ++ (judge₀ ms Γ t ∷ [])

mapL-++ : {A B : Set} (f : A → B) (xs ys : List A) → mapL f (xs ++ ys) ≡ mapL f xs ++ mapL f ys
mapL-++ f []       ys = refl
mapL-++ f (x ∷ xs) ys = cong (f x ∷_) (mapL-++ f xs ys)

------------------------------------------------------------------------
-- Main theorem: dropping ps* from `judge n` gives `judge₀`, at every fuel.

mutual
  forget-judge : ∀ n ms Γ t → forget (judge n ms Γ t) ≡ judge₀ ms Γ t
  forget-judge n ms Γ (var x) = refl
  forget-judge n ms Γ (cst k) = refl
  forget-judge n ms Γ (coh Θ ⋆ γ) = refl
  forget-judge n ms Γ (coh Θ (arr A t u) γ) =
    trans (cong₂ G (sym (invC-forget Θ A t u cs)) (sym (psC-forget Θ A t u cs)))
          (cong (λ cs′ → G (invC Θ A t u cs′) (psC Θ A t u cs′)) (forget-sub n ms Γ γ))
    where
    ty' = just (arr A t u [ γ ]ty)
    cs  = judgeSub n ms Γ γ
    G : Bool → Bool → IP
    G a b = ip (a ∨ objRule ms ty') (b ∨ ((a ∨ objRule ms ty') ∧ hdAtLeast 1 ty')) false

  forget-sub : ∀ n ms Γ γ → mapL forget (judgeSub n ms Γ γ) ≡ judgeSub₀ ms Γ γ
  forget-sub n ms Γ ⟨⟩       = refl
  forget-sub n ms Γ (γ ,ₛ t) =
    trans (mapL-++ forget (judgeSub n ms Γ γ) (judge n ms Γ t ∷ []))
          (cong₂ _++_ (forget-sub n ms Γ γ) (cong (_∷ []) (forget-judge n ms Γ t)))

-- The inv and ps judgments do not depend on ps*.
inv-same : ∀ ms Γ t → (ms , Γ) ⊢ t inv ≡ jinv (judge₀ ms Γ t)
inv-same ms Γ t = cong jinv (forget-judge (fuelOf Γ t) ms Γ t)

ps-same : ∀ ms Γ t → (ms , Γ) ⊢ t ps ≡ jps (judge₀ ms Γ t)
ps-same ms Γ t = cong jps (forget-judge (fuelOf Γ t) ms Γ t)

------------------------------------------------------------------------
-- ps* is defined from the ps judgment of `judge₀` alone.

mutual
  -- psStar n ms Γ t: the term t is ps*, read off ps (fuel n for the
  -- descent into boundaries, as in `judge`).
  psStar : Nat → Marks → Ctx → Tm → Bool
  psStar n ms Γ t = starDef n ms Γ (typeOf Γ t) (jps (judge₀ ms Γ t))

  starDef : Nat → Marks → Ctx → Maybe Ty → Bool → Bool
  starDef n ms Γ nothing  p = false
  starDef n ms Γ (just A) p = (dim A ==ℕ 1) ∨ (p ∧ ((dim A ==ℕ 2) ∨ bdDef n ms Γ A))

  bdDef : Nat → Marks → Ctx → Ty → Bool
  bdDef zero    ms Γ A           = false
  bdDef (suc n) ms Γ ⋆           = false
  bdDef (suc n) ms Γ (arr A s u) = psStar n ms Γ s ∧ psStar n ms Γ u

-- The type `judge` reads for each kind of term is `typeOf`.
mutual
  pss-def : ∀ n ms Γ t → jpss (judge n ms Γ t) ≡ psStar n ms Γ t
  pss-def n ms Γ (var x) = star-def n ms Γ (lookup Γ x) _
  pss-def n ms Γ (cst k) = star-def n ms Γ (just (ty k)) _
  pss-def n ms Γ (coh Θ ⋆ γ) = refl
  pss-def n ms Γ (coh Θ (arr A t u) γ) =
    trans (star-def n ms Γ (just (arr A t u [ γ ]ty)) _)
          (cong (starDef n ms Γ (just (arr A t u [ γ ]ty)))
                (cong jps (forget-judge n ms Γ (coh Θ (arr A t u) γ))))

  star-def : ∀ n ms Γ mA p → star n ms Γ mA p ≡ starDef n ms Γ mA p
  star-def n ms Γ nothing  p = refl
  star-def n ms Γ (just A) p = cong (λ b → (dim A ==ℕ 1) ∨ (p ∧ ((dim A ==ℕ 2) ∨ b))) (bd-def n ms Γ A)

  bd-def : ∀ n ms Γ A → bdStar n ms Γ A ≡ bdDef n ms Γ A
  bd-def zero    ms Γ A           = refl
  bd-def (suc n) ms Γ ⋆           = refl
  bd-def (suc n) ms Γ (arr A s u) = cong₂ _∧_ (pss-def n ms Γ s) (pss-def n ms Γ u)

-- At the fuel the judgment uses.
pss-is-psStar : ∀ ms Γ t → (ms , Γ) ⊢ t ps* ≡ psStar (fuelOf Γ t) ms Γ t
pss-is-psStar ms Γ t = pss-def (fuelOf Γ t) ms Γ t
