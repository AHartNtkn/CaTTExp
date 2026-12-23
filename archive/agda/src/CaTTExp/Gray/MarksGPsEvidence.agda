------------------------------------------------------------------------
-- Evidence for `ps`, with conjugation (spec §3.7 "Conjugation evidence
-- for ps", adopted 2026-12-22; ledger E11 (B2); soundness on paper in
-- notes/marks-soundness.md §5), over the kernel's mark judgment
-- CaTTExp.Gray.MarksG (through the term-mark judgment of
-- Gray.MarksGTermJudge and the inv evidence of Gray.MarksGSaturation).
--
-- Two mutually defined evidence forms:
--   IEv (for `t inv`)
--     base e            an evidence term of Gray.MarksGSaturation
--     canIP ies pes     can-intro whose argument judgments are upgraded
--                       by inv evidence (ies) and by ps evidence (pes),
--                       then fed to MarksG's invC (so ps evidence reaches
--                       the ps premises of (PS-fac)), or (OBJ-k)
--   PEv (for `t ps`)
--     pjud              the judgment itself
--     pinv e            (INV⇒PS): t inv by e, at hom-dimension ≥ 1
--     conj θ t′ eθ e′   θ : t ⇛ t′ or θ : t′ ⇛ t, θ inv by eθ, t′ ps by e′
--     pcan ies pes      can-intro for ps: (OP-ps) at hd ≥ 1 on upgraded
--                       arguments (or inv on them, as the judgment does)
--
-- Proved here: `pjud` is the kernel's ps judgment (`pjud-conservative`);
-- `base` is the inv evidence layer unchanged (`base-conservative`);
-- `canIP` with no upgrades is the old `can []` (`canIP-conservative`).
-- Examples with cc = ccV are in Gray.MarksGPsEvExamples.
--
-- Scope, stated honestly:
--  * soundness of conj (repleteness of the ps reading) and of the other
--    forms is on paper (marks-soundness.md §5), not encoded;
--  * as in Gray.MarksGSaturation: t itself is assumed well typed; the
--    terms evidence introduces (θ, t′) are type-checked by `wt`, and
--    their types read off by `typeOf`;
--  * `base` evidence keeps its own sub-evidence in the old form, so ps
--    evidence does not reach inside inv-intro or (INV-clock) premises
--    (only through canIP at the top and recursively in canIP/pcan);
--  * the empty signature, generic in cc, as for Gray.MarksGSaturation;
--  * FULL's mark premises with ps evidence (spec §3.7) are not encoded:
--    there is no ps evidence in the mark premises of substitutions
--    (Gray.MarksGEvSubst carries inv evidence only), and FULL is not
--    part of this kernel fragment;
--  * what conj checks: `between` compares the two boundaries of θ's
--    type with t and t′ syntactically; together with `wt Γ θ` this is
--    what makes θ one dimension above t and gives t and t′ the same
--    type (no separate dimension or type test; `wt Γ t′` is redundant,
--    and t's well-typedness follows for conj rather than being assumed);
--  * conj has no hd ≥ 1 restriction, unlike pinv and pcan: it transfers
--    a ps mark at hd 0 (or on an object) if one is declared. This is
--    sound by the same repleteness and harmless for the pure rules,
--    which read ps only at dⱼ ≥ 1, but differs from MarksG's convention
--    for derived ps;
--  * pcan does not consult the term marks on t itself (pjud covers it);
--  * the spec's remark that a context without ps marks has no ps
--    evidence (Prop. 8.2 unaffected) is not proved here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅)

module CaTTExp.Gray.MarksGPsEvidence
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGTermJudge ∅ cc
open import CaTTExp.Gray.MarksGSaturation cc
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG using (typeOf)

-- set the ps component at position i
upPs : Nat → List IP → List IP
upPs _       []       = []
upPs zero    (j ∷ js) = ip (jinv j) true ∷ js
upPs (suc n) (j ∷ js) = j ∷ upPs n js

-- θ's type has t and t′ as its two boundary cells, in either order
between : Maybe Ty → Tm → Tm → Bool
between (just (arr A a b)) t t′ = ((a ==Tm t) ∧ (b ==Tm t′)) ∨ ((a ==Tm t′) ∧ (b ==Tm t))
between _                  t t′ = false

mutual
  data IEv : Set where
    base  : Ev → IEv
    canIP : List (Nat × IEv) → List (Nat × PEv) → IEv

  data PEv : Set where
    pjud : PEv
    pinv : IEv → PEv
    conj : (θ t′ : Tm) → IEv → PEv → PEv
    pcan : List (Nat × IEv) → List (Nat × PEv) → PEv

mutual
  checkI : Marks → TMarks → Ctx → Tm → IEv → Bool
  checkI ms tm Γ t (base e) = checkEvT ms tm Γ t e
  checkI ms tm Γ (coh Θ (arr A t u) γ) (canIP ies pes) =
    invC ms Θ A t u (upAllP ms tm Γ (subTms γ) pes (upAllI ms tm Γ (subTms γ) ies (judgeSubM ms tm Γ γ)))
         (subTms γ)
    ∨ objRule ms (just (arr A t u [ γ ]ty))
  checkI ms tm Γ _ (canIP _ _) = false

  checkP : Marks → TMarks → Ctx → Tm → PEv → Bool
  checkP ms tm Γ t pjud = jps (judgeM ms tm Γ t)
  checkP ms tm Γ t (pinv e) = hdAtLeast 1 (typeOf Γ t) ∧ checkI ms tm Γ t e
  checkP ms tm Γ t (conj θ t′ eθ e′) =
       wt Γ θ ∧ wt Γ t′ ∧ between (typeOf Γ θ) t t′
     ∧ checkI ms tm Γ θ eθ ∧ checkP ms tm Γ t′ e′
  checkP ms tm Γ (coh Θ (arr A t u) γ) (pcan ies pes) =
    let comps = upAllP ms tm Γ (subTms γ) pes (upAllI ms tm Γ (subTms γ) ies (judgeSubM ms tm Γ γ))
        ty'   = just (arr A t u [ γ ]ty)
    in hdAtLeast 1 ty'
       ∧ (psC ms Θ A t u comps (subTms γ) ∨ (invC ms Θ A t u comps (subTms γ) ∨ objRule ms ty'))
  checkP ms tm Γ _ (pcan _ _) = false

  upAllI : Marks → TMarks → Ctx → List Tm → List (Nat × IEv) → List IP → List IP
  upAllI ms tm Γ ts []             js = js
  upAllI ms tm Γ ts ((i , e) ∷ es) js = upAllI ms tm Γ ts es (upI ms tm Γ (nthTm i ts) i e js)

  upI : Marks → TMarks → Ctx → Maybe Tm → Nat → IEv → List IP → List IP
  upI ms tm Γ (just a) i e js = if checkI ms tm Γ a e then upInv i js else js
  upI ms tm Γ nothing  i e js = js

  upAllP : Marks → TMarks → Ctx → List Tm → List (Nat × PEv) → List IP → List IP
  upAllP ms tm Γ ts []             js = js
  upAllP ms tm Γ ts ((i , e) ∷ es) js = upAllP ms tm Γ ts es (upP ms tm Γ (nthTm i ts) i e js)

  upP : Marks → TMarks → Ctx → Maybe Tm → Nat → PEv → List IP → List IP
  upP ms tm Γ (just a) i e js = if checkP ms tm Γ a e then upPs i js else js
  upP ms tm Γ nothing  i e js = js

-- over variable marks only
checkIv : Marks → Ctx → Tm → IEv → Bool
checkIv ms = checkI ms []

checkPv : Marks → Ctx → Tm → PEv → Bool
checkPv ms = checkP ms []

-- conservativity
pjud-conservative : ∀ ms Γ t → checkPv ms Γ t pjud ≡ (ms , Γ) ⊢ t ps
pjud-conservative ms Γ t = cong jps (judgeM-conservative ms Γ t)

base-conservative : ∀ ms Γ t e → checkIv ms Γ t (base e) ≡ checkEv ms Γ t e
base-conservative ms Γ t e = refl

canIP-conservative : ∀ ms tm Γ t → checkI ms tm Γ t (canIP [] []) ≡ checkEvT ms tm Γ t (can [])
canIP-conservative ms tm Γ (var x)               = refl
canIP-conservative ms tm Γ (cst k)               = refl
canIP-conservative ms tm Γ (coh Θ ⋆ γ)           = refl
canIP-conservative ms tm Γ (coh Θ (arr A t u) γ) = refl
