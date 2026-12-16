------------------------------------------------------------------------
-- A defect of SUB's first encoding, machine-checked, and its repair
-- (ledger S64(c⁗)(ii″)).
--
-- The first encoding of SUB (CaTTExp.Binder.Sub as merged in PR 1044)
-- read the profile π = (ms₁, …, msₙ; τ) off the telescope T, L, π by
-- taking entries of type tag ⋆ T as levels until the first entry of
-- type tag ⋆ L, which carried the tail. The number of levels was found
-- by matching L. Substituting L := T (a locally closed term) changes
-- what is matched: Sub(x; []; ∅) over a variable x : ⋆ has a valid
-- side condition, but its instance at x := ⊤ reads the level entry as
-- the tail and is left with an entry over: its side condition fails.
-- So the side condition was not stable under substitution
-- (BinderLaws.side-stable fails), and substitution was not admissible
-- for that interface: a typed occurrence had an untyped instance.
--
-- `oldReader` below is that reader verbatim (readProf, baseE, baseOf
-- of PR 1044, with the side condition of `sub`); `old-unstable`
-- checks the failure. The repair (CaTTExp.Binder.Sub now): the
-- occurrence's selector y carries n, and readProf reads exactly n
-- level entries, then the tail. Each test is then an equality test
-- that substitution preserves, so the side condition is stable
-- (CaTTExp.Binder.SubLaws); `new-stable-here` checks the same example.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV; NK; ⊤c)
open import CaTTExp.Binder.Sub using (SKind; sSub)

module CaTTExp.Binder.SubSideUnstable where

open import CaTTExp.Binder.SubOnly 𝕊₀ (λ _ → tt) (λ _ → true) ccV
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas NK SKind using (LC)
open SC using (tag; untag; entries; Base; base; isTop; overΓ; allL; closedMs; lenE)

module oldReader where
  readProf : Tm → Tm → List (List Mark × Ty)
           → Maybe (List (List Mark) × List Mark × List (List Mark × Ty))
  readProf T′ L′ [] = nothing
  readProf T′ L′ ((ms , A) ∷ es) =
    if A ==Ty tag ⋆ L′ then just ([] , ms , es)
    else if A ==Ty tag ⋆ T′ then
      (readProf T′ L′ es >>= λ { (ps , τ , rest) → just (ms ∷ ps , τ , rest) })
    else nothing

  baseE : List (List Mark × Ty) → Maybe (Base × List (List Mark × Ty))
  baseE (([] , tT) ∷ ([] , tL) ∷ es) with untag tT | untag tL
  ... | just (⋆ , T′) | just (⋆ , L′) with readProf T′ L′ es
  ...   | just (ps , τ , rest) =
    if isTop T′ ∧ overΓ L′ ∧ allL closedMs ps ∧ closedMs τ
    then just (base T′ L′ ps τ (3 + lenE ps) , rest) else nothing
  ...   | nothing = nothing
  baseE _ | _ | _ = nothing
  baseE _ = nothing

  baseOf : Ctx → Maybe Base
  baseOf Tel with baseE (entries Tel)
  ... | just (b , []) = just b
  ... | _             = nothing

  -- the side condition of `sub` (and ι)
  sideSub : Nat → Ctx → Bool
  sideSub y Tel = (y ==ℕ 0) ∧ is-just (baseOf Tel)

one : Tm
one = cst ⊤c

-- Sub(x; []; ∅) over x : ⋆ (one level with no marks, no tail)
Δ : Ctx
Δ = ε ▸ tag ⋆ one ▸ tag ⋆ (var 0) ▸ tag ⋆ one ▸ tag ⋆ (var 0)

-- x := ⊤
σ : Sub
σ = ⟨⟩ ,ₛ one

lcσ : LC σ
lcσ = tt

_ : oldReader.sideSub 0 Δ ∷ oldReader.sideSub 0 (Δ [ σ ]tel) ∷ [] ≡ true ∷ false ∷ []
_ = refl

old-unstable : (∀ y Δ σ → LC σ → T (oldReader.sideSub y Δ) → T (oldReader.sideSub y (Δ [ σ ]tel))) → ⊥
old-unstable st = go (st 0 Δ σ lcσ tt)
  where
  go : T (oldReader.sideSub 0 (Δ [ σ ]tel)) → ⊥
  go ()

-- the repaired side condition, with the count n = 1 as selector
new-stable-here : bside sSub 1 Δ ∷ bside sSub 1 (Δ [ σ ]tel) ∷ [] ≡ true ∷ true ∷ []
new-stable-here = refl
