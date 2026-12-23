------------------------------------------------------------------------
-- Closing open binder syntax (each occurrence over the shortest prefix
-- of the context it needs), and the judgment parameters of a closed
-- kernel read through `unclose` (ledger S79 (d), and groundwork for
-- (b): no translation theorem is proved here; notes/catt-aesthetic-audit.md §3.4, §3.6).
--
-- For any binder signature 𝕊 (CaTTExp.Binder.Lift):
--
--  * `closeCtx Γ` closes the types of Γ entry by entry, and
--    `closeTm n Pᶜ t` closes a term over a context of length n whose
--    closed form, as an index prefix, is Pᶜ: every binder occurrence
--    bnd b y Δ ts at top level becomes bnd (b , p , 0) y (P ⧺ Δ′)
--    (vars p ++ ts′), with P the shortest prefix of Γ containing Δ's
--    free variables (`need`, which is how `lift` closes a nested
--    telescope over P only),
--    Δ′ = lift of Δ and ts′ the arguments closed in turn. This is the
--    closure of §3.2 with ρ the inclusion of that prefix (the
--    λ-lifting of `HonestHeads.open-cl`). Minimality makes the closed
--    form of an occurrence the same wherever it is closed (in a context
--    entry's type, inside an index, in an output type).
--  * `markᶜ` and `sideᶜ`: a mark judgment and a coherence side
--    condition for the closed syntax, the open kernel's read through
--    `unclose`. With these, a closed kernel judges marks and coherence
--    side conditions exactly as the open kernel judges the unclosed
--    terms. (Their stability under substitution follows from the open
--    one's and `uTm-sub` of CaTTExp.Binder.LiftSubst; not assembled
--    here.)
--
-- Nothing here is trusted by the examples: `closeTm` only builds
-- terms, which the certified checker of `liftSig` then judges, and
-- the examples check by `refl` that unclose returns the open term.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.LiftClose (𝕊 : Signature) where

open import CaTTExp.Binder.Lift 𝕊
import CaTTExp.Binder.Syntax S.K BL as L

-- The variables var 0 … var (n - 1), and the references to the first
-- n entries of an index (at depth 0).
vars : Nat → L.Sub
vars zero    = L.⟨⟩
vars (suc n) = vars n L.,ₛ L.var n

-- A closed top-level context or type as an index prefix: var j
-- becomes bvar 0 j (closed indices contain no var, so the
-- substitution only reaches top-level parameter arguments).
asIdx : Nat → L.Ctx → L.Ctx
asIdx n Pᶜ = Pᶜ L.[ refsP 0 n ]tel

-- Closing terms over a context of length n with index form Pᶜ (n is
-- kept for the interface; every occurrence uses the prefix it needs).
module _ (n : Nat) (Pᶜ : L.Ctx) where
  mutual
    closeTy : S.Ty → L.Ty
    closeTy S.⋆           = L.⋆
    closeTy (S.arr A t u) = L.arr (closeTy A) (closeTm t) (closeTm u)

    closeTm : S.Tm → L.Tm
    closeTm (S.var i)       = L.var i
    closeTm (S.bvar d j)    = L.bvar d j
    closeTm (S.coh Γ A σ)   = L.coh (fromMaybe L.ε (embTel Γ)) (fromMaybe L.⋆ (embTy A)) (closeSub σ)
    closeTm (S.cst k)       = L.cst k
    closeTm (S.bnd b y Δ ts) =
      L.bnd (b , need Δ , 0) y (takeL (need Δ) Pᶜ L.⧺ fromMaybe L.ε (liftTel₀ (need Δ) (takeL (need Δ) Pᶜ) Δ))
            (vars (need Δ) L.++ₛ closeSub ts)

    closeSub : S.Sub → L.Sub
    closeSub S.⟨⟩       = L.⟨⟩
    closeSub (σ S.,ₛ t) = closeSub σ L.,ₛ closeTm t

-- A context, closed entry by entry over its own prefix.
closeCtx : S.Ctx → L.Ctx
closeCtx S.ε             = L.ε
closeCtx (Γ S.▸[ ms ] A) =
  closeCtx Γ L.▸[ ms ] closeTy (S.len Γ) (asIdx (S.len Γ) (closeCtx Γ)) A

-- A term (type) of Γ, closed over the whole of Γ.
closeIn : S.Ctx → S.Tm → L.Tm
closeIn Γ = closeTm (S.len Γ) (asIdx (S.len Γ) (closeCtx Γ))

closeTyIn : S.Ctx → S.Ty → L.Ty
closeTyIn Γ = closeTy (S.len Γ) (asIdx (S.len Γ) (closeCtx Γ))

------------------------------------------------------------------------
-- Judgment parameters read through unclose.

markᶜ : (S.Ctx → S.Mark → S.Tm → Bool) → L.Ctx → L.Mark → L.Tm → Bool
markᶜ mark Γ m t = mark (uTel Γ) m (uTm t)

sideᶜ : (S.Ctx → S.Ty → S.Tm → S.Tm → Bool) → L.Ctx → L.Ty → L.Tm → L.Tm → Bool
sideᶜ side Δ A t u = side (uTel Δ) (uTy A) (uTm t) (uTm u)
