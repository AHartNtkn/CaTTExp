------------------------------------------------------------------------
-- LiftB: `Binder/Lift` with repair R-b (ledger S79;
-- notes/conjectures/closed-binder-translation-verification.md §2, §5).
--
-- SUPERSEDED by `Binder/LiftP` (positional outputs): LiftB fails
-- presupposition, with an ambiguous dictionary (`Binder/LiftBAmbig`)
-- and with a unique one (`Binder/LiftBUnique`). Kept for those checks.
--
-- The only change: a former's output type and its argument telescope
-- are lifted with a dictionary
-- of the closed occurrences stored in its index (`stored`; every bnd
-- and coh met at depth 0 of the entries after P and the targets).
-- When lifting meets, at depth 0 of the output, of the argument
-- telescope (where declarations never apply) or of a generated telescope, an occurrence whose open form is one of them, it writes
-- the stored closed term (entries renamed to the current scope,
-- `rnTm`) instead of closing it again. A declared target still takes
-- priority, and reuse happens only if the occurrence's arguments
-- consume no declared target. A generated occurrence is closed over
-- at least the parameters its reused subterms need (`needRU`). So copies of the body and its faces in
-- an output are the stored closed terms, and generated occurrences
-- (β at the faces, Λ of the body) have indices built from them.
--
-- Formers are still heads: the output is a function of the closed
-- index, so `liftSigB-laws` is proved by `head-laws` exactly as for
-- `Lift`. The rest of this header is `Lift`'s.
--
-- Known limit: the lookup takes the first stored term with a given open
-- form; two stored closures of one open term would be ambiguous (in the
-- example, reusing whole coh terms first is what avoids it).
------------------------------------------------------------------------
------------------------------------------------------------------------
-- Closed binders (ledger S79, notes/catt-aesthetic-audit.md §3).
--
-- CaTT's coh has closed data: in coh Δ A σ, only σ is in the
-- surrounding scope, so substitution never enters Δ or A. A binder
-- occurrence `bnd b y Δ ts` of CaTTExp.Binder has an *open* telescope
-- Δ (its `var i` are parameters from the surrounding context), so
-- substitution enters Δ, and every former must prove the stability
-- laws `BinderLaws` (CaTTExp.Binder.Laws).
--
-- This module turns any binder signature 𝕊 into one with closed
-- binders, 𝕊ᶜ (`liftSig`), whose formers are triples (b , p , m), m the number of declared targets
-- (below, `targets`; m = 0 is the plain closure):
--
--   bnd (b , p , m) y Δᶜ (ρ ++ ts)
--
--   Δᶜ = P ⧺ Tg ⧺ Δ′   a *closed* telescope: its first p entries P are
--                 the parameter context, the next m entries Tg are
--                 declared targets (below; m = 0 is the plain closure),
--                 Δ′ is b's telescope written over P (P's entry j is
--                 bvar 0 j, Δ′'s own entry k is bvar 0 (p + m + k));
--   ρ             the p parameters, in the surrounding scope;
--   ts            b's own arguments.
--
-- b's interface is read on the *reopened* telescope Δₒ: Δ′ with P's
-- entries replaced by the free variables var 0 … var (p - 1), i.e. b's
-- open telescope in the context P (`reopen`). Nested closed binders
-- inside Δᶜ are first turned back into open ones (`unclose`), so b's
-- side condition sees ordinary 𝕊 syntax. b's argument telescope and
-- result type, which are 𝕊 syntax over P and b's arguments, are
-- closed again (`lift`): P's variable j becomes argument j, b's
-- argument i becomes argument p + i, and a nested binder occurrence
-- becomes a closed one whose parameter context is the shortest prefix
-- of its *scope* containing everything its telescope refers to, applied
-- to the references to that prefix, unless a declared target says
-- otherwise (below). The scope is P followed by the enclosing entries
-- the telescope can see: b's arguments (in the result type), the
-- earlier entries of the telescope being lifted (in an entry's type),
-- and so on outwards through enclosing nested binders (since
-- 2026-12-18; before, the scope was P only, all of P before minimal
-- closure, and an occurrence mentioning b's arguments or enclosing
-- entries made lift fail).
--
-- `lift` is partial: it fails (and the side condition of (b , p) then
-- fails) on a free variable ≥ p, on a bound variable past every
-- enclosing level, and on a coh whose data contain a binder (excluded
-- anyway by S69). CaTTExp.Binder.LiftExamples and
-- CaTTExp.Binder.LiftNestedExamples check BREP instances, the latter
-- with nested telescopes that mention enclosing entries and b's
-- arguments.
--
-- Result (`liftSig-laws`): for EVERY binder signature 𝕊, 𝕊ᶜ satisfies
-- BinderLaws, because every former of 𝕊ᶜ is a head in the sense of
-- CaTTExp.Binder.Heads (closed index, arity and type) and `head-laws`
-- applies. No hypothesis on 𝕊's own interface is used. The closedness
-- of the arity and type is a Boolean conjunct of the side condition
-- (`bsideᶜ`), so it holds by construction; what is not by construction
-- is that the side condition still accepts the intended terms, which
-- the examples check.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.LiftB (𝕊 : Signature) where

module S = Signature 𝕊

-- (b , p , m): the former b, p parameters, m declared targets.
BL : Set
BL = S.B × Nat × Nat

import CaTTExp.Binder.Syntax S.K BL as L

------------------------------------------------------------------------
-- Small helpers.

fromMaybe : ∀ {a} {A : Set a} → A → Maybe A → A
fromMaybe d nothing  = d
fromMaybe d (just x) = x

_≤ℕ_ : Nat → Nat → Bool
m ≤ℕ n = m <ℕ suc n

-- Leftmost p entries / all but the leftmost p (contexts are snoc lists).
takeS : Nat → S.Ctx → S.Ctx
takeS p S.ε = S.ε
takeS p (Δ S.▸[ ms ] A) = if S.len Δ <ℕ p then (takeS p Δ S.▸[ ms ] A) else takeS p Δ

dropS : Nat → S.Ctx → S.Ctx
dropS p S.ε = S.ε
dropS p (Δ S.▸[ ms ] A) = if S.len Δ <ℕ p then S.ε else (dropS p Δ S.▸[ ms ] A)

takeL : Nat → L.Ctx → L.Ctx
takeL p L.ε = L.ε
takeL p (Δ L.▸[ ms ] A) = if L.len Δ <ℕ p then (takeL p Δ L.▸[ ms ] A) else takeL p Δ

takeₛ : Nat → S.Sub → S.Sub
takeₛ p S.⟨⟩ = S.⟨⟩
takeₛ p (σ S.,ₛ t) = if S.lenₛ σ <ℕ p then (takeₛ p σ S.,ₛ t) else takeₛ p σ

dropₛ : Nat → S.Sub → S.Sub
dropₛ p S.⟨⟩ = S.⟨⟩
dropₛ p (σ S.,ₛ t) = if S.lenₛ σ <ℕ p then S.⟨⟩ else (dropₛ p σ S.,ₛ t)

------------------------------------------------------------------------
-- Instantiating a prefix (𝕊 syntax): in the binder at depth d, entry
-- j < p becomes ρ's term j and entry q + k becomes entry k (q ≥ p is
-- the length of the prefix removed: the parameters and the declared
-- targets). Entries p ≤ j < q (targets) are left as they are; the side
-- condition forbids b's telescope to mention them (`refsOK`).

mutual
  ipTy : Nat → S.Sub → Nat → Nat → S.Ty → S.Ty
  ipTy d ρ p q S.⋆           = S.⋆
  ipTy d ρ p q (S.arr A t u) = S.arr (ipTy d ρ p q A) (ipTm d ρ p q t) (ipTm d ρ p q u)

  ipTm : Nat → S.Sub → Nat → Nat → S.Tm → S.Tm
  ipTm d ρ p q (S.var i)       = S.var i
  ipTm d ρ p q (S.bvar e j)    =
    if e ==ℕ d then (if j <ℕ p then S.pickOr ρ j (S.bvar e j)
                     else (if j <ℕ q then S.bvar e j else S.bvar e (j ∸ q)))
    else S.bvar e j
  ipTm d ρ p q (S.coh Γ A σ)   = S.coh Γ A (ipSub d ρ p q σ)
  ipTm d ρ p q (S.cst k)       = S.cst k
  ipTm d ρ p q (S.bnd b y Δ σ) = S.bnd b y (ipTel (suc d) (S.shSub 0 ρ) p q Δ) (ipSub d ρ p q σ)

  ipTel : Nat → S.Sub → Nat → Nat → S.Ctx → S.Ctx
  ipTel d ρ p q S.ε             = S.ε
  ipTel d ρ p q (Δ S.▸[ ms ] A) = ipTel d ρ p q Δ S.▸[ ms ] ipTy d ρ p q A

  ipSub : Nat → S.Sub → Nat → Nat → S.Sub → S.Sub
  ipSub d ρ p q S.⟨⟩       = S.⟨⟩
  ipSub d ρ p q (σ S.,ₛ t) = ipSub d ρ p q σ S.,ₛ ipTm d ρ p q t

------------------------------------------------------------------------
-- unclose: closed-binder syntax back to 𝕊's open syntax.
-- bnd (b , p) y (P ⧺ Δ′) (ρ ++ ts)  ↦  bnd b y Δ′[ρ / P] ts.

mutual
  uTy : L.Ty → S.Ty
  uTy L.⋆           = S.⋆
  uTy (L.arr A t u) = S.arr (uTy A) (uTm t) (uTm u)

  uTm : L.Tm → S.Tm
  uTm (L.var i)              = S.var i
  uTm (L.bvar d j)           = S.bvar d j
  uTm (L.coh Γ A σ)          = S.coh (uTel Γ) (uTy A) (uSub σ)
  uTm (L.cst k)              = S.cst k
  uTm (L.bnd (b , p , m) y Δ ts) = openAt b y p m (uTel Δ) (uSub ts)

  uTel : L.Ctx → S.Ctx
  uTel L.ε             = S.ε
  uTel (Δ L.▸[ ms ] A) = uTel Δ S.▸[ ms ] uTy A

  uSub : L.Sub → S.Sub
  uSub L.⟨⟩       = S.⟨⟩
  uSub (σ L.,ₛ t) = uSub σ S.,ₛ uTm t

  openAt : S.B → Nat → Nat → Nat → S.Ctx → S.Sub → S.Tm
  -- The parameters live in the surrounding scope, one binder outside
  -- the telescope, so their bound variables are shifted (`shSub 0`)
  -- when they are put into it (as `opTm` does under a binder).
  openAt b y p m Δ ts = S.bnd b y (ipTel 0 (S.shSub 0 (takeₛ p ts)) p (p + m) (dropS (p + m) Δ)) (dropₛ p ts)

-- b's open telescope over P: P's entries become var 0 … var (p - 1).
reopen : Nat → Nat → L.Ctx → S.Ctx
reopen p m Δᶜ = ipTel 0 (S.fresh 0 p) p (p + m) (dropS (p + m) (uTel Δᶜ))

------------------------------------------------------------------------
-- Declared targets (notes/catt-aesthetic-audit.md §3.5). Entries
-- p … p + m - 1 of the index declare, in order, how the nested
-- occurrences of b's result type (depth 0, left to right, an
-- occurrence before those in its own arguments) are written. An entry
-- t →_A u (meant as the tag t →_A t; only its source t is read), whose
-- term t is a closed occurrence over P (it mentions no other entry of
-- the index), declares a *head*: the next occurrence, with former b′,
-- selector y′ and own arguments ts, is written with t's closed index
-- and t's parameter arguments, and with b′, y′ and ts lifted
-- (`retarget`); it is accepted only if that term reopens to the
-- occurrence. So t's own former, selector and non-parameter arguments
-- are ignored: a closed ∀ T declares the head of T itself and of any
-- former about T, such as the leg π_σ at an argument σ of b (σ is not
-- an entry of the index, so the whole occurrence could not be
-- declared). An entry of type ⋆ says "close it again" (minimally), as
-- does running out of entries. Argument telescopes are always closed
-- again. That is how a former names the ∀ it is about, as coh names
-- its type. Unlike coh's type, the declaration is not forced: unused
-- targets are accepted, so closed syntax is not canonical (harmless:
-- unclose forgets them).

-- The term of a tag entry.
tagTm : L.Ty → L.Tm
tagTm (L.arr _ t _) = t
tagTm L.⋆           = L.var 0

-- Entries lo … hi - 1 of a context (snoc list), leftmost first.
slice : Nat → Nat → L.Ctx → List L.Ty
slice lo hi L.ε = []
slice lo hi (Δ L.▸[ _ ] A) =
  if (L.len Δ <ℕ hi) ∧ not (L.len Δ <ℕ lo) then slice lo hi Δ ++ (A ∷ []) else slice lo hi Δ

targets : Nat → Nat → L.Ctx → List L.Tm
targets p m Δᶜ = mapL tagTm (slice p (p + m) Δᶜ)
  where
  mapL : ∀ {A B : Set} → (A → B) → List A → List B
  mapL f []       = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

-- Bound-variable discipline: at depth d (the index's own binder),
-- every entry j referred to satisfies ok j.
mutual
  refsTy : (Nat → Bool) → Nat → L.Ty → Bool
  refsTy ok d L.⋆           = true
  refsTy ok d (L.arr A t u) = refsTy ok d A ∧ refsTm ok d t ∧ refsTm ok d u

  refsTm : (Nat → Bool) → Nat → L.Tm → Bool
  refsTm ok d (L.var _)       = true
  refsTm ok d (L.bvar e j)    = if e ==ℕ d then ok j else true
  refsTm ok d (L.coh _ _ σ)   = refsSub ok d σ
  refsTm ok d (L.cst _)       = true
  refsTm ok d (L.bnd _ _ Δ σ) = refsTel ok (suc d) Δ ∧ refsSub ok d σ

  refsTel : (Nat → Bool) → Nat → L.Ctx → Bool
  refsTel ok d L.ε             = true
  refsTel ok d (Δ L.▸[ _ ] A) = refsTel ok d Δ ∧ refsTy ok d A

  refsSub : (Nat → Bool) → Nat → L.Sub → Bool
  refsSub ok d L.⟨⟩       = true
  refsSub ok d (σ L.,ₛ t) = refsSub ok d σ ∧ refsTm ok d t

allB : ∀ {A : Set} → (A → Bool) → List A → Bool
allB f []       = true
allB f (x ∷ xs) = f x ∧ allB f xs

-- Targets mention only P; b's telescope does not mention the targets.
refsOK : Nat → Nat → L.Ctx → Bool
refsOK p m Δᶜ =
  allB (refsTm (λ j → j <ℕ p) 0) (targets p m Δᶜ) ∧
  allB (refsTy (λ j → (j <ℕ p) ∨ not (j <ℕ (p + m))) 0) (slice (p + m) (L.len Δᶜ) Δᶜ)

-- A target with its reopened (open) form.
reopenTm : Nat → L.Tm → S.Tm
reopenTm p t = ipTm 0 (S.fresh 0 p) p p (uTm t)

-- A target entry t →_A t declares t's head; an entry of type ⋆
-- declares "close the next occurrence again" (a placeholder).
tgtList : Nat → Nat → L.Ctx → List (Maybe L.Tm)
tgtList p m Δᶜ = go (slice p (p + m) Δᶜ)
  where
  go : List L.Ty → List (Maybe L.Tm)
  go []                    = []
  go (L.arr _ t _ ∷ ts)    = just t ∷ go ts
  go (L.⋆ ∷ ts)            = nothing ∷ go ts

-- A declared head used at an occurrence of former b, selector y and
-- own (lifted) arguments ts′: the target's closed index and its first
-- p₀ arguments (its parameters), with b, y and ts′. A target that is
-- not a closed occurrence gives a variable, which never matches.
takeL-ₛ : Nat → L.Sub → L.Sub
takeL-ₛ p L.⟨⟩ = L.⟨⟩
takeL-ₛ p (σ L.,ₛ t) = if L.lenₛ σ <ℕ p then (takeL-ₛ p σ L.,ₛ t) else takeL-ₛ p σ

retarget : L.Tm → S.B → Nat → L.Sub → L.Tm
retarget (L.bnd (_ , p₀ , m₀) _ Idx args) b y ts′ = L.bnd (b , p₀ , m₀) y Idx (takeL-ₛ p₀ args L.++ₛ ts′)
retarget _ b y ts′ = L.var 0

------------------------------------------------------------------------
-- lift: 𝕊 syntax over P (free variables < p) and the current level's
-- own entries (b's arguments, or the earlier entries of a telescope;
-- at depth d, and every call in this module uses d = 0, since a nested
-- telescope is lifted at its own depth 0) to closed-binder syntax, in
-- a scope Oᶜ = P ⧺ (own entries). Free variable j < p becomes bvar d j,
-- bvar d k becomes bvar d (p + k), and bvar (d + 1 + i) k (an entry of
-- the i-th enclosing level) becomes bvar d (os[i] + k); anything else
-- makes lift fail.
--
-- A nested occurrence bnd b′ y′ Δn tsn becomes bnd (b′ , p′ , 0) y′
-- (Oᶜ|p′ ⧺ Δn′) (references to the scope's first p′ entries ++ tsn′),
-- with p′ = `needIn` the shortest prefix of the scope that Δn refers
-- to, and Δn′ lifted at its own depth 0 over p′, with the current
-- level's own entries as its innermost enclosing level.
--
-- coh's data are closed and head-free in every typable term (S69);
-- they are copied when binder-free and make lift fail otherwise.

refsP : Nat → Nat → L.Sub
refsP d zero    = L.⟨⟩
refsP d (suc p) = refsP d p L.,ₛ L.bvar d p

mutual
  embTy : S.Ty → Maybe L.Ty
  embTy S.⋆           = just L.⋆
  embTy (S.arr A t u) = embTy A >>= λ A′ → embTm t >>= λ t′ → embTm u >>= λ u′ → just (L.arr A′ t′ u′)

  embTm : S.Tm → Maybe L.Tm
  embTm (S.var i)       = just (L.var i)
  embTm (S.bvar d j)    = just (L.bvar d j)
  embTm (S.coh Γ A σ)   = embTel Γ >>= λ Γ′ → embTy A >>= λ A′ → embSub σ >>= λ σ′ → just (L.coh Γ′ A′ σ′)
  embTm (S.cst k)       = just (L.cst k)
  embTm (S.bnd _ _ _ _) = nothing

  embTel : S.Ctx → Maybe L.Ctx
  embTel S.ε             = just L.ε
  embTel (Δ S.▸[ ms ] A) = embTel Δ >>= λ Δ′ → embTy A >>= λ A′ → just (Δ′ L.▸[ ms ] A′)

  embSub : S.Sub → Maybe L.Sub
  embSub S.⟨⟩       = just L.⟨⟩
  embSub (σ S.,ₛ t) = embSub σ >>= λ σ′ → embTm t >>= λ t′ → just (σ′ L.,ₛ t′)

-- Targets still to be used, in the order the nested occurrences of
-- the output are met (depth 0, left to right, an occurrence before
-- the occurrences in its own arguments): `just t` says the next
-- occurrence is written with t's head (`retarget`), and must reopen to
-- the open occurrence; `nothing` says the next occurrence is closed
-- again (over the prefix of its scope it needs).
TG : Set
TG = List (Maybe L.Tm)

-- The parameters a telescope over P only needs: the shortest prefix
-- of P containing its free variables (1 + the largest, or 0). Used by
-- CaTTExp.Binder.LiftClose at top level; inside `lift` the general
-- form is `needIn` below, which agrees with `need` on telescopes over
-- P only. Closing over that prefix only (minimal closure) makes an
-- occurrence the same closed term wherever it is closed: inside an
-- index, in a context entry's type (closed over its own prefix), or in
-- an output type.
maxL : List Nat → Nat
maxL []       = 0
maxL (x ∷ xs) = max (suc x) (maxL xs)

need : S.Ctx → Nat
need Δn = maxL (S.fvTel Δn)

-- Scope positions referred to from outside a nested telescope. While
-- lifting, `os` gives, for each enclosing level of entries (innermost
-- first), the scope position of its entry 0: at depth d, bvar (d + 1 + i) k
-- is scope position os[i] + k. (The current level's own entries,
-- bvar d k, are positions p + k.)
nthN : Nat → List Nat → Maybe Nat
nthN _       []       = nothing
nthN zero    (x ∷ _)  = just x
nthN (suc i) (_ ∷ xs) = nthN i xs

mutual
  posTy : List Nat → Nat → S.Ty → List Nat
  posTy os e S.⋆           = []
  posTy os e (S.arr A t u) = posTy os e A ++ (posTm os e t ++ posTm os e u)

  posTm : List Nat → Nat → S.Tm → List Nat
  posTm os e (S.var j)       = j ∷ []
  posTm os e (S.bvar f k)    =
    if e <ℕ f then fromMaybe [] (nthN (f ∸ suc e) os >>= λ b → just ((b + k) ∷ [])) else []
  posTm os e (S.coh _ _ σ)   = posSub os e σ
  posTm os e (S.cst _)       = []
  posTm os e (S.bnd _ _ Δ σ) = posTel os (suc e) Δ ++ posSub os e σ

  posTel : List Nat → Nat → S.Ctx → List Nat
  posTel os e S.ε             = []
  posTel os e (Δ S.▸[ _ ] A) = posTel os e Δ ++ posTy os e A

  posSub : List Nat → Nat → S.Sub → List Nat
  posSub os e S.⟨⟩       = []
  posSub os e (σ S.,ₛ t) = posSub os e σ ++ posTm os e t

-- The scope a nested telescope needs: the shortest prefix containing
-- every position it refers to (free variables, and entries of the
-- enclosing levels `os`).
needIn : List Nat → S.Ctx → Nat
needIn os Δn = maxL (posTel os 0 Δn)

-- The nested-scope check: no free variable ≥ p.
fvBelow : Nat → S.Ctx → Bool
fvBelow p Δn = allB (λ j → j <ℕ p) (S.fvTel Δn)

------------------------------------------------------------------------
-- Reuse of stored closed subterms (repair R-b, ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §2).
-- An entry: a closed occurrence `cl` met at depth 0 of a stored index
-- with q = p + m leading entries (parameters and targets) of which the
-- first pS are parameters, and its reopened open form `pat` (P as
-- free variables, the index's own entries as bvar 0 k). When lifting
-- meets `pat` at depth 0 of a scope with p′ parameters, it writes `cl`
-- with the index's entry k renamed to the scope's entry k (bvar 0
-- (p′ + k)) instead of closing the occurrence again.
record RUe : Set where
  constructor ru-e
  field
    pat : S.Tm
    cl  : L.Tm
    q   : Nat
    pS  : Nat
RU : Set
RU = List RUe

mutual
  rnTm : Nat → Nat → Nat → L.Tm → Maybe L.Tm
  rnTm q pS p′ (L.bvar e j) =
    if e ==ℕ 0
    then (if j <ℕ pS then (if j <ℕ p′ then just (L.bvar 0 j) else nothing)
          else (if j <ℕ q then nothing else just (L.bvar 0 (p′ + (j ∸ q)))))
    else just (L.bvar e j)
  rnTm q pS p′ (L.coh Γ A σ)   = rnSub q pS p′ σ >>= λ σ′ → just (L.coh Γ A σ′)
  rnTm q pS p′ (L.bnd b y Δ σ) = rnSub q pS p′ σ >>= λ σ′ → just (L.bnd b y Δ σ′)
  rnTm q pS p′ t = just t
  rnSub : Nat → Nat → Nat → L.Sub → Maybe L.Sub
  rnSub q pS p′ L.⟨⟩ = just L.⟨⟩
  rnSub q pS p′ (σ L.,ₛ t) = rnSub q pS p′ σ >>= λ σ′ → rnTm q pS p′ t >>= λ t′ → just (σ′ L.,ₛ t′)

rnEntries : Nat → Nat → Nat → L.Tm → Maybe L.Tm
rnEntries = rnTm

-- Parameters a stored term needs (1 + its largest reference to P).
mutual
  prefTm : Nat → L.Tm → Nat
  prefTm pS (L.bvar e j) = if (e ==ℕ 0) ∧ (j <ℕ pS) then suc j else 0
  prefTm pS (L.coh _ _ σ) = prefSub pS σ
  prefTm pS (L.bnd _ _ _ σ) = prefSub pS σ
  prefTm pS _ = 0
  prefSub : Nat → L.Sub → Nat
  prefSub pS L.⟨⟩ = 0
  prefSub pS (σ L.,ₛ t) = max (prefSub pS σ) (prefTm pS t)

-- Does an open term occur at depth 0 of an open telescope?
mutual
  occTm : S.Tm → S.Tm → Bool
  occTm o t = (t S.==Tm o) ∨ occIn o t
  occIn : S.Tm → S.Tm → Bool
  occIn o (S.coh _ _ σ) = occSub o σ
  occIn o (S.bnd _ _ _ σ) = occSub o σ
  occIn o _ = false
  occSub : S.Tm → S.Sub → Bool
  occSub o S.⟨⟩ = false
  occSub o (σ S.,ₛ t) = occSub o σ ∨ occTm o t
  occTy : S.Tm → S.Ty → Bool
  occTy o S.⋆ = false
  occTy o (S.arr A t u) = occTy o A ∨ occTm o t ∨ occTm o u
  occTel : S.Tm → S.Ctx → Bool
  occTel o S.ε = false
  occTel o (Δ S.▸[ _ ] A) = occTel o Δ ∨ occTy o A

-- The parameters the stored terms reused inside a nested telescope
-- need: a generated occurrence is closed over at least these.
needRU : List RUe → S.Ctx → Nat
needRU [] Δn = 0
needRU (e ∷ es) Δn = max (if occTel (RUe.pat e) Δn then prefTm (RUe.pS e) (RUe.cl e) else 0) (needRU es Δn)

nJust : TG → Nat
nJust [] = 0
nJust (just _ ∷ xs) = suc (nJust xs)
nJust (nothing ∷ xs) = nJust xs

lookRU : RU → Nat → S.Tm → Maybe L.Tm
lookRU [] p o = nothing
lookRU (e ∷ es) p o = if RUe.pat e S.==Tm o then rnEntries (RUe.q e) (RUe.pS e) p (RUe.cl e) else lookRU es p o

mutual
  -- Oᶜ is the closed scope: its first p entries are P, the next ones
  -- the current level's own entries (of the telescope being lifted, or
  -- the former's arguments), written bvar d (p + k); scope position i
  -- is written bvar d i. os locates the enclosing levels' entries.
  liftTy : RU → Nat → L.Ctx → List Nat → Nat → TG → S.Ty → Maybe (L.Ty × TG)
  liftTy ru p Oᶜ os d tg S.⋆           = just (L.⋆ , tg)
  liftTy ru p Oᶜ os d tg (S.arr A t u) =
    liftTy ru p Oᶜ os d tg A >>= λ { (A′ , tg₁) → liftTm ru p Oᶜ os d tg₁ t >>= λ { (t′ , tg₂) →
    liftTm ru p Oᶜ os d tg₂ u >>= λ { (u′ , tg₃) → just (L.arr A′ t′ u′ , tg₃) } } }

  liftTm : RU → Nat → L.Ctx → List Nat → Nat → TG → S.Tm → Maybe (L.Tm × TG)
  liftTm ru p Oᶜ os d tg (S.var j)         = if j <ℕ p then just (L.bvar d j , tg) else nothing
  liftTm ru p Oᶜ os d tg (S.bvar e k)      =
    if e ==ℕ d then just (L.bvar e (p + k) , tg)
    else (if e <ℕ d then just (L.bvar e k , tg)
          else (nthN (e ∸ suc d) os >>= λ b → just (L.bvar d (b + k) , tg)))
  liftTm ru p Oᶜ os d tg (S.coh Γ A σ)     = reuseC (if d ==ℕ 0 then lookRU ru p (S.coh Γ A σ) else nothing)
    where
    reuseC : Maybe L.Tm → Maybe (L.Tm × TG)
    reuseC (just t) = liftSub ru p Oᶜ os d tg σ >>= λ { (_ , tg′) →
      if nJust tg ==ℕ nJust tg′ then just (t , tg′) else liftCoh ru p Oᶜ os d tg Γ A σ }
    reuseC nothing  = liftCoh ru p Oᶜ os d tg Γ A σ
  liftTm ru p Oᶜ os d tg (S.cst k)         = just (L.cst k , tg)
  liftTm ru p Oᶜ os d tg (S.bnd b y Δn ts) = use tg
    where
    look : RU → Maybe L.Tm
    look [] = nothing
    look (e ∷ es) = if RUe.pat e S.==Tm S.bnd b y Δn ts then rnEntries (RUe.q e) (RUe.pS e) p (RUe.cl e) else look es
    -- Seen from Δn, the current level's own entries are one level out.
    os′ : List Nat
    os′ = p ∷ os
    -- closed again over the prefix of the scope its telescope needs
    p′ : Nat
    p′ = max (needIn os′ Δn) (needRU ru Δn)
    reclose : TG → Maybe (L.Tm × TG)
    reclose tg′ =
      (if fvBelow p Δn ∧ (p′ ≤ℕ L.len Oᶜ) then just tt else nothing) >>= λ _ →
      liftTel ru p′ (takeL p′ Oᶜ) os′ 0 [] Δn >>= λ { (Δ′ , _) → liftSub ru p Oᶜ os d tg′ ts >>= λ { (ts′ , tg″) →
      just (L.bnd (b , p′ , 0) y (takeL p′ Oᶜ L.⧺ Δ′) (refsP d p′ L.++ₛ ts′) , tg″) } }
    -- reuse a stored closed term (consuming the targets of its
    -- arguments, which must all be placeholders), else close again
    reuseOr : TG → Maybe (L.Tm × TG)
    reuseOr tg′ with (if d ==ℕ 0 then look ru else nothing)
    ... | nothing = reclose tg′
    ... | just t  = liftSub ru p Oᶜ os d tg′ ts >>= λ { (_ , tg″) →
      if nJust tg′ ==ℕ nJust tg″ then just (t , tg″) else reclose tg′ }
    -- A declared head is used only at depth 0 (where P's entries
    -- are 0 … p - 1), with the occurrence's own former, selector and
    -- lifted arguments, and only if the result reopens to this
    -- occurrence; otherwise lift fails.
    use : TG → Maybe (L.Tm × TG)
    use []              = reuseOr []
    use (nothing ∷ tg′) = reuseOr tg′
    use (just t ∷ tg′)  =
      liftSub ru p Oᶜ os d tg′ ts >>= λ { (ts′ , tg″) →
      if (d ==ℕ 0) ∧ (S.bnd b y Δn ts S.==Tm reopenTm p (retarget t b y ts′))
      then just (retarget t b y ts′ , tg″) else nothing }

  liftCoh : RU → Nat → L.Ctx → List Nat → Nat → TG → S.Ctx → S.Ty → S.Sub → Maybe (L.Tm × TG)
  liftCoh ru p Oᶜ os d tg Γ A σ =
    embTel Γ >>= λ Γ′ → embTy A >>= λ A′ → liftSub ru p Oᶜ os d tg σ >>= λ { (σ′ , tg′) → just (L.coh Γ′ A′ σ′ , tg′) }

  -- Pᶜ has length p; entry k is lifted in the scope Pᶜ ⧺ (the entries
  -- before it).
  liftTel : RU → Nat → L.Ctx → List Nat → Nat → TG → S.Ctx → Maybe (L.Ctx × TG)
  liftTel ru p Pᶜ os d tg S.ε             = just (L.ε , tg)
  liftTel ru p Pᶜ os d tg (Δ S.▸[ ms ] A) =
    liftTel ru p Pᶜ os d tg Δ >>= λ { (Δ′ , tg₁) → liftTy ru p (Pᶜ L.⧺ Δ′) os d tg₁ A >>= λ { (A′ , tg₂) → just (Δ′ L.▸[ ms ] A′ , tg₂) } }

  liftSub : RU → Nat → L.Ctx → List Nat → Nat → TG → S.Sub → Maybe (L.Sub × TG)
  liftSub ru p Oᶜ os d tg S.⟨⟩       = just (L.⟨⟩ , tg)
  liftSub ru p Oᶜ os d tg (σ S.,ₛ t) =
    liftSub ru p Oᶜ os d tg σ >>= λ { (σ′ , tg₁) → liftTm ru p Oᶜ os d tg₁ t >>= λ { (t′ , tg₂) → just (σ′ L.,ₛ t′ , tg₂) } }

-- Closing with no targets.
liftTel₀ : Nat → L.Ctx → S.Ctx → Maybe L.Ctx
liftTel₀ p Pᶜ Δ = liftTel [] p Pᶜ [] 0 [] Δ >>= λ r → just (fst r)

liftTm₀ : Nat → L.Ctx → S.Tm → Maybe L.Tm
liftTm₀ p Pᶜ t = liftTm [] p Pᶜ [] 0 [] t >>= λ r → just (fst r)

liftTy₀ : Nat → L.Ctx → TG → S.Ty → Maybe L.Ty
liftTy₀ p Pᶜ tg A = liftTy [] p Pᶜ [] 0 tg A >>= λ r → just (fst r)

------------------------------------------------------------------------
-- The interface of the closed former (b , p).

-- The stored closed occurrences of an index (entries after P and the
-- targets, depth 0, an occurrence before those in its arguments).
mutual
  colTy : Nat → Nat → L.Ty → RU
  colTy p m L.⋆ = []
  colTy p m (L.arr A t u) = colTy p m A ++ (colTm p m t ++ colTm p m u)
  colTm : Nat → Nat → L.Tm → RU
  colTm p m t@(L.coh _ _ σ) = ru-e (ipTm 0 (S.fresh 0 p) p (p + m) (uTm t)) t (p + m) p ∷ colSub p m σ
  colTm p m t@(L.bnd _ _ _ σ) = ru-e (ipTm 0 (S.fresh 0 p) p (p + m) (uTm t)) t (p + m) p ∷ colSub p m σ
  colTm p m _ = []
  colSub : Nat → Nat → L.Sub → RU
  colSub p m L.⟨⟩ = []
  colSub p m (σ L.,ₛ t) = colSub p m σ ++ colTm p m t

stored : Nat → Nat → L.Ctx → RU
stored p m Δᶜ = go (slice (p + m) (L.len Δᶜ) Δᶜ)
  where
  go : List L.Ty → RU
  go [] = []
  go (A ∷ As) = colTy p m A ++ go As

argsM : S.B → Nat → Nat → Nat → L.Ctx → Maybe L.Ctx
argsM b y p m Δᶜ =
  liftTel (stored p m Δᶜ) p (takeL p Δᶜ) [] 0 [] (S.bargs b y (reopen p m Δᶜ)) >>= λ r → just (fst r) >>= λ A′ →
  just (takeL p Δᶜ L.⧺ A′)

resM : S.B → Nat → Nat → Nat → L.Ctx → Maybe L.Ty
-- The result type is lifted in the scope P ⧺ (closed arguments), so a
-- nested occurrence whose telescope mentions b's arguments is closed
-- over them too.
resM b y p m Δᶜ =
  argsM b y p m Δᶜ >>= λ Aᶜ →
  liftTy (stored p m Δᶜ) p Aᶜ [] 0 (tgtList p m Δᶜ) (S.bres b y (reopen p m Δᶜ)) >>= λ r → just (fst r)

bargsᶜ : BL → Nat → L.Ctx → L.Ctx
bargsᶜ (b , p , m) y Δᶜ = fromMaybe L.ε (argsM b y p m Δᶜ)

bresᶜ : BL → Nat → L.Ctx → L.Ty
bresᶜ (b , p , m) y Δᶜ = fromMaybe L.⋆ (resM b y p m Δᶜ)

bsideᶜ : BL → Nat → L.Ctx → Bool
bsideᶜ (b , p , m) y Δᶜ =
  ((p + m) ≤ℕ L.len Δᶜ) ∧ L.scTel? 0 Δᶜ ∧ (refsOK p m Δᶜ ∧ S.bside b y (reopen p m Δᶜ)) ∧
  is-just (argsM b y p m Δᶜ) ∧ is-just (resM b y p m Δᶜ) ∧
  L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ) ∧ L.scTy? 0 (bresᶜ (b , p , m) y Δᶜ)

------------------------------------------------------------------------
-- The signature.

_==BL_ : BL → BL → Bool
(b , p , m) ==BL (c , q , n) = (b S.==B c) ∧ ((p ==ℕ q) ∧ (m ==ℕ n))

==BL-sound : ∀ x z → T (x ==BL z) → x ≡ z
==BL-sound (b , p , m) (c , q , n) h
  with S.==B-sound b c (∧-fst h)
     | ==ℕ-sound p q (∧-fst {p ==ℕ q} (∧-snd {b S.==B c} h))
     | ==ℕ-sound m n (∧-snd {p ==ℕ q} (∧-snd {b S.==B c} h))
... | refl | refl | refl = refl

-- Constants keep their types, which must be binder-free (true of every
-- signature in the development: constants have closed types, S70).
-- A constant whose type contains a binder would get type ⋆ here, so
-- for such a signature liftSig differs from 𝕊 on constants; the laws
-- are unaffected.
liftSigB : Signature
liftSigB = record
  { K         = S.K
  ; _==K_     = S._==K_
  ; ==K-sound = S.==K-sound
  ; B         = BL
  ; _==B_     = _==BL_
  ; ==B-sound = ==BL-sound
  ; ty        = λ k → fromMaybe L.⋆ (embTy (S.ty k))
  ; Valid     = S.Valid
  ; valid?    = S.valid?
  ; bside     = bsideᶜ
  ; bargs     = bargsᶜ
  ; bres      = bresᶜ
  }

------------------------------------------------------------------------
-- Every closed former is a head, so BinderLaws hold for liftSig, for
-- every 𝕊.

open import CaTTExp.Binder.Heads liftSigB using (HeadAt; head-laws)
open import CaTTExp.Binder.Laws liftSigB using (BinderLaws)

private
  T∧₃ : ∀ {a b c} → T (a ∧ b ∧ c) → T a × T b × T c
  T∧₃ {a} {b} h = ∧-fst h , ∧-fst {b} (∧-snd {a} h) , ∧-snd {b} (∧-snd {a} h)

closed-head : ∀ x → HeadAt x
closed-head (b , p , m) y Δᶜ h =
  let h₁ = ∧-snd {(p + m) ≤ℕ L.len Δᶜ} h
      sc = ∧-fst {L.scTel? 0 Δᶜ} h₁
      h₂ = ∧-snd {L.scTel? 0 Δᶜ} h₁
      h₃ = ∧-snd {refsOK p m Δᶜ ∧ S.bside b y (reopen p m Δᶜ)} h₂
      h₄ = ∧-snd {is-just (argsM b y p m Δᶜ)} h₃
      h₅ = ∧-snd {is-just (resM b y p m Δᶜ)} h₄
  in sc , ∧-fst {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅ , ∧-snd {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅

liftSigB-laws : BinderLaws
liftSigB-laws = head-laws closed-head
