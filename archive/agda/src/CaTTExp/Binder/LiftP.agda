------------------------------------------------------------------------
-- LiftP: closed binders with positional outputs (ledger S79; the
-- stored-outputs response, notes/conjectures/answered/
-- closed-binder-stored-outputs-analysis-2026-12-22.md §2, and its
-- check in notes/archive/reviews/closed-binder-stored-outputs-2026-12-22.md).
--
-- `Binder/Lift` reads a former's interface on its reopened index, in
-- which every stored closed occurrence is unclosed, and closes the
-- output again. A stored occurrence that is not the default closure of
-- its open form is then lost: it comes back as the default one. This
-- module keeps it. When the index is reopened, each closed occurrence
-- at depth 0 of the former's own entries (after P and the targets) is
-- tested: if closing its reopened form again by `lift`'s rule, in its
-- own scope, gives it back, it is *default* and is reopened as before;
-- otherwise it is *opaque* and is reopened as a code, the binder-free
-- term coh (⋆, …, ⋆) ⋆ args with i + 1 stars, i its number in a table
-- of opaque heads (former, selector, closed index), args its own
-- (reopened) arguments. Codes are never typable (coh's type is never ⋆),
-- substitution and shifting act on their arguments only, as on a
-- closed head, and syntactic equality on them is closed equality.
--
-- So the former's open side condition and template run on syntax in
-- which every copy of an index position is literally that position
-- (the positional rule), and their syntactic comparisons, such as the
-- body's type against W → X_j or the η input's type against W → ∀Δ,
-- compare closed terms (the response's endpoint tests). When the output
-- and the argument telescope are closed again, a code is decoded to its
-- opaque head applied to its lifted arguments, and a generated
-- occurrence (∀, π, Λ of a face, a lower β) is closed over the shortest
-- prefix of its scope its telescope, codes included, refers to.
--
-- Scope of the encoding: Position WITHOUT declarations (with them:
-- `Binder/LiftPD`). A declared
-- head (targets, as in `Lift`) is accepted when its erasure equals the
-- erasure of the occurrence, codes erased to their heads. The analysis
-- (§3) shows that an erasure test alone is unsound for presupposition
-- (declare only the middle object of map β's composite); its exact
-- local equations (§4) are not encoded here. Only the former's own
-- entries are coded: closed occurrences in P's types are reopened as
-- in `Lift`. That suffices for the closed-equality reading of the
-- endpoint tests: 𝕊's side condition receives only the own telescope,
-- in which P's entries are variables whose types are not passed.
--
-- Formers are still heads, so `liftSigP-laws` is `head-laws` as in
-- `Lift`. Limits: an opaque occurrence's marks are those of a code
-- (none), so an opaque marked occurrence at a position whose mark the
-- former's side condition tests is not seen as marked; the default
-- test uses `lift`'s shortest-prefix closure, so parameter contexts
-- chosen by the translation (general P with ρ) are opaque wherever
-- they are not prefixes, which is intended. The rest of the header is
-- `Lift`'s.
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

module CaTTExp.Binder.LiftP (𝕊 : Signature) where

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


_==BL_ : BL → BL → Bool
(b , p , m) ==BL (c , q , n) = (b S.==B c) ∧ ((p ==ℕ q) ∧ (m ==ℕ n))

==BL-sound : ∀ x z → T (x ==BL z) → x ≡ z
==BL-sound (b , p , m) (c , q , n) h
  with S.==B-sound b c (∧-fst h)
     | ==ℕ-sound p q (∧-fst {p ==ℕ q} (∧-snd {b S.==B c} h))
     | ==ℕ-sound m n (∧-snd {p ==ℕ q} (∧-snd {b S.==B c} h))
... | refl | refl | refl = refl

module LE = L.Equality S._==K_ S.==K-sound _==BL_ ==BL-sound

------------------------------------------------------------------------
-- Codes for opaque heads.

-- An opaque head: former, selector and closed index.
Tab : Set
Tab = List (BL × Nat × L.Ctx)

nthT : Nat → Tab → Maybe (BL × Nat × L.Ctx)
nthT _       []       = nothing
nthT zero    (x ∷ _)  = just x
nthT (suc i) (_ ∷ xs) = nthT i xs

-- The code of a head already in the table (equal heads share a code,
-- so that syntactic equality of codes is closed equality).
findT : BL × Nat × L.Ctx → Tab → Maybe Nat
findT h [] = nothing
findT h@(f , y , Δ) ((g , z , Θ) ∷ xs) =
  if (f ==BL g) ∧ (y ==ℕ z) ∧ (Δ LE.==Ctx Θ) then just 0 else (findT h xs >>= λ i → just (suc i))

lenT : Tab → Nat
lenT []       = 0
lenT (_ ∷ xs) = suc (lenT xs)

starsL : Nat → L.Ctx
starsL zero    = L.ε
starsL (suc n) = starsL n L.▸ L.⋆

codeL : Nat → L.Sub → L.Tm
codeL i σ = L.coh (starsL (suc i)) L.⋆ σ

-- coh (⋆, …, ⋆) ⋆ with n + 1 unmarked stars is code n.
isCode : S.Ctx → S.Ty → Maybe Nat
isCode Γ S.⋆ = go Γ
  where
  go : S.Ctx → Maybe Nat
  go S.ε = nothing
  go (S.ε S.▸[ [] ] S.⋆) = just 0
  go (Δ S.▸[ [] ] S.⋆) = go Δ >>= λ n → just (suc n)
  go _ = nothing
isCode _ _ = nothing

-- Erasure of open syntax with codes: a code is its head, unclosed.
mutual
  erTy : Tab → S.Ty → S.Ty
  erTy tb S.⋆           = S.⋆
  erTy tb (S.arr A t u) = S.arr (erTy tb A) (erTm tb t) (erTm tb u)

  erTm : Tab → S.Tm → S.Tm
  erTm tb (S.coh Γ A σ) = dec (isCode Γ A >>= λ i → nthT i tb)
    where
    dec : Maybe (BL × Nat × L.Ctx) → S.Tm
    dec (just ((b , p , m) , y , Δ)) = openAt b y p m (uTel Δ) (erSub tb σ)
    dec nothing = S.coh Γ A (erSub tb σ)
  erTm tb (S.bnd b y Δ σ) = S.bnd b y (erTel tb Δ) (erSub tb σ)
  erTm tb t = t

  erTel : Tab → S.Ctx → S.Ctx
  erTel tb S.ε             = S.ε
  erTel tb (Δ S.▸[ ms ] A) = erTel tb Δ S.▸[ ms ] erTy tb A

  erSub : Tab → S.Sub → S.Sub
  erSub tb S.⟨⟩       = S.⟨⟩
  erSub tb (σ S.,ₛ t) = erSub tb σ S.,ₛ erTm tb t

-- All but the first q entries of a closed substitution.
dropLₛ : Nat → L.Sub → L.Sub
dropLₛ q L.⟨⟩ = L.⟨⟩
dropLₛ q (σ L.,ₛ t) = if L.lenₛ σ <ℕ q then L.⟨⟩ else (dropLₛ q σ L.,ₛ t)

------------------------------------------------------------------------
-- lift, as in `Lift`, with codes decoded (`tb`) and declared heads
-- compared by erasure.

mutual
  liftTy : Tab → Nat → L.Ctx → List Nat → Nat → TG → S.Ty → Maybe (L.Ty × TG)
  liftTy tb p Oᶜ os d tg S.⋆           = just (L.⋆ , tg)
  liftTy tb p Oᶜ os d tg (S.arr A t u) =
    liftTy tb p Oᶜ os d tg A >>= λ { (A′ , tg₁) → liftTm tb p Oᶜ os d tg₁ t >>= λ { (t′ , tg₂) →
    liftTm tb p Oᶜ os d tg₂ u >>= λ { (u′ , tg₃) → just (L.arr A′ t′ u′ , tg₃) } } }

  liftTm : Tab → Nat → L.Ctx → List Nat → Nat → TG → S.Tm → Maybe (L.Tm × TG)
  liftTm tb p Oᶜ os d tg (S.var j)         = if j <ℕ p then just (L.bvar d j , tg) else nothing
  liftTm tb p Oᶜ os d tg (S.bvar e k)      =
    if e ==ℕ d then just (L.bvar e (p + k) , tg)
    else (if e <ℕ d then just (L.bvar e k , tg)
          else (nthN (e ∸ suc d) os >>= λ b → just (L.bvar d (b + k) , tg)))
  liftTm tb p Oᶜ os d tg (S.coh Γ A σ)     = dec (isCode Γ A >>= λ i → nthT i tb)
    where
    -- a code: its opaque head, applied to its lifted arguments. A copy
    -- is a binder occurrence of the output like any other, so at depth
    -- 0 it consumes the next target: a placeholder leaves it alone, a
    -- declared head replaces its head and parameters if the erasures
    -- agree (as for an occurrence that is closed again).
    dec : Maybe (BL × Nat × L.Ctx) → Maybe (L.Tm × TG)
    dec (just (f , y , Δ)) = useC (if d ==ℕ 0 then tg else [])
      where
      -- the inherited parameter arguments (the first q) are part of the
      -- head and are not traversed for targets
      q₀ : Nat
      q₀ = fst (snd f)
      plain : TG → Maybe (L.Tm × TG)
      plain tg′ = liftSubFrom tb p Oᶜ os d tg′ q₀ σ >>= λ { (σ′ , tg″) → just (L.bnd f y Δ σ′ , tg″) }
      useC : TG → Maybe (L.Tm × TG)
      useC []              = plain tg
      useC (nothing ∷ tg′) = plain tg′
      useC (just t ∷ tg′)  = decl f
        where
        decl : BL → Maybe (L.Tm × TG)
        decl (b , _ , _) =
          liftSubFrom tb p Oᶜ os d tg′ q₀ σ >>= λ { (σ′ , tg″) →
          if erTm tb (S.coh Γ A σ) S.==Tm reopenTm p (retarget t b y (dropLₛ q₀ σ′))
          then just (retarget t b y (dropLₛ q₀ σ′) , tg″) else nothing }
    dec nothing =
      embTel Γ >>= λ Γ′ → embTy A >>= λ A′ → liftSub tb p Oᶜ os d tg σ >>= λ { (σ′ , tg′) → just (L.coh Γ′ A′ σ′ , tg′) }
  liftTm tb p Oᶜ os d tg (S.cst k)         = just (L.cst k , tg)
  liftTm tb p Oᶜ os d tg (S.bnd b y Δn ts) = use tg
    where
    os′ : List Nat
    os′ = p ∷ os
    p′ : Nat
    p′ = needIn os′ Δn
    reclose : TG → Maybe (L.Tm × TG)
    reclose tg′ =
      (if fvBelow p Δn ∧ (p′ ≤ℕ L.len Oᶜ) then just tt else nothing) >>= λ _ →
      liftTel tb p′ (takeL p′ Oᶜ) os′ 0 [] Δn >>= λ { (Δ′ , _) → liftSub tb p Oᶜ os d tg′ ts >>= λ { (ts′ , tg″) →
      just (L.bnd (b , p′ , 0) y (takeL p′ Oᶜ L.⧺ Δ′) (refsP d p′ L.++ₛ ts′) , tg″) } }
    use : TG → Maybe (L.Tm × TG)
    use []              = reclose []
    use (nothing ∷ tg′) = reclose tg′
    use (just t ∷ tg′)  =
      liftSub tb p Oᶜ os d tg′ ts >>= λ { (ts′ , tg″) →
      if (d ==ℕ 0) ∧ (erTm tb (S.bnd b y Δn ts) S.==Tm reopenTm p (retarget t b y ts′))
      then just (retarget t b y ts′ , tg″) else nothing }

  liftTel : Tab → Nat → L.Ctx → List Nat → Nat → TG → S.Ctx → Maybe (L.Ctx × TG)
  liftTel tb p Pᶜ os d tg S.ε             = just (L.ε , tg)
  liftTel tb p Pᶜ os d tg (Δ S.▸[ ms ] A) =
    liftTel tb p Pᶜ os d tg Δ >>= λ { (Δ′ , tg₁) → liftTy tb p (Pᶜ L.⧺ Δ′) os d tg₁ A >>= λ { (A′ , tg₂) → just (Δ′ L.▸[ ms ] A′ , tg₂) } }

  -- liftSub, with the first q entries lifted with no targets
  liftSubFrom : Tab → Nat → L.Ctx → List Nat → Nat → TG → Nat → S.Sub → Maybe (L.Sub × TG)
  liftSubFrom tb p Oᶜ os d tg q S.⟨⟩       = just (L.⟨⟩ , tg)
  liftSubFrom tb p Oᶜ os d tg q (σ S.,ₛ t) =
    liftSubFrom tb p Oᶜ os d tg q σ >>= λ { (σ′ , tg₁) →
    (if S.lenₛ σ <ℕ q then liftTm tb p Oᶜ os d [] t >>= (λ { (t′ , _) → just (t′ , tg₁) }) else liftTm tb p Oᶜ os d tg₁ t)
      >>= λ { (t′ , tg₂) → just (σ′ L.,ₛ t′ , tg₂) } }

  liftSub : Tab → Nat → L.Ctx → List Nat → Nat → TG → S.Sub → Maybe (L.Sub × TG)
  liftSub tb p Oᶜ os d tg S.⟨⟩       = just (L.⟨⟩ , tg)
  liftSub tb p Oᶜ os d tg (σ S.,ₛ t) =
    liftSub tb p Oᶜ os d tg σ >>= λ { (σ′ , tg₁) → liftTm tb p Oᶜ os d tg₁ t >>= λ { (t′ , tg₂) → just (σ′ L.,ₛ t′ , tg₂) } }

-- Closing with no targets and no codes (as `Lift`'s).
liftTel₀ : Nat → L.Ctx → S.Ctx → Maybe L.Ctx
liftTel₀ p Pᶜ Δ = liftTel [] p Pᶜ [] 0 [] Δ >>= λ r → just (fst r)

liftTm₀ : Nat → L.Ctx → S.Tm → Maybe L.Tm
liftTm₀ p Pᶜ t = liftTm [] p Pᶜ [] 0 [] t >>= λ r → just (fst r)

------------------------------------------------------------------------
-- Reopening with opaque heads kept.

-- The index without its targets: own entry k (at p + m + k) becomes
-- p + k. (Own entries never mention the targets, `refsOK`.)
mutual
  stTy : Nat → Nat → Nat → L.Ty → L.Ty
  stTy p m d L.⋆           = L.⋆
  stTy p m d (L.arr A t u) = L.arr (stTy p m d A) (stTm p m d t) (stTm p m d u)

  stTm : Nat → Nat → Nat → L.Tm → L.Tm
  stTm p m d (L.bvar e j)    = if (e ==ℕ d) ∧ not (j <ℕ (p + m)) then L.bvar e (j ∸ m) else L.bvar e j
  stTm p m d (L.coh Γ A σ)   = L.coh Γ A (stSub p m d σ)
  stTm p m d (L.bnd f y Δ σ) = L.bnd f y Δ (stSub p m d σ)
  stTm p m d t               = t

  stSub : Nat → Nat → Nat → L.Sub → L.Sub
  stSub p m d L.⟨⟩       = L.⟨⟩
  stSub p m d (σ L.,ₛ t) = stSub p m d σ L.,ₛ stTm p m d t

-- Code the opaque occurrences at depth 0 of a closed term at an own
-- entry of the index, an occurrence's arguments first. Oᶜ is its scope
-- without targets (P, then the own entries before it). An occurrence
-- is default when lifting its reopened form (arguments already coded)
-- in Oᶜ gives back the occurrence (without targets).
mutual
  cdTy : Nat → Nat → L.Ctx → Tab → L.Ty → L.Ty × Tab
  cdTy p m Oᶜ tb L.⋆           = L.⋆ , tb
  cdTy p m Oᶜ tb (L.arr A t u) =
    let (A′ , tb₁) = cdTy p m Oᶜ tb A
        (t′ , tb₂) = cdTm p m Oᶜ tb₁ t
        (u′ , tb₃) = cdTm p m Oᶜ tb₂ u
    in L.arr A′ t′ u′ , tb₃

  cdTm : Nat → Nat → L.Ctx → Tab → L.Tm → L.Tm × Tab
  cdTm p m Oᶜ tb (L.coh Γ A σ) = let (σ′ , tb′) = cdSub p m Oᶜ tb σ in L.coh Γ A σ′ , tb′
  cdTm p m Oᶜ tb t@(L.bnd f y Δ σ) =
    let (σ′ , tb′) = cdSub p m Oᶜ tb σ
        o = ipTm 0 (S.fresh 0 p) p (p + m) (uTm (L.bnd f y Δ σ′))
    in pick tb′ σ′ (liftTm tb′ p Oᶜ [] 0 [] o)
    where
    opq : Tab → L.Sub → L.Tm × Tab
    opq tb′ σ′ with findT (f , y , Δ) tb′
    ... | just i  = codeL i σ′ , tb′
    ... | nothing = codeL (lenT tb′) σ′ , tb′ ++ ((f , y , Δ) ∷ [])
    pick : Tab → L.Sub → Maybe (L.Tm × TG) → L.Tm × Tab
    pick tb′ σ′ (just (r , _)) =
      if r LE.==Tm stTm p m 0 t then (L.bnd f y Δ σ′ , tb′) else opq tb′ σ′
    pick tb′ σ′ nothing = opq tb′ σ′
  cdTm p m Oᶜ tb t = t , tb

  cdSub : Nat → Nat → L.Ctx → Tab → L.Sub → L.Sub × Tab
  cdSub p m Oᶜ tb L.⟨⟩       = L.⟨⟩ , tb
  cdSub p m Oᶜ tb (σ L.,ₛ t) =
    let (σ′ , tb₁) = cdSub p m Oᶜ tb σ
        (t′ , tb₂) = cdTm p m Oᶜ tb₁ t
    in σ′ L.,ₛ t′ , tb₂

-- The own entries, left to right, coded in their scopes.
cdEntries : Nat → Nat → L.Ctx → Tab → List (List L.Mark × L.Ty) → L.Ctx → L.Ctx × Tab
cdEntries p m Oᶜ tb []              acc = acc , tb
cdEntries p m Oᶜ tb ((ms , A) ∷ es) acc =
  let (A′ , tb′) = cdTy p m Oᶜ tb A
  in cdEntries p m (Oᶜ L.▸[ ms ] stTy p m 0 A) tb′ es (acc L.▸[ ms ] A′)

entriesFrom : Nat → L.Ctx → List (List L.Mark × L.Ty)
entriesFrom n L.ε = []
entriesFrom n (Δ L.▸[ ms ] A) = if L.len Δ <ℕ n then entriesFrom n Δ else (entriesFrom n Δ ++ ((ms , A) ∷ []))

-- The coded index (P and the targets unchanged) and its table.
coded : Nat → Nat → L.Ctx → L.Ctx × Tab
coded p m Δᶜ = cdEntries p m (takeL p Δᶜ) [] (entriesFrom (p + m) Δᶜ) (takeL (p + m) Δᶜ)

tabOf : Nat → Nat → L.Ctx → Tab
tabOf p m Δᶜ = snd (coded p m Δᶜ)

-- b's open telescope over P, with opaque heads coded.
reopenP : Nat → Nat → L.Ctx → S.Ctx
reopenP p m Δᶜ = reopen p m (fst (coded p m Δᶜ))

------------------------------------------------------------------------
-- The interface of the closed former (b , p , m).

argsM : S.B → Nat → Nat → Nat → L.Ctx → Maybe L.Ctx
argsM b y p m Δᶜ =
  liftTel (tabOf p m Δᶜ) p (takeL p Δᶜ) [] 0 [] (S.bargs b y (reopenP p m Δᶜ)) >>= λ r →
  just (takeL p Δᶜ L.⧺ fst r)

resM : S.B → Nat → Nat → Nat → L.Ctx → Maybe L.Ty
resM b y p m Δᶜ =
  argsM b y p m Δᶜ >>= λ Aᶜ →
  liftTy (tabOf p m Δᶜ) p Aᶜ [] 0 (tgtList p m Δᶜ) (S.bres b y (reopenP p m Δᶜ)) >>= λ r → just (fst r)

bargsᶜ : BL → Nat → L.Ctx → L.Ctx
bargsᶜ (b , p , m) y Δᶜ = fromMaybe L.ε (argsM b y p m Δᶜ)

bresᶜ : BL → Nat → L.Ctx → L.Ty
bresᶜ (b , p , m) y Δᶜ = fromMaybe L.⋆ (resM b y p m Δᶜ)

bsideᶜ : BL → Nat → L.Ctx → Bool
bsideᶜ (b , p , m) y Δᶜ =
  ((p + m) ≤ℕ L.len Δᶜ) ∧ L.scTel? 0 Δᶜ ∧ (refsOK p m Δᶜ ∧ S.bside b y (reopenP p m Δᶜ)) ∧
  is-just (argsM b y p m Δᶜ) ∧ is-just (resM b y p m Δᶜ) ∧
  L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ) ∧ L.scTy? 0 (bresᶜ (b , p , m) y Δᶜ)

-- The side condition with 𝕊's test read on the erasure of the index
-- (as in `Lift`), the interface still computed positionally. With
-- declarations the endpoint tests against the *default* heads do not
-- apply (a declaration replaces the default); `Binder/LiftPD` uses this
-- for formers with declarations, together with the exact check.
bsideᴱ : BL → Nat → L.Ctx → Bool
bsideᴱ (b , p , m) y Δᶜ =
  ((p + m) ≤ℕ L.len Δᶜ) ∧ L.scTel? 0 Δᶜ ∧ (refsOK p m Δᶜ ∧ S.bside b y (reopen p m Δᶜ)) ∧
  is-just (argsM b y p m Δᶜ) ∧ is-just (resM b y p m Δᶜ) ∧
  L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ) ∧ L.scTy? 0 (bresᶜ (b , p , m) y Δᶜ)

------------------------------------------------------------------------
-- The signature.

-- Constants keep their types, which must be binder-free (true of every
-- signature in the development: constants have closed types, S70).
-- A constant whose type contains a binder would get type ⋆ here, so
-- for such a signature liftSig differs from 𝕊 on constants; the laws
-- are unaffected.
liftSigP : Signature
liftSigP = record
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

open import CaTTExp.Binder.Heads liftSigP using (HeadAt; head-laws)
open import CaTTExp.Binder.Laws liftSigP using (BinderLaws)

private
  T∧₃ : ∀ {a b c} → T (a ∧ b ∧ c) → T a × T b × T c
  T∧₃ {a} {b} h = ∧-fst h , ∧-fst {b} (∧-snd {a} h) , ∧-snd {b} (∧-snd {a} h)

closed-head : ∀ x → HeadAt x
closed-head (b , p , m) y Δᶜ h =
  let h₁ = ∧-snd {(p + m) ≤ℕ L.len Δᶜ} h
      sc = ∧-fst {L.scTel? 0 Δᶜ} h₁
      h₂ = ∧-snd {L.scTel? 0 Δᶜ} h₁
      h₃ = ∧-snd {refsOK p m Δᶜ ∧ S.bside b y (reopenP p m Δᶜ)} h₂
      h₄ = ∧-snd {is-just (argsM b y p m Δᶜ)} h₃
      h₅ = ∧-snd {is-just (resM b y p m Δᶜ)} h₄
  in sc , ∧-fst {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅ , ∧-snd {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅

closed-headᴱ : ∀ b p m y Δᶜ → T (bsideᴱ (b , p , m) y Δᶜ) →
  T (L.scTel? 0 Δᶜ) × T (L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)) × T (L.scTy? 0 (bresᶜ (b , p , m) y Δᶜ))
closed-headᴱ b p m y Δᶜ h =
  let h₁ = ∧-snd {(p + m) ≤ℕ L.len Δᶜ} h
      sc = ∧-fst {L.scTel? 0 Δᶜ} h₁
      h₂ = ∧-snd {L.scTel? 0 Δᶜ} h₁
      h₃ = ∧-snd {refsOK p m Δᶜ ∧ S.bside b y (reopen p m Δᶜ)} h₂
      h₄ = ∧-snd {is-just (argsM b y p m Δᶜ)} h₃
      h₅ = ∧-snd {is-just (resM b y p m Δᶜ)} h₄
  in sc , ∧-fst {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅ , ∧-snd {L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)} h₅

liftSigP-laws : BinderLaws
liftSigP-laws = head-laws closed-head
