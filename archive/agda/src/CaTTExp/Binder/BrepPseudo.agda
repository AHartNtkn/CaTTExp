------------------------------------------------------------------------
-- BREP over a marked diagram: pseudo limits (spec §6.1, §6.5; ledger
-- S77(d), seam K-I8).
--
-- BREP's diagrams (CaTTExp.Binder.Brep) are unmarked pure contexts Θ:
-- every cone cell of lim_Θ is lax. A pseudo limit marks some arrows of
-- Θ inv; the cone cells over them are then invertible. This module
-- gives, for a list ms of marked entries of Θ, the formers
--
--   ∀, π, Λ, β, β⁻, η, η⁻  at (Θ, ms)
--
-- as BREP's construction (BrepMM's MMConstructionG, as the integrated
-- kernel uses it) instantiated with the injection `inP ms`, so every
-- former a construction builds (the limit object, its legs, the Λ and
-- β inside β's and η's types) is the pseudo one at the same ms. Two
-- things differ from the lax formers:
--
--   (1) Λ's premise (spec §6.1): the component over a marked arrow is
--       inv. The binder typing rule checks marks of *arguments* only
--       (CaTTExp.Binder.TypingWith, `marksOK`), never of telescope
--       tags. So at a pseudo limit the components over marked arrows
--       are Λ's (and β's) *arguments*, each at an entry ▸[ inv ] A_j
--       (A_j its component type, `cellTy`), and the telescope keeps the
--       other components as tags:
--
--         Λ  =  bnd (inP ms (brep kLam Θ)) 0 (Tθ ▸ tag W ▸ c_j, j ∉ ms)
--                   (c_j, j ∈ ms).
--
--       The side condition and the result type are BREP's, read on the
--       full telescope `fill` rebuilds: the k-th marked component is
--       the argument bvar 0 k in the result (opTy 0 ts instantiates
--       it), and the closed term `junk` in the side condition, which
--       reads the components' types (bodyOK) and their bound variables
--       (bbTag) only; the arguments themselves are typed and
--       mark-checked by the typing rule. The Λs and βs a construction
--       builds (with the full telescope and no arguments) are put in
--       the same form by `fix`.
--
--   (2) The legs over marked arrows are inv: that is a mark clause,
--       given by the integrated kernel (CaTTExp.Kernel, formerMarks).
--
-- Scope: Θ ≠ pt of dimension ≤ 1 (BREP's β and η at limits need it, and
-- it keeps every component type free of arrow components, so the
-- arguments' types mention no argument), ms nonempty, strictly
-- increasing, every entry an arrow of Θ. Λ and β on cells (kLamC,
-- kBetaC) and the cone rule over a pseudo limit are not given (the
-- side condition fails). Pseudo limits are not operation sources
-- (the kernel's lim? sees lax limits only).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepMM using (RKind; Shape; module MMConstructionG)

module CaTTExp.Binder.BrepPseudo (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inP : List Nat → BF → B) (inL : Nat → B) (inA : Nat → Nat → Nat → B)
  (inR : RKind → Shape → Nat → B)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (lim? : B → Maybe P.Ctx) (lst? : B → Maybe Nat) (res? : B → Maybe Bool) where

open Syntax K B

-- BREP's construction at the pseudo injection for ms.
module MP (ms : List Nat) =
  MMConstructionG K B _==K_ ==K-sound _==B_ ==B-sound (inP ms) inL inA inR top? shape lim? lst? res?

-- Helpers that build no former (any instance gives the same ones).
private
  module M0 = MP []

open M0 using (tag; untagAll; lastN; dropR; tagsAll; ncells; cellTy; low1; take; drop; mapL; allL)

-- A closed term (BREP's own placeholder, CaTTExp.Binder.Cyl's junk).
junk : Tm
junk = coh ε ⋆ ⟨⟩

------------------------------------------------------------------------
-- The marked entries.

incr : List Nat → Bool
incr []            = true
incr (a ∷ [])      = true
incr (a ∷ b ∷ ns)  = (a <ℕ b) ∧ incr (b ∷ ns)

isArrAt : P.Ctx → Nat → Bool
isArrAt Θ j with P.lookup Θ j
... | just (P.arr _ _ _) = true
... | _                  = false

nonempty : List Nat → Bool
nonempty []      = false
nonempty (_ ∷ _) = true

pseudoOK : List Nat → P.Ctx → Bool
pseudoOK ms Θ = not (isPt Θ) ∧ low1 Θ ∧ nonempty ms ∧ incr ms ∧ allL (isArrAt Θ) ms

-- Kinds over a pseudo limit, and those whose telescope holds Λ's
-- components.
kindP : Kind → Bool
kindP kAll   = true
kindP kLeg   = true
kindP kLam   = true
kindP kBeta  = true
kindP kBetaI = true
kindP kEta   = true
kindP kEtaI  = true
kindP _      = false

hasComps : Kind → Bool
hasComps kLam   = true
hasComps kBeta  = true
hasComps kBetaI = true
hasComps _      = false

------------------------------------------------------------------------
-- The full component list.

-- The components c_0 … c_{n-1}: the marked ones (j ∈ ms) are ph k for
-- the k-th marked one, at their component type; the others are the
-- telescope's tags, in order.
fillGo : P.Ctx → List Nat → List Tm → Tm → (Nat → Tm) →
         Nat → Nat → Nat → List Tm → List (Ty × Tm) → List (Ty × Tm)
fillGo Θ ms θs W ph j zero    k cs us = us
fillGo Θ ms θs W ph j (suc n) k cs us with elem j ms
... | true  = (cellTy Θ j (θs ++ (W ∷ cs)) , ph k) ∷ fillGo Θ ms θs W ph (suc j) n (suc k) (cs ++ (ph k ∷ [])) us
fillGo Θ ms θs W ph j (suc n) k cs [] | false = []
fillGo Θ ms θs W ph j (suc n) k cs ((A , c) ∷ us) | false =
  (A , c) ∷ fillGo Θ ms θs W ph (suc j) n k (cs ++ (c ∷ [])) us

-- A telescope Tθ ▸ tag ⋆ W ▸ (tags): its first part, θ and W, and the
-- tags after it.
record Split : Set where
  constructor split
  field
    pre : Ctx
    θs  : List Tm
    W   : Tm
    us  : List (Ty × Tm)

lastOr : List Tm → Tm
lastOr []       = junk
lastOr (t ∷ []) = t
lastOr (_ ∷ ts) = lastOr ts

splitTel : P.Ctx → Ctx → Maybe Split
splitTel Θ Tel =
  let h = suc (P.len Θ)
      r = len Tel ∸ h
      pre = dropR r Tel in
  if h <ℕ suc (len Tel)
  then (untagAll (lastN h pre) >>= λ ps →
        untagAll (lastN r Tel) >>= λ us →
        just (split pre (take (P.len Θ) (mapL snd ps)) (lastOr (mapL snd ps)) us))
  else nothing

-- The full telescope, with ph k for the k-th marked component.
fill : List Nat → P.Ctx → (Nat → Tm) → Ctx → Ctx
fill ms Θ ph Tel with splitTel Θ Tel
... | just (split pre θs W us) = tagsAll pre (fillGo Θ ms θs W ph 0 (ncells Θ) 0 [] us)
... | nothing                  = Tel

-- The telescope has exactly the unmarked components.
countM : List Nat → Nat → Nat → Nat
countM ms j zero    = 0
countM ms j (suc n) = (if elem j ms then 1 else 0) + countM ms (suc j) n

lenOK : List Nat → P.Ctx → Ctx → Bool
lenOK ms Θ Tel = len Tel ==ℕ (suc (P.len Θ) + (ncells Θ ∸ countM ms 0 (ncells Θ)))

-- The arguments: the marked components, each marked inv.
argsGo : P.Ctx → List Nat → List Tm → Tm → Nat → Nat → List Tm → List (Ty × Tm) → Ctx → Ctx
argsGo Θ ms θs W j zero    cs us acc = acc
argsGo Θ ms θs W j (suc n) cs us acc with elem j ms
... | true  = argsGo Θ ms θs W (suc j) n (cs ++ (junk ∷ [])) us
                     (acc ▸[ minv ∷ [] ] cellTy Θ j (θs ++ (W ∷ cs)))
argsGo Θ ms θs W j (suc n) cs [] acc | false = acc
argsGo Θ ms θs W j (suc n) cs ((A , c) ∷ us) acc | false =
  argsGo Θ ms θs W (suc j) n (cs ++ (c ∷ [])) us acc

compArgs : List Nat → P.Ctx → Ctx → Ctx
compArgs ms Θ Tel with splitTel Θ Tel
... | just (split pre θs W us) = argsGo Θ ms θs W 0 (ncells Θ) [] us ε
... | nothing                  = ε

------------------------------------------------------------------------
-- Putting the Λs and βs a construction builds in the pseudo form.

-- Split the components of a full telescope into the unmarked tags and
-- the marked terms.
partGo : List Nat → Nat → List (Ty × Tm) → List (Ty × Tm) × List Tm
partGo ms j []             = [] , []
partGo ms j ((A , c) ∷ cs) with partGo ms (suc j) cs | elem j ms
... | (us , ts) | true  = us , (c ∷ ts)
... | (us , ts) | false = ((A , c) ∷ us) , ts

lsub : List Tm → Sub
lsub ts = go ⟨⟩ ts
  where
  go : Sub → List Tm → Sub
  go σ []       = σ
  go σ (t ∷ ts) = go (σ ,ₛ t) ts

-- bnd b y Tel ⟨⟩ with b a pseudo Λ, β or β⁻ at (Θ, ms): the
-- occurrence with the marked components as arguments.
toPseudo : List Nat → P.Ctx → B → Nat → Ctx → Tm
toPseudo ms Θ b y Tel with splitTel Θ Tel
... | nothing = bnd b y Tel ⟨⟩
... | just (split pre θs W us) with partGo ms 0 us
...   | (us′ , ts) = bnd b y (tagsAll pre us′) (lsub ts)

isCompB : List Nat → P.Ctx → B → Bool
isCompB ms Θ b =
  (b ==B inP ms (brep kLam Θ)) ∨ ((b ==B inP ms (brep kBeta Θ)) ∨ (b ==B inP ms (brep kBetaI Θ)))

module Fix (ms : List Nat) (Θ : P.Ctx) where
  mutual
    fxTy : Ty → Ty
    fxTy ⋆           = ⋆
    fxTy (arr A t u) = arr (fxTy A) (fxTm t) (fxTm u)

    fxTm : Tm → Tm
    fxTm (var i)              = var i
    fxTm (bvar e j)           = bvar e j
    fxTm (coh Δ A σ)          = coh Δ A (fxSub σ)
    fxTm (cst k)              = cst k
    fxTm (bnd b y Δ ⟨⟩)       =
      if isCompB ms Θ b then toPseudo ms Θ b y (fxTel Δ) else bnd b y (fxTel Δ) ⟨⟩
    fxTm (bnd b y Δ (σ ,ₛ t)) = bnd b y (fxTel Δ) (fxSub σ ,ₛ fxTm t)

    fxTel : Ctx → Ctx
    fxTel ε             = ε
    fxTel (Δ ▸[ m ] A)  = fxTel Δ ▸[ m ] fxTy A

    fxSub : Sub → Sub
    fxSub ⟨⟩       = ⟨⟩
    fxSub (σ ,ₛ t) = fxSub σ ,ₛ fxTm t

------------------------------------------------------------------------
-- The interface.

argRef : Nat → Tm
argRef k = bvar 0 k

junkRef : Nat → Tm
junkRef _ = junk

side : List Nat → BF → Nat → Ctx → Bool
side ms (brep k Θ) y Tel =
  pseudoOK ms Θ ∧ kindP k ∧
  (if hasComps k
   then lenOK ms Θ Tel ∧ MP.side ms (brep k Θ) y (fill ms Θ junkRef Tel)
   else MP.side ms (brep k Θ) y Tel)

args : List Nat → BF → Nat → Ctx → Ctx
args ms (brep k Θ) y Tel =
  if hasComps k then compArgs ms Θ Tel else MP.argsS ms (brep k Θ) y Tel

res : List Nat → BF → Nat → Ctx → Ty
res ms (brep k Θ) y Tel =
  Fix.fxTy ms Θ (MP.res ms (brep k Θ) y (if hasComps k then fill ms Θ argRef Tel else Tel))
