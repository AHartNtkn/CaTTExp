------------------------------------------------------------------------
-- The mark judgment of the two-tier kernel (spec §3.2–3.3), pure
-- fragment, over the side condition of CaTTExp.Gray.SupportG with a
-- coherence-case predicate cc (at cc = ccV: the variable-form
-- coherence case of spec ch. 2, the kernel's side condition).
--
-- CaTTExp.Gray.Marks encodes the §3.3 propagation rules over
-- CaTTExp.Gray.Support's fixed full-support coherence case. The kernel
-- decides (COH-inv) and the operation case with SupportG's cohG and
-- opCaseC instead, and §3.3 has two clauses Gray.Marks lacks. This
-- module is Gray.Marks' rule set (without the ps* component, which is
-- a definition over ps: Gray.MarksNoPsStar) with these changes:
--
--   * (COH-inv) reads cohG, (OP-inv)/(OP-ps) read opCaseC
--     (SupportG cc); every other ingredient (cells, homs, topT,
--     dimensions) is Gray.Support's;
--   * (OBJ-seg): g = x₁ ⊗ … ⊗ xₙ is inv when, for some m, the 0-target
--     of xₘ[γ] is grpd_k with k ≤ d₁ + … + dₘ (the block (p, m] of the
--     spec with p = 0, which is the largest block ending at m);
--   * (OP-ps) concludes ps only at hd(t) ≥ 1, like (INV⇒PS). At
--     hd(t) = 0 the meaning of ps ("y ⊗ t is invertible for every
--     earlier y with hd(y) ≥ 1") fails in general, since y ⊗ t is then
--     a whiskering of y; Gray.Marks' (OP-ps) has no such premise and
--     derives it, e.g. for a composite of two inv arrows. No rule reads
--     ps at hom-dimension 0 ((PS-fac) and (OP-ps) read it at dⱼ ≥ 1),
--     so only mark premises of substitutions can see the difference
--     (spec §3.3, ledger S62(a), found by the cross-check);
--   * object atoms `trunc n` (n ≥ −2), read through the entailment
--     trunc n ⇒ grpd_k for k ≥ max(1, n + 1) (§3.2). `linv_p` is read
--     by no pure rule (only by chapter 8's gap clause), so it is not an
--     atom here.
--
-- The judgments are Booleans computed by structural recursion
-- (`judge`); `_⊢_inv`, `_⊢_ps` are the user-facing forms. The native
-- checker `checker/` implements the same rules, and its verdicts are
-- cross-checked against `judge` by evaluation (`kcheck --agda`,
-- ledger S62(a)).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksG
  (𝕊 : Signature)
  (cc : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → List (List Nat) → List (List Nat) → Bool)
  where

open Signature 𝕊
open import CaTTExp.Gray.SupportG 𝕊 cc

------------------------------------------------------------------------
-- Marks.  `mtrunc m` is the atom trunc (m − 2), so mtrunc 0 = trunc −2.

data Mark : Set where
  minv mps : Mark
  mgrpd    : Nat → Mark
  mtrunc   : Nat → Mark

Marks : Set
Marks = List (Nat × Mark)

isInvM isPsM : Mark → Bool
isInvM minv = true
isInvM _    = false
isPsM mps = true
isPsM _   = false

-- The atom entails grpd_k for some k ≤ h.
--   grpd_k:   k ≤ h.
--   trunc n:  grpd_k for every k ≥ max(1, n + 1), so iff max(1, n+1) ≤ h;
--             with m = n + 2, n + 1 = m ∸ 1 when m ≥ 1.
grpdLe : Nat → Mark → Bool
grpdLe h (mgrpd k)  = k <ℕ suc h
grpdLe h (mtrunc m) = (0 <ℕ h) ∧ ((m ∸ 1) <ℕ suc h)
grpdLe h _          = false

hasMark : (Mark → Bool) → Marks → Nat → Bool
hasMark p ms x = any (λ m → (fst m ==ℕ x) ∧ p (snd m)) ms

-- An object term is grpd_k for some k ≤ h. Object terms of the pure
-- fragment are variables (marked) or constants and object-valued cohs
-- (no marks).
objGrpd : Marks → Nat → Tm → Bool
objGrpd ms h (var C) = hasMark (grpdLe h) ms C
objGrpd ms h _       = false

hdAtLeast : Nat → Maybe Ty → Bool
hdAtLeast n (just A) = n <ℕ dim A
hdAtLeast n nothing  = false

-- (OBJ-k): the 0-target of t is grpd_k with k ≤ hd(t) = dim − 1, hd ≥ 1.
objRule : Marks → Maybe Ty → Bool
objRule ms nothing  = false
objRule ms (just A) with endsTy A
... | just (_ , b) = objGrpd ms (dim A ∸ 1) b ∧ (1 <ℕ dim A)
... | nothing      = false

------------------------------------------------------------------------
-- Factors of a top generator.

record IP : Set where
  constructor ip
  field
    jinv jps : Bool
open IP public

record Fac : Set where
  constructor fac
  field
    fd  : Nat          -- dᵢ, the hom-dimension of xᵢ
    fj  : IP           -- the judgments of xᵢ[γ]
    fo  : Nat → Bool   -- the 0-target of xᵢ[γ] is grpd_k for some k ≤ h
open Fac public

nthIP : Nat → List IP → IP
nthIP _       []       = ip false false
nthIP zero    (x ∷ _)  = x
nthIP (suc n) (_ ∷ xs) = nthIP n xs

nthTm : Nat → List Tm → Maybe Tm
nthTm _       []       = nothing
nthTm zero    (x ∷ _)  = just x
nthTm (suc n) (_ ∷ xs) = nthTm n xs

dimOf : List El → Nat → Nat
dimOf []       w = 0
dimOf (c ∷ cs) w = if lvl c ==ℕ w then hdim c else dimOf cs w

pos : Nat → Bool
pos zero    = false
pos (suc _) = true

objAtM : Marks → Maybe Tm → Nat → Bool
objAtM ms (just t) h = objGrpd ms h t
objAtM ms nothing  h = false

-- The factors of g: one per hom Θₖ; the k-th factor's 0-target is the
-- object aₖ (os = a₁, …, aₙ, the objects of Θ after the first).
facOf : Marks → List El → List IP → List Tm → List Nat → Tuple → List Fac
facOf ms cs comps ts (o ∷ os) (w ∷ g) =
  fac (dimOf cs w) (nthIP w comps) (objAtM ms (nthTm o ts)) ∷ facOf ms cs comps ts os g
facOf ms cs comps ts _ _ = []

-- (PS-fac): scanning left to right, `seen` records a positive factor.
psFac : Bool → List Fac → Bool
psFac seen []       = false
psFac seen (x ∷ xs) = (seen ∧ pos (fd x) ∧ jps (fj x)) ∨ psFac (seen ∨ pos (fd x)) xs

-- (OBJ-seg): s is d₁ + … + d_{m−1}.
objSeg : Nat → List Fac → Bool
objSeg s []       = false
objSeg s (x ∷ xs) = fo x (s + fd x) ∨ objSeg (s + fd x) xs

grayInv : List Fac → Bool
grayInv xs =
     any (λ x → pos (fd x) ∧ jinv (fj x)) xs                  -- INV-fac
  ∨ all (λ x → not (pos (fd x)) ∧ jinv (fj x)) xs             -- INV-obj
  ∨ psFac false xs                                           -- PS-fac
  ∨ objSeg 0 xs                                              -- OBJ-seg

-- The premise of (OP-ps) for one top generator.
grayPs : List Fac → Bool
grayPs xs = grayInv xs ∨ any (λ x → pos (fd x) ∧ jps (fj x)) xs

tailN : List Nat → List Nat
tailN []       = []
tailN (_ ∷ xs) = xs

-- (COH-inv) and (OP-inv); (OP-ps). `comps` and `ts` are the judgments
-- and the terms of γ.
invC psC : Marks → Ctx → Ty → Tm → Tm → List IP → List Tm → Bool
invC ms Θ A t u comps ts =
  cohG Θ A t u
  ∨ (opCaseC Θ A t u
     ∧ all (λ g → grayInv (facOf ms (cells Θ) comps ts (tailN (objs Θ)) g)) (topT (homs Θ)))
psC ms Θ A t u comps ts =
  opCaseC Θ A t u
  ∧ all (λ g → grayPs (facOf ms (cells Θ) comps ts (tailN (objs Θ)) g)) (topT (homs Θ))

subTms : Sub → List Tm
subTms ⟨⟩       = []
subTms (γ ,ₛ t) = subTms γ ++ (t ∷ [])

------------------------------------------------------------------------
-- The judgments.

-- The coh clause, given the judgments `comps` of γ: (COH-inv),
-- (OP-inv), (OBJ-k) for inv; (OP-ps) and (INV⇒PS), at hd ≥ 1, for ps.
cohJ : Marks → Ctx → Ty → List IP → Sub → IP
cohJ ms Θ ⋆           comps γ = ip false false
cohJ ms Θ (arr A t u) comps γ =
  let ty' = just (arr A t u [ γ ]ty)
      i   = invC ms Θ A t u comps (subTms γ) ∨ objRule ms ty'
      p   = hdAtLeast 1 ty' ∧ (psC ms Θ A t u comps (subTms γ) ∨ i)
  in ip i p

mutual
  judge : Marks → Ctx → Tm → IP
  judge ms Γ (var x) =
    let i = hasMark isInvM ms x ∨ objRule ms (lookup Γ x)
        p = hasMark isPsM ms x ∨ (i ∧ hdAtLeast 1 (lookup Γ x))
    in ip i p
  judge ms Γ (cst k) =
    let i = objRule ms (just (ty k))
        p = i ∧ hdAtLeast 1 (just (ty k))
    in ip i p
  judge ms Γ (coh Θ B γ) = cohJ ms Θ B (judgeSub ms Γ γ) γ

  judgeSub : Marks → Ctx → Sub → List IP
  judgeSub ms Γ ⟨⟩       = []
  judgeSub ms Γ (γ ,ₛ t) = judgeSub ms Γ γ ++ (judge ms Γ t ∷ [])

_⊢_inv _⊢_ps : Marks × Ctx → Tm → Bool
(ms , Γ) ⊢ t inv = jinv (judge ms Γ t)
(ms , Γ) ⊢ t ps  = jps (judge ms Γ t)
