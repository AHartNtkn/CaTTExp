------------------------------------------------------------------------
-- Mark claims on a shared table (ledger S62(a), step 2c).
--
-- The kernel's mark judgment `judge ms Γ t` (CaTTExp.Gray.MarksG) is a
-- structural recursion on t, so on a term with sharing it repeats the
-- work of every shared subterm. Here the judgments of the term items of
-- a table (CaTTExp.Dag.Table) are claimed, one per id, and each claim
-- is checked locally from the claims of the item's arguments:
--
--   V x        no claim: its judgment `judge ms Γ (var x)` is computed
--   C h as     if it has a claim, the claim must equal
--              cohJ ms Θ B (judgments of as) ⟦as⟧s, where R h = H c A,
--              Θ = ⟦c⟧c, B = ⟦A⟧ty (MarksG's coh clause), and every
--              argument must be known: a variable or a claimed coh item
--
-- Coh items without a claim are not checked (the terms of head types,
-- which live in the head's context, need none).
--
-- Each check reads one item and the claims of its arguments, so the
-- arguments' judgments are never recomputed. (The head and the
-- arguments are unfolded, but cohJ inspects only the head, the
-- arguments' outermost constructors and the type's ⋆-endpoints, which
-- lazy evaluation computes without unfolding the rest.) Claims are
-- untrusted: `val-sound` shows that if every local check passes, every
-- claim is the judgment of the item's unfolding, and `certifiedM`
-- concludes `judge ms Γ ⟦ n ⟧ ≡ v` for a root n from a run of the
-- checker that returned true.
--
-- Claims are coded as numbers: 0 no claim; 1 + 2·inv + ps.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.NatMap
import CaTTExp.Dag.Unfold as U

module CaTTExp.Dag.MarksTab
  (cc : Ctx → Ty → List (List Nat) → List (List Nat) → Bool)
  where

open import CaTTExp.Gray.MarksG ∅ cc

------------------------------------------------------------------------
-- Claims.

decIP : Nat → Maybe IP
decIP 0 = nothing
decIP 1 = just (ip false false)
decIP 2 = just (ip false true)
decIP 3 = just (ip true false)
decIP 4 = just (ip true true)
decIP _ = nothing

_==B_ : Bool → Bool → Bool
true  ==B b = b
false ==B b = not b

==B-sound : ∀ a b → T (a ==B b) → a ≡ b
==B-sound true  true  _ = refl
==B-sound false false _ = refl

_==IP_ : IP → IP → Bool
ip i p ==IP ip i' p' = (i ==B i') ∧ (p ==B p')

==IP-sound : ∀ x y → T (x ==IP y) → x ≡ y
==IP-sound (ip i p) (ip i' p') h
  rewrite ==B-sound i i' (∧-fst h) | ==B-sound p p' (∧-snd {i ==B i'} h) = refl

eqIPM : Maybe IP → IP → Bool
eqIPM (just x) y = x ==IP y
eqIPM nothing  y = false

fromIP : Maybe IP → IP
fromIP (just x) = x
fromIP nothing  = ip false false

isClaim : Nat → Bool
isClaim 0 = false
isClaim _ = true

------------------------------------------------------------------------
-- The local checks, for a table R, claims M, marks ms and context Γ.

module Local (R : Nat → Maybe Item) (M : Nat → Nat) (ms : Marks) (Γ : Ctx) where

  open import CaTTExp.Dag.Unfold R

  -- A known id: a variable, or a coh item with a claim.
  knownI : Nat → Maybe Item → Bool
  knownI a (just (V _))   = true
  knownI a (just (C _ _)) = isClaim (M a)
  knownI a _              = false

  isTmI : Nat → Bool
  isTmI a = knownI a (R a)

  allTm : List Nat → Bool
  allTm []       = true
  allTm (a ∷ as) = isTmI a ∧ allTm as

  valI : Nat → Maybe Item → IP
  valI a (just (V x)) = judge ms Γ (var x)
  valI a _            = fromIP (decIP (M a))

  valM : Nat → IP
  valM a = valI a (R a)

  compsL : List Nat → List IP
  compsL []       = []
  compsL (a ∷ as) = compsL as ++ (valM a ∷ [])

  okH : Nat → List Nat → Maybe Item → Bool
  okH n as (just (H c A)) = eqIPM (decIP (M n)) (cohJ ms ⟦ c ⟧c ⟦ A ⟧ty (compsL as) ⟦ as ⟧s)
  okH n as _              = false

  okI : Nat → Maybe Item → Bool
  okI n (just (C h as)) = decItem n (C h as) ∧ (not (isClaim (M n)) ∨ (allTm as ∧ okH n as (R h)))
  okI n (just (H c A))  = decItem n (H c A)
  okI n (just (S c A))  = decItem n (S c A)
  okI n _               = true

  ----------------------------------------------------------------------
  -- Soundness, given every local check.

  module Sound (ok : ∀ n → T (okI n (R n))) where

    dec : Decreasing
    dec k (V _)    e = tt
    dec k E        e = tt
    dec k (C h as) e = ∧-fst (subst (λ m → T (okI k m)) e (ok k))
    dec k (H c A)  e = subst (λ m → T (okI k m)) e (ok k)
    dec k (S c A)  e = subst (λ m → T (okI k m)) e (ok k)

    open Irr dec

    private
      below-tail : ∀ {k a as} → T (belowL k (a ∷ as)) → T (belowL k as)
      below-tail {k} {a} h = ∧-snd {a <ℕ k} h

      allTm-tail : ∀ {a as} → T (allTm (a ∷ as)) → T (allTm as)
      allTm-tail {a} h = ∧-snd {isTmI a} h

    private
      claimed : ∀ m {b} → T (isClaim m) → T (not (isClaim m) ∨ b) → T b
      claimed (suc m) _ h = h

      fromEq : ∀ m {y} → T (eqIPM m y) → fromIP m ≡ y
      fromEq (just x) {y} h = ==IP-sound x y h

    mutual
      -- Every term item has its claimed (or computed) judgment; f is
      -- fuel for the induction on ids.
      val-sound : ∀ f n → T (n <ℕ f) → T (isTmI n) → judge ms Γ ⟦ n ⟧ ≡ valM n
      val-sound f n lt tm = val-I f n (R n) refl lt tm (ok n)

      val-I : ∀ f n it → R n ≡ it → T (n <ℕ f) → T (knownI n it) → T (okI n it) →
              judge ms Γ ⟦ n ⟧ ≡ valI n it
      val-I f n (just (V x))    en lt tm okn = cong (judge ms Γ) (⟦⟧-V en)
      val-I f n (just (C h as)) en lt tm okn =
        val-H f n h as (R h) refl lt en (∧-fst okn) (∧-fst rest) (∧-snd {allTm as} rest)
        where rest = claimed (M n) tm (∧-snd {decItem n (C h as)} okn)
      val-I f n (just E)        en lt () okn
      val-I f n (just (S _ _))  en lt () okn
      val-I f n (just (H _ _))  en lt () okn
      val-I f n nothing         en lt () okn

      val-H : ∀ f n h as it → R h ≡ it → T (n <ℕ f) → R n ≡ just (C h as) →
              T (decItem n (C h as)) → T (allTm as) → T (okH n as it) →
              judge ms Γ ⟦ n ⟧ ≡ fromIP (decIP (M n))
      val-H f n h as (just (H c A)) eh lt en d tms oh =
        trans (cong (judge ms Γ) (⟦⟧-C en eh))
          (trans (cong (λ cs → cohJ ms ⟦ c ⟧c ⟦ A ⟧ty cs ⟦ as ⟧s)
                       (subs-sound f n as lt (∧-snd {h <ℕ n} d) tms))
                 (sym (fromEq (decIP (M n)) oh)))
      val-H f n h as (just (V _))   eh lt en d tms ()
      val-H f n h as (just (C _ _)) eh lt en d tms ()
      val-H f n h as (just E)       eh lt en d tms ()
      val-H f n h as (just (S _ _)) eh lt en d tms ()
      val-H f n h as nothing        eh lt en d tms ()

      -- The arguments of an item at n: all below n, all term items.
      subs-sound : ∀ f n as → T (n <ℕ f) → T (belowL n as) → T (allTm as) →
                   judgeSub ms Γ ⟦ as ⟧s ≡ compsL as
      subs-sound f n []       lt bl tm = refl
      subs-sound f n (a ∷ as) lt bl tm =
        cong₂ _++_ (subs-sound f n as lt (below-tail {n} {a} {as} bl) (allTm-tail {a} {as} tm))
                   (cong (_∷ []) (val-sound-lt f n a lt (∧-fst bl) (∧-fst tm)))

      val-sound-lt : ∀ f n a → T (n <ℕ f) → T (a <ℕ n) → T (isTmI a) → judge ms Γ ⟦ a ⟧ ≡ valM a
      val-sound-lt (suc f) n a lt an tm = val-sound f a (<-pred a n f an lt) tm

------------------------------------------------------------------------
-- The run: tables as NatMaps (CaTTExp.Dag.Run's encoding), every
-- entry checked by allN.

module Run (itemOf : Nat → Maybe Item) (item0 : itemOf 0 ≡ nothing) where

  check : NatMap → NatMap → Marks → Ctx → Nat → IP → Bool
  check Rt Mt ms Γ n v =
    allN (λ k x → Local.okI R M ms Γ k (itemOf x)) Rt
    ∧ (Local.isTmI R M ms Γ n ∧ (Local.valM R M ms Γ n ==IP v))
    where
    R : Nat → Maybe Item
    R k = itemOf (lookupN k Rt)
    M : Nat → Nat
    M k = lookupN k Mt

  certifiedM : ∀ Rt Mt ms Γ n v → T (check Rt Mt ms Γ n v) →
               judge ms Γ (U.⟦_⟧ (λ k → itemOf (lookupN k Rt)) n) ≡ v
  certifiedM Rt Mt ms Γ n v h =
    trans (S.val-sound (suc n) n (<-suc-self n) (∧-fst h2))
          (==IP-sound _ v (∧-snd {Local.isTmI R M ms Γ n} h2))
    where
    R : Nat → Maybe Item
    R k = itemOf (lookupN k Rt)
    M : Nat → Nat
    M k = lookupN k Mt
    p : Nat → Nat → Bool
    p k x = Local.okI R M ms Γ k (itemOf x)
    p0 : ∀ k → T (p k 0)
    p0 k rewrite item0 = tt
    h1 : T (allN p Rt)
    h1 = ∧-fst h
    h2 = ∧-snd {allN p Rt} h
    ok : ∀ k → T (Local.okI R M ms Γ k (R k))
    ok k = lookupN-ok p p0 Rt h1 k
    module S = Local.Sound R M ms Γ ok
