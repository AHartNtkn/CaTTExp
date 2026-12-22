------------------------------------------------------------------------
-- Gap marks on the list-extended kernel: the declared and closure
-- clauses (spec §8.1 "Gap marks"; notes/groupoid-core.md §1.11, plan
-- step 3; ledger S40(j), S64(c⁗)(v)).
--
-- A multimap (S₀, …, S_{k−1} ▸ Z) is a map ⟪S₀ … S_{k−1}⟫ → Z
-- (CaTTExp.Binder.BrepMM). The mark `mmix (gap at pl ql)` on such a map
-- is mix(P|Q) with P the inputs at, …, at + pl − 1 and Q the next ql
-- inputs (CaTTExp.Binder.Mark). One-slot planar substitution of
-- f : ⟪Φ⟫ → S_j into g is the composite ⟪L, f, R⟫ ; g with |L| = j
-- (BrepMM's `act` former, then CaTT's composite). This module gives a
-- mark judgment `mixMark` with two of §8.1's clauses:
--
--   (declared)  rule (MARK): a variable has the marks of its entry, so
--               a hypothesis may carry a gap mark, and a substitution
--               must certify it (the kernel's marked entries);
--   (closure)   if g carries mix(P|Q) and f : ⟪Φ⟫ → S_j with |Φ| = n,
--               then ⟪L, f, R⟫ ; g carries the shifted mark:
--                 slot j in L:  P and Q move by n − 1;
--                 slot j in P:  P has pl + n − 1 inputs;
--                 slot j in Q:  Q has ql + n − 1 inputs;
--                 slot j in R:  unchanged;
--               and no mark when the cut empties a block (n = 0 into a
--               block of one input); a nullary cut into a longer block
--               shrinks it by one.
--
-- The closure clause reads the composite syntactically: a CaTT
-- composite whose first argument is an `act` former occurrence. It
-- does not look at types: the gap is shifted by the act's numbers
-- alone. When the composite is well typed, the act's source list has
-- j + n + b inputs and g's has j + 1 + b, so the arithmetic is the
-- planar substitution of spec §8.1 [argued, not proved]. Marks may
-- therefore hold of ill-typed terms; they are meaningful only on typed
-- ones, which is all the checker consults.
--
-- PROVED: the judgment is stable under substitution and renaming
-- without using typing (`mix-sub`, `mix-ren`), so it satisfies the
-- kernel's hypotheses MarkSub, MarkRen and MarkVar (`markSub`,
-- `markRen`, `markVar`). Examples: CaTTExp.Binder.GapMarkExamples.
--
-- NOT ENCODED HERE (spec §8.1, open in ledger S64(c⁗)(v)):
--   * the target (graded) and source clauses, which read the inputs'
--     and the target's object marks;
--   * cuts along κ, (×-out) and C1′;
--   * the cells clause (the mark read on a cell at a time slot);
--   * (MIX-intro), and the \ᵐ heads (e^m, Λ^m, β^m, η^m);
--   * (MIX-refl) and (MIX-iso) (sound by notes/marks-soundness.md §4.6);
--   * soundness of the closure clause in the model (spec §8.1), not
--     checked here;
--   * a declared Gap is not checked against the entry's arity, nor for
--     nonempty blocks: `gap 0 0 1` or a gap past the last input may be
--     declared, and closure then shifts it (Binder/Mark's Gap record
--     admits pl = 0 and ql = 0);
--   * closure is literal syntax: a cut written another way (up to the
--     nest, swap and unit laws, through actT [] Φ S [] f = f, or as
--     another composite coherence) gets no mark;
--   * bound variables (`bvar`) of a telescope get no (MARK): varMark
--     reads `var` only.
-- The other marks (inv, ps, grpd, trunc) have rule (MARK) only here.
-- This is a standalone mark judgment over BrepMMSlot's signature, not
-- CaTTExp.Kernel's main one.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepMM using (MF; act)
open import CaTTExp.Binder.BrepMMSlot

module CaTTExp.Binder.GapMark (base : SBase) (shape : P.Ctx → Maybe P.Ctx) where

module SB = SBase base

𝕊 : Signature
𝕊 = slotSig base shape

open Signature 𝕊
open SlotConstruction K _==K_ ==K-sound SB.top? shape using (cmp)

------------------------------------------------------------------------
-- Gap arithmetic.

-- The mark after cutting n inputs into slot j of a map with mark g.
cutGap : Nat → Nat → Gap → Maybe Gap
cutGap j n (gap a p q) =
  if j <ℕ a then just (gap ((a + n) ∸ 1) p q)
  else if j <ℕ a + p then (if 0 <ℕ ((p + n) ∸ 1) then just (gap a ((p + n) ∸ 1) q) else nothing)
  else if j <ℕ (a + p) + q then (if 0 <ℕ ((q + n) ∸ 1) then just (gap a p ((q + n) ∸ 1)) else nothing)
  else just (gap a p q)

-- The marks of g that cutGap j n can send to a given mark, one per
-- case of cutGap (checked against cutGap by `preMix` below).
preGaps : Nat → Gap → List Gap
preGaps n (gap a p q) =
  gap ((a + 1) ∸ n) p q ∷ gap a ((p + 1) ∸ n) q ∷ gap a p ((q + 1) ∸ n) ∷ gap a p q ∷ []

_==MG_ : Maybe Gap → Gap → Bool
just g  ==MG h = g ==G h
nothing ==MG h = false

------------------------------------------------------------------------
-- Views of the composite ⟪L, f, R⟫ ; g.

-- CaTT's composite of two maps: its context and type.
private
  ctxOf : Tm → Ctx
  ctxOf (coh Γ _ _) = Γ
  ctxOf _           = ε

  tyOfC : Tm → Ty
  tyOfC (coh _ A _) = A
  tyOfC _           = ⋆

compΓ : Ctx
compΓ = ctxOf (cmp (var 0) (var 0) (var 0) (var 0) (var 0))

compA : Ty
compA = tyOfC (cmp (var 0) (var 0) (var 0) (var 0) (var 0))

data ActView : Tm → Set where
  isAct : ∀ j n k ρ → ActView (bnd (mm (act j n k)) 0 ε ρ)

actView? : (t : Tm) → Maybe (ActView t)
actView? (bnd (mm (act j n k)) zero ε ρ) = just (isAct j n k ρ)
actView? _                               = nothing

data CompView : Tm → Set where
  isComp : ∀ Γc Ac τ f z h → CompView (coh Γc Ac (τ ,ₛ f ,ₛ z ,ₛ h))

compView? : (t : Tm) → Maybe (CompView t)
compView? (coh Γc Ac (τ ,ₛ f ,ₛ z ,ₛ h)) = just (isComp Γc Ac τ f z h)
compView? _                              = nothing

------------------------------------------------------------------------
-- The judgment.

mutual
  mixMark : Ctx → Mark → Tm → Bool
  mixMark Γ (mmix g) t = varMark Γ (mmix g) t ∨ cutMix Γ g t
  mixMark Γ m        t = varMark Γ m t

  cutMix : Ctx → Gap → Tm → Bool
  cutMix Γ g t with compView? t
  ... | just (isComp Γc Ac τ f z h) = ((Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)) ∧ cutAct Γ g f h
  ... | nothing                     = false

  cutAct : Ctx → Gap → Tm → Tm → Bool
  cutAct Γ g f h with actView? f
  ... | just (isAct j n k ρ) = preMix Γ j n g (preGaps n g) h
  ... | nothing              = false

  -- Some candidate g′ is sent to g by the cut and is a mark of h.
  preMix : Ctx → Nat → Nat → Gap → List Gap → Tm → Bool
  preMix Γ j n g []        h = false
  preMix Γ j n g (g′ ∷ gs) h = ((cutGap j n g′ ==MG g) ∧ mixMark Γ (mmix g′) h) ∨ preMix Γ j n g gs h

------------------------------------------------------------------------
-- Stability, for every side condition of the kernel.

module Laws (side : Ctx → Ty → Tm → Tm → Bool) where

  open import CaTTExp.Binder.SyntaxLemmas K SF using (T∧; ∧T)
  open import CaTTExp.Binder.TypingWith 𝕊 side mixMark
  open import CaTTExp.Binder.Rename 𝕊 side mixMark
  open import CaTTExp.Binder.Subst 𝕊 side mixMark

  private
    ∨-elim : ∀ {C : Set} a {b} → T (a ∨ b) → (T a → C) → (T b → C) → C
    ∨-elim true  p l r = l tt
    ∨-elim false p l r = r p

    ∨l : ∀ a {b} → T a → T (a ∨ b)
    ∨l true _ = tt

    ∨r : ∀ a {b} → T b → T (a ∨ b)
    ∨r true  _ = tt
    ∨r false q = q

    all-∈ : ∀ (p : Mark → Bool) ms m → T (all p ms) → T (m ∈M ms) → T (p m)
    all-∈ p (n ∷ ns) m q r with m ==M n in e
    ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = fst (T∧ {p n} q)
    ... | false = all-∈ p ns m (snd (T∧ {p n} q)) r

    marks-lookup : ∀ Γ x m → T (m ∈M marksAt Γ x) → Σ Ty λ A → lookup Γ x ≡ just A
    marks-lookup (Γ ▸[ ms ] B) x m p with x ==ℕ len Γ
    ... | true  = B , refl
    ... | false = marks-lookup Γ x m p

    sub-len : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
    sub-len (⟨⟩-wf _)    = refl
    sub-len (,-wf s _ _) = cong suc (sub-len s)

    sub-marks : ∀ {Δ σ Γ i A} → Δ ⊢sub σ ∶ Γ → lookup Γ i ≡ just A →
                T (marksOK Δ (marksAt Γ i) (lookupₛ σ i))
    sub-marks {Γ = Γ ▸[ ms ] B} {i} (,-wf {σ} s _ o) eq with i ==ℕ len Γ in e
    ... | true  rewrite trans (==-transport i (sub-len s)) e = o
    ... | false rewrite trans (==-transport i (sub-len s)) e = sub-marks s eq

    -- A variable has its entry's marks under mixMark.
    self : ∀ Γ x m → T (m ∈M marksAt Γ x) → T (mixMark Γ m (var x))
    self Γ x (mmix g)   p = ∨l (mmix g ∈M marksAt Γ x) p
    self Γ x minv       p = p
    self Γ x mps        p = p
    self Γ x (mgrpd k)  p = p
    self Γ x (mtrunc k) p = p

  -- The stability argument, for any σ that sends each variable to a
  -- term with that variable's marks.
  module _ {Γ Δ : Ctx} (σ : Sub)
           (H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Δ m (lookupₛ σ x))) where

    var-sub : ∀ m t → T (varMark Γ m t) → T (mixMark Δ m (t [ σ ]tm))
    var-sub m (var x)       p = H m x p
    var-sub m (bvar _ _)    ()
    var-sub m (coh _ _ _)   ()
    var-sub m (cst _)       ()
    var-sub m (bnd _ _ _ _) ()

    mutual
      mix-sub : ∀ m t → T (mixMark Γ m t) → T (mixMark Δ m (t [ σ ]tm))
      mix-sub (mmix g) t p =
        ∨-elim (varMark Γ (mmix g) t) p (var-sub (mmix g) t)
          (λ c → ∨r (varMark Δ (mmix g) (t [ σ ]tm)) (cut-sub g t c))
      mix-sub minv       t p = var-sub minv t p
      mix-sub mps        t p = var-sub mps t p
      mix-sub (mgrpd k)  t p = var-sub (mgrpd k) t p
      mix-sub (mtrunc k) t p = var-sub (mtrunc k) t p

      cut-sub : ∀ g t → T (cutMix Γ g t) → T (cutMix Δ g (t [ σ ]tm))
      cut-sub g t c with compView? t | c
      ... | just (isComp Γc Ac τ f z h) | c′ =
        let (e , a) = T∧ {(Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)} c′ in
        ∧T {(Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)} e (act-sub g f h a)
      ... | nothing | ()

      act-sub : ∀ g f h → T (cutAct Γ g f h) → T (cutAct Δ g (f [ σ ]tm) (h [ σ ]tm))
      act-sub g f h a with actView? f | a
      ... | just (isAct j n k ρ) | a′ = pre-sub j n g (preGaps n g) h a′
      ... | nothing | ()

      pre-sub : ∀ j n g gs h → T (preMix Γ j n g gs h) → T (preMix Δ j n g gs (h [ σ ]tm))
      pre-sub j n g []        h ()
      pre-sub j n g (g′ ∷ gs) h a =
        ∨-elim ((cutGap j n g′ ==MG g) ∧ mixMark Γ (mmix g′) h) a
          (λ x → let (e , m) = T∧ {cutGap j n g′ ==MG g} x in
                 ∨l ((cutGap j n g′ ==MG g) ∧ mixMark Δ (mmix g′) (h [ σ ]tm))
                    (∧T {cutGap j n g′ ==MG g} e (mix-sub (mmix g′) h m)))
          (λ r → ∨r ((cutGap j n g′ ==MG g) ∧ mixMark Δ (mmix g′) (h [ σ ]tm)) (pre-sub j n g gs h r))

  markSub : MarkSub
  markSub {Γ} {Δ} {σ} {t} {m = m} sd _ p = mix-sub σ H m t p
    where
    H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Δ m (lookupₛ σ x))
    H m x q = let (A , eq) = marks-lookup Γ x m q in
              all-∈ (λ n → mixMark Δ n (lookupₛ σ x)) (marksAt Γ x) m (sub-marks sd eq) q

  markRen : MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {m = m} r _ p = mix-sub ρ H m t p
    where
    H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Γ′ m (lookupₛ ρ x))
    H m x q with marks-lookup Γ x m q
    ... | A , eq with _⊢ren_∶_.look r x eq
    ...   | j , ej , _ , mj rewrite ej =
      self Γ′ j m (subst (λ ms → T (m ∈M ms)) (sym mj) q)

  markVar : MarkVar
  markVar {Γ} {i} _ _ = go (marksAt Γ i) (λ m q → q)
    where
    go : ∀ ms → (∀ m → T (m ∈M ms) → T (m ∈M marksAt Γ i)) → T (marksOK Γ ms (var i))
    go []       _ = tt
    go (m ∷ ms) h = ∧T {mixMark Γ m (var i)} (self Γ i m (h m (∨l (m ==M m) (==M-refl m))))
                       (go ms (λ m′ q → h m′ (∨r (m′ ==M m) q)))
