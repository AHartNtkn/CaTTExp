{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- The Inv scheme at the kernel's own syntax: a step toward ledger S35's
-- "instantiate the abstract kernel at MarksG" (notes/mark-schemes.md
-- §9.5, notes/marks-soundness.md §6 Lemma T). The abstract kernel
-- itself (Tower's Cert, Schemes/EvidenceCert's Syn) is not instantiated
-- here; only the signature and the decoding of evidence are.
--
-- A tower signature (Schemes/Tower.agda's Sig) whose cells are terms of
-- a fixed context Γ of the kernel CaTTExp.Gray.MarksG (cc any coherence
-- case predicate), and whose Inv clauses are *syntactic* inverse data:
--
--   Clauses inv t  =  terms s, s′, l, r with the data checks of ICaTT's
--                     inv-intro at t (Gray.MarksGSaturation.introN):
--                     all four well typed (certified checker), s, s′ :
--                     w → u, l : s ; t → 1_w, r : t ; s′ → 1_u, read off
--                     t's type u → w;
--   Marked         =  the two witnesses l (true) and r (false), each
--                     again carrying Inv;
--   no ∀-clauses.
--
-- So Tow inv t is a coinductive tower of inverse and witness terms of t
-- over Γ, the shape of Lemma T's towers (generators s, s′, l, r, then the
-- same for l and r). No interpretation of these terms into a model, and
-- no link to Lemma T itself, is formalized here.
--
-- Proved here: checked inv evidence built from `invN` (inv-intro in
-- every dimension) decodes into such a tower (`towEv`), given a tower at
-- each of its `jud` leaves, supplied in the evidence's shape
-- (`IntroOnly t e`, constructor `jud′`). Its clause data and witness
-- towers are the evidence's (`towEv-data`, `towEv-l`, `towEv-r`; these
-- hold by definition, as sanity checks). So cells with finite intro
-- evidence (part of class D of notes/kernel-soundness.md §35.1) give
-- towers; the converse is not claimed.
--
-- Stated limitations (not hidden):
--  * the jud leaves need towers as data: a cell that is inv by a mark on
--    a variable or by (OBJ-k) has no syntactic inverse at all in pure
--    MarksG, and for (COH-inv)/(OP-inv) coherences no tower is built
--    here (inverse coherences may exist, but that is not proved). With
--    (DES) one expects towers to exist; unproved. So a leaf at a cell
--    with no syntactic inverse (e.g. an inv-marked object variable,
--    whose InvData is empty) cannot be decoded;
--  * the evidence forms inv₁, inv₂ (equal to invN at dimension 1, 2 by
--    MarksGSaturation's invN-agree₁/₂), clock and can are not decoded;
--  * only variable marks (checkEv = checkEvT ms [], no term marks); t
--    itself is not checked well typed (MarksGSaturation's standing
--    assumption).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅)
open import CaTTExp.Schemes.Tower using (Sig; module Generic)

module CaTTExp.Schemes.MarksGTower
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGTermJudge ∅ cc
open import CaTTExp.Gray.MarksGSaturation cc
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG using (typeOf)

module AtCtx (ms : Marks) (Γ : Ctx) where

  -- inv-intro's data checks at t (introN without its evidence checks)
  dataAt : Tm → (s s′ l r : Tm) → Maybe Ty → Bool
  dataAt t s s′ l r (just (arr A u w)) =
       wt Γ s ∧ wt Γ s′ ∧ wt Γ l ∧ wt Γ r
     ∧ eqTy (typeOf Γ s)  (arr A w u)
     ∧ eqTy (typeOf Γ s′) (arr A w u)
     ∧ eqTy (typeOf Γ l)  (arr (arr A w w) (compN (dim A) s (arr A w u) w t) (idN w A))
     ∧ eqTy (typeOf Γ r)  (arr (arr A u u) (compN (dim A) t (arr A u w) u s′) (idN u A))
  dataAt t s s′ l r _ = false

  record InvData (t : Tm) : Set where
    constructor invD
    field
      s s′ l r : Tm
      ok       : T (dataAt t s s′ l r (typeOf Γ t))

  data Nm : Set where inv : Nm

  sig : Sig
  sig = record
    { Name    = Nm
    ; Cell    = Tm
    ; Clauses = λ _ t → InvData t
    ; Marked  = λ _ _ _ → Bool
    ; mName   = λ _ _ _ _ → inv
    ; mCell   = λ { _ _ d true → InvData.l d ; _ _ d false → InvData.r d }
    ; Forall  = λ _ _ → ⊥
    ; fName   = λ _ _ _ → inv
    ; fCell   = λ { _ _ () } }

  open Generic sig

  -- evidence built from invN, with a tower supplied at each jud leaf
  data IntroOnly : Tm → Ev → Set where
    jud′  : ∀ {t} → Tow inv t → IntroOnly t jud
    invN′ : ∀ {t s s′ l r eL eR} → IntroOnly l eL → IntroOnly r eR →
            IntroOnly t (invN s s′ l r eL eR)

  private
    split : ∀ a1 a2 a3 a4 a5 a6 a7 a8 c d →
            T (a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ c ∧ d) →
            T (a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8) × (T c × T d)
    split true true true true true true true true true true _ = tt , tt , tt
    split false _ _ _ _ _ _ _ _ _ ()
    split true false _ _ _ _ _ _ _ _ ()
    split true true false _ _ _ _ _ _ _ ()
    split true true true false _ _ _ _ _ _ ()
    split true true true true false _ _ _ _ _ ()
    split true true true true true false _ _ _ _ ()
    split true true true true true true false _ _ _ ()
    split true true true true true true true false _ _ ()
    split true true true true true true true true false _ ()
    split true true true true true true true true true false ()

    -- introN splits into its data checks and the two evidence checks
    introN-split : ∀ t s s′ l r mA eL eR →
                   T (introN ms [] Γ t s s′ l r mA eL eR) →
                   T (dataAt t s s′ l r mA) × (T (checkEvT ms [] Γ l eL) × T (checkEvT ms [] Γ r eR))
    introN-split t s s′ l r (just (arr A u w)) eL eR p =
      split (wt Γ s) (wt Γ s′) (wt Γ l) (wt Γ r)
            (eqTy (typeOf Γ s)  (arr A w u)) (eqTy (typeOf Γ s′) (arr A w u))
            (eqTy (typeOf Γ l)  (arr (arr A w w) (compN (dim A) s (arr A w u) w t) (idN w A)))
            (eqTy (typeOf Γ r)  (arr (arr A u u) (compN (dim A) t (arr A u w) u s′) (idN u A)))
            (checkEvT ms [] Γ l eL) (checkEvT ms [] Γ r eR) p
    introN-split t s s′ l r nothing   eL eR ()
    introN-split t s s′ l r (just ⋆)  eL eR ()

  -- checked intro evidence gives a tower
  towEv : ∀ t e → IntroOnly t e → T (checkEv ms Γ t e) → Tow inv t
  towEv t jud (jud′ w) p = w
  towEv t (invN s s′ l r eL eR) (invN′ oL oR) p
    with introN-split t s s′ l r (typeOf Γ t) eL eR p
  ... | d , pl , pr = mk
    where
      mk : Tow inv t
      proj mk = invD s s′ l r d
      projEv mk true  = towEv l eL oL pl
      projEv mk false = towEv r eR oR pr
      all∀ mk ()

  -- its clause data and witness towers are the evidence's (by definition)
  module _ (t s s′ l r : Tm) (eL eR : Ev) (oL : IntroOnly l eL) (oR : IntroOnly r eR)
           (p : T (checkEv ms Γ t (invN s s′ l r eL eR))) where
    private w = towEv t (invN s s′ l r eL eR) (invN′ oL oR) p

    towEv-data : (InvData.s (proj w) ≡ s) × ((InvData.s′ (proj w) ≡ s′) ×
                 ((InvData.l (proj w) ≡ l) × (InvData.r (proj w) ≡ r)))
    towEv-data with introN-split t s s′ l r (typeOf Γ t) eL eR p
    ... | d , pl , pr = refl , refl , refl , refl

    towEv-l : Σ (T (checkEv ms Γ l eL)) (λ pl → projEv w true ≡ towEv l eL oL pl)
    towEv-l with introN-split t s s′ l r (typeOf Γ t) eL eR p
    ... | d , pl , pr = pl , refl

    towEv-r : Σ (T (checkEv ms Γ r eR)) (λ pr → projEv w false ≡ towEv r eR oR pr)
    towEv-r with introN-split t s s′ l r (typeOf Γ t) eL eR p
    ... | d , pl , pr = pr , refl
