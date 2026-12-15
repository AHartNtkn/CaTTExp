------------------------------------------------------------------------
-- The contraction row L-× with its general premise
-- (notes/vestigial-review.md §9; spec §9.6; ledger S49(i)).
--
-- FunSets.agda states L-× with a premise on the target alone
-- (isSet B, standing for B grpd_2).  The general row has a premise
-- Loc A W B, "κ_{A,W} is local at B", and three ways to discharge it:
--   * B grpd_2 (Campion: τ₁ sends ⊗ to ×; the original L-×);
--   * A grpd_1 (A is an ∞-groupoid: A ⊗ W ≃ A × W outright);
--   * W grpd_1 (the mirror case).
-- The cases are fields of LxRow: they are the rule, and their
-- soundness is semantic (notes §9), not proved here.
--
-- What is proved here, over the abstract model interface:
--   * Exp: the cartesian exponential [A, B] := A\B, with ev, λ, β, η
--     and uniqueness, for every pair A, B with  ∀ W → Loc A W B.
--     This is FunSets.Exp with the premise generalised; the proofs
--     are the same.
--   * exp-tgt: the exponential for every A when B grpd_2 (FunSets'
--     case), and exp-src: the exponential for every B when A grpd_1.
--     The second is new as a rule (its soundness is semantic): given
--     the field loc-src, function objects out of a grpd_1 object into
--     an arbitrary object.
--   grpd₁ and grpd₂ are abstract predicates on formulas, as isSet is
--   in FunSets; every result is conditional on an LxRow / ContrLoc.
--   * contr⇒loc: FunSets' record Contr is the instance
--     Loc A W B := isSet B.
--   * LxGraded (end of file): the graded row "A linv_p, W linv_q,
--     B grpd_{p+q}" as one field `loc`, with p, q finite or ∞;
--     graded⇒row derives LxRow's three premises from it, and
--     exp-graded gives F8 at a linv_p source and a grpd_{p+1} target.
-- Scope: 1-truncated, as in FunSets (≈ stands for an invertible cell).
-- The mirror case W grpd_1 is a field, but its exponential B/W is not
-- derived here.  No postulates.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model

module CaTTExp.Gray.Biclosed.FunSetsLoc (𝔐 : Model) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.FunSets 𝔐
open Model 𝔐

module _ (𝕎 : Weak) where
 open Weak 𝕎
 open WeakDefs 𝕎

 -- the row with a general premise
 record ContrLoc : Set₁ where
  field
    Loc   : Fm → Fm → Fm → Set
    unK   : Fm → Fm → V → V
    T-unK : ∀ {y A W B} → Loc A W B → y ∶ ((A ∷ W ∷ []) ▸ B) → unK A W y ∶ (((A ×F W) ∷ []) ▸ B)
    unK-l : ∀ {x A W B} → Loc A W B → x ∶ (((A ×F W) ∷ []) ▸ B) → unK A W (pc x 0 (κ A W)) ≈ x
    unK-r : ∀ {y A W B} → Loc A W B → y ∶ ((A ∷ W ∷ []) ▸ B) → pc (unK A W y) 0 (κ A W) ≈ y
    unK-cong : ∀ {y y′} A W → y ≈ y′ → unK A W y ≈ unK A W y′

 -- FunSets' row is the instance with a target-only premise
 contr⇒loc : Contr 𝕎 → ContrLoc
 contr⇒loc ℂ = record
   { Loc = λ _ _ B → Contr.isSet ℂ B
   ; unK = Contr.unK ℂ
   ; T-unK = Contr.T-unK ℂ
   ; unK-l = Contr.unK-l ℂ
   ; unK-r = Contr.unK-r ℂ
   ; unK-cong = Contr.unK-cong ℂ
   }

------------------------------------------------------------------------
-- F8 derived at every pair (A, B) with  ∀ W → Loc A W B

module ExpLoc (𝕎 : Weak) (ℂ : ContrLoc 𝕎) where
  open Weak 𝕎
  open WeakDefs 𝕎
  open ContrLoc ℂ

  LocAll : Fm → Fm → Set
  LocAll A B = ∀ W → Loc A W B

  κ-inj : ∀ {x x′ A W B} → Loc A W B →
          x ∶ (((A ×F W) ∷ []) ▸ B) → x′ ∶ (((A ×F W) ∷ []) ▸ B) →
          pc x 0 (κ A W) ≈ pc x′ 0 (κ A W) → x ≈ x′
  κ-inj {A = A} {W} l px px′ e =
    ≈-trans (≈-sym (unK-l l px)) (≈-trans (unK-cong A W e) (unK-l l px′))

  ev : Fm → Fm → V
  ev A B = unK A (A \\ B) (evL A B)

  T-ev : ∀ {A B} → LocAll A B → ev A B ∶ (((A ×F (A \\ B)) ∷ []) ▸ B)
  T-ev {A} {B} l = T-unK (l (A \\ B)) (T-evL A B)

  lam : Fm → Fm → Fm → V → V
  lam A W B f = curL A B (pc f 0 (κ A W))

  T-lam : ∀ {f A W B} → f ∶ (((A ×F W) ∷ []) ▸ B) → lam A W B f ∶ ((W ∷ []) ▸ (A \\ B))
  T-lam {A = A} {W} pf = T-curL (T-pc0 pf (T-κ A W))

  lam-cong : ∀ {f f′} A W B → f ≈ f′ → lam A W B f ≈ lam A W B f′
  lam-cong A W B e = curL-cong A B (pc-cong 0 e ≈-refl)

  ev-κ : ∀ {g A W B} → LocAll A B → g ∶ ((W ∷ []) ▸ (A \\ B)) →
         pc (pc (ev A B) 0 (prodMap A W g)) 0 (κ A W) ≈ pc (evL A B) 1 g
  ev-κ {g} {A} {W} {B} l pg =
    _ ≈⟨ seq00 (T-ev l) (T-prodMap pg) (T-κ A W) ⟩
    pc (ev A B) 0 (pc (prodMap A W g) 0 (κ A W))
      ≈⟨ pc-cong 0 ≈-refl (κ-nat pg) ⟩
    pc (ev A B) 0 (pc (κ A (A \\ B)) 1 g)
      ≈⟨ ≈-sym (seq01 (T-ev l) (T-κ A (A \\ B)) pg) ⟩
    pc (pc (ev A B) 0 (κ A (A \\ B))) 1 g
      ≈⟨ pc-cong 1 (unK-r (l (A \\ B)) (T-evL A B)) ≈-refl ⟩
    pc (evL A B) 1 g ∎

  β : ∀ {f A W B} → LocAll A B → f ∶ (((A ×F W) ∷ []) ▸ B) →
      pc (ev A B) 0 (prodMap A W (lam A W B f)) ≈ f
  β {f} {A} {W} {B} l pf =
    κ-inj (l W) (T-pc0 (T-ev l) (T-prodMap (T-lam pf))) pf
      (≈-trans (ev-κ l (T-lam pf)) (curL-r (T-pc0 pf (T-κ A W))))

  η : ∀ {g A W B} → LocAll A B → g ∶ ((W ∷ []) ▸ (A \\ B)) →
      lam A W B (pc (ev A B) 0 (prodMap A W g)) ≈ g
  η {g} {A} {W} {B} l pg =
    ≈-trans (curL-cong A B (ev-κ l pg)) (curL-l pg)

  uni : ∀ {g h A W B} → LocAll A B → g ∶ ((W ∷ []) ▸ (A \\ B)) → h ∶ ((W ∷ []) ▸ (A \\ B)) →
        pc (ev A B) 0 (prodMap A W g) ≈ pc (ev A B) 0 (prodMap A W h) → g ≈ h
  uni {A = A} {W} {B} l pg ph e =
    ≈-trans (≈-sym (η l pg)) (≈-trans (lam-cong A W B e) (η l ph))

------------------------------------------------------------------------
-- The row's three premises, and the exponentials they give

module _ (𝕎 : Weak) where
 record LxRow : Set₁ where
  field
    contr  : ContrLoc 𝕎
    grpd₁ grpd₂ : Fm → Set
  open ContrLoc contr
  field
    loc-tgt : ∀ {A W B} → grpd₂ B → Loc A W B
    loc-src : ∀ {A W B} → grpd₁ A → Loc A W B
    loc-srcR : ∀ {A W B} → grpd₁ W → Loc A W B

module Exps (𝕎 : Weak) (ℝ : LxRow 𝕎) where
  open LxRow ℝ
  open ExpLoc 𝕎 contr public

  -- the original case: every A, a grpd_2 target
  exp-tgt : ∀ {A B} → grpd₂ B → LocAll A B
  exp-tgt b _ = loc-tgt b

  -- the new case: a grpd_1 source, every target
  exp-src : ∀ {A B} → grpd₁ A → LocAll A B
  exp-src a _ = loc-src a

------------------------------------------------------------------------
-- The graded row (ledger S49(i); vestigial-review.md §9.6;
-- gray-cartesian-locality-classes answer, Theorems 1.2 and 1.3):
--   A linv_p,  W linv_q,  B grpd_{p+q}   ⟹   κ_{A,W} local at B,
-- with p, q ∈ {1, 2, …} ∪ {∞}.  linv_∞ is grpd_1 (an ∞-groupoid),
-- grpd_∞ is no condition, and linv_1 is no condition.  One field; the
-- three premises of LxRow are derived from it (graded⇒row).  The
-- soundness of the field is semantic (Theorem 1.3, and Theorem 1.2 /
-- Proposition 9.3 for ∞), not proved here.  Dim also has fin 0, read as
-- linv_0 = no condition; the field's p = 0 or q = 0 instances are sound
-- too, since they follow from the p = 1 instances by grpd_k ⊆ grpd_{k+1}.

data Dim : Set where
  fin : Nat → Dim
  inf : Dim

_⊕_ : Dim → Dim → Dim
fin p ⊕ fin q = fin (p + q)
fin _ ⊕ inf   = inf
inf   ⊕ _     = inf

-- grpd_k extended by grpd_∞ := no condition
GrpdD : (Nat → Fm → Set) → Dim → Fm → Set
GrpdD G (fin k) B = G k B
GrpdD G inf     B = ⊤

module _ (𝕎 : Weak) where
 record LxGraded : Set₁ where
  field
    contr : ContrLoc 𝕎
    Linv  : Dim → Fm → Set          -- linv_p; Linv inf is grpd_1
    Grpd  : Nat → Fm → Set          -- grpd_k, k finite
    linv-1 : ∀ A → Linv (fin 1) A   -- linv_1 is no condition
    loc : ∀ {p q A W B} → Linv p A → Linv q W → GrpdD Grpd (p ⊕ q) B →
          ContrLoc.Loc contr A W B

 -- the three premises of LxRow are the instances (1, 1), (∞, 1), (1, ∞)
 graded⇒row : LxGraded → LxRow 𝕎
 graded⇒row 𝔾 = record
   { contr    = contr
   ; grpd₁    = Linv inf
   ; grpd₂    = Grpd 2
   ; loc-tgt  = λ {A} {W} b → loc (linv-1 A) (linv-1 W) b
   ; loc-src  = λ {A} {W} a → loc {q = fin 1} a (linv-1 W) tt
   ; loc-srcR = λ {A} {W} w → loc {p = fin 1} (linv-1 A) w tt
   }
   where open LxGraded 𝔾

module ExpsGraded (𝕎 : Weak) (𝔾 : LxGraded 𝕎) where
  open LxGraded 𝔾
  open ExpLoc 𝕎 contr public

  -- F8 at a linv_p source and a grpd_{p+1} target: Loc A W B for every W
  -- (W need only satisfy linv_1, which is no condition).
  exp-graded : ∀ {p A B} → Linv (fin p) A → Grpd (p + 1) B → LocAll A B
  exp-graded {p} {A} {B} a b W = loc {p = fin p} {q = fin 1} a (linv-1 W) b
