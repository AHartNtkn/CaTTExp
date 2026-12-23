------------------------------------------------------------------------
-- × is ⊗ plus marks: the premise-free product row (×-out) and the
-- derivation of L-× from it (ledger S53; notes/no-go-reexamined.md §1).
--
-- Semantics (not proved here): C1′ (notes/conjectures/gray-vs-cartesian.md,
-- researcher proof verified 2026-11-18): κ_{A,W} : A ⊗ W → A × W is the
-- localization of A ⊗ W at its mixed cells.  So maps A × W → B are the
-- multimaps (A, W ▸ B) whose A|W gap inverts mixed cells, for EVERY B.
--
-- Over the abstract model interface of FunSets, this module states:
--   * MixRow: an abstract gap mark  Mix A W B y  on binary multimaps,
--     and the row (×-out): unK inverts precomposition with κ on marked
--     multimaps, with no premise on A, W or B; every cut along κ is
--     marked (mix-κ).
--   * MixClauses: the mark's clauses from h-levels, in graded form
--     (A linv_p, W linv_q, B grpd_{p+q} ⟹ every multimap is marked).
--     Their soundness is semantic (Theorem 1.3 / Proposition 9.3 of the
--     notes, through C1′), not proved here.
--   * clauses⇒graded: FunSetsLoc's graded L-× row (LxGraded) is DERIVED
--     from (×-out) plus the clauses.  So L-× in all its premise forms is
--     an instance (graded⇒row then gives the three original premises).
--   * MixRes / ExpMix: with a marked residual A \\ᵐ B (the cartesian
--     internal hom; C1″), the cartesian exponential with ev, λ, β, η
--     and uniqueness holds for EVERY pair A, B, with no h-level premise.
-- Scope: 1-truncated, as FunSets (≈ stands for an invertible cell).
-- Every result is conditional on the record fields.  No postulates.
-- What this module does NOT show (independent honesty review, 2026-12-15,
-- notes/no-go-reexamined.md §4.2):
--   * clauses⇒graded is a repackaging: mix-graded is LxGraded.loc in
--     pointwise form, so the content is in the fields (soundness on paper,
--     no-go-reexamined.md §4.1).
--   * Only binary multimaps (A, W ▸ B) with no outer context and no time
--     slot: the row at every gap, the cell-level reading of the mark (a cell
--     with marked endpoints need not be marked) and block gaps are not
--     represented.  1-truncated.
--   * No instance of MixRow or MixRes is built.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model

module CaTTExp.Gray.Biclosed.ProdMarked (𝔐 : Model) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.FunSets 𝔐
open import CaTTExp.Gray.Biclosed.FunSetsLoc 𝔐
open Model 𝔐

module _ (𝕎 : Weak) where
 open Weak 𝕎
 open WeakDefs 𝕎

 -- (×-out): maps out of A × W are the gap-marked multimaps (A, W ▸ B)
 record MixRow : Set₁ where
  field
    Mix   : Fm → Fm → Fm → V → Set
    unK   : Fm → Fm → V → V
    T-unK : ∀ {y A W B} → Mix A W B y → y ∶ ((A ∷ W ∷ []) ▸ B) →
            unK A W y ∶ (((A ×F W) ∷ []) ▸ B)
    unK-l : ∀ {x A W B} → x ∶ (((A ×F W) ∷ []) ▸ B) → unK A W (pc x 0 (κ A W)) ≈ x
    unK-r : ∀ {y A W B} → Mix A W B y → y ∶ ((A ∷ W ∷ []) ▸ B) →
            pc (unK A W y) 0 (κ A W) ≈ y
    unK-cong : ∀ {y y′} A W → y ≈ y′ → unK A W y ≈ unK A W y′
    -- a cut along κ inverts the mixed cells (κ does, C1′ step 1)
    mix-κ : ∀ {x A W B} → x ∶ (((A ×F W) ∷ []) ▸ B) → Mix A W B (pc x 0 (κ A W))

 -- the clauses of the mark that come from h-levels (graded form)
 record MixClauses (ℳ : MixRow) : Set₁ where
  open MixRow ℳ
  field
    Linv  : Dim → Fm → Set
    Grpd  : Nat → Fm → Set
    linv-1 : ∀ A → Linv (fin 1) A
    mix-graded : ∀ {p q A W B y} → Linv p A → Linv q W → GrpdD Grpd (p ⊕ q) B →
                 y ∶ ((A ∷ W ∷ []) ▸ B) → Mix A W B y

 -- "every multimap (A, W ▸ B) is marked" is a locality premise for ContrLoc
 mix⇒loc : MixRow → ContrLoc 𝕎
 mix⇒loc ℳ = record
   { Loc = λ A W B → ∀ {y} → y ∶ ((A ∷ W ∷ []) ▸ B) → Mix A W B y
   ; unK = unK
   ; T-unK = λ l py → T-unK (l py) py
   ; unK-l = λ _ px → unK-l px
   ; unK-r = λ l py → unK-r (l py) py
   ; unK-cong = unK-cong
   }
   where open MixRow ℳ

 -- L-× (graded, hence every premise form) is derived from (×-out) + clauses
 clauses⇒graded : (ℳ : MixRow) → MixClauses ℳ → LxGraded 𝕎
 clauses⇒graded ℳ 𝒞 = record
   { contr = mix⇒loc ℳ
   ; Linv = Linv
   ; Grpd = Grpd
   ; linv-1 = linv-1
   ; loc = λ a w b py → mix-graded a w b py
   }
   where open MixClauses 𝒞

 -- the original three premises, through FunSetsLoc.graded⇒row
 clauses⇒row : (ℳ : MixRow) → MixClauses ℳ → LxRow 𝕎
 clauses⇒row ℳ 𝒞 = graded⇒row 𝕎 (clauses⇒graded ℳ 𝒞)

 -- the marked residual: represents gap-marked multimaps (A, W ▸ B)
 record MixRes (ℳ : MixRow) : Set₁ where
  open MixRow ℳ
  field
    _\\ᵐ_ : Fm → Fm → Fm
    evM   : Fm → Fm → V
    T-evM : ∀ A B → evM A B ∶ ((A ∷ (A \\ᵐ B) ∷ []) ▸ B)
    mix-evM : ∀ A B → Mix A (A \\ᵐ B) B (evM A B)
    curM  : Fm → Fm → V → V
    T-curM : ∀ {y A W B} → Mix A W B y → y ∶ ((A ∷ W ∷ []) ▸ B) →
             curM A B y ∶ ((W ∷ []) ▸ (A \\ᵐ B))
    curM-r : ∀ {y A W B} → Mix A W B y → y ∶ ((A ∷ W ∷ []) ▸ B) →
             pc (evM A B) 1 (curM A B y) ≈ y
    curM-l : ∀ {g A W B} → g ∶ ((W ∷ []) ▸ (A \\ᵐ B)) → curM A B (pc (evM A B) 1 g) ≈ g
    curM-cong : ∀ {y y′} A B → y ≈ y′ → curM A B y ≈ curM A B y′

------------------------------------------------------------------------
-- F8 for EVERY pair (A, B): [A, B] := A \\ᵐ B

module ExpMix (𝕎 : Weak) (ℳ : MixRow 𝕎) (ℛ : MixRes 𝕎 ℳ) where
  open Weak 𝕎
  open WeakDefs 𝕎
  open MixRow ℳ
  open MixRes ℛ

  κ-inj : ∀ {x x′ A W B} →
          x ∶ (((A ×F W) ∷ []) ▸ B) → x′ ∶ (((A ×F W) ∷ []) ▸ B) →
          pc x 0 (κ A W) ≈ pc x′ 0 (κ A W) → x ≈ x′
  κ-inj {A = A} {W} px px′ e =
    ≈-trans (≈-sym (unK-l px)) (≈-trans (unK-cong A W e) (unK-l px′))

  ev : Fm → Fm → V
  ev A B = unK A (A \\ᵐ B) (evM A B)

  T-ev : ∀ A B → ev A B ∶ (((A ×F (A \\ᵐ B)) ∷ []) ▸ B)
  T-ev A B = T-unK (mix-evM A B) (T-evM A B)

  lam : Fm → Fm → Fm → V → V
  lam A W B f = curM A B (pc f 0 (κ A W))

  T-lam : ∀ {f A W B} → f ∶ (((A ×F W) ∷ []) ▸ B) → lam A W B f ∶ ((W ∷ []) ▸ (A \\ᵐ B))
  T-lam {A = A} {W} pf = T-curM (mix-κ pf) (T-pc0 pf (T-κ A W))

  lam-cong : ∀ {f f′} A W B → f ≈ f′ → lam A W B f ≈ lam A W B f′
  lam-cong A W B e = curM-cong A B (pc-cong 0 e ≈-refl)

  ev-κ : ∀ {g A W B} → g ∶ ((W ∷ []) ▸ (A \\ᵐ B)) →
         pc (pc (ev A B) 0 (prodMap A W g)) 0 (κ A W) ≈ pc (evM A B) 1 g
  ev-κ {g} {A} {W} {B} pg =
    _ ≈⟨ seq00 (T-ev A B) (T-prodMap pg) (T-κ A W) ⟩
    pc (ev A B) 0 (pc (prodMap A W g) 0 (κ A W))
      ≈⟨ pc-cong 0 ≈-refl (κ-nat pg) ⟩
    pc (ev A B) 0 (pc (κ A (A \\ᵐ B)) 1 g)
      ≈⟨ ≈-sym (seq01 (T-ev A B) (T-κ A (A \\ᵐ B)) pg) ⟩
    pc (pc (ev A B) 0 (κ A (A \\ᵐ B))) 1 g
      ≈⟨ pc-cong 1 (unK-r (mix-evM A B) (T-evM A B)) ≈-refl ⟩
    pc (evM A B) 1 g ∎

  β : ∀ {f A W B} → f ∶ (((A ×F W) ∷ []) ▸ B) →
      pc (ev A B) 0 (prodMap A W (lam A W B f)) ≈ f
  β {f} {A} {W} {B} pf =
    κ-inj (T-pc0 (T-ev A B) (T-prodMap (T-lam pf))) pf
      (≈-trans (ev-κ (T-lam pf)) (curM-r (mix-κ pf) (T-pc0 pf (T-κ A W))))

  η : ∀ {g A W B} → g ∶ ((W ∷ []) ▸ (A \\ᵐ B)) →
      lam A W B (pc (ev A B) 0 (prodMap A W g)) ≈ g
  η {g} {A} {W} {B} pg =
    ≈-trans (curM-cong A B (ev-κ pg)) (curM-l pg)

  uni : ∀ {g h A W B} → g ∶ ((W ∷ []) ▸ (A \\ᵐ B)) → h ∶ ((W ∷ []) ▸ (A \\ᵐ B)) →
        pc (ev A B) 0 (prodMap A W g) ≈ pc (ev A B) 0 (prodMap A W h) → g ≈ h
  uni {A = A} {W} {B} pg ph e =
    ≈-trans (≈-sym (η pg)) (≈-trans (lam-cong A W B e) (η ph))
