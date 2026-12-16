------------------------------------------------------------------------
-- Theorem S with inv read as strictly invertible (ledger C5b): the
-- interpretation.
--
-- As in Sem.agda (the flat reading), a term t is interpreted, given
-- values ε of the context variables, as a semantic cell ⟦t⟧ : SC, and a
-- cell type A as a predicate Mem A on SC.  Two things change.
--   * Mem (hom inv g A s t) c asks that c be strictly invertible: it has
--     a two-sided inverse for the top composition of the model's hom
--     ω-category of cells (Inv/CellStr.IsInv).  The flat reading asked
--     for ⟦s⟧ ≈ ⟦t⟧ instead.
--   * glue a⁻ x a⁺ is interpreted as the composite it stands for,
--     a⁻ ∘ x ∘ (a⁺)⁻¹, with a± whiskered up to the dimension of x by
--     identities when x is higher (glV).  The flat reading took ⟦x⟧.
--     Accordingly the coherence c of a template is r⁻¹ of the ball b
--     with all its collars adjoined (chainS), as in
--     free-objects-proofs.md §5.4, and ε is the identity on that cell.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model
import CaTTExp.Gray.Biclosed.Inv.CellStr as CS

module CaTTExp.Gray.Biclosed.Inv.Sem (𝔐 : Model) (𝒞 : CS.CellStr 𝔐) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.Typing
open Model 𝔐
open import CaTTExp.Gray.Biclosed.ModelFacts 𝔐
open import CaTTExp.Gray.Biclosed.RowSem 𝔐
open CS 𝔐
open CS.CellStr 𝒞
open import CaTTExp.Gray.Biclosed.Sem 𝔐 public
  using (SC; sc; val; ar; dm; gp; vals; sumAr; hiD; hiG; compS; corSC; idSC; sRow; gapIs)

------------------------------------------------------------------------
-- The collar composite

-- a ∘_j x ∘_j b⁻¹ for collars a, b of dimension suc j and x of
-- dimension suc (m + j), at gap g
glV : Nat → Nat → Nat → V → V → V → V
glV j m g a x b = vc j g (vc j g (lift j m g a) x) (lift j m g (invv j g b))

glSC : SC → SC → SC → SC
glSC (sc a _ zero    _) x                  b              = x
glSC (sc a _ (suc j) _) (sc x ax dx gx) (sc b _ _ _) = sc (glV j (dx ∸ suc j) gx a x b) ax dx gx

------------------------------------------------------------------------
-- Memberships

record HomMem (m : Mode) (g : Nat) (A : CTy) (MA : SC → Set) (s t c : SC) : Set where
  field
    cell : CellAt (suc (dim A)) g (baseM A) (val c)
    mAr  : ar c ≡ length (ins (baseM A))
    mDm  : dm c ≡ suc (dim A)
    mGp  : gp c ≡ g
    gapA : gapIs g A
    memS : MA s
    memT : MA t
    fS   : pc (val c) g (δ false (dim A)) ≈ val s
    fT   : pc (val c) g (δ true (dim A)) ≈ val t
    invt : m ≡ inv → IsInv vc (dim A) g (baseM A) (val c)
open HomMem public

------------------------------------------------------------------------
-- Interpretation, given values of the context variables

module Interp (ε : Nat → SC) where

  nthS : List SC → Nat → SC
  nthS []       i       = ε i
  nthS (c ∷ cs) zero    = c
  nthS (c ∷ cs) (suc i) = nthS cs i

  -- y with the collars of levels < j of the instance cs adjoined
  chainS : List SC → Nat → SC → SC
  chainS cs zero    y = y
  chainS cs (suc j) y = glSC (nthS cs (aM j)) (chainS cs j y) (nthS cs (aP j))

  -- the ball of the instance, with all its collars
  bhat : Tmpl → List SC → SC
  bhat t cs = chainS cs (dimn t) (nthS cs (pos (dimn t) 0))

  hereS : Goal → Tmpl → List Fm → List SC → SC
  hereS gc t φs cs =
    sc (rinvS ρ′ (gap t) (dimn t) (val (bhat t cs))) (length (ins (H ρ′))) (dimn t) (gap t)
    where ρ′ = sRow (nthF φs) (row t)
  hereS gε t φs cs =
    sc (degen (dimn t) (rgap ρ′ (gap t)) (val (bhat t cs))) (length (ins (B ρ′))) (suc (dimn t)) (rgap ρ′ (gap t))
    where ρ′ = sRow (nthF φs) (row t)

  mutual
    ⟦_⟧ : Tm → SC
    ⟦ var i ⟧          = ε i
    ⟦ mP U W ⟧         = corSC (cm U W)
    ⟦ eL A C ⟧         = sc (evL A C) 2 0 0
    ⟦ eR A C ⟧         = sc (evR A C) 2 0 0
    ⟦ pP Δ Θ ⟧         = corSC (cp Δ Θ)
    ⟦ pt ⟧             = corSC cpt
    ⟦ iP Θ ⟧           = corSC (cι Θ)
    ⟦ idt A ⟧          = idSC A
    ⟦ comp f gs ⟧      = compS ⟦ f ⟧ ⟦ gs ⟧s
    ⟦ glue a x b ⟧     = glSC ⟦ a ⟧ ⟦ x ⟧ ⟦ b ⟧
    ⟦ here t e φs ts ⟧ = hereS e t φs ⟦ ts ⟧s

    ⟦_⟧s : List Tm → List SC
    ⟦ [] ⟧s     = []
    ⟦ x ∷ xs ⟧s = ⟦ x ⟧ ∷ ⟦ xs ⟧s

  Mem : CTy → SC → Set
  Mem (op M)          c = (val c ∶ M) × (ar c ≡ length (ins M)) × (dm c ≡ 0)
  Mem (hom m g A s t) c = HomMem m g A (Mem A) ⟦ s ⟧ ⟦ t ⟧ c

  Mem-≡ : ∀ A {c c′} → c ≡ c′ → Mem A c → Mem A c′
  Mem-≡ A refl p = p
