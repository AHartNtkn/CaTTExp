------------------------------------------------------------------------
-- Clause (a′) at n = 0 as a mark clause (spec §8.0 item 3; ledger
-- S40(e6); notes/chapter8-brep.md §7.9).
--
-- (a′): for every n and C, the comparison κ_n : C/⟦Dⁿ⟧ →
-- lim_{(Dⁿ)°}(const C) is inv. It replaces GB-probe, so the probe
-- corolla p_{Δ,Θ} and the probe-pair row get no translation of their own.
--
-- At n = 0, (a′) says C/I ≃ C, the residual's unit law. It adds to
-- this kernel only because the inner-slot unit row is not encoded; it is
-- not progress on deriving GB-probe, which needs n ≥ 1.
--
-- The mark judgment here is a standalone one, `kappaMark`, not added to
-- the kernel's main mark judgment: (MARK), a variable has the marks of its
-- entry, plus
--
--   (a′₀)  κ₀(C) is inv, for every term C,
--
-- with κ₀(C) := Λ(⟪C/I, pt⟫ ; e^r) : C/I → lim_{pt} C
-- (CaTTExp.Binder.BrepGB.kappa0). It is decided syntactically: a term is
-- κ₀(C) when it equals kappa0 C for the C read off its first tag.
--
-- Checked: κ₀(C) is well typed with type C/I → lim_{pt} C, and (DES)'s
-- left inverse, whose argument is marked inv in its arity, accepts it.
-- By the definition of kappaMark, no map of the same type that is not
-- κ₀ (an inv-marked variable aside) is accepted there (one instance, an
-- unmarked variable, is checked), and κ₀ under (MARK) alone is not.
--
-- Scope.
--   * Only n = 0. For n ≥ 1 the cone of κ_n has cells: the time-slot
--     reading of e^r at the generator cells of ⟦Dⁿ⟧ is the slot action
--     on cells, ⟪W, α⟫ ▹ e^r, which CaTTExp.Binder.BrepMM does not
--     encode (S40(e1)). ⟦Dⁿ⟧ for n ≥ 1 also has no image in the
--     translation yet. Open, owner the S40(e) thread.
--   * ⟦D⁰⟧ is read as I (CaTTExp.Binder.BrepGB's choice, chapter 8's
--     A1 with ⟦D⁰⟧ ≃ ⊤).
--   * kappa0 C [σ] = kappa0 (C [σ]) holds by construction (kappa0
--     mentions no variable but C, which is locally closed), but it is
--     not proved here. The mark judgment's renaming and substitution
--     hypotheses (MarkRen, MarkSub) are not proved here for this clause.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepMM
open import CaTTExp.Binder.BrepGBExamples using (NK; ⊤c; 𝕊)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepGBMark where

open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open MMConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (lstT; tag)
open import CaTTExp.Binder.BrepGB NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape

-- C, read off the first tag of an occurrence.
kappaArg : Tm → Maybe Tm
kappaArg (bnd _ _ (((ε ▸[ _ ] arr _ C _) ▸[ _ ] _) ▸[ _ ] _) _) = just C
kappaArg _ = nothing

isKappa0 : Tm → Bool
isKappa0 t with kappaArg t
... | just C  = t ==Tm kappa0 C
... | nothing = false

-- (MARK) and (a′₀).
kappaMark : Ctx → Mark → Tm → Bool
kappaMark Γ m t = varMark Γ m t ∨ ((m ==M minv) ∧ isKappa0 t)

import CaTTExp.Binder.CheckWith as CW
module K = CW 𝕊 cattSide kappaMark   -- with (a′₀)
module V = CW 𝕊 cattSide varMark     -- (MARK) alone

okK okV : Ctx → Tm → Bool
okK Γ t = is-just (K.infer Γ t)
okV Γ t = is-just (V.infer Γ t)

------------------------------------------------------------------------
-- Examples. Γ = (C : ⋆, g : C/I → lim_{pt} C).

CI : Tm
CI = rhomT (var 0) unitT

Γκ : Ctx
Γκ = ε ▸ ⋆ ▸ arr ⋆ CI (limPt (var 0))

_ : (K.infer Γκ (kappa0 (var 0)) >>= λ r → just (fst r)) ≡ just (arr ⋆ CI (limPt (var 0)))
_ = refl

-- (DES)'s left inverse at a 1-cell t : u → v, whose argument t is
-- marked inv in the destructor's arity: κ₀⁻ˡ : lim_{pt} C → C/I.
linvAt : Tm → Tm
linvAt t = bnd (dz (Des.linv 1)) 0 ε (⟨⟩ ,ₛ CI ,ₛ limPt (var 0) ,ₛ t)

_ : (K.infer Γκ (linvAt (kappa0 (var 0))) >>= λ r → just (fst r)) ≡ just (arr ⋆ (limPt (var 0)) CI)
_ = refl

-- κ₀ has an inverse; the variable g of the same type does not; under
-- (MARK) alone κ₀ does not either; with g marked inv, (MARK) gives g one.
_ : okK Γκ (linvAt (kappa0 (var 0))) ∷ okK Γκ (linvAt (var 1)) ∷ okV Γκ (linvAt (kappa0 (var 0))) ∷
    okV (ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ CI (limPt (var 0))) (linvAt (var 1)) ∷ []
    ≡ true ∷ false ∷ false ∷ true ∷ []
_ = refl

_ : isKappa0 (kappa0 (var 0)) ∷ isKappa0 (var 1) ∷ [] ≡ true ∷ false ∷ []
_ = refl
