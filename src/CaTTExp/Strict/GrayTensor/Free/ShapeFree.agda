------------------------------------------------------------------------
-- Cells of a shape are their values on atoms (ledger E16, increment 5).
--
-- For a shape S and a setoid ω-category 𝒞, `AtomData S 𝒞` is an
-- assignment κ of a cell of 𝒞 to every atom ⟨g⟩ of S, of dimension
-- deg g up to ≈, whose sources and targets are, up to ≈, the 𝒞-values
-- of the attaching words `bdWord σ⁻ g`, `bdWord σ⁺ g` (the words that
-- compute the boundaries of ⟨g⟩ in ν(S), CaTTExp.Strict.Lift.Words).
--
--   extend    : AtomData S 𝒞 → CellOf S 𝒞      (FreeS: freeness of ν)
--   extend-atom : extend d sends ⟨g⟩ to κ g, up to ≈
--   restrict  : CellOf S 𝒞 → AtomData S 𝒞
--   unique    : cells agreeing on atoms up to ≈ are ≃F
--
-- so CellOf S 𝒞 and AtomData S 𝒞 correspond (extend ∘ restrict ≃F id
-- by `unique`, restrict ∘ extend = id on atoms up to ≈ by
-- `extend-atom`). `WithWords` gives `extendW`, `extendW-atom`,
-- `restrictW` against any checked word system (`WordSys`: words whose
-- ν(S)-values are the atom boundaries), e.g. the explicit ones of
-- GlobeWords; uniqueness is `unique`, which does not involve words. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Free.ShapeFree where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms
open import CaTTExp.Strict.Generation
open import CaTTExp.Strict.NuWords
open import CaTTExp.Strict.NuRows using (module Rows)
open import CaTTExp.Strict.Expr using (Expr; gen; cmp; bsrc; btgt)
import CaTTExp.Strict.Expr as E
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺)
open import CaTTExp.Strict.Lift using (module Words)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
import CaTTExp.Strict.GrayTensor.Free.EvalS as ES
open import CaTTExp.Strict.GrayTensor.Free.BdElimS
open import CaTTExp.Strict.GrayTensor.Free.LiftS using (module FreeS)

-- Functors carry values of expressions along.
module Carry {𝒜 ℬ : ωCat≈} (Φ : Functor≈ 𝒜 ℬ) {G : Set} (ι : G → ωCat≈.C 𝒜) where
  private
    module A = ωCat≈ 𝒜
    module B = ωCat≈ ℬ
    module EA = ES.Eval 𝒜 ι
    module EB = ES.Eval ℬ (λ g → F Φ (ι g))

  carry : ∀ {e x} → EA.Ev e x → EB.Ev e (F Φ x)
  carry (EA.ev-gen g)       = EB.ev-gen g
  carry (EA.ev-cmp n a b p) = EB.ev-eq (EB.ev-cmp n (carry a) (carry b) (img-ok Φ n p)) (B.≈-sym (F-comp Φ n _ _ p (img-ok Φ n p)))
  carry (EA.ev-src n a)     = EB.ev-eq (EB.ev-src n (carry a)) (B.≈-sym (F-src Φ n _))
  carry (EA.ev-tgt n a)     = EB.ev-eq (EB.ev-tgt n (carry a)) (B.≈-sym (F-tgt Φ n _))
  carry (EA.ev-eq a q)      = EB.ev-eq (carry a) (F-cong Φ q)

-- Values of expressions depend on generator values only up to ≈.
module Relabel (𝒞 : ωCat≈) {G : Set} (κ κ′ : G → ωCat≈.C 𝒞) (h : ∀ g → ωCat≈._≈_ 𝒞 (κ g) (κ′ g)) where
  private
    module C = ωCat≈ 𝒞
    module E1 = ES.Eval 𝒞 κ
    module E2 = ES.Eval 𝒞 κ′

  relabel : ∀ {e x} → E1.Ev e x → E2.Ev e x
  relabel (E1.ev-gen g)       = E2.ev-eq (E2.ev-gen g) (C.≈-sym (h g))
  relabel (E1.ev-cmp n a b p) = E2.ev-cmp n (relabel a) (relabel b) p
  relabel (E1.ev-src n a)     = E2.ev-src n (relabel a)
  relabel (E1.ev-tgt n a)     = E2.ev-tgt n (relabel a)
  relabel (E1.ev-eq a q)      = E2.ev-eq (relabel a) q

module _ (S : Shape) where
  private
    module W = Words (Shape.B S) (Shape.H S) (len S)
    module GS = Rows (Shape.B S) (Shape.H S) (len S)

  -- the atoms ⟨g⟩ of S (every basis element g, as deg g < len S)
  Atom : Set
  Atom = W.G

  atomDeg : Atom → Nat
  atomDeg = W.degG

  atom : Atom → ωCat≈.C (νS S)
  atom = ιν (Shape.B S) (Shape.H S) (len S)

  -- the attaching words: composites of atoms of lower degree computing
  -- the (deg g − 1)-source and -target of ⟨g⟩ in ν(S)
  bdWord : Sd → Atom → Expr Atom
  bdWord = W.Wν

  bdWord-ν : ∀ s g → ES.Eval.Ev (νS S) atom (bdWord s g) (SemS.bdC atomDeg bdWord (νS S) atom s (atomDeg g ∸ 1) (atom g))
  bdWord-ν σ⁻ g = ES.FromStrict.↑ (νω S) atom (W.Wν-ev σ⁻ g)
  bdWord-ν σ⁺ g = ES.FromStrict.↑ (νω S) atom (W.Wν-ev σ⁺ g)

  module _ (𝒞 : ωCat≈) where
    private
      module C = ωCat≈ 𝒞

    record AtomData : Set where
      field
        κ    : Atom → C.C
        dimκ : ∀ g → C.src (atomDeg g) (κ g) C.≈ κ g
        bdκ  : ∀ s g → 1 ≤ atomDeg g → ES.Eval.Ev 𝒞 κ (bdWord s g) (SemS.bdC atomDeg bdWord 𝒞 κ s (atomDeg g ∸ 1) (κ g))

    extend : AtomData → CellOf S 𝒞
    extend d = FreeS.functor (Shape.B S) (Shape.H S) (len S) 𝒞 (AtomData.κ d) (AtomData.dimκ d) (AtomData.bdκ d)

    extend-atom : ∀ d g → F (extend d) (atom g) C.≈ AtomData.κ d g
    extend-atom d g = FreeS.functor-gen (Shape.B S) (Shape.H S) (len S) 𝒞 (AtomData.κ d) (AtomData.dimκ d) (AtomData.bdκ d) g

    restrict : CellOf S 𝒞 → AtomData
    restrict Φ = record { κ = λ g → F Φ (atom g) ; dimκ = dimκ′ ; bdκ = bdκ′ }
      where
      dimκ′ : ∀ g → C.src (atomDeg g) (F Φ (atom g)) C.≈ F Φ (atom g)
      dimκ′ (i , iN , iL) = C.≈-trans (C.≈-sym (F-src Φ (atomDeg (i , iN , iL)) (atom (i , iN , iL)))) (F-cong Φ (GS.dim-atom i iN iL))
      bdκ′ : ∀ s g → 1 ≤ atomDeg g → ES.Eval.Ev 𝒞 (λ g → F Φ (atom g)) (bdWord s g)
               (SemS.bdC atomDeg bdWord 𝒞 (λ g → F Φ (atom g)) s (atomDeg g ∸ 1) (F Φ (atom g)))
      bdκ′ σ⁻ g _ = ES.Eval.ev-eq (Carry.carry Φ atom (bdWord-ν σ⁻ g)) (F-src Φ (atomDeg g ∸ 1) (atom g))
      bdκ′ σ⁺ g _ = ES.Eval.ev-eq (Carry.carry Φ atom (bdWord-ν σ⁺ g)) (F-tgt Φ (atomDeg g ∸ 1) (atom g))

    unique : (Φ Ψ : CellOf S 𝒞) → (∀ g → F Φ (atom g) C.≈ F Ψ (atom g)) → _≃F_ {νS S} {𝒞} Φ Ψ
    unique Φ Ψ h x =
      ES.Eval.ev-det 𝒞 (λ g → F Ψ (atom g))
        (Relabel.relabel 𝒞 (λ g → F Φ (atom g)) (λ g → F Ψ (atom g)) h (Carry.carry Φ atom ex))
        (Carry.carry Ψ atom ex)
      where
      ex = ES.FromStrict.↑ (νω S) atom (snd (generated (Shape.B S) (Shape.H S) (len S) x))

------------------------------------------------------------------------
-- The same against any word system: composition-only words of lower
-- degree, checked to compute the boundaries of the atoms in ν(S).
-- (Used to state atom data with explicit, hand-chosen words.)

open import CaTTExp.Strict.BdElim using (module Syn)
open import CaTTExp.Strict.GrayTensor.Free.LiftS using (module LiftS)

record WordSys (S : Shape) : Set where
  field
    W   : Sd → Atom S → Expr (Atom S)
    co  : ∀ s g → Syn.CO (atomDeg S) W (W s g)
    deg : ∀ s g → Syn.DegLe (atomDeg S) W (atomDeg S g ∸ 1) (W s g)
    evν : ∀ s g → 1 ≤ atomDeg S g →
          E.Eval.Ev (νω S) (atom S) (W s g) (Syn.Sem.bdC (atomDeg S) W (νω S) (atom S) s (atomDeg S g ∸ 1) (atom S g))

-- the attaching words of CaTTExp.Strict.Lift.Words form one
stdWords : ∀ S → WordSys S
stdWords S = record
  { W = W.Wν ; co = W.Wν-co ; deg = W.Wν-deg
  ; evν = λ { σ⁻ g _ → W.Wν-ev σ⁻ g ; σ⁺ g _ → W.Wν-ev σ⁺ g } }
  where module W = Words (Shape.B S) (Shape.H S) (len S)

module WithWords (S : Shape) (ws : WordSys S) (𝒞 : ωCat≈) where
  open WordSys ws
  private
    module C = ωCat≈ 𝒞

  record AtomDataW : Set where
    field
      κ    : Atom S → C.C
      dimκ : ∀ g → C.src (atomDeg S g) (κ g) C.≈ κ g
      bdκ  : ∀ s g → 1 ≤ atomDeg S g → ES.Eval.Ev 𝒞 κ (W s g) (SemS.bdC (atomDeg S) W 𝒞 κ s (atomDeg S g ∸ 1) (κ g))

  private
    module LH (d : AtomDataW) =
      LiftS.Hyps (Shape.B S) (Shape.H S) (len S) 𝒞 (AtomDataW.κ d) W co deg evν (AtomDataW.dimκ d) (AtomDataW.bdκ d)

  extendW : AtomDataW → CellOf S 𝒞
  extendW d = LH.functor d

  extendW-atom : ∀ d g → F (extendW d) (atom S g) C.≈ AtomDataW.κ d g
  extendW-atom d = LH.functor-gen d

  restrictW : CellOf S 𝒞 → AtomDataW
  restrictW Φ = record { κ = λ g → F Φ (atom S g) ; dimκ = AtomData.dimκ (restrict S 𝒞 Φ) ; bdκ = bdκ′ }
    where
    bdκ′ : ∀ s g → 1 ≤ atomDeg S g → ES.Eval.Ev 𝒞 (λ g → F Φ (atom S g)) (W s g)
             (SemS.bdC (atomDeg S) W 𝒞 (λ g → F Φ (atom S g)) s (atomDeg S g ∸ 1) (F Φ (atom S g)))
    bdκ′ σ⁻ g h = ES.Eval.ev-eq (Carry.carry Φ (atom S) (ES.FromStrict.↑ (νω S) (atom S) (evν σ⁻ g h))) (F-src Φ (atomDeg S g ∸ 1) (atom S g))
    bdκ′ σ⁺ g h = ES.Eval.ev-eq (Carry.carry Φ (atom S) (ES.FromStrict.↑ (νω S) (atom S) (evν σ⁺ g h))) (F-tgt Φ (atomDeg S g ∸ 1) (atom S g))
