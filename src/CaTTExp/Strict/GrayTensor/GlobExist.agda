------------------------------------------------------------------------
-- Cells of S ⊗ T from values on pairs of globes, for globular S and T
-- (ledger E16, increment 5d, first step).
--
-- Data (`GlobePairData`): for all n, m and cells x : λDⁿ → 𝒞,
-- y : λDᵐ → 𝒟, a cell κ₀(x, y) of ℰ, with
--   (K) κ₀ respects ≃F of x and y,
--   (D) κ₀(x, y) has dimension n + m,
--   (B) the boundaries of κ₀(x, y) are the values of the attaching words
--       of the top atom of λDⁿ ⊗ λDᵐ, read with the values
--       κ₀(x⟨ι_a⟩, y⟨ι_b⟩) on its lower atoms ⟨a ⊗ b⟩.
-- All three hold for κ₀(x, y) = Φ(x, y)(top) for a bimorphism Φ.
--
-- Result (`GlobCell.cell`): for globular shapes S = globS D₁, T = globS D₂
-- (every Batanin tree, in particular every globe) and cells x : S → 𝒞,
-- y : T → 𝒟, a functor ν(S ⊗ T) → ℰ whose value on each atom ⟨k ⊗ l⟩ is
-- κ₀(x⟨ι_k⟩, y⟨ι_l⟩) (`cell-atom`).
--
-- Proof: atom maps between globular shapes send generators to
-- generators (CaTTExp.Strict.GrayTensor.GlobSends), so ν(ι_k ⊗ ι_l)
-- sends every atom of λDⁿ ⊗ λDᵐ to an atom of S ⊗ T. Renaming the
-- attaching words of the top atom of λDⁿ ⊗ λDᵐ along it gives checked
-- attaching words for ⟨k ⊗ l⟩ (`GlobWords`), and (B) for
-- (x⟨ι_k⟩, y⟨ι_l⟩), with (K) and the agreement of maps that send the top
-- atom to the same atom (`GlobSends.Images.agree`), is the boundary
-- condition of the atom values for these words. Then freeness of ν
-- (CaTTExp.Strict.GrayTensor.Free.ShapeFree.WithWords). Nothing is
-- postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.GlobExist where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (ωCat; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit; module Atom)
open import CaTTExp.Strict.Expr using (Expr; gen; cmp; bsrc; btgt)
import CaTTExp.Strict.Expr as E
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺; module Syn)
open import CaTTExp.Strict.TensorBasis using (flatA; outer; unflat-flat; module TensorOrd)
open import CaTTExp.Strict.GlobBasis using (GData; module GB)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM; νS; νω; CellOf)
open import CaTTExp.Strict.GrayTensor.Compose using (module MapFacts; _∘M_)
open import CaTTExp.Strict.GrayTensor.NuFunctor using (νM-cong; νM-comp)
open import CaTTExp.Strict.GrayTensor.Enriched using (_⟨_⟩; ⟨⟩-app)
open import CaTTExp.Strict.GrayTensor.Globes using (globeG; globeShape; globe-top<)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atomMap)
open import CaTTExp.Strict.GrayTensor.AtomSend
open import CaTTExp.Strict.GrayTensor.GlobSends using (module Images; sends-∘)
open import CaTTExp.Strict.GrayTensor.Cellwise using (pos; degB; topG)
import CaTTExp.Strict.GrayTensor.Free.EvalS as ES
open import CaTTExp.Strict.GrayTensor.Free.BdElimS using (module SemS)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree
  using (Atom; atomDeg; atom; WordSys; stdWords; module WithWords; module Carry; module Relabel)

------------------------------------------------------------------------
-- Renaming the generators of an expression.

ren : ∀ {G G′ : Set} → (G → G′) → Expr G → Expr G′
ren r (gen g)      = gen (r g)
ren r (cmp n e e′) = cmp n (ren r e) (ren r e′)
ren r (bsrc n e)   = bsrc n (ren r e)
ren r (btgt n e)   = btgt n (ren r e)

module _ {G G′ : Set} (r : G → G′) {deg : G → Nat} {W : Sd → G → Expr G} {deg′ : G′ → Nat} {W′ : Sd → G′ → Expr G′} where
  ren-CO : ∀ {e} → Syn.CO deg W e → Syn.CO deg′ W′ (ren r e)
  ren-CO (Syn.co-gen g)     = Syn.co-gen (r g)
  ren-CO (Syn.co-cmp n a b) = Syn.co-cmp n (ren-CO a) (ren-CO b)

  ren-Deg : (∀ g → deg′ (r g) ≡ deg g) → ∀ {d e} → Syn.DegLe deg W d e → Syn.DegLe deg′ W′ d (ren r e)
  ren-Deg h (Syn.dl-gen {g} p) = Syn.dl-gen (subst (_≤ _) (sym (h g)) p)
  ren-Deg h (Syn.dl-cmp a b)   = Syn.dl-cmp (ren-Deg h a) (ren-Deg h b)

module _ (𝒞 : ωCat≈) {G G′ : Set} (r : G → G′) (κ : G′ → ωCat≈.C 𝒞) where
  private
    module E1 = ES.Eval 𝒞 (λ g → κ (r g))
    module E2 = ES.Eval 𝒞 κ

  ren-Ev : ∀ {e x} → E1.Ev e x → E2.Ev (ren r e) x
  ren-Ev (E1.ev-gen g)       = E2.ev-gen (r g)
  ren-Ev (E1.ev-cmp n a b p) = E2.ev-cmp n (ren-Ev a) (ren-Ev b) p
  ren-Ev (E1.ev-src n a)     = E2.ev-src n (ren-Ev a)
  ren-Ev (E1.ev-tgt n a)     = E2.ev-tgt n (ren-Ev a)
  ren-Ev (E1.ev-eq a q)      = E2.ev-eq (ren-Ev a) q

-- values in a strict ω-category read as a setoid one are strict values
module _ (𝒜 : ωCat) {G : Set} (ι : G → ωCat.C 𝒜) where
  private
    module W = ES.Eval (fromωCat 𝒜) ι
    module S = E.Eval 𝒜 ι

  down : ∀ {e x} → W.Ev e x → S.Ev e x
  down (W.ev-gen g)       = S.ev-gen g
  down (W.ev-cmp n a b p) = S.ev-cmp n (down a) (down b) p
  down (W.ev-src n a)     = S.ev-src n (down a)
  down (W.ev-tgt n a)     = S.ev-tgt n (down a)
  down (W.ev-eq a q)      = subst (S.Ev _) q (down a)

------------------------------------------------------------------------
-- The generator k ⊗ l of S ⊗ T determines k and l.

private
  1⊙ : ∀ {m} (v : Vec Nat m) → 1 ⊙ v ≡ v
  1⊙ v = trans (+c-comm v 0c) (+c-id v)

  ∷-inj : ∀ {A : Set} {m} {a b : A} {u v : Vec A m} → _≡_ {A = Vec A (suc m)} (a ∷ u) (b ∷ v) → (a ≡ b) × (u ≡ v)
  ∷-inj refl = refl , refl

  one≢0 : 1 ≡ 0 → ⊥
  one≢0 ()

  unit≢0 : ∀ {m} k → k < m → unit {m} k ≡ 0c → ⊥
  unit≢0 {suc m} zero    _       e = one≢0 (fst (∷-inj e))
  unit≢0 {suc m} (suc k) (s≤s l) e = unit≢0 k l (snd (∷-inj e))

  unit-inj : ∀ {m} k k′ → k < m → k′ < m → unit {m} k ≡ unit k′ → k ≡ k′
  unit-inj {suc m} zero    zero     _       _        e = refl
  unit-inj {suc m} zero    (suc k′) _       _        e = ⊥-elim (one≢0 (fst (∷-inj e)))
  unit-inj {suc m} (suc k) zero     _       _        e = ⊥-elim (one≢0 (sym (fst (∷-inj e))))
  unit-inj {suc m} (suc k) (suc k′) (s≤s l) (s≤s l′) e = cong suc (unit-inj k k′ l l′ (snd (∷-inj e)))

  outer-inj : ∀ {N M} k k′ l l′ → k < N → k′ < N → l < M → l′ < M →
              outer (unit {N} k) (unit {M} l) ≡ outer (unit k′) (unit l′) → (k ≡ k′) × (l ≡ l′)
  outer-inj {suc N} zero    zero     l l′ _       _        lM l′M e =
    refl , unit-inj l l′ lM l′M (trans (sym (1⊙ (unit l))) (trans (fst (∷-inj e)) (1⊙ (unit l′))))
  outer-inj {suc N} zero    (suc k′) l l′ _       _        lM l′M e = ⊥-elim (unit≢0 l lM (trans (sym (1⊙ (unit l))) (fst (∷-inj e))))
  outer-inj {suc N} (suc k) zero     l l′ _       _        lM l′M e = ⊥-elim (unit≢0 l′ l′M (trans (sym (1⊙ (unit l′))) (sym (fst (∷-inj e)))))
  outer-inj {suc N} (suc k) (suc k′) l l′ (s≤s q) (s≤s q′) lM l′M e =
    let r = outer-inj k k′ l l′ q q′ lM l′M (snd (∷-inj e)) in cong suc (fst r) , snd r

dec-uniq : ∀ (S T : Shape) i k l k′ l′ → k < Shape.N S → k′ < Shape.N S → l < Shape.N T → l′ < Shape.N T →
           flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
           flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k′) (unit {Shape.N T} l′)) ≡ unit {Shape.N S * Shape.N T} i →
           (k ≡ k′) × (l ≡ l′)
dec-uniq S T i k l k′ l′ kN k′N lM l′M e e′ =
  outer-inj k k′ l l′ kN k′N lM l′M
    (trans (sym (unflat-flat gs (outer (unit k) (unit l))))
      (trans (cong (unflat gs) (trans e (sym e′))) (unflat-flat gs (outer (unit k′) (unit l′)))))
  where
  gs = Basis.gdeg (Shape.B S)
  open import CaTTExp.Strict.TensorBasis using (unflat)

------------------------------------------------------------------------
-- Decomposing the generators of S ⊗ T.

dec : ∀ (S T : Shape) i → i < Shape.N S * Shape.N T →
      Σ Nat (λ k → Σ Nat (λ l → (k < Shape.N S) × ((l < Shape.N T) ×
        ((flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i) ×
         (at 0 (Basis.gdeg (Shape.B (S ⊗S T))) i ≡ at 0 (Basis.gdeg (Shape.B S)) k + at 0 (Basis.gdeg (Shape.B T)) l)))))
dec S T = TensorOrd.gen⊗ (Shape.B S) (Shape.B T) (Shape.H S) (Shape.H T)

-- the top generator of λDᵖ has degree p
degTop : ∀ p → Atom.deg (GB.basis (globeG p)) p ≡ p
degTop p = trans (GB.gdeg-at (globeG p) p (globe-top< p)) (go p)
  where
  <ℕ-complete : ∀ m n → m < n → (m <ℕ n) ≡ true
  <ℕ-complete zero    (suc n) _       = refl
  <ℕ-complete (suc m) (suc n) (s≤s l) = <ℕ-complete m n l
  go : ∀ p → GData.gd (globeG p) p ≡ p
  go zero    = refl
  go (suc p) rewrite <ℕ-complete p (GData.N (globeG p)) (globe-top< p) = cong suc (go p)

------------------------------------------------------------------------
-- Reindexing along a composite.

⟨⟩-∘ : ∀ {𝒳 : ωCat≈} {U V W : Shape} (x : CellOf W 𝒳) (ψ : ShapeMap V W) (θ : ShapeMap U V) →
       _≃F_ {νS U} {𝒳} (_⟨_⟩ {𝒳} {U} {V} (_⟨_⟩ {𝒳} {V} {W} x ψ) θ) (_⟨_⟩ {𝒳} {U} {W} x (_∘M_ {U} {V} {W} ψ θ))
⟨⟩-∘ {𝒳} {U} {V} {W} x ψ θ c =
  subst (λ z → ωCat≈._≈_ 𝒳 (Functor≈.F (_⟨_⟩ {𝒳} {U} {V} (_⟨_⟩ {𝒳} {V} {W} x ψ) θ) c) z) eq (ωCat≈.≈-refl 𝒳)
  where
  eq : Functor≈.F (_⟨_⟩ {𝒳} {U} {V} (_⟨_⟩ {𝒳} {V} {W} x ψ) θ) c ≡ Functor≈.F (_⟨_⟩ {𝒳} {U} {W} x (_∘M_ {U} {V} {W} ψ θ)) c
  eq = trans (⟨⟩-app {𝒳} {U} {V} (_⟨_⟩ {𝒳} {V} {W} x ψ) θ c)
         (trans (⟨⟩-app {𝒳} {V} {W} x ψ (Functor≈.F (νM {U} {V} θ) c))
           (trans (cong (Functor≈.F x) (sym (νM-comp {U} {V} {W} ψ θ c)))
                  (sym (⟨⟩-app {𝒳} {U} {W} x (_∘M_ {U} {V} {W} ψ θ) c))))

------------------------------------------------------------------------
-- Values on atoms of S ⊗ T read off values on pairs of globes.

module Vals {𝒞 𝒟 ℰ : ωCat≈} (κ₀ : ∀ p q → CellOf (globeShape p) 𝒞 → CellOf (globeShape q) 𝒟 → ωCat≈.C ℰ) where
  valAt : ∀ (S T : Shape) → CellOf S 𝒞 → CellOf T 𝒟 → ∀ k l → k < Shape.N S → l < Shape.N T → ωCat≈.C ℰ
  valAt S T x y k l kN lM =
    κ₀ (Atom.deg (Shape.B S) k) (Atom.deg (Shape.B T) l)
       (_⟨_⟩ {𝒞} {globeShape (Atom.deg (Shape.B S) k)} {S} x (atomMap S k kN))
       (_⟨_⟩ {𝒟} {globeShape (Atom.deg (Shape.B T) l)} {T} y (atomMap T l lM))

  -- κ₀(x⟨ι_k⟩, y⟨ι_l⟩) on the atom ⟨k ⊗ l⟩ (opaque: it is a field type below)
  opaque
    val : ∀ (S T : Shape) → CellOf S 𝒞 → CellOf T 𝒟 → Atom (S ⊗S T) → ωCat≈.C ℰ
    val S T x y g =
      valAt S T x y (fst (dec S T (fst g) (fst (snd g)))) (fst (snd (dec S T (fst g) (fst (snd g)))))
            (fst (snd (snd (dec S T (fst g) (fst (snd g)))))) (fst (snd (snd (snd (dec S T (fst g) (fst (snd g)))))))

  opaque
    unfolding val
    val-def : ∀ S T x y g →
              val S T x y g ≡
              valAt S T x y (fst (dec S T (fst g) (fst (snd g)))) (fst (snd (dec S T (fst g) (fst (snd g)))))
                    (fst (snd (snd (dec S T (fst g) (fst (snd g)))))) (fst (snd (snd (snd (dec S T (fst g) (fst (snd g)))))))
    val-def S T x y g = refl

-- the top atom of λDᵖ ⊗ λDᵠ (opaque: it appears in a field type below)
opaque
  topA : ∀ p q → Atom (globeShape p ⊗S globeShape q)
  topA p q =
    topG p q , fst (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q))) ,
    degB (globeShape p ⊗S globeShape q) (topG p q) (fst (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q))))

opaque
  unfolding topA
  topA-flat : ∀ p q → flatA (Basis.gdeg (Shape.B (globeShape p))) (outer (unit {Shape.N (globeShape p)} p) (unit {Shape.N (globeShape q)} q))
                      ≡ unit {Shape.N (globeShape p) * Shape.N (globeShape q)} (fst (topA p q))
  topA-flat p q = snd (snd (pos (globeShape p) (globeShape q) p q (globe-top< p) (globe-top< q)))

-- the attaching words of the top atom, and its degree (opaque, as above)
opaque
  topW : ∀ p q → Sd → Expr (Atom (globeShape p ⊗S globeShape q))
  topW p q s = WordSys.W (stdWords (globeShape p ⊗S globeShape q)) s (topA p q)

  topD : Nat → Nat → Nat
  topD p q = atomDeg (globeShape p ⊗S globeShape q) (topA p q)

opaque
  unfolding topW
  topW-def : ∀ p q s → topW p q s ≡ WordSys.W (stdWords (globeShape p ⊗S globeShape q)) s (topA p q)
  topW-def p q s = refl

  topD-def : ∀ p q → topD p q ≡ atomDeg (globeShape p ⊗S globeShape q) (topA p q)
  topD-def p q = refl

-- source or target
bdS : ∀ (ℰ : ωCat≈) → Sd → Nat → ωCat≈.C ℰ → ωCat≈.C ℰ
bdS ℰ σ⁻ = ωCat≈.src ℰ
bdS ℰ σ⁺ = ωCat≈.tgt ℰ

------------------------------------------------------------------------
-- The data.

record GlobePairData (𝒞 𝒟 ℰ : ωCat≈) : Set where
  private
    module ℰ = ωCat≈ ℰ
  field
    κ₀      : ∀ p q → CellOf (globeShape p) 𝒞 → CellOf (globeShape q) 𝒟 → ℰ.C
    κ₀-cong : ∀ p q {x x′ y y′} → _≃F_ {νS (globeShape p)} {𝒞} x x′ → _≃F_ {νS (globeShape q)} {𝒟} y y′ →
              κ₀ p q x y ℰ.≈ κ₀ p q x′ y′
    κ₀-dim  : ∀ p q (x : CellOf (globeShape p) 𝒞) (y : CellOf (globeShape q) 𝒟) → ℰ.src (p + q) (κ₀ p q x y) ℰ.≈ κ₀ p q x y
    κ₀-bd   : ∀ p q (x : CellOf (globeShape p) 𝒞) (y : CellOf (globeShape q) 𝒟) s → 1 ≤ topD p q →
              ES.Eval.Ev ℰ (Vals.val {𝒞} {𝒟} {ℰ} κ₀ (globeShape p) (globeShape q) x y) (topW p q s) (bdS ℰ s (topD p q ∸ 1) (κ₀ p q x y))
