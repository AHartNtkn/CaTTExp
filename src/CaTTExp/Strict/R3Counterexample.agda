------------------------------------------------------------------------
-- The finite chain-level facts of the round-3 counterexample to
-- strict-quotient Gray relative coherence (ledger S37(e′);
-- notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md
-- §2).
--
-- The L-context Γ has 25 variables:
--   x, y, z; f, g : x → z; u, u′ : x → y; v, v′ : y → z;
--   ξ : f → uv, ζ : u′v′ → g, d, e : f → g, α : u → u′, β : v → v′;
--   p₀, p₁ : d → S₀; r₀, r₁ : S₁ → e; a₀, a₁ : p₀ → p₁;
--   b₀, b₁ : r₀ → r₁; A : a₀ ∗₂ J → a₁ ∗₂ J; B : J ∗₂ b₀ → J ∗₂ b₁,
-- with J = (ξ ∗₁ I) ∗₁ ζ : S₀ → S₁ and I the directed interchanger.
--
-- What is checked here, by evaluation:
--   (1) `hyp-K`: the strict quotient's basis complex K (J ↦ 1, so
--       S₀ = S₁ = S, chain ξ + α + β + ζ) satisfies ∂∂ = 0, the degree
--       and augmentation conditions, unitality, and a linear order with
--       ∂⁻ before and ∂⁺ after (hence strongly loop-free). These are the
--       hypotheses `Hyp` of `Strict.Generation`.
--   (2) `atomK-A`, `atomK-B`: in K, the atoms of A and B have the rows
--       of their strict boundaries, (a₀, a₁), (p₀, p₁), (d, S), (f, g),
--       (x, z) and (b₀, b₁), (r₀, r₁), (S, e), (f, g), (x, z).
--   (3) `hyp-H`: the word complex λH of the Gray hom H = 𝔉(Γ)(x, z)
--       satisfies the same hypotheses: its linearization is strong
--       Steiner.
--   (4) `atomH-A`, `atomH-B`: in λH the atoms of A and B have rows
--       (p₀, p₁), (d, s₀) and (r₀, r₁), (s₁, e).
--   (5) `actual≢atom-A`, `actual≢atom-B`: these differ from the actual
--       rows of A and B in H, which are (p₀ + I, p₁ + I), (d, s₁) and
--       (I + r₀, I + r₁), (s₀, e).
--
-- What is NOT checked here:
--   * The actual rows `actA2`, `actA1`, `actB2`, `actB1` are entered
--     by hand. They are the chain counts of the faces a₀ ∗₂ J, a₁ ∗₂ J
--     and J ∗₂ b₀, J ∗₂ b₁ in H: J has degree-2 chain I, source chain
--     s₀ = ξ + B₀ + A₁ + ζ and target chain s₁ = ξ + A₀ + B₁ + ζ.
--     Deriving them from L syntax and the word basis (R2 Part I) is not
--     formalized.
--   * The L-typing of Γ, the identification of H's word basis, and the
--     homotopical failure (ELid₆, FULL₇; the middle-wire obstruction)
--     are not formalized. They rest on the cited argument and its
--     independent check.
--   * The step from (1)–(2) to F(Γ) ≅ νK (Steiner's basis theorems,
--     with every variable sent to its atom) is not formalized. Only A
--     and B have their atom rows compared here; for the other variables
--     the atom rows are read off K by hand as their declared types.
--   * "Strongly loop-free" is not a formal statement here: `Hyp` asks
--     for the linear order, which contains Steiner's relation since
--     supp (∂b)₋ ⊆ supp ∂⁻b and supp (∂b)₊ ⊆ supp ∂⁺b.
-- So this module certifies the combinatorial premises: (1)–(2) are the
-- finite checks behind "F(Γ) is strong Steiner on the variables", and
-- (3)–(5) those behind "λH is strong Steiner but H is not homwise
-- strong Steiner" (R2 Part V's full-table test fails at A and B),
-- given the unformalized identifications above.
------------------------------------------------------------------------
module CaTTExp.Strict.R3Counterexample where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms
open import CaTTExp.Strict.Generation using (Hyp)
open import CaTTExp.Strict.BasisCheck using (mkHyp)

private
  e : ∀ {m} → Nat → Vec Nat m
  e = unit

  z : ∀ {m} → Vec Nat m
  z = 0c

  _⊕_ : ∀ {m} → Vec Nat m → Vec Nat m → Vec Nat m
  _⊕_ = _+c_
  infixl 6 _⊕_

------------------------------------------------------------------------
-- (1)–(2) The strict quotient K, in the strong order
--   x f d p₀ a₀ A a₁ p₁ ξ u α u′ y v β v′ ζ r₀ b₀ B b₁ r₁ e g z
--   0 1 2 3  4  5 6  7  8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24

module K where
  x  = 0 ; f  = 1 ; d  = 2 ; p₀ = 3 ; a₀ = 4 ; A  = 5 ; a₁ = 6 ; p₁ = 7
  ξ  = 8 ; u  = 9 ; α  = 10 ; u′ = 11 ; y = 12 ; v = 13 ; β = 14 ; v′ = 15
  ζ  = 16 ; r₀ = 17 ; b₀ = 18 ; B = 19 ; b₁ = 20 ; r₁ = 21 ; e′ = 22
  g  = 23 ; zz = 24

  S : Vec Nat 25
  S = e ξ ⊕ e α ⊕ e β ⊕ e ζ

  basis : Basis 25
  basis = record
    { gdeg   = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []
    -- ∂⁺ (targets)
    ; bplus  = z ∷ e zz ∷ e g ∷ S ∷ e p₁ ∷ e a₁ ∷ e p₁ ∷ S
             ∷ (e u ⊕ e v) ∷ e y ∷ e u′ ∷ e y ∷ z ∷ e zz ∷ e v′ ∷ e zz
             ∷ e g ∷ e e′ ∷ e r₁ ∷ e b₁ ∷ e r₁ ∷ e e′ ∷ e g ∷ e zz ∷ z ∷ []
    -- ∂⁻ (sources)
    ; bminus = z ∷ e x ∷ e f ∷ e d ∷ e p₀ ∷ e a₀ ∷ e p₀ ∷ e d
             ∷ e f ∷ e x ∷ e u ∷ e x ∷ z ∷ e y ∷ e v ∷ e y
             ∷ (e u′ ⊕ e v′) ∷ S ∷ e r₀ ∷ e b₀ ∷ e r₀ ∷ S ∷ e f ∷ e x ∷ z ∷ []
    }

  hyp-K : Hyp basis
  hyp-K = mkHyp basis refl refl refl tt tt refl tt

  open Atom basis using (ent)

  -- (2) The atom of A has exactly A's strict boundary rows.
  atomK-A : (ent A 4 ≡ (e a₀ , e a₁)) × (ent A 3 ≡ (e p₀ , e p₁))
          × (ent A 2 ≡ (e d , S)) × (ent A 1 ≡ (e f , e g)) × (ent A 0 ≡ (e x , e zz))
  atomK-A = refl , refl , refl , refl , refl

  atomK-B : (ent B 4 ≡ (e b₀ , e b₁)) × (ent B 3 ≡ (e r₀ , e r₁))
          × (ent B 2 ≡ (S , e e′)) × (ent B 1 ≡ (e f , e g)) × (ent B 0 ≡ (e x , e zz))
  atomK-B = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- (3)–(5) The word complex λH of H = 𝔉(Γ)(x, z), degrees are hom
-- degrees, in the strong order
--   f d p₀ a₀ A a₁ p₁ ξ uv B₀ uv′ A₁ I A₀ u′v B₁ u′v′ ζ r₀ b₀ B b₁ r₁ e g
--   0 1 2  3  4 5  6  7 8  9  10  11 12 13 14  15 16   17 18 19 20 21 22 23 24
-- with B₀ = u ◁ β, A₁ = α ▷ v′, A₀ = α ▷ v, B₁ = u′ ◁ β, I = (α, β).

module H where
  f  = 0 ; d  = 1 ; p₀ = 2 ; a₀ = 3 ; A  = 4 ; a₁ = 5 ; p₁ = 6 ; ξ = 7
  uv = 8 ; B₀ = 9 ; uv′ = 10 ; A₁ = 11 ; I = 12 ; A₀ = 13 ; u′v = 14 ; B₁ = 15
  u′v′ = 16 ; ζ = 17 ; r₀ = 18 ; b₀ = 19 ; B = 20 ; b₁ = 21 ; r₁ = 22 ; e′ = 23 ; g = 24

  s₀ s₁ : Vec Nat 25
  s₀ = e ξ ⊕ e B₀ ⊕ e A₁ ⊕ e ζ
  s₁ = e ξ ⊕ e A₀ ⊕ e B₁ ⊕ e ζ

  basis : Basis 25
  basis = record
    { gdeg   = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []
    ; bplus  = z ∷ e g ∷ s₀ ∷ e p₁ ∷ e a₁ ∷ e p₁ ∷ s₀ ∷ e uv
             ∷ z ∷ e uv′ ∷ z ∷ e u′v′ ∷ (e A₀ ⊕ e B₁) ∷ e u′v ∷ z ∷ e u′v′
             ∷ z ∷ e g ∷ e e′ ∷ e r₁ ∷ e b₁ ∷ e r₁ ∷ e e′ ∷ e g ∷ z ∷ []
    ; bminus = z ∷ e f ∷ e d ∷ e p₀ ∷ e a₀ ∷ e p₀ ∷ e d ∷ e f
             ∷ z ∷ e uv ∷ z ∷ e uv′ ∷ (e B₀ ⊕ e A₁) ∷ e uv ∷ z ∷ e u′v
             ∷ z ∷ e u′v′ ∷ s₁ ∷ e r₀ ∷ e b₀ ∷ e r₀ ∷ s₁ ∷ e f ∷ z ∷ []
    }

  hyp-H : Hyp basis
  hyp-H = mkHyp basis refl refl refl tt tt refl tt

  open Atom basis using (ent)

  -- (4) The atoms of A and B.
  atomH-A : (ent A 2 ≡ (e p₀ , e p₁)) × (ent A 1 ≡ (e d , s₀))
  atomH-A = refl , refl

  atomH-B : (ent B 2 ≡ (e r₀ , e r₁)) × (ent B 1 ≡ (s₁ , e e′))
  atomH-B = refl , refl

  -- (5) The actual rows (entered by hand, see the header).
  actA2 actA1 actB2 actB1 : Vec Nat 25 × Vec Nat 25
  actA2 = (e p₀ ⊕ e I , e p₁ ⊕ e I)
  actA1 = (e d , s₁)
  actB2 = (e I ⊕ e r₀ , e I ⊕ e r₁)
  actB1 = (s₀ , e e′)

  private
    0≢1 : ¬ (0 ≡ 1)
    0≢1 ()

  -- The degree-2 rows differ at I, and the degree-1 rows at A₀ (for A)
  -- and B₀ (for B).
  actual≢atom-A : ¬ (ent A 2 ≡ actA2) × ¬ (ent A 1 ≡ actA1)
  actual≢atom-A = (λ q → 0≢1 (cong (λ r → at 0 (fst r) I) q))
                , (λ q → 0≢1 (cong (λ r → at 0 (snd r) A₀) q))

  actual≢atom-B : ¬ (ent B 2 ≡ actB2) × ¬ (ent B 1 ≡ actB1)
  actual≢atom-B = (λ q → 0≢1 (cong (λ r → at 0 (fst r) I) q))
                , (λ q → 0≢1 (cong (λ r → at 0 (fst r) B₀) q))
