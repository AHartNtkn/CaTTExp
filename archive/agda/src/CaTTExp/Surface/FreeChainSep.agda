------------------------------------------------------------------------
-- The chain-table model on the generators of a variable context, and
-- separation in F_presS(Γ) (open-issues S50(d)).
--
-- A variable context is one whose arrow types have variables as faces,
-- each face variable having the arrow's base type (`VarCtx`; this is
-- what well-typedness says about a context whose types mention only
-- variables). Generator i of type A, of dimension d = dim A, is read as
-- the table (`gT`) that has A's boundary below d (`tyTab`: at level
-- dim B of a type arr B (var a) (var b), the chain δ_a under the source
-- sign and δ_b under the target sign) and δ_i at level d. Its faces
-- are then exactly the tables of its face variables (`gsrc-ok`,
-- `gtgt-ok`), so CaTTExp.Uniform.FreeChain.ChainEqs and
-- CaTTExp.Uniform.FreeChainP4.ChainP4 give FreeAll models of presS and
-- of presP4ω and presP5ω on `genSet Γ` (presP5ω: the degree-5 rule
-- operations and the top-cut square in every degree), and of
-- trivialize presP5ω IsSquare (squares set to identities), and by
-- soundness, in F_presS(Γ) and (modules `P4`, `P5`, `Sq`) in
-- F_presP4ω(Γ), F_presP5ω(Γ), F_{trivialize presP5ω IsSquare}(Γ):
--
--   * gen-distinct: gen d i ≐ gen d′ j forces i ≡ j;
--   * gen-not-id:   gen d i ≐ idT k c is impossible when k < d (in
--                   particular for d = suc k, the dimension of idT k c).
--
-- These are refutations of ≐-derivations; nothing here decides ≐.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
import CaTTExp.Subst as SubstM
open import CaTTExp.Uniform.FreeAll hiding (Sub; sub)
open import CaTTExp.Uniform.FreeChain
open import CaTTExp.Uniform.FreeChainP4 using (module ChainP4; module ChainP5)
open import CaTTExp.Uniform.InnerTrivial using (trivialize)

module CaTTExp.Surface.FreeChainSep
  (side : Ctx → Ty → Tm → Tm → Bool)
  (closedS : SubstM.Closed ∅ side)
  (val : Ctx → Ty → Tm → Tm → FTm)
  where

open import CaTTExp.Surface.ImageFree side closedS presS val using (genSet; η; lookup-η; srcI; tgtI; ⟦_⟧)

------------------------------------------------------------------------
-- Generator tables.

δ : Nat → Nat → Nat
δ i c = if i ==ℕ c then 1 else 0

vix : Tm → Nat
vix (var j) = j
vix _       = 0

-- the boundary table of a type: entries below its dimension
tyTab : Ty → Tab
tyTab ⋆           j b c = 0
tyTab (arr A s u) j b c =
  if j <ℕ dim A then tyTab A j b c
  else (if j ==ℕ dim A then (if b then δ (vix u) c else δ (vix s) c) else 0)

tyTabM : Maybe Ty → Tab
tyTabM nothing  j b c = 0
tyTabM (just A) j b c = tyTab A j b c

-- generator i at dimension d: its type's boundary, then δ_i at d
gT : Ctx → Nat → Nat → Tab
gT Γ d i j b c = if j <ℕ d then tyTabM (lookup Γ i) j b c else (if j ==ℕ d then δ i c else 0)

VarCtx : Ctx → Set
VarCtx Γ = ∀ {i A s u} → lookup Γ i ≡ just (arr A s u) →
           (Σ Nat λ a → (s ≡ var a) × (lookup Γ a ≡ just A)) ×
           (Σ Nat λ b → (u ≡ var b) × (lookup Γ b ≡ just A))

private
  gT-lt : ∀ Γ d i j b c → T (j <ℕ d) → gT Γ d i j b c ≡ tyTabM (lookup Γ i) j b c
  gT-lt Γ d i j b c p rewrite T→≡ p = refl

  gT-eq : ∀ Γ d i b c → gT Γ d i d b c ≡ δ i c
  gT-eq Γ d i b c rewrite <-irr d | ==-refl d = refl

  tyTab-lt : ∀ A s u j b c → T (j <ℕ dim A) → tyTab (arr A s u) j b c ≡ tyTab A j b c
  tyTab-lt A s u j b c p rewrite T→≡ p = refl

  tyTab-eq : ∀ A s u b c → tyTab (arr A s u) (dim A) b c ≡ δ (vix (if b then u else s)) c
  tyTab-eq A s u b c rewrite <-irr (dim A) | ==-refl (dim A) with b
  ... | true  = refl
  ... | false = refl

  δ-same : ∀ i → δ i i ≡ 1
  δ-same i rewrite ==-refl i = refl

  δ-diff : ∀ j i → ¬ (j ≡ i) → δ j i ≡ 0
  δ-diff j i ne with j ==ℕ i in q
  ... | true  = ⊥-elim (ne (==ℕ-sound j i (subst T (sym q) tt)))
  ... | false = refl

  ≡→≗ : ∀ {A B : Tab} → A ≡ B → A ≗ B
  ≡→≗ refl = ≗-refl

  1≢0 : ¬ (1 ≡ 0)
  1≢0 ()

------------------------------------------------------------------------
-- The model on a variable context.

module Sep (Γ : Ctx) (vc : VarCtx Γ) where
  open Eval (gT Γ)
  open Free presS (genSet Γ)

  -- the b-face of generator i is the table of its face variable a
  face-ok : ∀ i A s u a (b : Bool) → lookup Γ i ≡ just (arr A s u) → lookup Γ a ≡ just A →
            vix (if b then u else s) ≡ a →
            trunc (dim A) b (cut (suc (dim A)) (gT Γ (suc (dim A)) i)) ≗ cut (dim A) (gT Γ (dim A) a)
  face-ok i A s u a b ei ea ev j b′ c with ord3 j (dim A)
  ... | LT p =
    trans (tr-lt n b (cut (suc n) (gT Γ (suc n) i)) j b′ c p) (trans (tr-lt (suc n) false (gT Γ (suc n) i) j b′ c (<-suc j n p))
   (trans (gT-lt Γ (suc n) i j b′ c (<-suc j n p)) (trans (cong (λ m → tyTabM m j b′ c) ei)
   (trans (tyTab-lt A s u j b′ c p) (trans (cong (λ m → tyTabM m j b′ c) (sym ea))
   (sym (trans (tr-lt n false (gT Γ n a) j b′ c p) (gT-lt Γ n a j b′ c p))))))))
    where n = dim A
  ... | EQ refl =
    trans (tr-eq n b (cut (suc n) (gT Γ (suc n) i)) b′ c) (trans (tr-lt (suc n) false (gT Γ (suc n) i) n b c (n<sn n))
   (trans (gT-lt Γ (suc n) i n b c (n<sn n)) (trans (cong (λ m → tyTabM m n b c) ei)
   (trans (tyTab-eq A s u b c) (trans (cong (λ x → δ x c) ev)
   (sym (trans (tr-eq n false (gT Γ n a) b′ c) (gT-eq Γ n a false c))))))))
    where n = dim A
  ... | GT p = trans (tr-gt (dim A) b (cut (suc (dim A)) (gT Γ (suc (dim A)) i)) j b′ c p) (sym (tr-gt (dim A) false (gT Γ (dim A) a) j b′ c p))

  gsrc-ok : ∀ {n i} → GenSet.G (genSet Γ) (suc n) i →
            ev (sF (suc n) (gen (suc n) i)) ≗ ev (GenSet.gs (genSet Γ) i)
  gsrc-ok (⋆ , e , ())
  gsrc-ok {i = i} (arr A s u , e , refl) with vc e
  ... | (a , refl , ea) , _ =
    ≗-trans (face-ok i A (var a) u a false e ea refl)
            (≡→≗ (sym (trans (cong (λ m → ev (srcI m (η Γ))) e) (cong ev (lookup-η Γ a A ea)))))

  gtgt-ok : ∀ {n i} → GenSet.G (genSet Γ) (suc n) i →
            ev (tF (suc n) (gen (suc n) i)) ≗ ev (GenSet.gt (genSet Γ) i)
  gtgt-ok (⋆ , e , ())
  gtgt-ok {i = i} (arr A s u , e , refl) with vc e
  ... | _ , (b , refl , eb) =
    ≗-trans (face-ok i A s (var b) b true e eb refl)
            (≡→≗ (sym (trans (cong (λ m → ev (tgtI m (η Γ))) e) (cong ev (lookup-η Γ b A eb)))))

  open ChainEqs (genSet Γ) (gT Γ) gsrc-ok gtgt-ok public using (chainModel; sound≗)
  open ChainP4 (genSet Γ) (gT Γ) gsrc-ok gtgt-ok public using (chainModelP4; sound≗P4)
  open ChainP5 (genSet Γ) (gT Γ) gsrc-ok gtgt-ok public using (chainModelP5; sound≗P5; chainModelSq; sound≗Sq)

  ----------------------------------------------------------------------
  -- Separation, for any relation contained in equality of tables.

  module Separate (_≈′_ : FTm → FTm → Set) (snd′ : ∀ {x y} → x ≈′ y → ev x ≗ ev y) where
    gen-distinct : ∀ {d d′ i j} → ¬ (i ≡ j) → ¬ (gen d i ≈′ gen d′ j)
    gen-distinct {d} {d′} {i} {j} ne p with snd′ p | ord3 d d′
    ... | e | EQ refl =
      1≢0 (trans (sym (trans (tr-eq d false (gT Γ d i) false i) (trans (gT-eq Γ d i false i) (δ-same i))))
          (trans (e d false i) (trans (tr-eq d false (gT Γ d j) false i) (trans (gT-eq Γ d j false i)
                 (δ-diff j i (λ q → ne (sym q)))))))
    ... | e | LT q =
      1≢0 (trans (sym (trans (tr-eq d′ false (gT Γ d′ j) false j) (trans (gT-eq Γ d′ j false j) (δ-same j))))
          (trans (sym (e d′ false j)) (tr-gt d false (gT Γ d i) d′ false j q)))
    ... | e | GT q =
      1≢0 (trans (sym (trans (tr-eq d false (gT Γ d i) false i) (trans (gT-eq Γ d i false i) (δ-same i))))
          (trans (e d false i) (tr-gt d′ false (gT Γ d′ j) d false i q)))

    gen-not-id : ∀ {d i k c} → T (k <ℕ d) → ¬ (gen d i ≈′ idT k c)
    gen-not-id {d} {i} {k} {c} kd p =
      1≢0 (trans (sym (trans (tr-eq d false (gT Γ d i) false i) (trans (gT-eq Γ d i false i) (δ-same i))))
          (trans (snd′ p d false i) (tr-gt k false (ev c) d false i kd)))

  -- in F_presS(Γ)
  open Separate _≐_ sound≗ public

  -- in F_presP4ω(Γ), the comparison layer included
  module P4 = Separate (Free._≐_ presP4ω (genSet Γ)) sound≗P4

  -- in F_presP5ω(Γ), with the degree-5 operations and the squares
  module P5 = Separate (Free._≐_ presP5ω (genSet Γ)) sound≗P5

  -- with the squares set to identities in every degree
  module Sq = Separate (Free._≐_ (trivialize presP5ω IsSquare) (genSet Γ)) sound≗Sq

------------------------------------------------------------------------
-- Example: Γ₀ = (x : ⋆, y : ⋆, f : x → y).

module Example where
  Γ₀ : Ctx
  Γ₀ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  vc₀ : VarCtx Γ₀
  vc₀ {zero}                ()
  vc₀ {suc zero}            ()
  vc₀ {suc (suc zero)}      refl = (0 , refl , refl) , (1 , refl , refl)
  vc₀ {suc (suc (suc i))}   ()

  open Sep Γ₀ (λ {i} {A} {s} {u} → vc₀ {i} {A} {s} {u})
  open Free presS (genSet Γ₀)

  x≢y : ¬ (gen 0 0 ≐ gen 0 1)
  x≢y = gen-distinct (λ ())

  f-not-id : ¬ (gen 1 2 ≐ idT 0 (gen 0 0))
  f-not-id = gen-not-id tt

  f-not-id-P4 : ¬ (Free._≐_ presP4ω (genSet Γ₀) (gen 1 2) (idT 0 (gen 0 0)))
  f-not-id-P4 = P4.gen-not-id tt

  f-not-id-P5 : ¬ (Free._≐_ presP5ω (genSet Γ₀) (gen 1 2) (idT 0 (gen 0 0)))
  f-not-id-P5 = P5.gen-not-id tt

  f-not-id-Sq : ¬ (Free._≐_ (trivialize presP5ω IsSquare) (genSet Γ₀) (gen 1 2) (idT 0 (gen 0 0)))
  f-not-id-Sq = Sq.gen-not-id tt
