------------------------------------------------------------------------
-- Examples for (SLOT-coh), the coherence former of planar substitution
-- (CaTTExp.Binder.BrepMMSlot, module SlotCoh; notes/slot-coherence.md).
-- Every check is by refl.
--
--   1. nest, unit and swap (both directions) are (SLOT-coh) instances
--      with the same telescope and the same type, at every parameter
--      in {0, 1, 2}⁵ (nest, swap) and {0, 1, 2}² (unit) that the old
--      formers admit; so those formers are redundant.
--   2. At a context: the instance and the old former have the same
--      type.
--   3. Higher coherence: the inverse laws (nest ; nest⁻¹ ⇛ 1 and
--      nest⁻¹ ; nest ⇛ 1) and a filler between two different parallel
--      composites of slot laws, all accepted.
--   4. Associativity across list objects is a coherence; the planar
--      reordering f ∘ (a, b) ⇒ f ∘ (b, a) is rejected (different
--      images); a coherence that leaves a node unused is rejected; so
--      are a telescope with a free variable, a marked entry, and a type
--      built from a head the former does not know.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; pt)
open import CaTTExp.Binder.BrepMM using (MF; old; lst; act; rsd; dz; rLam; rBeta; Shape)
open import CaTTExp.Binder.BrepMMSlot
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.BrepMMSlotCohExamples where

data NK : Set where
  ⊤c : NK

base : SBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK SF as Syntax

𝕊 = slotSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open SlotConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape

open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
import CaTTExp.Binder.CheckWith as CW
module V = CW 𝕊 cattSide varMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = V.infer Γ t >>= λ r → just (fst r)

open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy

-- p then q, 2-cells x ⇒ y ⇒ z between maps P → Q.
vc : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vc P Q x y z p q = Cy.rwT 1 0 p (arr (arr ⋆ P Q) x y) z q

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

andL : List Bool → Bool
andL []       = true
andL (b ∷ bs) = b ∧ andL bs

concatL : ∀ {a} {X : Set a} → List (List X) → List X
concatL []         = []
concatL (xs ∷ xss) = xs ++ concatL xss

mapL′ : ∀ {a b} {X : Set a} {Y : Set b} → (X → Y) → List X → List Y
mapL′ f []       = []
mapL′ f (x ∷ xs) = f x ∷ mapL′ f xs

r3 : List Nat
r3 = 0 ∷ 1 ∷ 2 ∷ []

pside : Ctx → Bool
pside Tel = slotSide pc 0 Tel

------------------------------------------------------------------------
-- 1. The old laws are instances, at every small parameter.

nestOK : Nat → Nat → Nat → Nat → Nat → Bool
nestOK a₁ a₂ n b₂ b₁ =
  (not (0 <ℕ a₁ + b₁)) ∨
  (pside (Nest.arity a₁ a₂ n b₂ b₁ ▸ Nest.resTy a₁ a₂ n b₂ b₁ true) ∧
   pside (Nest.arity a₁ a₂ n b₂ b₁ ▸ Nest.resTy a₁ a₂ n b₂ b₁ false))

swapOK : Nat → Nat → Nat → Nat → Nat → Bool
swapOK a n m p b =
  pside (Swap.arity a n m p b ▸ Swap.resTy a n m p b true) ∧
  pside (Swap.arity a n m p b ▸ Swap.resTy a n m p b false)

unitOK : Nat → Nat → Bool
unitOK a b = pside (Unit.arity a b ▸ Unit.resTy a b true) ∧ pside (Unit.arity a b ▸ Unit.resTy a b false)

grid5 : (Nat → Nat → Nat → Nat → Nat → Bool) → Bool
grid5 F = andL (concatL (mapL′ (λ a → concatL (mapL′ (λ c → concatL (mapL′ (λ n →
            concatL (mapL′ (λ d → mapL′ (λ b → F a c n d b) r3) r3)) r3)) r3)) r3))

nest-instances : grid5 nestOK ≡ true
nest-instances = refl

swap-instances : grid5 swapOK ≡ true
swap-instances = refl

unit-instances : andL (concatL (mapL′ (λ a → mapL′ (λ b → unitOK a b) r3) r3)) ≡ true
unit-instances = refl

------------------------------------------------------------------------
-- 2. At a context. Γ₃ = (A B C D E : ⋆, f : B → C, g : C → D,
-- g′ : ⟪E, C⟫ → D), as in BrepMMSlotExamples.

Γ₃ : Ctx
Γ₃ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 2) (var 3)
       ▸ arr ⋆ (lstT (var 4 ∷ var 2 ∷ [])) (var 3)

module NF = Nest 1 0 1 0 0      -- ⟪A, f ; g⟫ ⇒ ⟪A, f⟫ ; ⟪A, g⟫
module NI = Nest 1 1 1 0 0      -- with g′ : ⟪E, C⟫ → D

σF σI : Sub
σF = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 5 ,ₛ var 6
σI = ⟨⟩ ,ₛ var 0 ,ₛ var 4 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 5 ,ₛ var 7

nest-same :
  tyOf Γ₃ (slotCohT NF.arity (NF.resTy true) σF) ∷
  tyOf Γ₃ (slotCohT NI.arity (NI.resTy false) σI) ∷ [] ≡
  tyOf Γ₃ (nestT true (var 0 ∷ []) [] (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 6)) ∷
  tyOf Γ₃ (nestT false (var 0 ∷ []) (var 4 ∷ []) (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 7)) ∷ []
nest-same = refl

unit-swap-same :
  tyOf Γ₃ (slotCohT (Unit.arity 1 0) (Unit.resTy 1 0 true) (⟨⟩ ,ₛ var 0 ,ₛ var 1)) ∷
  tyOf Γ₃ (slotCohT (Swap.arity 0 1 0 1 0) (Swap.resTy 0 1 0 1 0 false)
             (⟨⟩ ,ₛ var 1 ,ₛ var 2 ,ₛ var 2 ,ₛ var 3 ,ₛ var 5 ,ₛ var 6)) ∷ [] ≡
  tyOf Γ₃ (unitLawT true (var 0 ∷ []) (var 1) []) ∷
  tyOf Γ₃ (swapT false [] (var 1 ∷ []) (var 2) [] (var 2 ∷ []) (var 3) [] (var 5) (var 6)) ∷ []
unit-swap-same = refl

unit-swap-ok :
  ok (tyOf Γ₃ (slotCohT (Unit.arity 1 0) (Unit.resTy 1 0 true) (⟨⟩ ,ₛ var 0 ,ₛ var 1))) ∷
  ok (tyOf Γ₃ (slotCohT (Swap.arity 0 1 0 1 0) (Swap.resTy 0 1 0 1 0 false)
             (⟨⟩ ,ₛ var 1 ,ₛ var 2 ,ₛ var 2 ,ₛ var 3 ,ₛ var 5 ,ₛ var 6))) ∷ [] ≡ true ∷ true ∷ []
unit-swap-ok = refl

nest-ok : ok (tyOf Γ₃ (slotCohT NF.arity (NF.resTy true) σF)) ≡ true
nest-ok = refl

------------------------------------------------------------------------
-- 3. Higher coherence over NF's context Π (A B C D : ⋆, f : B → C,
-- g : C → D).

bvS : Nat → Sub
bvS zero    = ⟨⟩
bvS (suc n) = bvS n ,ₛ bvar 0 n

-- The identity 2-cell on h : P → Q.
id2 : Tm → Tm → Tm → Tm
id2 P Q h = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2)) (⟨⟩ ,ₛ P ,ₛ Q ,ₛ h)

nT nB : Tm               -- the two nest cells, over Π
nT = slotCohT NF.arity (NF.resTy true)  (bvS 6)
nB = slotCohT NF.arity (NF.resTy false) (bvS 6)

open NF using (src; tgt; lhs; rhs)

inv₁ inv₂ : Ty              -- nest ; nest⁻¹ ⇛ 1 and nest⁻¹ ; nest ⇛ 1
inv₁ = arr (arr (arr ⋆ src tgt) lhs lhs) (vc src tgt lhs rhs lhs nT nB) (id2 src tgt lhs)
inv₂ = arr (arr (arr ⋆ src tgt) rhs rhs) (vc src tgt rhs lhs rhs nB nT) (id2 src tgt rhs)

-- A filler between nest and nest ; nest⁻¹ ; nest.
fill : Ty
fill = arr (arr (arr ⋆ src tgt) lhs rhs) nT (vc src tgt lhs lhs rhs (vc src tgt lhs rhs lhs nT nB) nT)

higher : andL (pside (NF.arity ▸ inv₁) ∷ pside (NF.arity ▸ inv₂) ∷ pside (NF.arity ▸ fill) ∷ []) ≡ true
higher = refl

higher-at : ok (tyOf Γ₃ (slotCohT NF.arity inv₁ σF)) ∷ ok (tyOf Γ₃ (slotCohT NF.arity fill σF)) ∷ []
          ≡ true ∷ true ∷ []
higher-at = refl

------------------------------------------------------------------------
-- 4. Images. Π₄ = (x Z : ⋆, a b : ⟪⟫ → x, f : ⟪x, x⟫ → Z, c : ⟪⟫ → x).

e₀ : Tm
e₀ = lstT []

Π₄ : Ctx
Π₄ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ e₀ (bvar 0 0) ▸ arr ⋆ e₀ (bvar 0 0)
       ▸ arr ⋆ (lstT (bvar 0 0 ∷ bvar 0 0 ∷ [])) (bvar 0 1) ▸ arr ⋆ e₀ (bvar 0 0)

x Z a b f c xx : Tm
x = bvar 0 0 ; Z = bvar 0 1 ; a = bvar 0 2 ; b = bvar 0 3 ; f = bvar 0 4 ; c = bvar 0 5
xx = lstT (x ∷ x ∷ [])

-- a in the left slot of ⟪x, x⟫, b in the right.
aL bR : Tm
aL = actT [] [] x (x ∷ []) a          -- x → ⟪x, x⟫
bR = actT (x ∷ []) [] x [] b          -- x → ⟪x, x⟫

fab₁ fab₂ fba fbaR : Tm
fab₁ = cmp e₀ xx Z (cmp e₀ x xx b aL) f          -- (b ; ⟪a, x⟫) ; f = f ∘ (a, b)
fab₂ = cmp e₀ x Z b (cmp x xx Z aL f)            -- b ; (⟪a, x⟫ ; f)
fba  = cmp e₀ xx Z (cmp e₀ x xx a bR) f          -- f ∘ (a, b) through the other slot
fbaR = cmp e₀ xx Z (cmp e₀ x xx a (actT [] [] x (x ∷ []) b)) f   -- f ∘ (b, a)

Π₄′ : Ctx                                        -- Π₄ without c
Π₄′ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ e₀ (bvar 0 0) ▸ arr ⋆ e₀ (bvar 0 0)
        ▸ arr ⋆ (lstT (bvar 0 0 ∷ bvar 0 0 ∷ [])) (bvar 0 1)

hom : Tm → Tm → Ty
hom s u = arr (arr ⋆ e₀ Z) s u

images :
  pside (Π₄′ ▸ hom fab₁ fab₂) ∷        -- associativity across list objects
  pside (Π₄′ ▸ hom fab₁ fba) ∷         -- a then b, two ways: same image
  pside (Π₄′ ▸ hom fab₁ fbaR) ∷        -- planar reordering: different images
  pside (Π₄ ▸ hom fab₁ fab₂) ∷         -- c unused: not full
  [] ≡ true ∷ true ∷ false ∷ false ∷ []

-- The reordering is well typed (so it is the side condition that
-- refuses it), and the accepted coherences type-check at a context.
Γ₄ : Ctx
Γ₄ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ e₀ (var 0) ▸ arr ⋆ e₀ (var 0) ▸ arr ⋆ (lstT (var 0 ∷ var 0 ∷ [])) (var 1)

σ₄ : Sub
σ₄ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4

-- The reordered pair, read in Γ₄.
fab₁Γ fbaRΓ : Tm
fab₁Γ = cmp (lstT []) (lstT (var 0 ∷ var 0 ∷ [])) (var 1)
          (cmp (lstT []) (var 0) (lstT (var 0 ∷ var 0 ∷ [])) (var 3) (actT [] [] (var 0) (var 0 ∷ []) (var 2))) (var 4)
fbaRΓ = cmp (lstT []) (lstT (var 0 ∷ var 0 ∷ [])) (var 1)
          (cmp (lstT []) (var 0) (lstT (var 0 ∷ var 0 ∷ [])) (var 2) (actT [] [] (var 0) (var 0 ∷ []) (var 3))) (var 4)

at-ctx : ok (tyOf Γ₄ fab₁Γ) ∷ ok (tyOf Γ₄ fbaRΓ) ∷
         ok (tyOf Γ₄ (slotCohT Π₄′ (hom fab₁ fab₂) σ₄)) ∷ ok (tyOf Γ₄ (slotCohT Π₄′ (hom fab₁ fba) σ₄)) ∷
         ok (tyOf Γ₄ (slotCohT Π₄′ (hom fab₁ fbaR) σ₄)) ∷ []
       ≡ true ∷ true ∷ true ∷ true ∷ false ∷ []
at-ctx = refl

-- Other refusals: a free variable in the telescope, a marked entry, a
-- head the former does not know (a constant object).
Π₅ : Ctx
Π₅ = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 0)

idv : Tm → Tm
idv X = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X)

refusals :
  pside (Π₅ ▸ arr (arr ⋆ (bvar 0 0) (bvar 0 0)) (bvar 0 1) (cmp (bvar 0 0) (bvar 0 0) (bvar 0 0) (bvar 0 1) (idv (bvar 0 0)))) ∷
  pside (Π₅ ▸ arr (arr ⋆ (bvar 0 0) (bvar 0 0)) (bvar 0 1) (cmp (bvar 0 0) (bvar 0 0) (bvar 0 0) (bvar 0 1) (idv (var 0)))) ∷
  pside (ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ (bvar 0 0) (bvar 0 0)
           ▸ arr (arr ⋆ (bvar 0 0) (bvar 0 0)) (bvar 0 1) (cmp (bvar 0 0) (bvar 0 0) (bvar 0 0) (bvar 0 1) (idv (bvar 0 0)))) ∷
  pside (ε ▸ ⋆ ▸ arr (arr ⋆ (cst ⊤c) (cst ⊤c)) (idv (cst ⊤c)) (idv (cst ⊤c))) ∷
  [] ≡ true ∷ false ∷ false ∷ false ∷ []
refusals = refl

-- Refusals that only the allowed-heads check and the marks check
-- catch: a head the former does not know above the lowest level (the
-- old `nest` former, whose lowest maps are fine), and a marked last
-- entry.
oldN : Tm
oldN = bnd (sn 1 0 1 0 0 true) 0 ε (bvS 6)

refusals-hi :
  pside (NF.arity ▸ arr (arr (arr ⋆ src tgt) lhs rhs) nT nT) ∷
  pside (NF.arity ▸ arr (arr (arr ⋆ src tgt) lhs rhs) nT oldN) ∷
  pside (Π₄′ ▸ hom fab₁ fab₂) ∷
  pside (Π₄′ ▸[ minv ∷ [] ] hom fab₁ fab₂) ∷ [] ≡ true ∷ false ∷ true ∷ false ∷ []
refusals-hi = refl
images = refl

------------------------------------------------------------------------
-- 5. The form with inv cells (notes/slot-coherence.md §2.4). Π₆ =
-- (A B C D : ⋆, h₀ h₁ : B → C, α : h₀ ⇒ h₁ inv, h₂ : B → C, β : h₁ ⇒ h₂ inv),
-- in pasting order.

Π₆ : Ctx
Π₆ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (bvar 0 2) ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 4) (bvar 0 5)
       ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 5) (bvar 0 7)

module C6 where
  Ao Bo Co Do h₀ h₁ h₂ : Tm
  Ao = bvar 0 0 ; Bo = bvar 0 1 ; Co = bvar 0 2 ; Do = bvar 0 3
  h₀ = bvar 0 4 ; h₁ = bvar 0 5 ; h₂ = bvar 0 7

  -- ⟪A, –, D⟫: R is nonempty.
  sl : Tm → Tm
  sl h = actT (Ao ∷ []) (Bo ∷ []) Co (Do ∷ []) h

  s₆ t₆ : Tm
  s₆ = lstT (Ao ∷ Bo ∷ Do ∷ [])
  t₆ = lstT (Ao ∷ Co ∷ Do ∷ [])

  H : Ty
  H = arr ⋆ s₆ t₆

  -- ⟪A, α ; β, D⟫, ⟪A, α, D⟫ and ⟪A, β, D⟫ as instances over Π₆.
  cαβ cα cβ : Tm
  cαβ = slotCohT Π₆ (arr H (sl h₀) (sl h₂)) (bvS 9)
  cα  = slotCohT Π₆ (arr H (sl h₀) (sl h₁)) (bvS 9)
  cβ  = slotCohT Π₆ (arr H (sl h₁) (sl h₂)) (bvS 9)

open C6 using (sl; H; cαβ; cα; cβ)

-- Π₆ with α unmarked, and with a second cell parallel to α.
Π₆u Π₆p : Ctx
Π₆u = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (bvar 0 2) ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
       ▸ arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 4) (bvar 0 5)
       ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 5) (bvar 0 7)
Π₆p = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (bvar 0 2) ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
        ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 4) (bvar 0 5)
        ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 4) (bvar 0 5)

cells :
  pside (Π₆ ▸ arr H (sl C6.h₀) (sl C6.h₁)) ∷               -- ⟪A, α, D⟫, R nonempty
  pside (Π₆ ▸ arr H (sl C6.h₁) (sl C6.h₀)) ∷               -- and its reverse
  pside (Π₆ ▸ arr H (sl C6.h₀) (sl C6.h₂)) ∷               -- ⟪A, α ; β, D⟫
  pside (Π₆ ▸ arr (arr H (sl C6.h₀) (sl C6.h₂)) cαβ (vc C6.s₆ C6.t₆ (sl C6.h₀) (sl C6.h₁) (sl C6.h₂) cα cβ)) ∷
                                                           -- functoriality
  pside (Π₆u ▸ arr H (sl C6.h₁) (sl C6.h₂)) ∷              -- an unmarked cell
  pside (Π₆p ▸ arr H (sl C6.h₀) (sl C6.h₁)) ∷               -- parallel cells: not a pasting context
  [] ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ []
cells = refl

-- At a context with α inv, the instance has the type of the old ⟪L, α, R⟫
-- clause (`sc`, R nonempty), so that clause is redundant.
Γ₆ : Ctx
Γ₆ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 1) (var 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (var 1) (var 2)) (var 4) (var 5)
       ▸ arr ⋆ (var 1) (var 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (var 1) (var 2)) (var 5) (var 7)

σ₆ : Sub
σ₆ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5 ,ₛ var 6 ,ₛ var 7 ,ₛ var 8

sc-redundant :
  tyOf Γ₆ (slotCohT Π₆ (arr H (sl C6.h₀) (sl C6.h₁)) σ₆) ≡
  tyOf Γ₆ (cellActT (var 0 ∷ []) (var 1 ∷ []) (var 2) (var 3 ∷ []) 1 (⟨⟩ ,ₛ var 4 ,ₛ var 5 ,ₛ var 6))
sc-redundant = refl

sc-ok : ok (tyOf Γ₆ (slotCohT Π₆ (arr H (sl C6.h₀) (sl C6.h₁)) σ₆)) ≡ true
sc-ok = refl

-- An argument for α must carry the mark: in Γ₆u, α is unmarked.
Γ₆u : Ctx
Γ₆u = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 1) (var 2)
       ▸ arr (arr ⋆ (var 1) (var 2)) (var 4) (var 5)
       ▸ arr ⋆ (var 1) (var 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (var 1) (var 2)) (var 5) (var 7)

needs-mark : ok (tyOf Γ₆u (slotCohT Π₆ (arr H (sl C6.h₀) (sl C6.h₁)) σ₆)) ≡ false
needs-mark = refl

-- Refusals the cell checks alone catch: a cell marked `mps` instead of
-- inv, and an inv loop on a composite (a cell with no class).
Π₆m Π₆l : Ctx
Π₆m = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (bvar 0 2) ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
        ▸[ mps ∷ [] ] arr (arr ⋆ (bvar 0 1) (bvar 0 2)) (bvar 0 4) (bvar 0 5)
Π₆l = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (bvar 0 2)
        ▸[ minv ∷ [] ] arr H (sl C6.h₀) (sl C6.h₀)

cell-refusals :
  pside (Π₆m ▸ arr H (sl C6.h₀) (sl C6.h₁)) ∷
  pside (Π₆l ▸ arr (arr H (sl C6.h₀) (sl C6.h₀)) (bvar 0 5) (idv (sl C6.h₀))) ∷ [] ≡ false ∷ false ∷ []
cell-refusals = refl

------------------------------------------------------------------------
-- 6. The rewriting form (notes/slot-coherence.md §2.5): the cylinder
-- of Π = (x y : ⋆, f : ⟪x, x⟫ → y, c : ⟪⟫ → x). Cyl =
--   0 x₀  1 x₁  2 y₀  3 y₁  4 eₓ : x₀ → x₁  5 e_y : y₀ → y₁
--   6 f₀ : ⟪x₀, x₀⟫ → y₀  7 c₀ : ⟪⟫ → x₀  8 f₁ : ⟪x₁, x₁⟫ → y₁  9 c₁ : ⟪⟫ → x₁
--  10 s_f : f₁ ∘ ⟪eₓ, eₓ⟫ ⇒ e_y ∘ f₀ (inv)   11 s_c : c₁ ⇒ eₓ ∘ c₀ (inv)

module Cyl where
  x₀ x₁ y₀ y₁ eₓ e_y f₀ c₀ f₁ c₁ : Tm
  x₀ = bvar 0 0 ; x₁ = bvar 0 1 ; y₀ = bvar 0 2 ; y₁ = bvar 0 3
  eₓ = bvar 0 4 ; e_y = bvar 0 5 ; f₀ = bvar 0 6 ; c₀ = bvar 0 7
  f₁ = bvar 0 8 ; c₁ = bvar 0 9

  X00 X10 X11 : Tm
  X00 = lstT (x₀ ∷ x₀ ∷ []) ; X10 = lstT (x₁ ∷ x₀ ∷ []) ; X11 = lstT (x₁ ∷ x₁ ∷ [])

  -- ⟪eₓ, eₓ⟫ : ⟪x₀, x₀⟫ → ⟪x₁, x₁⟫, one slot at a time.
  ee : Tm
  ee = cmp X00 X10 X11 (actT [] (x₀ ∷ []) x₁ (x₀ ∷ []) eₓ) (actT (x₁ ∷ []) (x₀ ∷ []) x₁ [] eₓ)

  sqF-src sqF-tgt sqC-tgt : Tm
  sqF-src = cmp X00 X11 y₁ ee f₁
  sqF-tgt = cmp X00 y₀ y₁ f₀ e_y
  sqC-tgt = cmp e₀ x₀ x₁ c₀ eₓ

  base₁₀ : Ctx
  base₁₀ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ x₀ x₁ ▸ arr ⋆ y₀ y₁
             ▸ arr ⋆ X00 y₀ ▸ arr ⋆ e₀ x₀ ▸ arr ⋆ X11 y₁ ▸ arr ⋆ e₀ x₁

  sqF sqC : Ty
  sqF = arr (arr ⋆ X00 y₁) sqF-src sqF-tgt
  sqC = arr (arr ⋆ e₀ x₁) c₁ sqC-tgt

  ΠC : Ctx
  ΠC = base₁₀ ▸[ minv ∷ [] ] sqF ▸[ minv ∷ [] ] sqC

  -- c ⊗ c, then f, in each copy: ⟪⟫ → ⟪x, x⟫ → y.
  fcc₀ fcc₁ : Tm
  fcc₀ = cmp e₀ (lstT (x₀ ∷ x₀ ∷ [])) y₀ (cmp e₀ x₀ (lstT (x₀ ∷ x₀ ∷ [])) c₀ (actT [] [] x₀ (x₀ ∷ []) c₀)) f₀
  fcc₁ = cmp e₀ (lstT (x₁ ∷ x₁ ∷ [])) y₁ (cmp e₀ x₁ (lstT (x₁ ∷ x₁ ∷ [])) c₁ (actT [] [] x₁ (x₁ ∷ []) c₁)) f₁

  -- The span-translation comparison of the head f ∘ (c, c):
  -- f₁ ∘ (c₁, c₁) ⇒ e_y ∘ f₀ ∘ (c₀, c₀).
  hr : Ty
  hr = arr (arr ⋆ e₀ y₁) fcc₁ (cmp e₀ y₀ y₁ fcc₀ e_y)

  -- Its reverse. (The inverse law hr ; hr⁻ ⇛ 1 is below, CylHi; its
-- lowest maps agree trivially, so it is also checked at a context,
-- law-at.)
  hrR : Ty
  hrR = arr (arr ⋆ e₀ y₁) (cmp e₀ y₀ y₁ fcc₀ e_y) fcc₁

  ΠC-noC : Ctx                     -- without s_c: c₁ and eₓ ∘ c₀ differ
  ΠC-noC = base₁₀ ▸[ minv ∷ [] ] sqF

  -- s_f unmarked, s_f lax (mps), and a second square parallel to s_f.
  ΠC-u ΠC-m ΠC-2 ΠC-loop : Ctx
  ΠC-u = base₁₀ ▸ sqF ▸[ minv ∷ [] ] sqC
  ΠC-m = base₁₀ ▸[ mps ∷ [] ] sqF ▸[ minv ∷ [] ] sqC
  ΠC-2 = base₁₀ ▸[ minv ∷ [] ] sqF ▸[ minv ∷ [] ] sqC ▸[ minv ∷ [] ] sqF
  ΠC-loop = base₁₀ ▸[ minv ∷ [] ] arr (arr ⋆ X00 y₁) sqF-src sqF-src

  -- s_c written the other way round (oriented by the order), and ΠC
  -- with an extra object z that no side uses (not full).
  ΠC-rev ΠC-z : Ctx
  ΠC-rev = base₁₀ ▸[ minv ∷ [] ] sqF ▸[ minv ∷ [] ] arr (arr ⋆ e₀ x₁) sqC-tgt c₁
  ΠC-z = base₁₀ ▸[ minv ∷ [] ] sqF ▸[ minv ∷ [] ] sqC ▸ ⋆

  -- A cell into a list object (a whiskered square) is not a rule.
  ΠC-list : Ctx
  ΠC-list = base₁₀ ▸[ minv ∷ [] ] arr (arr ⋆ X00 X11) ee ee

open Cyl using (ΠC; hr; hrR; sqF; sqC)

-- The two comparisons as heads over ΠC, and the inverse law
-- hr ; hr⁻ ⇛ 1 at the next level.
module CylHi where
  open Cyl
  tgtE : Tm
  tgtE = cmp e₀ y₀ y₁ fcc₀ e_y
  h hR : Tm
  h  = slotCohT ΠC hr  (bvS 12)
  hR = slotCohT ΠC hrR (bvS 12)
  law : Ty
  law = arr (arr (arr ⋆ e₀ y₁) fcc₁ fcc₁) (vc e₀ y₁ fcc₁ tgtE fcc₁ h hR) (id2 e₀ y₁ fcc₁)

cyl :
  pside (ΠC ▸ sqF) ∷                    -- the square itself
  pside (ΠC ▸ hr) ∷                     -- the (HR) comparison of f ∘ (c, c)
  pside (ΠC ▸ hrR) ∷                    -- and its reverse
  pside (Cyl.ΠC-noC ▸ hr) ∷             -- without s_c: different normal forms
  pside (Cyl.ΠC-u ▸ hr) ∷               -- an unmarked square
  pside (Cyl.ΠC-m ▸ hr) ∷               -- a lax square
  pside (Cyl.ΠC-2 ▸ hr) ∷               -- two squares with one source: overlap
  pside (Cyl.ΠC-loop ▸ arr (arr ⋆ Cyl.X00 Cyl.y₁) Cyl.sqF-src Cyl.sqF-src) ∷  -- a loop: not oriented
  pside (Cyl.ΠC-list ▸ arr (arr ⋆ Cyl.X00 Cyl.X11) Cyl.ee Cyl.ee) ∷             -- a cell into a list
  pside (Cyl.ΠC-rev ▸ hr) ∷             -- s_c reversed: the same rule
  pside (Cyl.ΠC-z ▸ hr) ∷               -- z unused: not full
  pside (ΠC ▸ CylHi.law) ∷              -- the inverse law, one level up
  [] ≡ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []
cyl = refl

------------------------------------------------------------------------
-- 6b. (HR) for a head, as a 3-cell. The head H over Πb = (x y : ⋆,
-- f : ⟪x, x⟫ → y, c : ⟪⟫ → x) is associativity across a list object:
-- (c ; ⟪c, x⟫) ; f ⇒ c ; (⟪c, x⟫ ; f). Over the cylinder (entries as in
-- §6), with Sₘ : m₁ ⇒ e_y ∘ m₀ the square of a map m (itself an
-- instance), (HR) for H is the 3-cell
--   H₁ ; S_{m2}  ⇛  S_{m1} ; (H₀ ▹ e_y).
-- It is accepted over ΠC, and type-checks at the context ΓC of the same
-- shape; over ΠC-noC (no s_c) the squares are not instances, and the
-- 3-cell is refused at the context.

-- f ∘ (c, c), two ways.
m1 m2 : Tm → Tm → Tm → Tm → Tm
m1 x y f c = cmp e₀ (lstT (x ∷ x ∷ [])) y (cmp e₀ x (lstT (x ∷ x ∷ [])) c (actT [] [] x (x ∷ []) c)) f
m2 x y f c = cmp e₀ x y c (cmp x (lstT (x ∷ x ∷ [])) y (actT [] [] x (x ∷ []) c) f)

Πb : Ctx
Πb = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (bvar 0 0 ∷ bvar 0 0 ∷ [])) (bvar 0 1) ▸ arr ⋆ e₀ (bvar 0 0)

Hty : Ty
Hty = arr (arr ⋆ e₀ (bvar 0 1)) (m1 (bvar 0 0) (bvar 0 1) (bvar 0 2) (bvar 0 3)) (m2 (bvar 0 0) (bvar 0 1) (bvar 0 2) (bvar 0 3))

-- Whiskering a 2-cell α : p ⇒ q (P → Q) by k : Q → R.
wh : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
wh P Q R p q α k =
  coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)
         ▸ ⋆ ▸ arr ⋆ (var 1) (var 5))
      (arr (arr ⋆ (var 0) (var 5)) (cmp (var 0) (var 1) (var 5) (var 2) (var 6)) (cmp (var 0) (var 1) (var 5) (var 3) (var 6)))
      (⟨⟩ ,ₛ P ,ₛ Q ,ₛ p ,ₛ q ,ₛ α ,ₛ R ,ₛ k)

-- The cylinder at v (bvar 0 for the telescope, var for a context).
module CylP (v : Nat → Tm) where
  x₀ x₁ y₀ y₁ eₓ e_y f₀ c₀ f₁ c₁ : Tm
  x₀ = v 0 ; x₁ = v 1 ; y₀ = v 2 ; y₁ = v 3 ; eₓ = v 4 ; e_y = v 5
  f₀ = v 6 ; c₀ = v 7 ; f₁ = v 8 ; c₁ = v 9

  X00 X10 X11 : Tm
  X00 = lstT (x₀ ∷ x₀ ∷ []) ; X10 = lstT (x₁ ∷ x₀ ∷ []) ; X11 = lstT (x₁ ∷ x₁ ∷ [])

  ee : Tm
  ee = cmp X00 X10 X11 (actT [] (x₀ ∷ []) x₁ (x₀ ∷ []) eₓ) (actT (x₁ ∷ []) (x₀ ∷ []) x₁ [] eₓ)

  baseC : Ctx
  baseC = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ x₀ x₁ ▸ arr ⋆ y₀ y₁
           ▸ arr ⋆ X00 y₀ ▸ arr ⋆ e₀ x₀ ▸ arr ⋆ X11 y₁ ▸ arr ⋆ e₀ x₁

  sqFc sqCc : Ty
  sqFc = arr (arr ⋆ X00 y₁) (cmp X00 X11 y₁ ee f₁) (cmp X00 y₀ y₁ f₀ e_y)
  sqCc = arr (arr ⋆ e₀ x₁) c₁ (cmp e₀ x₀ x₁ c₀ eₓ)

  ctx ctxNoC : Ctx
  ctx    = baseC ▸[ minv ∷ [] ] sqFc ▸[ minv ∷ [] ] sqCc
  ctxNoC = baseC ▸[ minv ∷ [] ] sqFc

  -- The two copies of each map, and the square type of a map.
  a₀ a₁ b₀ b₁ : Tm
  a₀ = m1 x₀ y₀ f₀ c₀ ; a₁ = m1 x₁ y₁ f₁ c₁
  b₀ = m2 x₀ y₀ f₀ c₀ ; b₁ = m2 x₁ y₁ f₁ c₁

  e∘ : Tm → Tm
  e∘ m = cmp e₀ y₀ y₁ m e_y

  sqTy : Tm → Tm → Ty
  sqTy m₁ m₀ = arr (arr ⋆ e₀ y₁) m₁ (e∘ m₀)

module CB6 = CylP (bvar 0)

-- The heads, with arguments at v, and the (HR) type.
module HRP (v : Nat → Tm) (tel : Ctx) where
  open CylP v
  vS : Nat → Sub
  vS zero    = ⟨⟩
  vS (suc n) = vS n ,ₛ v n

  H₀ H₁ Sa Sb : Tm
  H₀ = slotCohT Πb Hty (⟨⟩ ,ₛ x₀ ,ₛ y₀ ,ₛ f₀ ,ₛ c₀)
  H₁ = slotCohT Πb Hty (⟨⟩ ,ₛ x₁ ,ₛ y₁ ,ₛ f₁ ,ₛ c₁)
  Sa = slotCohT tel (CB6.sqTy CB6.a₁ CB6.a₀) (vS 12)
  Sb = slotCohT tel (CB6.sqTy CB6.b₁ CB6.b₀) (vS 12)

  hrH : Ty
  hrH = arr (arr (arr ⋆ e₀ y₁) a₁ (e∘ b₀))
            (vc e₀ y₁ a₁ b₁ (e∘ b₀) H₁ Sb)
            (vc e₀ y₁ a₁ (e∘ a₀) (e∘ b₀) Sa (wh e₀ y₀ y₁ a₀ b₀ H₀ e_y))

module HB  = HRP (bvar 0) CB6.ctx
module HBn = HRP (bvar 0) CB6.ctxNoC
module CV6 = CylP var
module HV  = HRP var CB6.ctx
module HVn = HRP var CB6.ctxNoC

hr-head :
  pside (Πb ▸ Hty) ∷                                 -- H is a head
  pside (CB6.ctx ▸ CB6.sqTy CB6.a₁ CB6.a₀) ∷          -- the squares of its maps
  pside (CB6.ctx ▸ CB6.sqTy CB6.b₁ CB6.b₀) ∷
  pside (CB6.ctx ▸ HB.hrH) ∷                          -- (HR) for H
  ok (tyOf CV6.ctx (slotCohT CB6.ctx HB.hrH (HV.vS 12))) ∷    -- at a context
  ok (tyOf CV6.ctxNoC (slotCohT CB6.ctxNoC HBn.hrH (HVn.vS 11))) ∷  -- no s_c: refused
  [] ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
hr-head = refl

-- The inverse law of §6 at a context: it type-checks over ΠC, and over
-- ΠC-noC, where hr is not an instance, it is refused.
law-at :
  ok (tyOf CV6.ctx (slotCohT Cyl.ΠC CylHi.law (HV.vS 12))) ∷
  ok (tyOf CV6.ctxNoC (slotCohT Cyl.ΠC-noC CylHi.law (HVn.vS 11))) ∷ [] ≡ true ∷ false ∷ []
law-at = refl

------------------------------------------------------------------------
-- 6c. The cylinder of a context with a cell (notes/slot-coherence.md
-- §2.5): Πα = (x y : ⋆, g h : x → y, α : g ⇒ h inv). Cyl(Πα) =
--   0 x₀  1 x₁  2 y₀  3 y₁  4 eₓ  5 e_y  6 g₀  7 h₀  8 α₀ (inv)
--   9 g₁  10 h₁  11 α₁ (inv)  12 s_g : g₁ ∘ eₓ ⇒ e_y ∘ g₀ (inv)
--  13 s_h : h₁ ∘ eₓ ⇒ e_y ∘ h₀ (inv)
--  14 σ_α : s_g ; (α₀ ▹ e_y) ⇛ (eₓ ◃ α₁) ; s_h (inv), the cylinder's
--     component on α.
-- The α's collapse g and h; s_g and s_h then have one rule, and with
-- σ_α they form a pasting context. Without σ_α (or with a second,
-- parallel filler) the group is not one, and the context is refused.

-- Whiskering on the left: k : P → Q, then α : p ⇒ q (Q → R).
wl : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
wl P Q R k p q α =
  coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ arr ⋆ (var 1) (var 3)
         ▸ arr (arr ⋆ (var 1) (var 3)) (var 4) (var 5))
      (arr (arr ⋆ (var 0) (var 3)) (cmp (var 0) (var 1) (var 3) (var 2) (var 4)) (cmp (var 0) (var 1) (var 3) (var 2) (var 5)))
      (⟨⟩ ,ₛ P ,ₛ Q ,ₛ k ,ₛ R ,ₛ p ,ₛ q ,ₛ α)

Πα : Ctx
Πα = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 1) ▸ arr ⋆ (bvar 0 0) (bvar 0 1)
       ▸[ minv ∷ [] ] arr (arr ⋆ (bvar 0 0) (bvar 0 1)) (bvar 0 2) (bvar 0 3)

module CylA (v : Nat → Tm) where
  x₀ x₁ y₀ y₁ eₓ e_y g₀ h₀ α₀ g₁ h₁ α₁ s_g s_h : Tm
  x₀ = v 0 ; x₁ = v 1 ; y₀ = v 2 ; y₁ = v 3 ; eₓ = v 4 ; e_y = v 5
  g₀ = v 6 ; h₀ = v 7 ; α₀ = v 8 ; g₁ = v 9 ; h₁ = v 10 ; α₁ = v 11
  s_g = v 12 ; s_h = v 13

  ge he eg eh : Tm               -- g₁ ∘ eₓ, h₁ ∘ eₓ, e_y ∘ g₀, e_y ∘ h₀
  ge = cmp x₀ x₁ y₁ eₓ g₁ ; he = cmp x₀ x₁ y₁ eₓ h₁
  eg = cmp x₀ y₀ y₁ g₀ e_y ; eh = cmp x₀ y₀ y₁ h₀ e_y

  H₀₁ : Ty
  H₀₁ = arr (arr ⋆ x₀ y₁) ge eh

  σTy : Ty
  σTy = arr H₀₁ (vc x₀ y₁ ge eg eh s_g (wh x₀ y₀ y₁ g₀ h₀ α₀ e_y))
                (vc x₀ y₁ ge he eh (wl x₀ x₁ y₁ eₓ g₁ h₁ α₁) s_h)

  pre : Ctx
  pre = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ x₀ x₁ ▸ arr ⋆ y₀ y₁
          ▸ arr ⋆ x₀ y₀ ▸ arr ⋆ x₀ y₀ ▸[ minv ∷ [] ] arr (arr ⋆ x₀ y₀) g₀ h₀
          ▸ arr ⋆ x₁ y₁ ▸ arr ⋆ x₁ y₁ ▸[ minv ∷ [] ] arr (arr ⋆ x₁ y₁) g₁ h₁
          ▸[ minv ∷ [] ] arr (arr ⋆ x₀ y₁) ge eg
          ▸[ minv ∷ [] ] arr (arr ⋆ x₀ y₁) he eh

  σRev : Ty                       -- the filler written the other way
  σRev = arr H₀₁ (vc x₀ y₁ ge he eh (wl x₀ x₁ y₁ eₓ g₁ h₁ α₁) s_h)
                 (vc x₀ y₁ ge eg eh s_g (wh x₀ y₀ y₁ g₀ h₀ α₀ e_y))

  full noσ twoσ revσ : Ctx
  revσ = pre ▸[ minv ∷ [] ] σRev
  full = pre ▸[ minv ∷ [] ] σTy
  noσ  = pre
  twoσ = pre ▸[ minv ∷ [] ] σTy ▸[ minv ∷ [] ] σTy

  -- A filler on whiskered squares, k ∘ (s_g ; …) ⇛ k ∘ (… ; s_h), with
  -- k : y₁ → z (entries 14, 15): it does not join s_g and s_h, so the
  -- group stays two squares with no edge.
  z k : Tm
  z = v 14 ; k = v 15
  σW : Ty
  σW = arr (arr (arr ⋆ x₀ z) (cmp x₀ y₁ z ge k) (cmp x₀ y₁ z eh k))
           (wh x₀ y₁ z ge eh (vc x₀ y₁ ge eg eh s_g (wh x₀ y₀ y₁ g₀ h₀ α₀ e_y)) k)
           (wh x₀ y₁ z ge eh (vc x₀ y₁ ge he eh (wl x₀ x₁ y₁ eₓ g₁ h₁ α₁) s_h) k)
  whσ : Ctx
  whσ = pre ▸ ⋆ ▸ arr ⋆ y₁ z ▸[ minv ∷ [] ] σW
  kH : Ty                         -- k ∘ g₁ ∘ eₓ ⇒ k ∘ e_y ∘ h₀, full here
  kH = arr (arr ⋆ x₀ z) (cmp x₀ y₁ z ge k) (cmp x₀ y₁ z eh k)

module AB = CylA (bvar 0)
module AV = CylA var

-- The head H : g ⇒ h over Πα (an instance of §2.4), with copy-i
-- arguments, and (HR) for it: (eₓ ◃ H₁) ; s_h ⇛ s_g ; (H₀ ▹ e_y).
module HRA (v : Nat → Tm) (tel : Ctx) where
  open CylA v
  Hg : Ty
  Hg = arr (arr ⋆ (bvar 0 0) (bvar 0 1)) (bvar 0 2) (bvar 0 3)
  H₀ H₁ : Tm
  H₀ = slotCohT Πα Hg (⟨⟩ ,ₛ x₀ ,ₛ y₀ ,ₛ g₀ ,ₛ h₀ ,ₛ α₀)
  H₁ = slotCohT Πα Hg (⟨⟩ ,ₛ x₁ ,ₛ y₁ ,ₛ g₁ ,ₛ h₁ ,ₛ α₁)
  hrA : Ty
  hrA = arr H₀₁ (vc x₀ y₁ ge he eh (wl x₀ x₁ y₁ eₓ g₁ h₁ H₁) s_h)
                (vc x₀ y₁ ge eg eh s_g (wh x₀ y₀ y₁ g₀ h₀ H₀ e_y))

module RB = HRA (bvar 0) AB.full

vS′ : Nat → Sub
vS′ zero    = ⟨⟩
vS′ (suc n) = vS′ n ,ₛ var n

cyl-cells :
  pside (Πα ▸ RB.Hg) ∷                                     -- H is a head
  pside (AB.full ▸ AB.H₀₁) ∷                               -- the square of g, through α
  pside (AB.full ▸ RB.hrA) ∷                               -- (HR) for H
  ok (tyOf AV.full (slotCohT AB.full RB.hrA (vS′ 15))) ∷  -- at a context
  pside (AB.noσ ▸ AB.H₀₁) ∷                                -- no σ_α: two squares, one rule
  pside (AB.twoσ ▸ AB.H₀₁) ∷                               -- two parallel fillers
  pside (AB.revσ ▸ AB.H₀₁) ∷                               -- the filler reversed
  pside (AB.whσ ▸ AB.kH) ∷                                 -- a filler on whiskered squares
  [] ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ []
cyl-cells = refl
