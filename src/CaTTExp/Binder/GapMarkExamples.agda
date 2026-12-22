------------------------------------------------------------------------
-- Examples for CaTTExp.Binder.GapMark: the closure clause of gap marks
-- under one-slot planar substitution, checked by refl, and a marked
-- entry certified by a substitution.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepMMSlot
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.GapMarkExamples where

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

open import CaTTExp.Binder.GapMark base coneShape
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open SlotConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (lstT; actT; cmp)
import CaTTExp.Binder.CheckWith as CW
module M = CW 𝕊 cattSide mixMark

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = M.infer Γ t >>= λ r → just (fst r)

------------------------------------------------------------------------
-- The context: objects U A W Z X Y (0 … 5), then
--   6  h   : ⟪A, W⟫ → Z      mix(A|W)  (gap 0 1 1)
--   7  f   : ⟪X, Y⟫ → A
--   8  f′  : ⟪X, Y⟫ → W
--   9  f₀  : ⟪⟫ → A
--   10 h₃  : ⟪U, A, W⟫ → Z   mix(A|W)  (gap 1 1 1)
--   11 f″  : ⟪X, Y⟫ → U
--   12 h₀  : ⟪A, W⟫ → Z      unmarked

U A W Z X Y : Tm
U = var 0
A = var 1
W = var 2
Z = var 3
X = var 4
Y = var 5

g011 g111 : Gap
g011 = gap 0 1 1
g111 = gap 1 1 1

Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆
      ▸[ mmix g011 ∷ [] ] arr ⋆ (lstT (A ∷ W ∷ [])) Z
      ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) A
      ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) W
      ▸ arr ⋆ (lstT []) A
      ▸[ mmix g111 ∷ [] ] arr ⋆ (lstT (U ∷ A ∷ W ∷ [])) Z
      ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) U
      ▸ arr ⋆ (lstT (A ∷ W ∷ [])) Z

h f f′ f₀ h₃ f″ h₀ : Tm
h  = var 6
f  = var 7
f′ = var 8
f₀ = var 9
h₃ = var 10
f″ = var 11
h₀ = var 12

-- A cut of k : ⟪L, S, R⟫ → Z by e : ⟪Φ⟫ → S.
cut : List Tm → List Tm → Tm → List Tm → Tm → Tm → Tm
cut L Φ S R e k = cmp (lstT (L ++ Φ ++ R)) (lstT (L ++ S ∷ R)) Z (actT L Φ S R e) k

-- Into P: ⟪X, Y, W⟫ → Z, mix(XY|W).
t₁ : Tm
t₁ = cut [] (X ∷ Y ∷ []) A (W ∷ []) f h

-- Into Q: ⟪A, X, Y⟫ → Z, mix(A|XY).
t₂ : Tm
t₂ = cut (A ∷ []) (X ∷ Y ∷ []) W [] f′ h

-- Into L: ⟪X, Y, A, W⟫ → Z, mix(A|W) moved by one.
t₃ : Tm
t₃ = cut [] (X ∷ Y ∷ []) U (A ∷ W ∷ []) f″ h₃

-- A nullary cut into the one-input block P: ⟪W⟫ → Z, no mark.
t₄ : Tm
t₄ = cut [] [] A (W ∷ []) f₀ h

-- Two cuts: t₁ then f′ into W: ⟪X, Y, X, Y⟫ → Z, mix(XY|XY).
t₅ : Tm
t₅ = cut (X ∷ Y ∷ []) (X ∷ Y ∷ []) W [] f′ t₁

-- The same cut of the unmarked h₀.
t₆ : Tm
t₆ = cut [] (X ∷ Y ∷ []) A (W ∷ []) f h₀

-- Every example is well typed, at the expected type.
types : tyOf Γ t₁ ∷ tyOf Γ t₂ ∷ tyOf Γ t₃ ∷ tyOf Γ t₄ ∷ tyOf Γ t₅ ∷ tyOf Γ t₆ ∷ []
      ≡ just (arr ⋆ (lstT (X ∷ Y ∷ W ∷ [])) Z)
      ∷ just (arr ⋆ (lstT (A ∷ X ∷ Y ∷ [])) Z)
      ∷ just (arr ⋆ (lstT (X ∷ Y ∷ A ∷ W ∷ [])) Z)
      ∷ just (arr ⋆ (lstT (W ∷ [])) Z)
      ∷ just (arr ⋆ (lstT (X ∷ Y ∷ X ∷ Y ∷ [])) Z)
      ∷ just (arr ⋆ (lstT (X ∷ Y ∷ W ∷ [])) Z)
      ∷ []
types = refl

-- The marks the closure clause gives.
marks : mixMark Γ (mmix (gap 0 2 1)) t₁
      ∷ mixMark Γ (mmix (gap 0 1 2)) t₂
      ∷ mixMark Γ (mmix (gap 2 1 1)) t₃
      ∷ mixMark Γ (mmix (gap 0 2 2)) t₅
      ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ []
marks = refl

-- And no others: the unshifted gap, a wrong block, the emptied block,
-- the unmarked map, and an inv mark (rule (MARK) only).
nonmarks : mixMark Γ (mmix g011) t₁
         ∷ mixMark Γ (mmix (gap 0 1 2)) t₁
         ∷ mixMark Γ (mmix (gap 0 2 1)) t₂
         ∷ mixMark Γ (mmix g111) t₃
         ∷ mixMark Γ (mmix (gap 0 0 1)) t₄
         ∷ mixMark Γ (mmix g011) t₄
         ∷ mixMark Γ (mmix (gap 0 2 1)) t₆
         ∷ mixMark Γ (mmix (gap 0 2 1)) t₅
         ∷ mixMark Γ minv t₁
         ∷ [] ≡ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
nonmarks = refl

------------------------------------------------------------------------
-- A substitution must certify a marked entry. Target context
-- (X Y W Z : ⋆, k : ⟪X, Y, W⟫ → Z marked mix(XY|W)); the substitution
-- sends k to t₁ (accepted) or to t₆ (rejected: the same map type, but
-- built from the unmarked h₀).

Θ : Ctx
Θ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸[ mmix (gap 0 2 1) ∷ [] ] arr ⋆ (lstT (var 0 ∷ var 1 ∷ var 2 ∷ [])) (var 3)

σ : Tm → Sub
σ k = ⟨⟩ ,ₛ X ,ₛ Y ,ₛ W ,ₛ Z ,ₛ k

certify : Tm → Bool
certify k = ok (M.ctx? Γ >>= λ w → M.checkSub 400 Γ w (σ k) Θ)

certified : certify t₁ ∷ certify t₆ ∷ [] ≡ true ∷ false ∷ []
certified = refl

------------------------------------------------------------------------
-- Edge cases. Context Γ′: objects U A W Z X Y (0 … 5), then
--   6  k  : ⟪U, A, A, W⟫ → Z   mix(AA|W)  (gap 1 2 1)
--   7  e₀ : ⟪⟫ → U
--   8  a₀ : ⟪⟫ → A
--   9  w  : ⟪X, Y⟫ → W
--   10 r  : ⟪A, W, U⟫ → Z      mix(A|W)   (gap 0 1 1)
--   11 e  : ⟪X, Y⟫ → U

Γ′ : Ctx
Γ′ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆
       ▸[ mmix (gap 1 2 1) ∷ [] ] arr ⋆ (lstT (U ∷ A ∷ A ∷ W ∷ [])) Z
       ▸ arr ⋆ (lstT []) U
       ▸ arr ⋆ (lstT []) A
       ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) W
       ▸[ mmix g011 ∷ [] ] arr ⋆ (lstT (A ∷ W ∷ U ∷ [])) Z
       ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) U

k e₀ a₀ w r e : Tm
k  = var 6
e₀ = var 7
a₀ = var 8
w  = var 9
r  = var 10
e  = var 11

-- n = 0 into L: ⟪A, A, W⟫ → Z, the blocks move left by one.
u₁ : Tm
u₁ = cut [] [] U (A ∷ A ∷ W ∷ []) e₀ k

-- n = 0 into the two-input block P: ⟪U, A, W⟫ → Z, P shrinks to one.
u₂ : Tm
u₂ = cut (U ∷ []) [] A (A ∷ W ∷ []) a₀ k

-- A cut at the boundary slot after P, i.e. into Q: Q grows to two.
u₃ : Tm
u₃ = cut (U ∷ A ∷ A ∷ []) (X ∷ Y ∷ []) W [] w k

-- A cut into R: ⟪A, W, X, Y⟫ → Z, the mark is unchanged.
u₄ : Tm
u₄ = cut (A ∷ W ∷ []) (X ∷ Y ∷ []) U [] e r

-- The composite's substitution shape under another coherence (here
-- the identity's context and type): not read as a cut.
u₅ : Tm
u₅ = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0))
       (⟨⟩ ,ₛ actT [] [] U (A ∷ A ∷ W ∷ []) e₀ ,ₛ Z ,ₛ k)

edge-types : tyOf Γ′ u₁ ∷ tyOf Γ′ u₂ ∷ tyOf Γ′ u₃ ∷ tyOf Γ′ u₄ ∷ []
           ≡ just (arr ⋆ (lstT (A ∷ A ∷ W ∷ [])) Z)
           ∷ just (arr ⋆ (lstT (U ∷ A ∷ W ∷ [])) Z)
           ∷ just (arr ⋆ (lstT (U ∷ A ∷ A ∷ X ∷ Y ∷ [])) Z)
           ∷ just (arr ⋆ (lstT (A ∷ W ∷ X ∷ Y ∷ [])) Z)
           ∷ []
edge-types = refl

edge-marks : mixMark Γ′ (mmix (gap 0 2 1)) u₁
           ∷ mixMark Γ′ (mmix (gap 1 1 1)) u₂
           ∷ mixMark Γ′ (mmix (gap 1 2 2)) u₃
           ∷ mixMark Γ′ (mmix g011) u₄
           ∷ mixMark Γ′ (mmix (gap 1 2 1)) u₁
           ∷ mixMark Γ′ (mmix (gap 1 2 1)) u₂
           ∷ mixMark Γ′ (mmix (gap 0 1 2)) u₄
           ∷ mixMark Γ′ (mmix (gap 0 2 1)) u₅
           ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []
edge-marks = refl
