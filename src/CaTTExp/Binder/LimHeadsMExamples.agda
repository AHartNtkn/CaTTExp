------------------------------------------------------------------------
-- Examples for CaTTExp.Binder.LimHeadsM in the kernel
-- CaTTExp.Binder.LimMOnly (mark judgment MarksBG, certified checker),
-- with the specified cone shape (CaTTExp.Cones). Every statement is
-- `refl`.
--
-- The diagram is a cospan x → z ← y. With both arrows marked, the head
-- is the pseudo pullback: it is formed over any arrows F, G (the marks
-- ask nothing of the instance), and its cone cells over them are inv.
-- With one arrow marked it is the comma-style limit with one inv cone
-- cell. With none, it is the lax pullback, with no inv cone cell.
-- Marks on an object entry, out of order, repeated, or out of range
-- are rejected by the head's validity test.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.LimHeadsM using (LimMF; limMF; legMF)

module CaTTExp.Binder.LimHeadsMExamples where

open import CaTTExp.Binder.LimMOnly 𝕊₀ ccV coneShape
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

-- The cospan x0 → z2 ← y1, arrows f3 : x → z, g4 : y → z.
Csp : P.Ctx
Csp = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 2) P.▸ P.arr P.⋆ (P.var 1) (P.var 2)

-- Instances: A, B, C : ⋆, F : A → C, G : B → C, unmarked (Θ₀), and
-- with F and G marked inv (Θ), checked once below to change nothing.
Θ Θ₀ : Ctx
Θ  = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ (var 0) (var 2) ▸[ minv ∷ [] ] arr ⋆ (var 1) (var 2)
Θ₀ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 2) ▸ arr ⋆ (var 1) (var 2)

γ : Sub
γ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4

lim leg : List Nat → Nat → Tm
lim ms _ = bnd (limMF Csp ms) 0 ε γ
leg ms g = bnd (legMF Csp ms) g ε γ

ps px : List Nat
ps = 3 ∷ 4 ∷ []
px = 3 ∷ []

mapB : (Nat → Bool) → List Nat → List Bool
mapB f []       = []
mapB f (x ∷ xs) = f x ∷ mapB f xs

typed : Ctx → Tm → Bool
typed Γ t = is-just (tyOf Γ t)

------------------------------------------------------------------------
-- The pseudo pullback.

-- Formed over arbitrary F and G, as over inv ones.
_ : tyOf Θ₀ (lim ps 0) ∷ tyOf Θ (lim ps 0) ∷ [] ≡ just ⋆ ∷ just ⋆ ∷ []
_ = refl

-- Its five cone legs are typed; the cells over F and G are inv, the
-- three legs to the vertices are not.
_ : mapB (λ g → typed Θ₀ (leg ps g)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : mapB (λ g → mark Θ₀ minv (leg ps g)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ false ∷ false ∷ false ∷ true ∷ true ∷ []
_ = refl

-- Over inv-marked F and G the same: typed, the same inv legs.
_ : mapB (λ g → typed Θ (leg ps g)) (3 ∷ 4 ∷ []) ∷ mapB (λ g → mark Θ minv (leg ps g)) (0 ∷ 3 ∷ 4 ∷ [])
  ∷ [] ≡ (true ∷ true ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ []
_ = refl

-- The cone cell over f is a 2-cell λ_z ⇒ (λ_x then F) in the hom
-- from the limit to C, as for the lax cone.
srcBase : Maybe Ty → Maybe (Ty × Tm)
srcBase (just (arr A s _)) = just (A , s)
srcBase _                  = nothing

_ : srcBase (tyOf Θ₀ (leg ps 3)) ≡ just (arr ⋆ (lim ps 0) (var 2) , leg ps 2)
_ = refl

------------------------------------------------------------------------
-- Half pseudo: only f marked.

_ : typed Θ₀ (lim px 0) ∷ mapB (λ g → typed Θ₀ (leg px g)) (3 ∷ 4 ∷ []) ≡ true ∷ true ∷ true ∷ []
_ = refl

_ : mapB (λ g → mark Θ₀ minv (leg px g)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ false ∷ false ∷ false ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Lax: no marks. No inv cone cell.

_ : typed Θ₀ (lim [] 0) ∷ mapB (λ g → typed Θ₀ (leg [] g)) (3 ∷ 4 ∷ []) ≡ true ∷ true ∷ true ∷ []
_ = refl

_ : mapB (λ g → mark Θ₀ minv (leg [] g)) (3 ∷ 4 ∷ []) ≡ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Rejections, each by the head's validity test alone (the telescope
-- is unmarked, so there is no mark premise): a mark on an object entry,
-- marks out of order or repeated, a mark past the base.
_ : typed Θ₀ (lim (0 ∷ []) 0) ∷ typed Θ₀ (lim (4 ∷ 3 ∷ []) 0) ∷ typed Θ₀ (lim (3 ∷ 3 ∷ []) 0) ∷ typed Θ₀ (lim (5 ∷ []) 0) ∷ []
  ≡ false ∷ false ∷ false ∷ false ∷ []
_ = refl
