------------------------------------------------------------------------
-- FULL's ε on cells and the lift on cells (ledger S64(c⁗)(iii), S83;
-- CaTTExp.Binder.Full's EpsCyl, extL), checked with the
-- kernel's side condition and mark judgment on binder syntax
-- (CaTTExp.Binder.FullBG), over the examples of
-- CaTTExp.Binder.FullBGExamples: Inv(Y) := Full([D¹, Y]; x. c inv).
-- Every statement is `refl`.
--
--   * ε on a 2-cell α : a ⇒ b between maps W → L is a 3-cell
--     (⟨α⟩ ▹ ι) ∗₁ ε_b ⇛ ε_a ∗₁ α; on a 3-cell it is a 4-cell. Its type
--     is well formed, its 1-boundary is (ι ∘ ⟨a⟩, b), and its two faces
--     are built from the cells named.
--   * (FULL-lift) at k = 1: parallel 2-cells γ, γ′ : f₀ ⇒ f₁ between
--     maps ⊤ → Full and a 3-cell Φ : γ ▹ ι ⇛ γ′ ▹ ι give γ ⇛ γ′, with
--     E_Φ : (lift ▹ ι) ⇛ Φ, a 4-cell; both well formed, E inv.
--   * There is no primitive η, ε⁻ or inverse law any more (η is the
--     derived lift of ε, CaTTExp.Binder.Full's etaOf; the inverses are
--     (DES)'s); η on cells, the lift of a conjugate, is not encoded.
--   * Negative: a lift between cells that do not land in Full is
--     rejected.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Full using (FB; bB; fB; kFull; kIota; kIntro; kEps; kMk; kLift; kLiftE)
open import CaTTExp.Binder.FullBGExamples

module CaTTExp.Binder.FullCellsExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark using (infer; ctx?)
open FC using (comp; tag; fullOf; iotaOf; introTelOf)

private
  fromJ : Maybe Ty → Ty
  fromJ (just A) = A
  fromJ nothing  = ⋆

  -- does s occur in t (as a subterm)?
  occurs : Tm → Tm → Bool
  occurs s t = go (FC.subTms t)
    where
    go : List Tm → Bool
    go []       = false
    go (u ∷ us) = (u ==Tm s) ∨ go us

  -- the 1-boundary (source and target maps) of a cell type
  bdry1 : Ty → Maybe (Tm × Tm)
  bdry1 ⋆                      = nothing
  bdry1 (arr ⋆ _ _)            = nothing
  bdry1 (arr (arr ⋆ _ _) s t)  = just (s , t)
  bdry1 (arr (arr (arr A a b) s′ t′) _ _) = bdry1 (arr (arr A a b) s′ t′)

  faces : Ty → Maybe (Tm × Tm)
  faces ⋆           = nothing
  faces (arr _ s t) = just (s , t)

------------------------------------------------------------------------
-- ε on a 2-cell. Over Γc: points p, p′ of Inv(Y) and a 2-cell
-- α : p ; ι ⇒ p′ ; ι (FullBGExamples). W = ⊤, h = α.

εα : Tm
εα = eps one αTy (var 3)

εαTy : Ty
εαTy = fromJ (tyOf Γc εα)

εa εb ⟨α⟩ : Tm
εa  = eps one (arr ⋆ one LY) hp
εb  = eps one (arr ⋆ one LY) hp′
⟨α⟩ = intro one αTy (var 3)

_ : dim εαTy ∷ [] ≡ 3 ∷ []
_ = refl

_ : wfTy Γc εα ≡ true
_ = refl

-- 1-boundary: ι ∘ ⟨a⟩ ⇒ b, the boundary of ε at the source map a.
_ : bdry1 εαTy ≡ just (comp (intro one (arr ⋆ one LY) hp) (arr ⋆ one InvY) LY ιI , hp′)
_ = refl

-- The faces: (⟨α⟩ ▹ ι) ∗₁ ε_b mentions ⟨α⟩ and ε_b (not α, not ε_a);
-- ε_a ∗₁ α mentions ε_a and α (not ⟨α⟩, not ε_b).
_ : (faces εαTy >>= λ st → just (occurs ⟨α⟩ (fst st) ∷ occurs εb (fst st) ∷ occurs εa (fst st)
                                   ∷ occurs εa (snd st) ∷ occurs (var 3) (snd st) ∷ occurs ⟨α⟩ (snd st) ∷ []))
    ≡ just (true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [])
_ = refl

-- ε on α is inv (head mark).
_ : mark Γc minv εα ≡ true
_ = refl

------------------------------------------------------------------------
-- ε on a 3-cell Ξ : α ⇛ α′ between two such 2-cells.

Γ3 : Ctx
Γ3 = Γc ▸ αTy ▸ arr αTy (var 3) (var 4)

ΞTy : Ty
ΞTy = arr αTy (var 3) (var 4)

εΞ : Tm
εΞ = eps one ΞTy (var 5)

_ : dim (fromJ (tyOf Γ3 εΞ)) ∷ [] ≡ 4 ∷ []
_ = refl

_ : wfTy Γ3 εΞ ≡ true
_ = refl

-- ⟨Ξ⟩ itself: a 3-cell ⟨α⟩ ⇛ ⟨α′⟩.
_ : tyOf Γ3 (intro one ΞTy (var 5))
    ≡ just (arr (arr (arr ⋆ one InvY) (intro one (arr ⋆ one LY) hp) (intro one (arr ⋆ one LY) hp′))
                ⟨α⟩ (intro one αTy (var 4)))
_ = refl

------------------------------------------------------------------------
-- (FULL-lift) on cells. Over Γl: points f₀, f₁ of Inv(Y), parallel
-- 2-cells γ, γ′ : f₀ ⇒ f₁, and a 3-cell Φ : γ ▹ ι ⇛ γ′ ▹ ι (its type is
-- Binder.Full's whTy, the whisker type).

γTy : Ty
γTy = arr (arr ⋆ one InvY) (var 1) (var 2)

ΦTy : Ty
ΦTy = FC.whTy TbI baseI (arr γTy (var 3) (var 4))

Γl : Ctx
Γl = ΓY ▸ arr ⋆ one InvY ▸ arr ⋆ one InvY ▸ γTy ▸ γTy ▸ ΦTy

liftTel : Ctx
liftTel = TbI ▸ tag ⋆ one ▸ tag γTy (var 3) ▸ tag γTy (var 4) ▸ tag ΦTy (var 5)

liftΦ EΦ : Tm
liftΦ = bnd (fB kLift)  0 liftTel ⟨⟩
EΦ    = bnd (fB kLiftE) 0 liftTel ⟨⟩

-- Γl is a well-formed context (so γ ▹ ι is a well-typed whisker) …
_ : is-just (ctx? Γl) ≡ true
_ = refl

-- … the lift is a 3-cell γ ⇛ γ′, and E a 4-cell, both well formed …
_ : tyOf Γl liftΦ ≡ just (arr γTy (var 3) (var 4))
_ = refl

_ : dim (fromJ (tyOf Γl EΦ)) ≡ 4
_ = refl

_ : wfTy Γl liftΦ ∷ wfTy Γl EΦ ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- … E's target is Φ, and E is inv while the premise-free lift is not.
_ : (faces (fromJ (tyOf Γl EΦ)) >>= λ st → just (snd st)) ≡ just (var 5)
_ = refl

_ : mark Γl minv EΦ ∷ mark Γl minv liftΦ ∷ [] ≡ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Negative.

-- A lift between cells into [D¹, Y] (not into Full) is rejected: Γd has
-- maps a, b : ⊤ → [D¹, Y] and a 2-cell between them.
_ : ok (tyOf Γd (bnd (fB kLift) 0 (TbI ▸ tag ⋆ one ▸ tag (arr ⋆ one LY) (var 1) ▸ tag (arr ⋆ one LY) (var 2)
                                       ▸ tag (arr (arr ⋆ one LY) (var 1) (var 2)) (var 3)) ⟨⟩)) ≡ false
_ = refl
