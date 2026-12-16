------------------------------------------------------------------------
-- FULL's ε and η on cells and the inverse laws (ledger S64(c⁗)(iii);
-- CaTTExp.Binder.Full's EpsCyl, EtaCyl, lawL, lawR), checked with the
-- kernel's side condition and mark judgment on binder syntax
-- (CaTTExp.Binder.FullBG), over the examples of
-- CaTTExp.Binder.FullBGExamples: Inv(Y) := Full([D¹, Y]; x. c inv).
-- Every statement is `refl`.
--
--   * ε on a 2-cell α : a ⇒ b between maps W → L is a 3-cell
--     (⟨α⟩ ▹ ι) ∗₁ ε_b ⇛ ε_a ∗₁ α; on a 3-cell it is a 4-cell. Its type
--     is well formed, its 1-boundary is (ι ∘ ⟨a⟩, b), and its two faces
--     are built from the cells named.
--   * η on a 2-cell γ : f₀ ⇒ f₁ between maps W → Full is a 3-cell
--     ⟨γ ▹ ι⟩ ∗₁ η_{f₁} ⇛ η_{f₀} ∗₁ γ; on a 3-cell a 4-cell.
--   * The laws ε ∗ ε⁻ ⇛ 1, ε⁻ ∗ ε ⇛ 1 and the same for η, at maps and
--     at cells, are well formed and inv.
--   * Negatives: η on a cell between maps that do not land in Full,
--     and a law at a telescope that is not ε's, are rejected.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Full using (FB; bB; fB; kFull; kIota; kIntro; kEps; kEpsI; kEta; kEtaI; kMk; kEpsL; kEpsR; kEtaL; kEtaR)
open import CaTTExp.Binder.FullBGExamples

module CaTTExp.Binder.FullCellsExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark using (infer)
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

-- ε⁻ on α is the same cylinder reversed.
rev : Ty → Ty
rev (arr A s t) = arr A t s
rev ⋆           = ⋆

_ : tyOf Γc (epsI one αTy (var 3)) ≡ just (rev εαTy)
_ = refl

-- ε and ε⁻ on α are inv (head marks).
_ : mark Γc minv εα ∷ mark Γc minv (epsI one αTy (var 3)) ∷ [] ≡ true ∷ true ∷ []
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

_ : wfTy Γ3 εΞ ∷ wfTy Γ3 (epsI one ΞTy (var 5)) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- ⟨Ξ⟩ itself: a 3-cell ⟨α⟩ ⇛ ⟨α′⟩.
_ : tyOf Γ3 (intro one ΞTy (var 5))
    ≡ just (arr (arr (arr ⋆ one InvY) (intro one (arr ⋆ one LY) hp) (intro one (arr ⋆ one LY) hp′))
                ⟨α⟩ (intro one αTy (var 4)))
_ = refl

------------------------------------------------------------------------
-- η on a 2-cell. Over Γη: points f₀, f₁ of Inv(Y) and γ : f₀ ⇒ f₁ (a
-- 2-cell between maps ⊤ → Inv(Y)).

Γη : Ctx
Γη = ΓY ▸ arr ⋆ one InvY ▸ arr ⋆ one InvY ▸ arr (arr ⋆ one InvY) (var 1) (var 2)

γTy : Ty
γTy = arr (arr ⋆ one InvY) (var 1) (var 2)

etaOn etaIOn : Ty → Tm → Tm
etaOn  B f = bnd (fB kEta)  0 (TbI ▸ tag ⋆ one ▸ tag B f) ⟨⟩
etaIOn B f = bnd (fB kEtaI) 0 (TbI ▸ tag ⋆ one ▸ tag B f) ⟨⟩

ηγ : Tm
ηγ = etaOn γTy (var 3)

ηγTy : Ty
ηγTy = fromJ (tyOf Γη ηγ)

η₀ η₁ : Tm
η₀ = etaOn (arr ⋆ one InvY) (var 1)
η₁ = etaOn (arr ⋆ one InvY) (var 2)

_ : dim ηγTy ∷ [] ≡ 3 ∷ []
_ = refl

_ : wfTy Γη ηγ ∷ wfTy Γη (etaIOn γTy (var 3)) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- 1-boundary: ⟨f₀ ▹ ι⟩ ⇒ f₁; the faces ⟨γ ▹ ι⟩ ∗₁ η_{f₁} and η_{f₀} ∗₁ γ.
_ : bdry1 ηγTy ≡ just (intro one (arr ⋆ one LY) (comp (var 1) (arr ⋆ one InvY) LY ιI) , var 2)
_ = refl

_ : (faces ηγTy >>= λ st → just (occurs η₁ (fst st) ∷ occurs η₀ (fst st) ∷ occurs (var 3) (fst st)
                                   ∷ occurs η₀ (snd st) ∷ occurs η₁ (snd st) ∷ occurs (var 3) (snd st) ∷ []))
    ≡ just (true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ [])
_ = refl

_ : mark Γη minv ηγ ≡ true
_ = refl

-- η on a 3-cell between two such 2-cells.
Γη3 : Ctx
Γη3 = Γη ▸ γTy ▸ arr γTy (var 3) (var 4)

_ : dim (fromJ (tyOf Γη3 (etaOn (arr γTy (var 3) (var 4)) (var 5)))) ∷ [] ≡ 4 ∷ []
_ = refl

_ : wfTy Γη3 (etaOn (arr γTy (var 3) (var 4)) (var 5)) ≡ true
_ = refl

------------------------------------------------------------------------
-- The inverse laws.

lawOn : FB → Ctx → Tm
lawOn k Tel = bnd k 0 Tel ⟨⟩

-- ε at the map ι (FullBGExamples: ⟨ι⟩ : Inv(Y) → Inv(Y)).
ειTel : Ctx
ειTel = introTel InvY (arr ⋆ InvY LY) ιI

_ : wfTy ΓY (lawOn (fB kEpsL) ειTel) ∷ wfTy ΓY (lawOn (fB kEpsR) ειTel) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- εL : ε ∗ ε⁻ ⇛ 1, a 3-cell whose target is the identity on ι ∘ ⟨ι⟩.
_ : dim (fromJ (tyOf ΓY (lawOn (fB kEpsL) ειTel))) ∷ [] ≡ 3 ∷ []
_ = refl

-- at the 2-cell α
αTel : Ctx
αTel = introTel one αTy (var 3)

_ : wfTy Γc (lawOn (fB kEpsL) αTel) ∷ wfTy Γc (lawOn (fB kEpsR) αTel) ∷ [] ≡ true ∷ true ∷ []
_ = refl

_ : dim (fromJ (tyOf Γc (lawOn (fB kEpsL) αTel))) ∷ [] ≡ 4 ∷ []
_ = refl

-- η's laws at a map and at a 2-cell
_ : wfTy Γp (lawOn (fB kEtaL) etaTel) ∷ wfTy Γp (lawOn (fB kEtaR) etaTel)
    ∷ wfTy Γη (lawOn (fB kEtaL) (TbI ▸ tag ⋆ one ▸ tag γTy (var 3)))
    ∷ wfTy Γη (lawOn (fB kEtaR) (TbI ▸ tag ⋆ one ▸ tag γTy (var 3))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- all inv
_ : mark ΓY minv (lawOn (fB kEpsL) ειTel) ∷ mark Γc minv (lawOn (fB kEpsR) αTel)
    ∷ mark Γp minv (lawOn (fB kEtaL) etaTel) ∷ mark Γp minv (lawOn (fB kEtaR) etaTel) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Negatives.

-- η on a 2-cell between maps into [D¹, Y] (not into Full) is rejected.
_ : ok (tyOf Γd (etaOn (arr (arr ⋆ one LY) (var 1) (var 2)) (var 3))) ≡ false
_ = refl

-- A law at η's telescope under ε's name (and conversely) is rejected.
_ : ok (tyOf Γp (lawOn (fB kEpsL) etaTel)) ∷ ok (tyOf ΓY (lawOn (fB kEtaL) ειTel)) ∷ []
    ≡ false ∷ false ∷ []
_ = refl
