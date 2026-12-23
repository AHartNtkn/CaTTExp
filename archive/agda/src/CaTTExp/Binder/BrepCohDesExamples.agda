------------------------------------------------------------------------
-- (DES) beside BrepCoh (ledger S52 (b3), for uni_y): BrepCoh's
-- comparisons and laws are inv under the head mark judgment at
-- `cohInv?` (CaTTExp.Binder.HeadMark), so DES's destructors give their
-- inverses. In particular the inverse of a law t ; t⁻ ⇒ id is a unit
-- id ⇒ t ; t⁻, which the mates of uni_y's squares need.
--
-- Checked by the certified checker with headMark as the kernel's mark
-- parameter. Every statement is `refl`. At ℕ (BrepCohExamples' pt):
--   * the left inverse of β's law lawR (β ; β⁻ ⇛ id) types, with the
--     reversed type id ⇛ β ; β⁻, and so do its right inverse and its
--     two unit cells; the same for the cone rule's law and for η's;
--   * η on a 2-cell γ : f ⇒ f′ between maps ℕ → ℕ (Brep's η on cells)
--     and η⁻ on it type, with reversed types, and η's law there has a
--     left inverse;
--   * negative: under varMark (no head axiom) the left inverse of β's
--     law is rejected, and under headMark the left inverse of an
--     unmarked variable (s : X → X of the model) is rejected; tri and
--     natWE (map bodies only) reject a 2-cell body, although η takes it.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kEta; kEtaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples
  using (𝕊; NK; Γm; σm; sTel; eTel; Γc; Tθ; ℕ; X; one; zero′)
open import CaTTExp.Binder.Des using (DesF; des; linvK; rinvK; unitLK; unitRK)

module CaTTExp.Binder.BrepCohDesExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckWith 𝕊 cattSide headMark as H
import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark as V

tyH tyV : Ctx → Tm → Maybe Ty
tyH Γ t = H.infer Γ t >>= λ r → just (fst r)
tyV Γ t = V.infer Γ t >>= λ r → just (fst r)

sph : Ty → Sub
sph ⋆           = ⟨⟩
sph (arr A s t) = sph A ,ₛ s ,ₛ t

dimT : Ty → Nat
dimT ⋆           = 0
dimT (arr A _ _) = suc (dimT A)

-- A destructor of kind k at t, given t's type.
dst : _ → Tm → Maybe Ty → Tm
dst k t (just A) = bnd (dz (des k (dimT A))) 0 ε (sph A ,ₛ t)
dst k t nothing  = coh ε ⋆ ⟨⟩

rev : Maybe Ty → Maybe Ty
rev (just (arr A s t)) = just (arr A t s)
rev _                  = nothing

eqM : Maybe Ty → Maybe Ty → Bool
eqM (just A) (just B) = A ==Ty B
eqM _ _ = false

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

lawβ lawη lawc : Tm
lawβ = bnd (law lawR pBeta pt) 0 sTel σm
lawη = bnd (law lawR pEta pt) 0 eTel ⟨⟩
lawc = bnd (law lawR pCone pt) 0 Tθ (fresh 0 9)

inv1 : Ctx → Tm → List Bool
inv1 Γ t = eqM (tyH Γ (dst linvK t (tyH Γ t))) (rev (tyH Γ t))
         ∷ eqM (tyH Γ (dst rinvK t (tyH Γ t))) (rev (tyH Γ t))
         ∷ ok (tyH Γ (dst unitLK t (tyH Γ t)))
         ∷ ok (tyH Γ (dst unitRK t (tyH Γ t)))
         ∷ []

_ : inv1 Γm lawβ ++ inv1 ε lawη ++ inv1 Γc lawc
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : ok (tyV Γm (dst linvK lawβ (tyH Γm lawβ))) ∷ ok (tyH Γm (dst linvK (var 2) (tyH Γm (var 2)))) ∷ []
    ≡ false ∷ false ∷ []
_ = refl

-- η on cells, over Γγ = (f, f′ : ℕ → ℕ, γ : f ⇒ f′).
Γγ : Ctx
Γγ = ε ▸ arr ⋆ ℕ ℕ ▸ arr ⋆ ℕ ℕ ▸ arr (arr ⋆ ℕ ℕ) (var 0) (var 1)

tg : Ty → Tm → Ty
tg A t = arr A t t

γTel : Ctx
γTel = Tθ ▸ tg ⋆ ℕ ▸ tg (arr (arr ⋆ ℕ ℕ) (var 0) (var 1)) (var 2)

ηγ ηIγ lawηγ : Tm
ηγ    = bnd (old (brep kEta pt)) 0 γTel ⟨⟩
ηIγ   = bnd (old (brep kEtaI pt)) 0 γTel ⟨⟩
lawηγ = bnd (law lawL pEta pt) 0 γTel ⟨⟩

wf : Ctx → Tm → Bool
wf Γ t = ok (tyH Γ t >>= λ A → H.ctx? (Γ ▸ A) >>= λ _ → just tt)

_ : wf Γγ ηγ ∷ eqM (tyH Γγ ηIγ) (rev (tyH Γγ ηγ)) ∷ wf Γγ lawηγ
    ∷ eqM (tyH Γγ (dst linvK lawηγ (tyH Γγ lawηγ))) (rev (tyH Γγ lawηγ)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- tri and natWE at a 2-cell body: rejected (their types are for maps).
Γt : Ctx
Γt = Γm ▸ arr ⋆ ℕ ℕ ▸ arr ⋆ ℕ ℕ ▸ arr (arr ⋆ ℕ ℕ) (var 3) (var 4)

triγ natWEγ : Tm
triγ   = bnd (cell pTri fwd pt) 0 (Tθ ▸ tg ⋆ ℕ ▸ tg (arr (arr ⋆ ℕ ℕ) (var 3) (var 4)) (var 5)) σm
natWEγ = bnd (cell pNatWE fwd pt) 0
           (Tθ ▸ tg ⋆ ℕ ▸ tg (arr (arr ⋆ ℕ ℕ) (var 0) (var 1)) (var 2) ▸ tg ⋆ one ▸ tg (arr ⋆ one ℕ) zero′) ⟨⟩

_ : ok (tyH Γt triγ) ∷ ok (tyH Γγ natWEγ) ∷ [] ≡ false ∷ false ∷ []
_ = refl
