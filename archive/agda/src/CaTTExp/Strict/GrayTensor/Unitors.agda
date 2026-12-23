------------------------------------------------------------------------
-- The unit shape and the unitors of the Gray tensor (ledger E16,
-- increment 2).
--
-- `pointS` is λD⁰ (one generator, of degree 0). The left unitor
-- λ : T → pointS ⊗ T sends l to pt ⊗ l, and the right unitor
-- ρ : S → S ⊗ pointS sends k to k ⊗ pt. Both commute with ∂⁺ and ∂⁻ on
-- all chains (`λ-∂`, `ρ-∂`): ∂pt = 0 and pt has even degree, so the
-- Leibniz rule leaves only the other factor's boundary. As maps of
-- shapes: `lunitM`, `runitM`. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Unitors where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.BasisCheck using (mapV; at-map; lin-⊙; ⊙-0c)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Cylinder using (units; lin-units; lin-hom; at-units)
open import CaTTExp.Strict.GlobBasis using (point)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit; unit-sup; augm-unit; supM-out; module DUnit)

pointS : Shape
pointS = globS point 1 (λ { zero _ → s≤s z≤n ; (suc i) (s≤s ()) })

private
  P1 = Shape.B pointS
  gpt = Basis.gdeg P1
  e0 : Vec Nat 1
  e0 = unit 0

  +0 : ∀ n → n + 0 ≡ n
  +0 zero    = refl
  +0 (suc n) = cong suc (+0 n)

  bd0 : ∀ β → lin e0 (Tensor.bK P1 P1 β) ≡ 0c
  bd0 true  = refl
  bd0 false = refl

  -- ∂ of the point is zero, on either side of a tensor
  bdpt : ∀ {M} (C : Basis M) β → lin e0 (Tensor.bK P1 C β) ≡ 0c
  bdpt C true  = refl
  bdpt C false = refl

  bdpt′ : ∀ {N} (B : Basis N) β → lin e0 (Tensor.bL B P1 β) ≡ 0c
  bdpt′ B true  = refl
  bdpt′ B false = refl

module Left (T : Shape) where
  private
    module T = Shape T
    M = T.N
    C = T.B
    gC = Basis.gdeg C
    module L  = TensorLay P1 C
    module TT = Tensor P1 C

  lu : Chn M → Chn (1 * M)
  lu c = flatA gpt (outer e0 c)

  lu-+ : ∀ a b → lu (a +c b) ≡ lu a +c lu b
  lu-+ a b = trans (cong (flatA gpt) (outer-+r e0 a b)) (flat-+ gpt (outer e0 a) (outer e0 b))

  lu-0 : lu 0c ≡ 0c
  lu-0 = trans (cong (flatA gpt) (outer-0r e0)) (flat-0 gpt)

  lu-∂ : ∀ β c → lu (lin c (TT.bL β)) ≡ lin (lu c) (flatA gpt (L.fam β))
  lu-∂ β c =
    sym (trans (L.d⊗ β (lu c))
          (trans (cong (λ X → flatA gpt (TT.D β X)) (unflat-flat gpt (outer e0 c)))
            (trans (cong (flatA gpt) (DUnit.D-unit P1 C β 0 c (s≤s z≤n)))
              (cong (flatA gpt) (trans (cong (λ f → outer f c +m outer e0 (lin c (TT.bL β))) (bdpt C β))
                                       (trans (cong (_+m outer e0 (lin c (TT.bL β))) (outer-0l c)) (+m-id _)))))))

  private
    Qλ : Vec (Chn (1 * M)) M
    Qλ = mapV lu (units M)
    linλ : ∀ c → lin c Qλ ≡ lu c
    linλ c = trans (lin-hom lu lu-+ lu-0 c (units M)) (cong lu (lin-units c))
    Qλ-at : ∀ i → i < M → at 0c Qλ i ≡ lu (unit i)
    Qλ-at i l = trans (at-map lu 0c 0c lu-0 (units M) i) (cong lu (at-units M i l))

  lunitM : ShapeMap T (pointS ⊗S T)
  lunitM = record { Q = Qλ ; ch = ch ; dq = dq ; aq = aq }
    where
    ch : LinHom.ChainQ C L.B⊗ Qλ
    ch i l =
      trans (cong₂ _+c_ (trans (linλ _) (trans (cong lu (sym (lin-unit i l (TT.bL true)))) (lu-∂ true (unit i))))
                        (cong (λ v → lin v (flatA gpt (L.fam false))) (Qλ-at i l)))
        (trans (+c-comm _ _)
          (sym (cong₂ _+c_ (trans (linλ _) (trans (cong lu (sym (lin-unit i l (TT.bL false)))) (lu-∂ false (unit i))))
                           (cong (λ v → lin v (flatA gpt (L.fam true))) (Qλ-at i l)))))
    dq : LinHom.DegQ C L.B⊗ Qλ
    dq i l =
      trans (cong (prj (at 0 gC i) L.gdeg⊗) (Qλ-at i l))
        (trans (SupS→prj _ L.gdeg⊗ _ (L.supS-flat _ (outer e0 (unit i)) (supM-out gpt gC 0 _ e0 (unit i) (unit-sup gpt 0) (unit-sup gC i))))
               (sym (Qλ-at i l)))
    aq : LinHom.AugQ C L.B⊗ Qλ
    aq i l =
      trans (cong (augm L.gdeg⊗) (Qλ-at i l))
        (trans (L.augm-flat (outer e0 (unit i)))
          (trans (augM-outer gpt gC e0 (unit i))
            (trans (cong (1 *_) (augm-unit gC i l)) (+0 _))))

module Right (S : Shape) where
  private
    module S = Shape S
    N = S.N
    B = S.B
    gB = Basis.gdeg B
    module L  = TensorLay B P1
    module TT = Tensor B P1

  ru : Chn N → Chn (N * 1)
  ru c = flatA gB (outer c e0)

  ru-+ : ∀ a b → ru (a +c b) ≡ ru a +c ru b
  ru-+ a b = trans (cong (flatA gB) (outer-+l a b e0)) (flat-+ gB (outer a e0) (outer b e0))

  ru-0 : ru 0c ≡ 0c
  ru-0 = trans (cong (flatA gB) (outer-0l e0)) (flat-0 gB)

  private
    row0 : ∀ {R} (gs : Vec Nat R) α (c : Vec Nat R) → rowW gs TT.bL α (outer c e0) ≡ 0m
    row0 []       α []      = refl
    row0 (g ∷ gs) α (a ∷ c) =
      cong₂ _∷_ (trans (lin-⊙ a e0 (TT.bL (sg (even′ g) α))) (trans (cong (a ⊙_) (bdpt′ B (sg (even′ g) α))) (⊙-0c a)))
                (row0 gs α c)
      where open import CaTTExp.Strict.Cylinder using () renaming (even to even′)

  ru-∂ : ∀ β c → ru (lin c (TT.bK β)) ≡ lin (ru c) (flatA gB (L.fam β))
  ru-∂ β c =
    sym (trans (L.d⊗ β (ru c))
          (trans (cong (λ X → flatA gB (TT.D β X)) (unflat-flat gB (outer c e0)))
            (cong (flatA gB) (trans (cong₂ _+m_ (osum-outer (TT.bK β) c e0) (row0 gB β c))
                                    (trans (+m-comm _ 0m) (+m-id _))))))

  private
    Qρ : Vec (Chn (N * 1)) N
    Qρ = mapV ru (units N)
    linρ : ∀ c → lin c Qρ ≡ ru c
    linρ c = trans (lin-hom ru ru-+ ru-0 c (units N)) (cong ru (lin-units c))
    Qρ-at : ∀ i → i < N → at 0c Qρ i ≡ ru (unit i)
    Qρ-at i l = trans (at-map ru 0c 0c ru-0 (units N) i) (cong ru (at-units N i l))

  runitM : ShapeMap S (S ⊗S pointS)
  runitM = record { Q = Qρ ; ch = ch ; dq = dq ; aq = aq }
    where
    ch : LinHom.ChainQ B L.B⊗ Qρ
    ch i l =
      trans (cong₂ _+c_ (trans (linρ _) (trans (cong ru (sym (lin-unit i l (TT.bK true)))) (ru-∂ true (unit i))))
                        (cong (λ v → lin v (flatA gB (L.fam false))) (Qρ-at i l)))
        (trans (+c-comm _ _)
          (sym (cong₂ _+c_ (trans (linρ _) (trans (cong ru (sym (lin-unit i l (TT.bK false)))) (ru-∂ false (unit i))))
                           (cong (λ v → lin v (flatA gB (L.fam true))) (Qρ-at i l)))))
    dq : LinHom.DegQ B L.B⊗ Qρ
    dq i l =
      trans (cong₂ (λ g v → prj g L.gdeg⊗ v) (sym (+0 (at 0 gB i))) (Qρ-at i l))
        (trans (SupS→prj _ L.gdeg⊗ _ (L.supS-flat _ (outer (unit i) e0) (supM-out gB gpt _ 0 (unit i) e0 (unit-sup gB i) (unit-sup gpt 0))))
               (sym (Qρ-at i l)))
    aq : LinHom.AugQ B L.B⊗ Qρ
    aq i l =
      trans (cong (augm L.gdeg⊗) (Qρ-at i l))
        (trans (L.augm-flat (outer (unit i) e0))
          (trans (augM-outer gB gpt (unit i) e0)
            (trans (cong (_* 1) (augm-unit gB i l)) (*1 _))))
      where
      *1 : ∀ n → n * 1 ≡ n
      *1 zero    = refl
      *1 (suc n) = cong suc (*1 n)
