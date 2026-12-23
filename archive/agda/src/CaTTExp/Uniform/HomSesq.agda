------------------------------------------------------------------------
-- The cells of dimension 1–3 of a free algebra with the sesquicategory
-- structure in which ι has equal faces (e.g. Gray3.P4) form a strict
-- 2-category along 1-cells: the disjoint union of its homs (open-issues
-- E15; `notes/archive/gray-enrichment-agda.md`, H2b).
--
-- `Laws P hs GS`: the following sesquicategory equations of SigP: in
-- degree 3 with k = 2, units, associativity, whiskering by 2-cells
-- preserves identities and composites, identities act trivially,
-- action by a composite, left and right actions commute, globularity;
-- in degree 2, units and associativity of comp 2; as ≐ in the free
-- algebra F_P(Γ) of any all-degree presentation P with the
-- sesquicategory structure (`HasSesqui`), each one `≐-eq` of the schema
-- with its arguments and guards; plus the typing, faces and congruence
-- of lft 2 3, rgt 2 3, comp 3, comp 2, idT 2, idT 1.
--
-- `Hom P hs GS iota-eq`: the typed cells of dimension 1 to 3 of F_P(Γ), up
-- to ≐, each represented by a 3-cell (a cell of lower dimension by its
-- identities), with
--   * faces src 1 x = id (s₃x), src 0 x = id id (s₂s₃x) (raised),
--   * vertical composition c1 = comp 3,
--   * horizontal composition along 1-cells hT x y = (x ▷ s₃y)·(t₃x ◁ y)
--     (SigP's rgt 2 3, lft 2 3),
-- form a `Sesq2≈` (`homS`), so a strict 2-category (`hom2`, by
-- CaTTExp.Strict.Sesqui2) and a setoid strict ω-category (`homω`, by
-- CaTTExp.Strict.TruncCat). The only hypothesis beyond the
-- sesquicategory structure is `iota-eq`: the two faces of the cut-1
-- interchanger ι(x, y) are ≐; it is used once, for the interchange law.
-- With this hT, faces, congruence, units and associativity of hT hold for all
-- cells; the whiskering laws need one argument to be an identity.
-- The 0-cells of this 2-category are the 1-cells of the algebra; it is
-- the disjoint union of the homs between all pairs of 0-cells (the
-- restriction to one hom is not done here).
--
-- `Instance GS`: P = Gray3.P4 (presP4ω with r, t, ι trivialized), where
-- `iota-eq` is `InnerTrivial.Faces.faces-agree` for ι.
--
-- Scope: the free algebra (≈ is ≐ on typed terms), not an arbitrary
-- model; the model version needs model-level copies of these lemmas
-- (hypotheses there are value equalities). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Uniform.HomSesq where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import Agda.Builtin.String using (String; primStringEquality)
import CaTTExp.Uniform.SigP as S
open import CaTTExp.Uniform.FreeAll
open import CaTTExp.Strict.Omega using (_≤_; _<_; z≤n; s≤s)
open import CaTTExp.Strict.Sesqui2 using (Sesq2≈)
import CaTTExp.Strict.Sesqui2 as Sesqui2
open import CaTTExp.Strict.TruncCat using (CatT≈)
import CaTTExp.Strict.TruncCat as TruncCat
open import CaTTExp.Strict.GrayTensor.OmegaS using (ωCat≈)
import CaTTExp.Uniform.InnerTrivial as InnerTrivial
import CaTTExp.Uniform.Gray3 as Gray3

module Laws (P : Pres) (hs : HasSesqui P) (GS : GenSet) where
  open Free P GS

  private
    eqs∈ : ∀ n {e} → e ∈L S.sesqui (suc n) → Pres.Eq P e
    eqs∈ = snd hs
    ops∈ : ∀ n {o} → o ∈L S.sesquiOps (suc n) → Pres.Op P o
    ops∈ = fst hs

  Ty : Nat → FTm → Set
  Ty d x = Typed x × (dimF x ≡ d)

  -- substitutions by name
  σ1 : FTm → Sub
  σ1 X _ = X
  σ2 : String → FTm → String → FTm → Sub
  σ2 a A b B s = if primStringEquality s a then A else B
  σ3 : String → FTm → String → FTm → String → FTm → Sub
  σ3 a A b B c Cc s = if primStringEquality s a then A else (if primStringEquality s b then B else Cc)

  ----------------------------------------------------------------------
  -- the operations used: lft 2 3, rgt 2 3, comp 3, comp 2, idT 2, idT 1

  private
    oL = ops∈ 2 (there (there (there (there (∈-concatMap⁺ (S.sesquiActOps 3) {xs = S.upFrom 2 1} (there here) here)))))
    oR = ops∈ 2 (there (there (there (there (∈-concatMap⁺ (S.sesquiActOps 3) {xs = S.upFrom 2 1} (there here) (there here))))))
    oC3 = ops∈ 2 (there (there (there here)))
    oC2 = ops∈ 1 (there (there (there here)))
    oI2 = ops∈ 2 (there (there here))
    oI1 = ops∈ 1 (there (there here))

  ty-L : ∀ {l f} → Ty 2 l → Ty 3 f → tF 2 l ≐ sF 2 (sF 3 f) → Ty 3 (lft 2 3 l f)
  ty-L {l} {f} dl df g = t-op {σ = σ2 "x0" l "x1" f} oL refl (λ { here → dl ; (there here) → df }) (λ { here → g }) , refl
  ty-R : ∀ {f r} → Ty 3 f → Ty 2 r → tF 2 (tF 3 f) ≐ sF 2 r → Ty 3 (rgt 2 3 f r)
  ty-R {f} {r} df dr g = t-op {σ = σ2 "x0" f "x1" r} oR refl (λ { here → df ; (there here) → dr }) (λ { here → g }) , refl
  ty-C3 : ∀ {x y} → Ty 3 x → Ty 3 y → tF 3 x ≐ sF 3 y → Ty 3 (comp 3 x y)
  ty-C3 {x} {y} dx dy g = t-op {σ = σ2 "x0" x "x1" y} oC3 refl (λ { here → dx ; (there here) → dy }) (λ { here → g }) , refl
  ty-C2 : ∀ {x y} → Ty 2 x → Ty 2 y → tF 2 x ≐ sF 2 y → Ty 2 (comp 2 x y)
  ty-C2 {x} {y} dx dy g = t-op {σ = σ2 "x0" x "x1" y} oC2 refl (λ { here → dx ; (there here) → dy }) (λ { here → g }) , refl
  ty-I2 : ∀ {x} → Ty 2 x → Ty 3 (idT 2 x)
  ty-I2 {x} dx = t-op {σ = σ1 x} oI2 refl (λ { here → dx }) (λ ()) , refl
  ty-I1 : ∀ {x} → Ty 1 x → Ty 2 (idT 1 x)
  ty-I1 {x} dx = t-op {σ = σ1 x} oI1 refl (λ { here → dx }) (λ ()) , refl
  ty-s : ∀ {n x} → Ty (suc n) x → Ty n (sF (suc n) x)
  ty-s (d , e) = t-s d e , refl
  ty-t : ∀ {n x} → Ty (suc n) x → Ty n (tF (suc n) x)
  ty-t (d , e) = t-t d e , refl

  ----------------------------------------------------------------------
  -- faces of the operations

  s-L : ∀ {l f} → Ty 2 l → Ty 3 f → (g : tF 2 l ≐ sF 2 (sF 3 f)) → sF 3 (lft 2 3 l f) ≐ comp 2 l (sF 3 f)
  s-L {l} {f} dl df g = ≐-src {σ = σ2 "x0" l "x1" f} oL refl (λ { here → dl ; (there here) → df }) (λ { here → g })
  t-L : ∀ {l f} → Ty 2 l → Ty 3 f → (g : tF 2 l ≐ sF 2 (sF 3 f)) → tF 3 (lft 2 3 l f) ≐ comp 2 l (tF 3 f)
  t-L {l} {f} dl df g = ≐-tgt {σ = σ2 "x0" l "x1" f} oL refl (λ { here → dl ; (there here) → df }) (λ { here → g })
  s-R : ∀ {f r} → Ty 3 f → Ty 2 r → (g : tF 2 (tF 3 f) ≐ sF 2 r) → sF 3 (rgt 2 3 f r) ≐ comp 2 (sF 3 f) r
  s-R {f} {r} df dr g = ≐-src {σ = σ2 "x0" f "x1" r} oR refl (λ { here → df ; (there here) → dr }) (λ { here → g })
  t-R : ∀ {f r} → Ty 3 f → Ty 2 r → (g : tF 2 (tF 3 f) ≐ sF 2 r) → tF 3 (rgt 2 3 f r) ≐ comp 2 (tF 3 f) r
  t-R {f} {r} df dr g = ≐-tgt {σ = σ2 "x0" f "x1" r} oR refl (λ { here → df ; (there here) → dr }) (λ { here → g })
  s-C3 : ∀ {x y} → Ty 3 x → Ty 3 y → (g : tF 3 x ≐ sF 3 y) → sF 3 (comp 3 x y) ≐ sF 3 x
  s-C3 {x} {y} dx dy g = ≐-src {σ = σ2 "x0" x "x1" y} oC3 refl (λ { here → dx ; (there here) → dy }) (λ { here → g })
  t-C3 : ∀ {x y} → Ty 3 x → Ty 3 y → (g : tF 3 x ≐ sF 3 y) → tF 3 (comp 3 x y) ≐ tF 3 y
  t-C3 {x} {y} dx dy g = ≐-tgt {σ = σ2 "x0" x "x1" y} oC3 refl (λ { here → dx ; (there here) → dy }) (λ { here → g })
  s-C2 : ∀ {x y} → Ty 2 x → Ty 2 y → (g : tF 2 x ≐ sF 2 y) → sF 2 (comp 2 x y) ≐ sF 2 x
  s-C2 {x} {y} dx dy g = ≐-src {σ = σ2 "x0" x "x1" y} oC2 refl (λ { here → dx ; (there here) → dy }) (λ { here → g })
  t-C2 : ∀ {x y} → Ty 2 x → Ty 2 y → (g : tF 2 x ≐ sF 2 y) → tF 2 (comp 2 x y) ≐ tF 2 y
  t-C2 {x} {y} dx dy g = ≐-tgt {σ = σ2 "x0" x "x1" y} oC2 refl (λ { here → dx ; (there here) → dy }) (λ { here → g })
  s-I2 : ∀ {x} → Ty 2 x → sF 3 (idT 2 x) ≐ x
  s-I2 {x} dx = ≐-src {σ = σ1 x} oI2 refl (λ { here → dx }) (λ ())
  t-I2 : ∀ {x} → Ty 2 x → tF 3 (idT 2 x) ≐ x
  t-I2 {x} dx = ≐-tgt {σ = σ1 x} oI2 refl (λ { here → dx }) (λ ())
  s-I1 : ∀ {x} → Ty 1 x → sF 2 (idT 1 x) ≐ x
  s-I1 {x} dx = ≐-src {σ = σ1 x} oI1 refl (λ { here → dx }) (λ ())
  t-I1 : ∀ {x} → Ty 1 x → tF 2 (idT 1 x) ≐ x
  t-I1 {x} dx = ≐-tgt {σ = σ1 x} oI1 refl (λ { here → dx }) (λ ())

  ----------------------------------------------------------------------
  -- congruence

  cong-L : ∀ {l l′ f f′} → Ty 2 l → Ty 3 f → (g : tF 2 l ≐ sF 2 (sF 3 f)) →
           Ty 2 l′ → Ty 3 f′ → (g′ : tF 2 l′ ≐ sF 2 (sF 3 f′)) → l ≐ l′ → f ≐ f′ → lft 2 3 l f ≐ lft 2 3 l′ f′
  cong-L {l} {l′} {f} {f′} dl df g dl′ df′ g′ el ef =
    ≐-op {σ = σ2 "x0" l "x1" f} {τ = σ2 "x0" l′ "x1" f′} oL refl
      (λ { here → dl ; (there here) → df }) (λ { here → g })
      (λ { here → dl′ ; (there here) → df′ }) (λ { here → g′ })
      (λ { here → el ; (there here) → ef })
  cong-R : ∀ {f f′ r r′} → Ty 3 f → Ty 2 r → (g : tF 2 (tF 3 f) ≐ sF 2 r) →
           Ty 3 f′ → Ty 2 r′ → (g′ : tF 2 (tF 3 f′) ≐ sF 2 r′) → f ≐ f′ → r ≐ r′ → rgt 2 3 f r ≐ rgt 2 3 f′ r′
  cong-R {f} {f′} {r} {r′} df dr g df′ dr′ g′ ef er =
    ≐-op {σ = σ2 "x0" f "x1" r} {τ = σ2 "x0" f′ "x1" r′} oR refl
      (λ { here → df ; (there here) → dr }) (λ { here → g })
      (λ { here → df′ ; (there here) → dr′ }) (λ { here → g′ })
      (λ { here → ef ; (there here) → er })
  cong-C3 : ∀ {x x′ y y′} → Ty 3 x → Ty 3 y → (g : tF 3 x ≐ sF 3 y) →
            Ty 3 x′ → Ty 3 y′ → (g′ : tF 3 x′ ≐ sF 3 y′) → x ≐ x′ → y ≐ y′ → comp 3 x y ≐ comp 3 x′ y′
  cong-C3 {x} {x′} {y} {y′} dx dy g dx′ dy′ g′ ex ey =
    ≐-op {σ = σ2 "x0" x "x1" y} {τ = σ2 "x0" x′ "x1" y′} oC3 refl
      (λ { here → dx ; (there here) → dy }) (λ { here → g })
      (λ { here → dx′ ; (there here) → dy′ }) (λ { here → g′ })
      (λ { here → ex ; (there here) → ey })
  cong-C2 : ∀ {x x′ y y′} → Ty 2 x → Ty 2 y → (g : tF 2 x ≐ sF 2 y) →
            Ty 2 x′ → Ty 2 y′ → (g′ : tF 2 x′ ≐ sF 2 y′) → x ≐ x′ → y ≐ y′ → comp 2 x y ≐ comp 2 x′ y′
  cong-C2 {x} {x′} {y} {y′} dx dy g dx′ dy′ g′ ex ey =
    ≐-op {σ = σ2 "x0" x "x1" y} {τ = σ2 "x0" x′ "x1" y′} oC2 refl
      (λ { here → dx ; (there here) → dy }) (λ { here → g })
      (λ { here → dx′ ; (there here) → dy′ }) (λ { here → g′ })
      (λ { here → ex ; (there here) → ey })
  cong-I2 : ∀ {x x′} → Ty 2 x → Ty 2 x′ → x ≐ x′ → idT 2 x ≐ idT 2 x′
  cong-I2 {x} {x′} dx dx′ e = ≐-op {σ = σ1 x} {τ = σ1 x′} oI2 refl (λ { here → dx }) (λ ()) (λ { here → dx′ }) (λ ()) (λ { here → e })
  cong-I1 : ∀ {x x′} → Ty 1 x → Ty 1 x′ → x ≐ x′ → idT 1 x ≐ idT 1 x′
  cong-I1 {x} {x′} dx dx′ e = ≐-op {σ = σ1 x} {τ = σ1 x′} oI1 refl (λ { here → dx }) (λ ()) (λ { here → dx′ }) (λ ()) (λ { here → e })

  ----------------------------------------------------------------------
  -- the sesquicategory equations used (sesqui 3 and sesqui 2)

  private
    perK32 : ∀ {e} → e ∈L S.sesquiPerK 3 2 → e ∈L S.sesqui 3
    perK32 m = there (there (there (there (there (∈-concatMap⁺ (S.sesquiPerK 3) {xs = S.upFrom 2 1} (there here) m)))))

  -- left whiskering by a 2-cell preserves identities and composites,
  -- identities act trivially, and acting by a composite is acting twice
  L-id : ∀ {l F} → Ty 2 l → Ty 2 F → tF 2 l ≐ sF 2 F → lft 2 3 l (idT 2 F) ≐ idT 2 (comp 2 l F)
  L-id {l} {F} dl dF g = ≐-eq {σ = σ2 "l" l "F" F} (eqs∈ 2 (perK32 here)) (λ { here → dl ; (there here) → dF }) (λ { here → g })
  L-comp : ∀ {l f g} → Ty 2 l → Ty 3 f → Ty 3 g → tF 2 l ≐ sF 2 (sF 3 f) → tF 3 f ≐ sF 3 g →
           lft 2 3 l (comp 3 f g) ≐ comp 3 (lft 2 3 l f) (lft 2 3 l g)
  L-comp {l} {f} {g} dl df dg g1 g2 =
    ≐-eq {σ = σ3 "l" l "f" f "g" g} (eqs∈ 2 (perK32 (there here)))
      (λ { here → dl ; (there here) → df ; (there (there here)) → dg }) (λ { here → g1 ; (there here) → g2 })
  L-un : ∀ {f} → Ty 3 f → lft 2 3 (idT 1 (sF 2 (sF 3 f))) f ≐ f
  L-un {f} df = ≐-eq {σ = σ1 f} (eqs∈ 2 (perK32 (there (there here)))) (λ { here → df }) (λ ())
  L-act : ∀ {l m f} → Ty 2 l → Ty 2 m → Ty 3 f → tF 2 l ≐ sF 2 m → tF 2 m ≐ sF 2 (sF 3 f) →
          lft 2 3 (comp 2 l m) f ≐ lft 2 3 l (lft 2 3 m f)
  L-act {l} {m} {f} dl dm df g1 g2 =
    ≐-eq {σ = σ3 "l" l "m" m "f" f} (eqs∈ 2 (perK32 (there (there (there here)))))
      (λ { here → dl ; (there here) → dm ; (there (there here)) → df }) (λ { here → g1 ; (there here) → g2 })

  R-id : ∀ {l F} → Ty 2 l → Ty 2 F → tF 2 F ≐ sF 2 l → rgt 2 3 (idT 2 F) l ≐ idT 2 (comp 2 F l)
  R-id {l} {F} dl dF g = ≐-eq {σ = σ2 "l" l "F" F} (eqs∈ 2 (perK32 (there (there (there (there here))))))
                           (λ { here → dl ; (there here) → dF }) (λ { here → g })
  R-comp : ∀ {l f g} → Ty 2 l → Ty 3 f → Ty 3 g → tF 2 (tF 3 f) ≐ sF 2 l → tF 3 f ≐ sF 3 g →
           rgt 2 3 (comp 3 f g) l ≐ comp 3 (rgt 2 3 f l) (rgt 2 3 g l)
  R-comp {l} {f} {g} dl df dg g1 g2 =
    ≐-eq {σ = σ3 "l" l "f" f "g" g} (eqs∈ 2 (perK32 (there (there (there (there (there here)))))))
      (λ { here → dl ; (there here) → df ; (there (there here)) → dg }) (λ { here → g1 ; (there here) → g2 })
  R-un : ∀ {f} → Ty 3 f → rgt 2 3 f (idT 1 (tF 2 (tF 3 f))) ≐ f
  R-un {f} df = ≐-eq {σ = σ1 f} (eqs∈ 2 (perK32 (there (there (there (there (there (there here)))))))) (λ { here → df }) (λ ())
  R-act : ∀ {l m f} → Ty 2 l → Ty 2 m → Ty 3 f → tF 2 m ≐ sF 2 l → tF 2 (tF 3 f) ≐ sF 2 m →
          rgt 2 3 f (comp 2 m l) ≐ rgt 2 3 (rgt 2 3 f m) l
  R-act {l} {m} {f} dl dm df g1 g2 =
    ≐-eq {σ = σ3 "l" l "m" m "f" f} (eqs∈ 2 (perK32 (there (there (there (there (there (there (there here)))))))))
      (λ { here → dl ; (there here) → dm ; (there (there here)) → df }) (λ { here → g1 ; (there here) → g2 })
  LR : ∀ {l f r} → Ty 2 l → Ty 3 f → Ty 2 r → tF 2 l ≐ sF 2 (sF 3 f) → tF 2 (tF 3 f) ≐ sF 2 r →
       rgt 2 3 (lft 2 3 l f) r ≐ lft 2 3 l (rgt 2 3 f r)
  LR {l} {f} {r} dl df dr g1 g2 =
    ≐-eq {σ = σ3 "l" l "f" f "r" r} (eqs∈ 2 (perK32 (there (there (there (there (there (there (there (there here))))))))))
      (λ { here → dl ; (there here) → df ; (there (there here)) → dr }) (λ { here → g1 ; (there here) → g2 })

  -- units and associativity of comp 3 and comp 2
  C3-assoc : ∀ {x y z} → Ty 3 x → Ty 3 y → Ty 3 z → tF 3 x ≐ sF 3 y → tF 3 y ≐ sF 3 z →
             comp 3 (comp 3 x y) z ≐ comp 3 x (comp 3 y z)
  C3-assoc {x} {y} {z} dx dy dz g1 g2 =
    ≐-eq {σ = σ3 "x0" x "x1" y "x2" z} (eqs∈ 2 here)
      (λ { here → dx ; (there here) → dy ; (there (there here)) → dz }) (λ { here → g1 ; (there here) → g2 })
  C3-ul : ∀ {x} → Ty 3 x → comp 3 (idT 2 (sF 3 x)) x ≐ x
  C3-ul {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 2 (there here)) (λ { here → dx }) (λ ())
  C3-ur : ∀ {x} → Ty 3 x → comp 3 x (idT 2 (tF 3 x)) ≐ x
  C3-ur {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 2 (there (there here))) (λ { here → dx }) (λ ())
  C2-assoc : ∀ {x y z} → Ty 2 x → Ty 2 y → Ty 2 z → tF 2 x ≐ sF 2 y → tF 2 y ≐ sF 2 z →
             comp 2 (comp 2 x y) z ≐ comp 2 x (comp 2 y z)
  C2-assoc {x} {y} {z} dx dy dz g1 g2 =
    ≐-eq {σ = σ3 "x0" x "x1" y "x2" z} (eqs∈ 1 here)
      (λ { here → dx ; (there here) → dy ; (there (there here)) → dz }) (λ { here → g1 ; (there here) → g2 })
  C2-ul : ∀ {x} → Ty 2 x → comp 2 (idT 1 (sF 2 x)) x ≐ x
  C2-ul {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 1 (there here)) (λ { here → dx }) (λ ())
  C2-ur : ∀ {x} → Ty 2 x → comp 2 x (idT 1 (tF 2 x)) ≐ x
  C2-ur {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 1 (there (there here))) (λ { here → dx }) (λ ())

  G-s : ∀ {x} → Ty 3 x → sF 2 (sF 3 x) ≐ sF 2 (tF 3 x)
  G-s {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 2 (there (there (there here)))) (λ { here → dx }) (λ ())
  G-t : ∀ {x} → Ty 3 x → tF 2 (sF 3 x) ≐ tF 2 (tF 3 x)
  G-t {x} dx = ≐-eq {σ = σ1 x} (eqs∈ 2 (there (there (there (there here))))) (λ { here → dx }) (λ ())

------------------------------------------------------------------------
-- The cells of dimension ≤ 3 of the free algebra, read as a
-- sesquicategory along 1-cells: every cell is represented by a 3-cell
-- (lower cells by their identities), vertical composition is comp 3,
-- and h x y = (x ▷ s₃y) · (t₃x ◁ y). The interchange law is the
-- statement that the cut-1 interchanger ι has equal faces, taken as a
-- hypothesis (`iota-eq`), which `trivialize` provides.

module Hom (P : Pres) (hs : HasSesqui P) (GS : GenSet)
           (iota-eq : let open Free P GS in let open Laws P hs GS in
                      ∀ {x y} → Ty 3 x → Ty 3 y → tF 2 (tF 3 x) ≐ sF 2 (sF 3 y) →
                      comp 3 (lft 2 3 (sF 3 x) y) (rgt 2 3 x (tF 3 y)) ≐ comp 3 (rgt 2 3 x (sF 3 y)) (lft 2 3 (tF 3 x) y)) where
  open Free P GS
  open Laws P hs GS

  infixr 5 _∙_
  _∙_ : ∀ {x y z} → x ≐ y → y ≐ z → x ≐ z
  _∙_ = ≐-trans
  ! : ∀ {x y} → x ≐ y → y ≐ x
  ! = ≐-sym

  -- raised faces of a 3-cell
  s1 t1 s0 t0 : FTm → FTm
  s1 x = idT 2 (sF 3 x)
  t1 x = idT 2 (tF 3 x)
  s0 x = idT 2 (idT 1 (sF 2 (sF 3 x)))
  t0 x = idT 2 (idT 1 (tF 2 (tF 3 x)))

  ty-s1 : ∀ {x} → Ty 3 x → Ty 3 (s1 x)
  ty-s1 dx = ty-I2 (ty-s dx)
  ty-t1 : ∀ {x} → Ty 3 x → Ty 3 (t1 x)
  ty-t1 dx = ty-I2 (ty-t dx)
  ty-s0 : ∀ {x} → Ty 3 x → Ty 3 (s0 x)
  ty-s0 dx = ty-I2 (ty-I1 (ty-s (ty-s dx)))
  ty-t0 : ∀ {x} → Ty 3 x → Ty 3 (t0 x)
  ty-t0 dx = ty-I2 (ty-I1 (ty-t (ty-t dx)))

  -- peeling identities
  peel2 : ∀ {a b} → Ty 2 a → Ty 2 b → idT 2 a ≐ idT 2 b → a ≐ b
  peel2 da db e = ! (s-I2 da) ∙ (≐-s e ∙ s-I2 db)
  peel1 : ∀ {a b} → Ty 1 a → Ty 1 b → idT 1 a ≐ idT 1 b → a ≐ b
  peel1 da db e = ! (s-I1 da) ∙ (≐-s e ∙ s-I1 db)

  -- composability along 1 and along 0, unraised
  g1 : ∀ {x y} → Ty 3 x → Ty 3 y → t1 x ≐ s1 y → tF 3 x ≐ sF 3 y
  g1 dx dy e = peel2 (ty-t dx) (ty-s dy) e
  g0 : ∀ {x y} → Ty 3 x → Ty 3 y → t0 x ≐ s0 y → tF 2 (tF 3 x) ≐ sF 2 (sF 3 y)
  g0 dx dy e = peel1 (ty-t (ty-t dx)) (ty-s (ty-s dy)) (peel2 (ty-I1 (ty-t (ty-t dx))) (ty-I1 (ty-s (ty-s dy))) e)

  -- the horizontal composite
  hT : FTm → FTm → FTm
  hT x y = comp 3 (rgt 2 3 x (sF 3 y)) (lft 2 3 (tF 3 x) y)

  module _ {x y} (dx : Ty 3 x) (dy : Ty 3 y) (e : tF 2 (tF 3 x) ≐ sF 2 (sF 3 y)) where
    dR : Ty 3 (rgt 2 3 x (sF 3 y))
    dR = ty-R dx (ty-s dy) e
    dL : Ty 3 (lft 2 3 (tF 3 x) y)
    dL = ty-L (ty-t dx) dy e
    gh : tF 3 (rgt 2 3 x (sF 3 y)) ≐ sF 3 (lft 2 3 (tF 3 x) y)
    gh = t-R dx (ty-s dy) e ∙ ! (s-L (ty-t dx) dy e)
    ty-h : Ty 3 (hT x y)
    ty-h = ty-C3 dR dL gh
    -- faces of hT
    s3-h : sF 3 (hT x y) ≐ comp 2 (sF 3 x) (sF 3 y)
    s3-h = s-C3 dR dL gh ∙ s-R dx (ty-s dy) e
    t3-h : tF 3 (hT x y) ≐ comp 2 (tF 3 x) (tF 3 y)
    t3-h = t-C3 dR dL gh ∙ t-L (ty-t dx) dy e
    -- the 1-dimensional composability of the faces
    e-s : tF 2 (sF 3 x) ≐ sF 2 (sF 3 y)
    e-s = G-t dx ∙ e
    e-t : tF 2 (tF 3 x) ≐ sF 2 (tF 3 y)
    e-t = e ∙ G-s dy
    ty-cs : Ty 2 (comp 2 (sF 3 x) (sF 3 y))
    ty-cs = ty-C2 (ty-s dx) (ty-s dy) e-s
    ty-ct : Ty 2 (comp 2 (tF 3 x) (tF 3 y))
    ty-ct = ty-C2 (ty-t dx) (ty-t dy) e-t

  -- congruences with the second guard derived from the first
  cC3 : ∀ {x x′ y y′} → Ty 3 x → Ty 3 y → (g : tF 3 x ≐ sF 3 y) → Ty 3 x′ → Ty 3 y′ →
        x ≐ x′ → y ≐ y′ → comp 3 x y ≐ comp 3 x′ y′
  cC3 dx dy g dx′ dy′ ex ey = cong-C3 dx dy g dx′ dy′ (! (≐-t ex) ∙ (g ∙ ≐-s ey)) ex ey
  gC3 : ∀ {x x′ y y′} → tF 3 x ≐ sF 3 y → x ≐ x′ → y ≐ y′ → tF 3 x′ ≐ sF 3 y′
  gC3 g ex ey = ! (≐-t ex) ∙ (g ∙ ≐-s ey)
  cL : ∀ {l l′ f f′} → Ty 2 l → Ty 3 f → (g : tF 2 l ≐ sF 2 (sF 3 f)) → Ty 2 l′ → Ty 3 f′ →
       l ≐ l′ → f ≐ f′ → lft 2 3 l f ≐ lft 2 3 l′ f′
  cL dl df g dl′ df′ el ef = cong-L dl df g dl′ df′ (! (≐-t el) ∙ (g ∙ ≐-s (≐-s ef))) el ef
  gL : ∀ {l l′ f f′} → tF 2 l ≐ sF 2 (sF 3 f) → l ≐ l′ → f ≐ f′ → tF 2 l′ ≐ sF 2 (sF 3 f′)
  gL g el ef = ! (≐-t el) ∙ (g ∙ ≐-s (≐-s ef))
  cR : ∀ {f f′ r r′} → Ty 3 f → Ty 2 r → (g : tF 2 (tF 3 f) ≐ sF 2 r) → Ty 3 f′ → Ty 2 r′ →
       f ≐ f′ → r ≐ r′ → rgt 2 3 f r ≐ rgt 2 3 f′ r′
  cR df dr g df′ dr′ ef er = cong-R df dr g df′ dr′ (! (≐-t (≐-t ef)) ∙ (g ∙ ≐-s er)) ef er
  gR : ∀ {f f′ r r′} → tF 2 (tF 3 f) ≐ sF 2 r → f ≐ f′ → r ≐ r′ → tF 2 (tF 3 f′) ≐ sF 2 r′
  gR g ef er = ! (≐-t (≐-t ef)) ∙ (g ∙ ≐-s er)

  rf : ∀ {x d} → Ty d x → x ≐ x
  rf dx = ≐-refl (fst dx)

  -- composite of two equal identities
  idid : ∀ {c} → Ty 2 c → comp 3 (idT 2 c) (idT 2 c) ≐ idT 2 c
  idid dc = cC3 (ty-I2 dc) (ty-I2 dc) (t-I2 dc ∙ ! (s-I2 dc)) (ty-I2 (ty-s (ty-I2 dc))) (ty-I2 dc)
               (cong-I2 dc (ty-s (ty-I2 dc)) (! (s-I2 dc))) (rf (ty-I2 dc))
            ∙ C3-ul (ty-I2 dc)

  -- whiskering by an identity, through hT
  hT-idR : ∀ {x c} → Ty 3 x → Ty 2 c → (e : tF 2 (tF 3 x) ≐ sF 2 c) → hT x (idT 2 c) ≐ rgt 2 3 x c
  hT-idR {x} {c} dx dc e =
    cC3 (dR dx dI e′) (dL dx dI e′) (gh dx dI e′) dRc (ty-I2 dCc)
        (cR dx (ty-s dI) e′ dx dc (rf dx) (s-I2 dc))
        (L-id (ty-t dx) dc e)
    ∙ (cC3 dRc (ty-I2 dCc) gRI dRc (ty-I2 (ty-t dRc)) (rf dRc) (cong-I2 dCc (ty-t dRc) (! (t-R dx dc e)))
    ∙ C3-ur dRc)
    where
    dI = ty-I2 dc
    e′ : tF 2 (tF 3 x) ≐ sF 2 (sF 3 (idT 2 c))
    e′ = e ∙ ! (≐-s (s-I2 dc))
    dRc = ty-R dx dc e
    dCc = ty-C2 (ty-t dx) dc e
    gRI : tF 3 (rgt 2 3 x c) ≐ sF 3 (idT 2 (comp 2 (tF 3 x) c))
    gRI = t-R dx dc e ∙ ! (s-I2 dCc)

  hT-idL : ∀ {c y} → Ty 2 c → Ty 3 y → (e : tF 2 c ≐ sF 2 (sF 3 y)) → hT (idT 2 c) y ≐ lft 2 3 c y
  hT-idL {c} {y} dc dy e =
    cC3 (dR dI dy e′) (dL dI dy e′) (gh dI dy e′) (ty-I2 dCc) dLc
        (R-id (ty-s dy) dc e)
        (cL (ty-t dI) dy e′ dc dy (t-I2 dc) (rf dy))
    ∙ (cC3 (ty-I2 dCc) dLc gIL (ty-I2 (ty-s dLc)) dLc (cong-I2 dCc (ty-s dLc) (! (s-L dc dy e))) (rf dLc)
    ∙ C3-ul dLc)
    where
    dI = ty-I2 dc
    e′ : tF 2 (tF 3 (idT 2 c)) ≐ sF 2 (sF 3 y)
    e′ = ≐-t (t-I2 dc) ∙ e
    dLc = ty-L dc dy e
    dCc = ty-C2 dc (ty-s dy) e
    gIL : tF 3 (idT 2 (comp 2 c (sF 3 y))) ≐ sF 3 (lft 2 3 c y)
    gIL = t-I2 dCc ∙ ! (s-L dc dy e)

  ----------------------------------------------------------------------
  -- the faces, raised

  Cell : Set
  Cell = Σ FTm (Ty 3)

  srcC tgtC : Nat → Cell → Cell
  srcC zero          (x , dx) = s0 x , ty-s0 dx
  srcC (suc zero)    (x , dx) = s1 x , ty-s1 dx
  srcC (suc (suc n)) c        = c
  tgtC zero          (x , dx) = t0 x , ty-t0 dx
  tgtC (suc zero)    (x , dx) = t1 x , ty-t1 dx
  tgtC (suc (suc n)) c        = c

  _≈_ : Cell → Cell → Set
  (x , _) ≈ (y , _) = x ≐ y

  -- raising equalities
  up2 : ∀ {a b} → Ty 2 a → Ty 2 b → a ≐ b → idT 2 a ≐ idT 2 b
  up2 = cong-I2
  up1 : ∀ {a b} → Ty 1 a → Ty 1 b → a ≐ b → idT 2 (idT 1 a) ≐ idT 2 (idT 1 b)
  up1 da db e = cong-I2 (ty-I1 da) (ty-I1 db) (cong-I1 da db e)

  ----------------------------------------------------------------------
  -- globular laws

  private
    f-s0 : ∀ {x} → Ty 3 x → Ty 1 (sF 2 (sF 3 x))
    f-s0 dx = ty-s (ty-s dx)
    f-t0 : ∀ {x} → Ty 3 x → Ty 1 (tF 2 (tF 3 x))
    f-t0 dx = ty-t (ty-t dx)

  ss< : ∀ {m n} (c : Cell) → m < n → n < 2 → srcC m (srcC n c) ≈ srcC m c
  ss< {zero} {suc zero} (x , dx) _ _ = up1 (ty-s (ty-s (ty-s1 dx))) (f-s0 dx) (≐-s (s-I2 (ty-s dx)))
  ss< {suc m} {suc zero} c (s≤s ()) _
  ss< {m} {suc (suc n)} c _ (s≤s (s≤s ()))
  ss< {_} {zero} c () _

  st< : ∀ {m n} (c : Cell) → m < n → n < 2 → srcC m (tgtC n c) ≈ srcC m c
  st< {zero} {suc zero} (x , dx) _ _ = up1 (ty-s (ty-s (ty-t1 dx))) (f-s0 dx) (≐-s (s-I2 (ty-t dx)) ∙ ! (G-s dx))
  st< {suc m} {suc zero} c (s≤s ()) _
  st< {m} {suc (suc n)} c _ (s≤s (s≤s ()))
  st< {_} {zero} c () _

  ts< : ∀ {m n} (c : Cell) → m < n → n < 2 → tgtC m (srcC n c) ≈ tgtC m c
  ts< {zero} {suc zero} (x , dx) _ _ = up1 (ty-t (ty-t (ty-s1 dx))) (f-t0 dx) (≐-t (t-I2 (ty-s dx)) ∙ G-t dx)
  ts< {suc m} {suc zero} c (s≤s ()) _
  ts< {m} {suc (suc n)} c _ (s≤s (s≤s ()))
  ts< {_} {zero} c () _

  tt< : ∀ {m n} (c : Cell) → m < n → n < 2 → tgtC m (tgtC n c) ≈ tgtC m c
  tt< {zero} {suc zero} (x , dx) _ _ = up1 (ty-t (ty-t (ty-t1 dx))) (f-t0 dx) (≐-t (t-I2 (ty-t dx)))
  tt< {suc m} {suc zero} c (s≤s ()) _
  tt< {m} {suc (suc n)} c _ (s≤s (s≤s ()))
  tt< {_} {zero} c () _

  -- faces of the raised 0-faces
  private
    s3-s0 : ∀ {x} → Ty 3 x → sF 3 (s0 x) ≐ idT 1 (sF 2 (sF 3 x))
    s3-s0 dx = s-I2 (ty-I1 (f-s0 dx))
    t3-s0 : ∀ {x} → Ty 3 x → tF 3 (s0 x) ≐ idT 1 (sF 2 (sF 3 x))
    t3-s0 dx = t-I2 (ty-I1 (f-s0 dx))
    s3-t0 : ∀ {x} → Ty 3 x → sF 3 (t0 x) ≐ idT 1 (tF 2 (tF 3 x))
    s3-t0 dx = s-I2 (ty-I1 (f-t0 dx))
    t3-t0 : ∀ {x} → Ty 3 x → tF 3 (t0 x) ≐ idT 1 (tF 2 (tF 3 x))
    t3-t0 dx = t-I2 (ty-I1 (f-t0 dx))

  ss≥ : ∀ {m n} (c : Cell) → n ≤ m → m < 2 → srcC m (srcC n c) ≈ srcC n c
  ss≥ {zero} {zero} (x , dx) _ _ = up1 (ty-s (ty-s (ty-s0 dx))) (f-s0 dx) (≐-s (s3-s0 dx) ∙ s-I1 (f-s0 dx))
  ss≥ {suc zero} {zero} (x , dx) _ _ = up2 (ty-s (ty-s0 dx)) (ty-I1 (f-s0 dx)) (s3-s0 dx)
  ss≥ {suc zero} {suc zero} (x , dx) _ _ = up2 (ty-s (ty-s1 dx)) (ty-s dx) (s-I2 (ty-s dx))
  ss≥ {suc zero} {suc (suc n)} c (s≤s ()) _
  ss≥ {suc (suc m)} c _ (s≤s (s≤s ()))
  ss≥ {zero} {suc n} c () _

  ts≥ : ∀ {m n} (c : Cell) → n ≤ m → m < 2 → tgtC m (srcC n c) ≈ srcC n c
  ts≥ {zero} {zero} (x , dx) _ _ = up1 (ty-t (ty-t (ty-s0 dx))) (f-s0 dx) (≐-t (t3-s0 dx) ∙ t-I1 (f-s0 dx))
  ts≥ {suc zero} {zero} (x , dx) _ _ = up2 (ty-t (ty-s0 dx)) (ty-I1 (f-s0 dx)) (t3-s0 dx)
  ts≥ {suc zero} {suc zero} (x , dx) _ _ = up2 (ty-t (ty-s1 dx)) (ty-s dx) (t-I2 (ty-s dx))
  ts≥ {suc zero} {suc (suc n)} c (s≤s ()) _
  ts≥ {suc (suc m)} c _ (s≤s (s≤s ()))
  ts≥ {zero} {suc n} c () _

  st≥ : ∀ {m n} (c : Cell) → n ≤ m → m < 2 → srcC m (tgtC n c) ≈ tgtC n c
  st≥ {zero} {zero} (x , dx) _ _ = up1 (ty-s (ty-s (ty-t0 dx))) (f-t0 dx) (≐-s (s3-t0 dx) ∙ s-I1 (f-t0 dx))
  st≥ {suc zero} {zero} (x , dx) _ _ = up2 (ty-s (ty-t0 dx)) (ty-I1 (f-t0 dx)) (s3-t0 dx)
  st≥ {suc zero} {suc zero} (x , dx) _ _ = up2 (ty-s (ty-t1 dx)) (ty-t dx) (s-I2 (ty-t dx))
  st≥ {suc zero} {suc (suc n)} c (s≤s ()) _
  st≥ {suc (suc m)} c _ (s≤s (s≤s ()))
  st≥ {zero} {suc n} c () _

  tt≥ : ∀ {m n} (c : Cell) → n ≤ m → m < 2 → tgtC m (tgtC n c) ≈ tgtC n c
  tt≥ {zero} {zero} (x , dx) _ _ = up1 (ty-t (ty-t (ty-t0 dx))) (f-t0 dx) (≐-t (t3-t0 dx) ∙ t-I1 (f-t0 dx))
  tt≥ {suc zero} {zero} (x , dx) _ _ = up2 (ty-t (ty-t0 dx)) (ty-I1 (f-t0 dx)) (t3-t0 dx)
  tt≥ {suc zero} {suc zero} (x , dx) _ _ = up2 (ty-t (ty-t1 dx)) (ty-t dx) (t-I2 (ty-t dx))
  tt≥ {suc zero} {suc (suc n)} c (s≤s ()) _
  tt≥ {suc (suc m)} c _ (s≤s (s≤s ()))
  tt≥ {zero} {suc n} c () _

  scong : ∀ n {c c′} → n < 2 → c ≈ c′ → srcC n c ≈ srcC n c′
  scong zero {x , dx} {y , dy} _ e = up1 (f-s0 dx) (f-s0 dy) (≐-s (≐-s e))
  scong (suc zero) {x , dx} {y , dy} _ e = up2 (ty-s dx) (ty-s dy) (≐-s e)
  scong (suc (suc n)) (s≤s (s≤s ())) e

  tcong : ∀ n {c c′} → n < 2 → c ≈ c′ → tgtC n c ≈ tgtC n c′
  tcong zero {x , dx} {y , dy} _ e = up1 (f-t0 dx) (f-t0 dy) (≐-t (≐-t e))
  tcong (suc zero) {x , dx} {y , dy} _ e = up2 (ty-t dx) (ty-t dy) (≐-t e)
  tcong (suc (suc n)) (s≤s (s≤s ())) e

  ----------------------------------------------------------------------
  -- vertical composition

  c1C : ∀ (c d : Cell) → tgtC 1 c ≈ srcC 1 d → Cell
  c1C (x , dx) (y , dy) p = comp 3 x y , ty-C3 dx dy (g1 dx dy p)

  c1-cong′ : ∀ {c c′ d d′} (p : tgtC 1 c ≈ srcC 1 d) (p′ : tgtC 1 c′ ≈ srcC 1 d′) →
             c ≈ c′ → d ≈ d′ → c1C c d p ≈ c1C c′ d′ p′
  c1-cong′ {x , dx} {x′ , dx′} {y , dy} {y′ , dy′} p p′ ex ey = cC3 dx dy (g1 dx dy p) dx′ dy′ ex ey

  src-c1′ : ∀ c d p → srcC 1 (c1C c d p) ≈ srcC 1 c
  src-c1′ (x , dx) (y , dy) p = up2 (ty-s (ty-C3 dx dy (g1 dx dy p))) (ty-s dx) (s-C3 dx dy (g1 dx dy p))
  tgt-c1′ : ∀ c d p → tgtC 1 (c1C c d p) ≈ tgtC 1 d
  tgt-c1′ (x , dx) (y , dy) p = up2 (ty-t (ty-C3 dx dy (g1 dx dy p))) (ty-t dy) (t-C3 dx dy (g1 dx dy p))
  src0-c1′ : ∀ c d p → srcC 0 (c1C c d p) ≈ srcC 0 c
  src0-c1′ (x , dx) (y , dy) p = up1 (f-s0 (ty-C3 dx dy (g1 dx dy p))) (f-s0 dx) (≐-s (s-C3 dx dy (g1 dx dy p)))
  tgt0-c1′ : ∀ c d p → tgtC 0 (c1C c d p) ≈ tgtC 0 d
  tgt0-c1′ (x , dx) (y , dy) p = up1 (f-t0 (ty-C3 dx dy (g1 dx dy p))) (f-t0 dy) (≐-t (t-C3 dx dy (g1 dx dy p)))
  unit-l1′ : ∀ c p → c1C (srcC 1 c) c p ≈ c
  unit-l1′ (x , dx) p = C3-ul dx
  unit-r1′ : ∀ c p → c1C c (tgtC 1 c) p ≈ c
  unit-r1′ (x , dx) p = C3-ur dx
  assoc1′ : ∀ c d e p q p′ q′ → c1C (c1C c d p) e q ≈ c1C c (c1C d e p′) q′
  assoc1′ (x , dx) (y , dy) (z , dz) p q p′ q′ = C3-assoc dx dy dz (g1 dx dy p) (g1 dy dz p′)

  ----------------------------------------------------------------------
  -- horizontal composition

  hC : ∀ (c d : Cell) → tgtC 0 c ≈ srcC 0 d → Cell
  hC (x , dx) (y , dy) p = hT x y , ty-h dx dy (g0 dx dy p)

  h-cong′ : ∀ {c c′ d d′} (p : tgtC 0 c ≈ srcC 0 d) (p′ : tgtC 0 c′ ≈ srcC 0 d′) →
            c ≈ c′ → d ≈ d′ → hC c d p ≈ hC c′ d′ p′
  h-cong′ {x , dx} {x′ , dx′} {y , dy} {y′ , dy′} p p′ ex ey =
    cC3 (dR dx dy e) (dL dx dy e) (gh dx dy e) (dR dx′ dy′ e′) (dL dx′ dy′ e′)
        (cR dx (ty-s dy) e dx′ (ty-s dy′) ex (≐-s ey))
        (cL (ty-t dx) dy e (ty-t dx′) dy′ (≐-t ex) ey)
    where e = g0 dx dy p ; e′ = g0 dx′ dy′ p′

  src-h′ : ∀ c d p → srcC 0 (hC c d p) ≈ srcC 0 c
  src-h′ (x , dx) (y , dy) p =
    up1 (f-s0 (ty-h dx dy e)) (f-s0 dx) (≐-s (s3-h dx dy e) ∙ s-C2 (ty-s dx) (ty-s dy) (e-s dx dy e))
    where e = g0 dx dy p
  tgt-h′ : ∀ c d p → tgtC 0 (hC c d p) ≈ tgtC 0 d
  tgt-h′ (x , dx) (y , dy) p =
    up1 (f-t0 (ty-h dx dy e)) (f-t0 dy) (≐-t (t3-h dx dy e) ∙ t-C2 (ty-t dx) (ty-t dy) (e-t dx dy e))
    where e = g0 dx dy p

  src1-h′ : ∀ c d p q → srcC 1 (hC c d p) ≈ hC (srcC 1 c) (srcC 1 d) q
  src1-h′ (x , dx) (y , dy) p q =
    up2 (ty-s (ty-h dx dy e)) (ty-cs dx dy e) (s3-h dx dy e)
    ∙ ! (hT-idL (ty-s dx) (ty-s1 dy) eL ∙ L-id (ty-s dx) (ty-s dy) (e-s dx dy e))
    where
    e = g0 dx dy p
    eL : tF 2 (sF 3 x) ≐ sF 2 (sF 3 (idT 2 (sF 3 y)))
    eL = e-s dx dy e ∙ ! (≐-s (s-I2 (ty-s dy)))
  tgt1-h′ : ∀ c d p q → tgtC 1 (hC c d p) ≈ hC (tgtC 1 c) (tgtC 1 d) q
  tgt1-h′ (x , dx) (y , dy) p q =
    up2 (ty-t (ty-h dx dy e)) (ty-ct dx dy e) (t3-h dx dy e)
    ∙ ! (hT-idL (ty-t dx) (ty-t1 dy) eL ∙ L-id (ty-t dx) (ty-t dy) (e-t dx dy e))
    where
    e = g0 dx dy p
    eL : tF 2 (tF 3 x) ≐ sF 2 (sF 3 (idT 2 (tF 3 y)))
    eL = e-t dx dy e ∙ ! (≐-s (s-I2 (ty-t dy)))

  unit-l0′ : ∀ c p → hC (srcC 0 c) c p ≈ c
  unit-l0′ (x , dx) p = hT-idL (ty-I1 (f-s0 dx)) dx (t-I1 (f-s0 dx)) ∙ L-un dx
  unit-r0′ : ∀ c p → hC c (tgtC 0 c) p ≈ c
  unit-r0′ (x , dx) p = hT-idR dx (ty-I1 (f-t0 dx)) (! (s-I1 (f-t0 dx))) ∙ R-un dx

  cC2 : ∀ {x x′ y y′} → Ty 2 x → Ty 2 y → (g : tF 2 x ≐ sF 2 y) → Ty 2 x′ → Ty 2 y′ →
        x ≐ x′ → y ≐ y′ → comp 2 x y ≐ comp 2 x′ y′
  cC2 dx dy g dx′ dy′ ex ey = cong-C2 dx dy g dx′ dy′ (! (≐-t ex) ∙ (g ∙ ≐-s ey)) ex ey

  -- associativity of hT, from the sesquicategory laws (no hypothesis)
  assoc-hT : ∀ {x y z} (dx : Ty 3 x) (dy : Ty 3 y) (dz : Ty 3 z) →
             (exy : tF 2 (tF 3 x) ≐ sF 2 (sF 3 y)) (eyz : tF 2 (tF 3 y) ≐ sF 2 (sF 3 z)) →
             (e1 : tF 2 (tF 3 (hT x y)) ≐ sF 2 (sF 3 z)) (e2 : tF 2 (tF 3 x) ≐ sF 2 (sF 3 (hT y z))) →
             hT (hT x y) z ≐ hT x (hT y z)
  assoc-hT {x} {y} {z} dx dy dz exy eyz e1 e2 = LHS ∙ (C3-assoc dA dB dCc gAB gBC ∙ ! RHS)
    where
    sx = sF 3 x ; sy = sF 3 y ; sz = sF 3 z ; tx = tF 3 x ; ty = tF 3 y
    dsy = ty-s dy ; dsz = ty-s dz ; dtx = ty-t dx ; dty = ty-t dy
    esz : tF 2 sy ≐ sF 2 sz
    esz = e-s dy dz eyz
    dsyz = ty-C2 dsy dsz esz
    etxy : tF 2 tx ≐ sF 2 ty
    etxy = e-t dx dy exy
    dtxy = ty-C2 dtx dty etxy
    -- pieces
    eA : tF 2 tx ≐ sF 2 (comp 2 sy sz)
    eA = exy ∙ ! (s-C2 dsy dsz esz)
    dA = ty-R dx dsyz eA
    dRy = ty-R dy dsz eyz
    eB : tF 2 tx ≐ sF 2 (sF 3 (rgt 2 3 y sz))
    eB = exy ∙ ! (≐-s (s-R dy dsz eyz) ∙ s-C2 dsy dsz esz)
    dB = ty-L dtx dRy eB
    dLy = ty-L dty dz eyz
    eC : tF 2 tx ≐ sF 2 (sF 3 (lft 2 3 ty z))
    eC = exy ∙ ! (≐-s (s-L dty dz eyz) ∙ (s-C2 dty dsz eyz ∙ ! (G-s dy)))
    dCc = ty-L dtx dLy eC
    gAB : tF 3 (rgt 2 3 x (comp 2 sy sz)) ≐ sF 3 (lft 2 3 tx (rgt 2 3 y sz))
    gAB = t-R dx dsyz eA ∙ ! (s-L dtx dRy eB ∙ cC2 dtx (ty-s dRy) (eB) dtx dsyz (rf dtx) (s-R dy dsz eyz))
    gBC : tF 3 (lft 2 3 tx (rgt 2 3 y sz)) ≐ sF 3 (lft 2 3 tx (lft 2 3 ty z))
    gBC = t-L dtx dRy eB ∙ (cC2 dtx (ty-t dRy) (eB ∙ G-s dRy) dtx (ty-s dLy) (rf dtx)
            (t-R dy dsz eyz ∙ ! (s-L dty dz eyz)) ∙ ! (s-L dtx dLy eC))
    -- left side
    dRx = ty-R dx dsy exy
    dLx = ty-L dtx dy exy
    ghx = gh dx dy exy
    dH = ty-h dx dy exy
    eRx : tF 2 (tF 3 (rgt 2 3 x sy)) ≐ sF 2 sz
    eRx = ≐-t (t-R dx dsy exy) ∙ (t-C2 dtx dsy exy ∙ (G-t dy ∙ eyz))
    eLx : tF 2 (tF 3 (lft 2 3 tx y)) ≐ sF 2 sz
    eLx = ≐-t (t-L dtx dy exy) ∙ (t-C2 dtx dty etxy ∙ eyz)
    L1 : rgt 2 3 (hT x y) sz ≐ comp 3 (rgt 2 3 (rgt 2 3 x sy) sz) (rgt 2 3 (lft 2 3 tx y) sz)
    L1 = R-comp dsz dRx dLx eRx ghx
    L2 : rgt 2 3 (rgt 2 3 x sy) sz ≐ rgt 2 3 x (comp 2 sy sz)
    L2 = ! (R-act dsz dsy dx esz exy)
    L3 : rgt 2 3 (lft 2 3 tx y) sz ≐ lft 2 3 tx (rgt 2 3 y sz)
    L3 = LR dtx dy dsz exy eyz
    dRRx = ty-R dRx dsz eRx
    dRLx = ty-R dLx dsz eLx
    gRR : tF 3 (rgt 2 3 (rgt 2 3 x sy) sz) ≐ sF 3 (rgt 2 3 (lft 2 3 tx y) sz)
    gRR = t-R dRx dsz eRx ∙ (cC2 (ty-t dRx) dsz (≐-t (≐-refl (fst (ty-t dRx))) ∙ eRx) (ty-s dLx) dsz ghx (rf dsz) ∙ ! (s-R dLx dsz eLx))
    L4 : lft 2 3 (tF 3 (hT x y)) z ≐ lft 2 3 tx (lft 2 3 ty z)
    L4 = cL (ty-t dH) dz e1 dtxy dz (t3-h dx dy exy) (rf dz) ∙ L-act dtx dty dz etxy eyz
    LHS : hT (hT x y) z ≐ comp 3 (comp 3 (rgt 2 3 x (comp 2 sy sz)) (lft 2 3 tx (rgt 2 3 y sz))) (lft 2 3 tx (lft 2 3 ty z))
    LHS = cC3 (dR dH dz e1) (dL dH dz e1) (gh dH dz e1) (ty-C3 dA dB gAB) dCc
            (L1 ∙ cC3 dRRx dRLx gRR dA dB L2 L3) L4
    -- right side
    dK = ty-h dy dz eyz
    R1 : rgt 2 3 x (sF 3 (hT y z)) ≐ rgt 2 3 x (comp 2 sy sz)
    R1 = cR dx (ty-s dK) e2 dx dsyz (rf dx) (s3-h dy dz eyz)
    R2 : lft 2 3 tx (hT y z) ≐ comp 3 (lft 2 3 tx (rgt 2 3 y sz)) (lft 2 3 tx (lft 2 3 ty z))
    R2 = L-comp dtx dRy dLy eB (gh dy dz eyz)
    RHS : hT x (hT y z) ≐ comp 3 (rgt 2 3 x (comp 2 sy sz)) (comp 3 (lft 2 3 tx (rgt 2 3 y sz)) (lft 2 3 tx (lft 2 3 ty z)))
    RHS = cC3 (dR dx dK e2) (dL dx dK e2) (gh dx dK e2) dA (ty-C3 dB dCc gBC) R1 R2

  -- congruence of hT
  cH : ∀ {x x′ y y′} → Ty 3 x → Ty 3 y → (e : tF 2 (tF 3 x) ≐ sF 2 (sF 3 y)) → Ty 3 x′ → Ty 3 y′ →
       x ≐ x′ → y ≐ y′ → hT x y ≐ hT x′ y′
  cH {x} {x′} {y} {y′} dx dy e dx′ dy′ ex ey =
    cC3 (dR dx dy e) (dL dx dy e) (gh dx dy e) (dR dx′ dy′ e′) (dL dx′ dy′ e′)
        (cR dx (ty-s dy) e dx′ (ty-s dy′) ex (≐-s ey))
        (cL (ty-t dx) dy e (ty-t dx′) dy′ (≐-t ex) ey)
    where e′ = ! (≐-t (≐-t ex)) ∙ (e ∙ ≐-s (≐-s ey))

  -- hT with a cell of dimension ≤ 1 on the left: whiskering
  hT-D1L : ∀ {f y} → Ty 3 f → Ty 3 y → idT 2 (sF 3 f) ≐ f → (e : tF 2 (tF 3 f) ≐ sF 2 (sF 3 y)) →
           hT f y ≐ lft 2 3 (sF 3 f) y
  hT-D1L {f} {y} df dy D e =
    cH df dy e (ty-s1 df) dy (! D) (rf dy) ∙ hT-idL (ty-s df) dy (G-t df ∙ e)
  hT-D1R : ∀ {x f} → Ty 3 x → Ty 3 f → idT 2 (sF 3 f) ≐ f → (e : tF 2 (tF 3 x) ≐ sF 2 (sF 3 f)) →
           hT x f ≐ rgt 2 3 x (sF 3 f)
  hT-D1R {x} {f} dx df D e =
    cH dx df e dx (ty-s1 df) (rf dx) (! D) ∙ hT-idR dx (ty-s df) e

  h-c1-l′ : ∀ (f c d : Cell) (p : tgtC 1 c ≈ srcC 1 d) → srcC 1 f ≈ f → ∀ q q₁ q₂ r →
            hC f (c1C c d p) q ≈ c1C (hC f c q₁) (hC f d q₂) r
  h-c1-l′ (f , df) (x , dx) (y , dy) p D q q₁ q₂ r =
    hT-D1L df dxy D e ∙ (L-comp (ty-s df) dx dy (G-t df ∙ e1) gxy
    ∙ ! (cC3 (ty-h df dx e1) (ty-h df dy e2) (g1 (ty-h df dx e1) (ty-h df dy e2) r)
             (ty-L (ty-s df) dx (G-t df ∙ e1)) (ty-L (ty-s df) dy (G-t df ∙ e2))
             (hT-D1L df dx D e1) (hT-D1L df dy D e2)))
    where
    gxy = g1 dx dy p
    dxy = ty-C3 dx dy gxy
    e = g0 df dxy q ; e1 = g0 df dx q₁ ; e2 = g0 df dy q₂

  h-c1-r′ : ∀ (c d f : Cell) (p : tgtC 1 c ≈ srcC 1 d) → srcC 1 f ≈ f → ∀ q q₁ q₂ r →
            hC (c1C c d p) f q ≈ c1C (hC c f q₁) (hC d f q₂) r
  h-c1-r′ (x , dx) (y , dy) (f , df) p D q q₁ q₂ r =
    hT-D1R dxy df D e ∙ (R-comp (ty-s df) dx dy e1 gxy
    ∙ ! (cC3 (ty-h dx df e1) (ty-h dy df e2) (g1 (ty-h dx df e1) (ty-h dy df e2) r)
             (ty-R dx (ty-s df) e1) (ty-R dy (ty-s df) e2)
             (hT-D1R dx df D e1) (hT-D1R dy df D e2)))
    where
    gxy = g1 dx dy p
    dxy = ty-C3 dx dy gxy
    e = g0 dxy df q ; e1 = g0 dx df q₁ ; e2 = g0 dy df q₂

  interchange′ : ∀ (c d : Cell) q₁ q₂ q₃ q₄ r r′ →
                 c1C (hC c (srcC 1 d) q₁) (hC (tgtC 1 c) d q₂) r ≈ c1C (hC (srcC 1 c) d q₃) (hC c (tgtC 1 d) q₄) r′
  interchange′ (x , dx) (y , dy) q₁ q₂ q₃ q₄ r r′ =
    cC3 (ty-h dx (ty-s1 dy) e1) (ty-h (ty-t1 dx) dy e2) (g1 (ty-h dx (ty-s1 dy) e1) (ty-h (ty-t1 dx) dy e2) r)
        dRs dLt
        (hT-idR dx (ty-s dy) e) (hT-idL (ty-t dx) dy e)
    ∙ (! (iota-eq dx dy e)
    ∙ ! (cC3 (ty-h (ty-s1 dx) dy e3) (ty-h dx (ty-t1 dy) e4) (g1 (ty-h (ty-s1 dx) dy e3) (ty-h dx (ty-t1 dy) e4) r′)
             dLs dRt
             (hT-idL (ty-s dx) dy (G-t dx ∙ e)) (hT-idR dx (ty-t dy) (e ∙ G-s dy))))
    where
    e1 = g0 dx (ty-s1 dy) q₁ ; e2 = g0 (ty-t1 dx) dy q₂ ; e3 = g0 (ty-s1 dx) dy q₃ ; e4 = g0 dx (ty-t1 dy) q₄
    e : tF 2 (tF 3 x) ≐ sF 2 (sF 3 y)
    e = e1 ∙ ≐-s (s-I2 (ty-s dy))
    dRs = ty-R dx (ty-s dy) e
    dLt = ty-L (ty-t dx) dy e
    dLs = ty-L (ty-s dx) dy (G-t dx ∙ e)
    dRt = ty-R dx (ty-t dy) (e ∙ G-s dy)

  ----------------------------------------------------------------------
  -- the sesquicategory

  homS : Sesq2≈
  homS = record
    { C = Cell ; _≈_ = _≈_
    ; ≈-refl = λ {c} → rf (snd c) ; ≈-sym = ! ; ≈-trans = _∙_
    ; src = srcC ; tgt = tgtC
    ; src-cong = scong ; tgt-cong = tcong
    ; src-src-< = ss< ; src-tgt-< = st< ; tgt-src-< = ts< ; tgt-tgt-< = tt<
    ; src-src-≥ = ss≥ ; tgt-src-≥ = ts≥ ; src-tgt-≥ = st≥ ; tgt-tgt-≥ = tt≥
    ; c1 = c1C ; c1-cong = λ {c} {c′} {d} {d′} → c1-cong′ {c} {c′} {d} {d′}
    ; src-c1 = src-c1′ ; tgt-c1 = tgt-c1′ ; src0-c1 = src0-c1′ ; tgt0-c1 = tgt0-c1′
    ; unit-l1 = unit-l1′ ; unit-r1 = unit-r1′ ; assoc1 = assoc1′
    ; h = hC
    ; h-cong = λ {c} {c′} {d} {d′} _ → h-cong′ {c} {c′} {d} {d′}
    ; src-h = λ c d p _ → src-h′ c d p
    ; tgt-h = λ c d p _ → tgt-h′ c d p
    ; src1-h = λ c d p _ → src1-h′ c d p
    ; tgt1-h = λ c d p _ → tgt1-h′ c d p
    ; unit-l0 = unit-l0′ ; unit-r0 = unit-r0′
    ; assoc0 = λ { (x , dx) (y , dy) (z , dz) _ p q p′ q′ →
                   assoc-hT dx dy dz (g0 dx dy p) (g0 dy dz p′) (g0 (ty-h dx dy (g0 dx dy p)) dz q) (g0 dx (ty-h dy dz (g0 dy dz p′)) q′) }
    ; h-c1-l = h-c1-l′ ; h-c1-r = h-c1-r′
    ; interchange = interchange′
    }

  -- the strict 2-category and the setoid ω-category of cells ≤ 3
  hom2 : CatT≈ 2
  hom2 = Sesqui2.Derived.toCat homS

  homω : ωCat≈
  homω = TruncCat.ToOmega.toω hom2

------------------------------------------------------------------------
-- The instance: V through degree 4 with ι trivialized (here with r, t,
-- ι trivialized, as in CaTTExp.Uniform.Gray3).

module Instance (GS : GenSet) where
  P : Pres
  P = Gray3.P4
  hs : HasSesqui P
  hs = withEqs-sesqui presP4ω _ presP4ω-sesqui

  open Free P GS
  open Laws P hs GS
  open InnerTrivial.Faces presP4ω Gray3.In4 GS presP4ω-sesqui Gray3.in4-op Gray3.in4-ns

  -- ι trivialized: its two faces agree
  iota-eq : ∀ {x y} → Ty 3 x → Ty 3 y → tF 2 (tF 3 x) ≐ sF 2 (sF 3 y) →
            comp 3 (lft 2 3 (sF 3 x) y) (rgt 2 3 x (tF 3 y)) ≐ comp 3 (rgt 2 3 x (sF 3 y)) (lft 2 3 (tF 3 x) y)
  iota-eq {x} {y} dx dy e =
    faces-agree {σ = σ2 "x0" x "x1" y} {m = 3} (there (there here))
      (λ { here → dx ; (there here) → dy }) (λ { here → e }) refl
      (fst dsrc) (snd dsrc)
    where
    eL = ≐-trans (G-t dx) e
    eR = ≐-trans e (G-s dy)
    dsrc = ty-C3 (ty-L (ty-s dx) dy eL) (ty-R dx (ty-t dy) eR)
                 (≐-trans (t-L (ty-s dx) dy eL) (≐-sym (s-R dx (ty-t dy) eR)))

  open Hom P hs GS iota-eq public
