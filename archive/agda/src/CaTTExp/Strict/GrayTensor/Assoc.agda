------------------------------------------------------------------------
-- The associator of the Gray tensor of shapes (ledger E16,
-- increment 2).
--
-- α : (S ⊗ T) ⊗ U → S ⊗ (T ⊗ U) sends the generator (k ⊗ l) ⊗ m to
-- k ⊗ (l ⊗ m). On chains it undoes the layout of (S ⊗ T) ⊗ U into a
-- three-index array and lays it out again as S ⊗ (T ⊗ U) (`α`). On a
-- product of chains,
--     α ((u ⊗ v) ⊗ w) = u ⊗ (v ⊗ w)                     (`α-tri`).
-- `α-∂`: α commutes with ∂⁺ and with ∂⁻ on every generator, so with ∂⁺
-- and ∂⁻ on all chains (Steiner 2004 §7: the tensor of complexes is
-- associative): both sides expand by the Leibniz rule into three
-- terms, (∂k)⊗l⊗m, k⊗(∂l)⊗m and k⊗l⊗(∂m), and the sign of the last is
-- that of deg k + deg l on the left and of deg l after deg k on the
-- right, which agree (`sg-+`).
-- `assocM S T U : ShapeMap ((S ⊗S T) ⊗S U) (S ⊗S (T ⊗S U))` is α as a
-- map of shapes: its matrix is α on the unit chains, and ChainQ, DegQ,
-- AugQ hold. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Assoc where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.Generation using (Hyp)
open import CaTTExp.Strict.BasisCheck using (mapV; zipV; at-zip; at-map; lin-⊙; deg-at)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.NuMap using (module LinHom)
open import CaTTExp.Strict.Cylinder using (even; even-suc; units; lin-units; lin-hom; at-units)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.GrayTensor.Layout
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)

------------------------------------------------------------------------
-- Small lemmas.

private
  not-not : ∀ b → not (not b) ≡ b
  not-not true  = refl
  not-not false = refl

  sg-flip : ∀ b α → sg (not b) α ≡ sg b (not α)
  sg-flip true  α = refl
  sg-flip false α = sym (not-not α)

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

lin-unit : ∀ {P m} i → i < m → (vs : Vec (Vec Nat P) m) → lin (unit {m} i) vs ≡ at 0c vs i
lin-unit {P} {suc m} zero    _       (v ∷ vs) =
  trans (cong₂ _+c_ (trans (+c-comm v 0c) (+c-id v)) (lin-0 vs)) (trans (+c-comm v 0c) (+c-id v))
lin-unit {P} {suc m} (suc i) (s≤s l) (v ∷ vs) = trans (+c-id (lin (unit {m} i) vs)) (lin-unit i l vs)

-- the sign of the last factor
sg-+ : ∀ a b β → sg (even (a + b)) β ≡ sg (even b) (sg (even a) β)
sg-+ zero    b β = refl
sg-+ (suc a) b β =
  trans (cong (λ x → sg x β) (even-suc (a + b)))
    (trans (sg-flip (even (a + b)) β)
      (trans (sg-+ a b (not β))
             (cong (sg (even b)) (trans (sym (sg-flip (even a) β)) (cong (λ x → sg x β) (sym (even-suc a)))))))

-- a unit vector is supported at its own degree
unit-sup : ∀ {m} (gs : Vec Nat m) k → Sup (λ g → g ≡ at 0 gs k) gs (unit {m} k)
unit-sup {zero}  []       k       i       = inj₁ refl
unit-sup {suc m} (g ∷ gs) zero    zero    = inj₂ refl
unit-sup {suc m} (g ∷ gs) zero    (suc i) = inj₁ (z {m} i)
  where
  z : ∀ {m} i → at 0 (0c {m}) i ≡ 0
  z {zero}  i       = refl
  z {suc m} zero    = refl
  z {suc m} (suc i) = z {m} i
unit-sup {suc m} (g ∷ gs) (suc k) zero    = inj₁ refl
unit-sup {suc m} (g ∷ gs) (suc k) (suc i) = unit-sup gs k i

augm-unit : ∀ {m} (gs : Vec Nat m) k → k < m → augm gs (unit k) ≡ (if at 0 gs k ==ℕ 0 then 1 else 0)
augm-unit (g ∷ gs) zero    _       = trans (cong ((if g ==ℕ 0 then 1 else 0) +_) (a0 gs)) (r0 (if g ==ℕ 0 then 1 else 0))
  where
  a0 : ∀ {m} (gs : Vec Nat m) → augm gs 0c ≡ 0
  a0 []       = refl
  a0 (g ∷ gs) with g ==ℕ 0
  ... | true  = a0 gs
  ... | false = a0 gs
  r0 : ∀ n → n + 0 ≡ n
  r0 zero    = refl
  r0 (suc n) = cong suc (r0 n)
augm-unit (g ∷ gs) (suc k) (s≤s l) = trans (cong (_+ augm gs (unit k)) (if0 (g ==ℕ 0))) (augm-unit gs k l)
  where
  if0 : ∀ b → (if b then 0 else 0) ≡ 0
  if0 true  = refl
  if0 false = refl

-- an outer product of supported vectors is supported
supM-out : ∀ {N M} (gK : Vec Nat N) (gL : Vec Nat M) a b (f : Vec Nat N) (x : Vec Nat M) →
           Sup (λ g → g ≡ a) gK f → Sup (λ h → h ≡ b) gL x → SupM gK gL (a + b) (outer f x)
supM-out gK gL a b f x sf sx k =
  subst (Sup P gL) (sym (at-map (λ c → c ⊙ x) 0 0c refl f k)) (go (sf k))
  where
  P = λ h → at 0 gK k + h ≡ a + b
  go : at 0 f k ≡ 0 ⊎ at 0 gK k ≡ a → Sup P gL (at 0 f k ⊙ x)
  go (inj₁ z) = subst (λ c → Sup P gL (c ⊙ x)) (sym z) (sup-0 P gL)
  go (inj₂ e) = sup-⊙ P gL x (at 0 f k) (λ i → hd i (sx i))
    where
    hd : ∀ i → at 0 x i ≡ 0 ⊎ at 0 gL i ≡ b → at 0 x i ≡ 0 ⊎ P (at 0 gL i)
    hd i (inj₁ z) = inj₁ z
    hd i (inj₂ e′) = inj₂ (cong₂ _+_ e e′)

-- ∂ of a product with a unit vector on the left (the Leibniz rule)
module DUnit {N M : Nat} (B : Basis N) (C : Basis M) where
  open Tensor B C

  D-unit : ∀ β k (v : Vec Nat M) → k < N →
           D β (outer (unit {N} k) v) ≡ outer (lin (unit k) (bK β)) v +m outer (unit k) (lin v (bL (sg (even (at 0 (Basis.gdeg B) k)) β)))
  D-unit β k v kN =
    cong₂ _+m_ (osum-outer (bK β) (unit k) v)
      (trans (outer-row (Basis.gdeg B) bL β (unit k) v (not (even (at 0 (Basis.gdeg B) k))) par)
             (cong (λ s → outer (unit k) (lin v (bL s))) (trans (sg-flip (even (at 0 (Basis.gdeg B) k)) (not β)) (cong (sg (even (at 0 (Basis.gdeg B) k))) (not-not β)))))
    where
    par : ∀ k′ → at 0 (unit {N} k) k′ ≡ 0 ⊎ even (at 0 (Basis.gdeg B) k′) ≡ not (not (even (at 0 (Basis.gdeg B) k)))
    par k′ with unit-sup (Basis.gdeg B) k k′
    ... | inj₁ z = inj₁ z
    ... | inj₂ e = inj₂ (trans (cong even e) (sym (not-not _)))

------------------------------------------------------------------------
-- The associator.

module Assoc (S T U : Shape) where
  private
    module S = Shape S
    module T = Shape T
    module U = Shape U
    N = S.N
    M = T.N
    P = U.N
    B = S.B
    C = T.B
    D = U.B
    gB = Basis.gdeg B
    gC = Basis.gdeg C
    gD = Basis.gdeg D
    BC = TensorLay.B⊗ B C
    CD = TensorLay.B⊗ C D
    gBC = TensorLay.gdeg⊗ B C
    gCD = TensorLay.gdeg⊗ C D
    module LBC  = TensorLay B C
    module LCD  = TensorLay C D
    module LL   = TensorLay BC D
    module LR   = TensorLay B CD
    module TBC  = Tensor B C
    module TCD  = Tensor C D
    module TL   = Tensor BC D
    module TR   = Tensor B CD
    HBC = Shape.H (S ⊗S T)
    HCD = Shape.H (T ⊗S U)

  α : Chn ((N * M) * P) → Chn (N * (M * P))
  α c = flatA gB (mapV (flatA gC) (unflatA gB (unflat gBC c)))

  Tr : Vec Nat N → Vec Nat M → Vec Nat P → Chn (N * (M * P))
  Tr u v w = flatA gB (outer u (flatA gC (outer v w)))

  private
    unflat-+ : ∀ {R Q} (gs : Vec Nat R) (a b : Vec Nat (R * Q)) → unflat gs (a +c b) ≡ unflat gs a +m unflat gs b
    unflat-+ gs a b =
      trans (cong (unflat gs) (cong₂ _+c_ (sym (flat-unflat gs a)) (sym (flat-unflat gs b))))
        (trans (cong (unflat gs) (sym (flat-+ gs (unflat gs a) (unflat gs b)))) (unflat-flat gs (unflat gs a +m unflat gs b)))

    mapflat-zip : ∀ {R} (Zs Ws : Vec (Mat M P) R) →
                  mapV (flatA gC) (zipV (zipV _+c_) Zs Ws) ≡ mapV (flatA gC) Zs +m mapV (flatA gC) Ws
    mapflat-zip []       []       = refl
    mapflat-zip (Z ∷ Zs) (W ∷ Ws) =
      cong₂ _∷_ (trans (cong (flatA gC) (sym (+m≡zip Z W))) (flat-+ gC Z W)) (mapflat-zip Zs Ws)

    mapflat-0 : ∀ {R} (Zs : Vec (Mat M P) R) → (∀ i → at 0m Zs i ≡ 0m) → mapV (flatA gC) Zs ≡ 0m
    mapflat-0 []       h = refl
    mapflat-0 (Z ∷ Zs) h = cong₂ _∷_ (trans (cong (flatA gC) (h 0)) (flat-0 gC)) (mapflat-0 Zs (λ i → h (suc i)))

  α-+ : ∀ a b → α (a +c b) ≡ α a +c α b
  α-+ a b =
    trans (cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X)))
                (trans (unflat-+ gBC a b) (+m≡zip (unflat gBC a) (unflat gBC b))))
      (trans (cong (λ Zs → flatA gB (mapV (flatA gC) Zs)) (unflatA-zip _+c_ gB (unflat gBC a) (unflat gBC b)))
        (trans (cong (flatA gB) (mapflat-zip (unflatA gB (unflat gBC a)) (unflatA gB (unflat gBC b))))
               (flat-+ gB _ _)))

  α-0 : α 0c ≡ 0c
  α-0 = trans (cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X)))
                    (trans (cong (unflat gBC) (sym (flat-0 gBC))) (unflat-flat gBC 0m)))
          (trans (cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X))) (sym (flatA-unflatA gB 0m)))
            (trans (cong (λ Zs → flatA gB (mapV (flatA gC) Zs)) (unflatA-flatA gB (unflatA gB 0m)))
              (trans (cong (flatA gB) (mapflat-0 (unflatA gB 0m) z)) (flat-0 gB))))
    where
    z : ∀ i → at 0m (unflatA {M = M} gB (0m {N * M} {P})) i ≡ 0m
    z i = trans (cong (λ X → at 0m X i) (unflat0 gB)) (at0 {N} {gB} i)
      where
      unflat0 : ∀ {R} (gs : Vec Nat R) → unflatA {M = M} gs (0m {R * M} {P}) ≡ mapV (λ _ → 0m) gs
      unflat0 gs = trans (cong (unflatA gs) (sym (fl gs))) (unflatA-flatA gs (mapV (λ _ → 0m) gs))
        where
        rv0m : ∀ b → rv b (0m {M} {P}) ≡ 0m
        rv0m false = refl
        rv0m true  = r M
          where
          r : ∀ m → revV (0m {m} {P}) ≡ 0m
          r zero    = refl
          r (suc m) = trans (cong (λ v → snocV v 0c) (r m)) (sn m)
            where
            sn : ∀ m → snocV (0m {m} {P}) 0c ≡ 0m
            sn zero    = refl
            sn (suc m) = cong (0c ∷_) (sn m)
        ++0m : ∀ m {n} → (0m {m} {P}) ++V (0m {n} {P}) ≡ 0m
        ++0m zero    = refl
        ++0m (suc m) = cong (0c ∷_) (++0m m)
        fl : ∀ {R} (gs : Vec Nat R) → flatA gs (mapV (λ _ → 0m {M} {P}) gs) ≡ 0m
        fl []       = refl
        fl (g ∷ gs) = trans (cong₂ _++V_ (rv0m (odd g)) (fl gs)) (++0m M)
      at0 : ∀ {R} {gs : Vec Nat R} i → at 0m (mapV (λ _ → 0m {M} {P}) gs) i ≡ 0m
      at0 {gs = []}     i       = refl
      at0 {gs = g ∷ gs} zero    = refl
      at0 {gs = g ∷ gs} (suc i) = at0 {gs = gs} i

  -- α on a product of chains
  α-tri : ∀ u v w → α (flatA gBC (outer (flatA gB (outer u v)) w)) ≡ Tr u v w
  α-tri u v w =
    cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X))) (unflat-flat gBC (outer (flatA gB (outer u v)) w))
    ▸ cong (λ X → flatA gB (mapV (flatA gC) (unflatA gB X))) (flatA-map (λ a → a ⊙ w) gB (outer u v))
    ▸ cong (λ Zs → flatA gB (mapV (flatA gC) Zs)) (unflatA-flatA gB (mapV (mapV (λ a → a ⊙ w)) (outer u v)))
    ▸ cong (flatA gB) (rows u)
    where
    _▸_ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
    _▸_ = trans
    infixr 2 _▸_
    rows : ∀ {R} (u : Vec Nat R) → mapV (flatA gC) (mapV (mapV (λ a → a ⊙ w)) (outer u v)) ≡ outer u (flatA gC (outer v w))
    rows []      = refl
    rows (a ∷ u) = cong₂ _∷_ (trans (cong (flatA gC) (sym (outer-⊙ a v w))) (flat-outer-⊙ gC v a w)) (rows u)

  -- Tr is additive in each argument
  Tr-+1 : ∀ u u′ v w → Tr (u +c u′) v w ≡ Tr u v w +c Tr u′ v w
  Tr-+1 u u′ v w = trans (cong (flatA gB) (outer-+l u u′ _)) (flat-+ gB _ _)

  Tr-+2 : ∀ u v v′ w → Tr u (v +c v′) w ≡ Tr u v w +c Tr u v′ w
  Tr-+2 u v v′ w =
    trans (cong (λ x → flatA gB (outer u (flatA gC x))) (outer-+l v v′ w))
      (trans (cong (λ x → flatA gB (outer u x)) (flat-+ gC (outer v w) (outer v′ w)))
        (trans (cong (flatA gB) (outer-+r u _ _)) (flat-+ gB _ _)))

  Tr-+3 : ∀ u v w w′ → Tr u v (w +c w′) ≡ Tr u v w +c Tr u v w′
  Tr-+3 u v w w′ =
    trans (cong (λ x → flatA gB (outer u (flatA gC x))) (outer-+r v w w′))
      (trans (cong (λ x → flatA gB (outer u x)) (flat-+ gC (outer v w) (outer v w′)))
        (trans (cong (flatA gB) (outer-+r u _ _)) (flat-+ gB _ _)))

  ----------------------------------------------------------------------
  -- Generators.

  module Gen3 (i : Nat) (il : i < (N * M) * P) where
    open TensorOrd BC D HBC U.H using () renaming (gen⊗ to genL)
    open TensorOrd B C S.H T.H using () renaming (gen⊗ to genBC)
    q  = fst (genL i il)
    m  = fst (snd (genL i il))
    qN = fst (snd (snd (genL i il)))
    mP = fst (snd (snd (snd (genL i il))))
    flq = fst (snd (snd (snd (snd (genL i il)))))
    gq  = snd (snd (snd (snd (snd (genL i il)))))
    k  = fst (genBC q qN)
    l  = fst (snd (genBC q qN))
    kN = fst (snd (snd (genBC q qN)))
    lM = fst (snd (snd (snd (genBC q qN))))
    flk = fst (snd (snd (snd (snd (genBC q qN)))))
    gk  = snd (snd (snd (snd (snd (genBC q qN)))))

    -- e_i = (e_k ⊗ e_l) ⊗ e_m
    e-i : unit {(N * M) * P} i ≡ flatA gBC (outer (flatA gB (outer (unit {N} k) (unit {M} l))) (unit {P} m))
    e-i = trans (sym flq) (cong (λ x → flatA gBC (outer x (unit m))) (sym flk))

    deg-i : at 0 (LL.gdeg⊗) i ≡ (at 0 gB k + at 0 gC l) + at 0 gD m
    deg-i = trans gq (cong (_+ at 0 gD m) gk)

    α-i : α (unit i) ≡ Tr (unit k) (unit l) (unit m)
    α-i = trans (cong α e-i) (α-tri (unit k) (unit l) (unit m))

  -- α commutes with ∂^β on generators
  bdL : Bool → Vec (Chn ((N * M) * P)) ((N * M) * P)
  bdL β = flatA gBC (LL.fam β)

  bdR : Bool → Vec (Chn (N * (M * P))) (N * (M * P))
  bdR β = flatA gB (LR.fam β)

  α-∂ : ∀ β i → (il : i < (N * M) * P) →
        α (lin (unit i) (bdL β)) ≡ lin (α (unit i)) (bdR β)
  α-∂ β i il = trans lhs (sym rhs)
    where
    open Gen3 i il
    ek = unit {N} k
    el = unit {M} l
    em = unit {P} m
    eq = unit {N * M} q
    a  = lin ek (TBC.bK β)
    b  = lin el (TBC.bL (sg (even (at 0 gB k)) β))
    c  = lin em (TL.bL (sg (even (at 0 gBC q)) β))
    c′ = lin em (TCD.bL (sg (even (at 0 gC l)) (sg (even (at 0 gB k)) β)))

    c≡ : c ≡ c′
    c≡ = cong (λ s → lin em (TCD.bL s)) (trans (cong (λ g → sg (even g) β) gk) (sg-+ (at 0 gB k) (at 0 gC l) β))

    bkL : ∀ β → TL.bK β ≡ flatA gB (LBC.fam β)
    bkL true  = refl
    bkL false = refl

    bkBC : lin eq (TL.bK β) ≡ flatA gB (outer a el +m outer ek b)
    bkBC = trans (cong (lin eq) (bkL β))
             (trans (LBC.d⊗ β eq)
               (trans (cong (λ x → flatA gB (TBC.D β x)) (trans (cong (unflat gB) (sym flk)) (unflat-flat gB (outer ek el))))
                      (cong (flatA gB) (DUnit.D-unit B C β k el kN))))

    lhs : α (lin (unit i) (bdL β)) ≡ Tr a el em +c (Tr ek b em +c Tr ek el c)
    lhs =
      cong α (trans (cong (λ x → lin x (bdL β)) (sym flq)) (LL.d⊗ β _))
      ▸ cong (λ x → α (flatA gBC x)) (trans (cong (TL.D β) (unflat-flat gBC (outer eq em))) (DUnit.D-unit BC D β q em qN))
      ▸ cong α (flat-+ gBC _ _)
      ▸ α-+ _ _
      ▸ cong₂ _+c_ (cong (λ x → α (flatA gBC (outer x em))) bkBC
                    ▸ cong (λ x → α (flatA gBC (outer x em))) (flat-+ gB (outer a el) (outer ek b))
                    ▸ cong (λ x → α (flatA gBC x)) (outer-+l (flatA gB (outer a el)) (flatA gB (outer ek b)) em)
                    ▸ cong α (flat-+ gBC _ _)
                    ▸ α-+ _ _
                    ▸ cong₂ _+c_ (α-tri a el em) (α-tri ek b em))
                   (cong (λ x → α (flatA gBC (outer x c))) (sym flk) ▸ α-tri ek el c)
      ▸ +c-assoc _ _ _
      where
      _▸_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
      _▸_ = trans
      infixr 2 _▸_

    E = flatA gC (outer el em)

    rhs : lin (α (unit i)) (bdR β) ≡ Tr a el em +c (Tr ek b em +c Tr ek el c)
    rhs =
      cong (λ x → lin x (bdR β)) α-i
      ▸ LR.d⊗ β _
      ▸ cong (λ x → flatA gB (TR.D β x)) (unflat-flat gB (outer ek E))
      ▸ cong (flatA gB) (DUnit.D-unit B CD β k E kN)
      ▸ flat-+ gB _ _
      ▸ cong (Tr a el em +c_)
          (cong (λ x → flatA gB (outer ek x)) (bkCD (sg (even (at 0 gB k)) β))
           ▸ cong (λ x → flatA gB (outer ek x)) (flat-+ gC (outer b em) (outer el c′))
           ▸ cong (flatA gB) (outer-+r ek _ _)
           ▸ flat-+ gB _ _
           ▸ cong (λ x → Tr ek b em +c Tr ek el x) (sym c≡))
      where
      _▸_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
      _▸_ = trans
      infixr 2 _▸_
      bkCD : ∀ γ → lin E (TR.bL γ) ≡ flatA gC (outer (lin el (TBC.bL γ)) em +m outer el (lin em (TCD.bL (sg (even (at 0 gC l)) γ))))
      bkCD γ = trans (bk γ) (trans (cong (λ x → flatA gC (TCD.D γ x)) (unflat-flat gC (outer el em)))
                                   (trans (cong (flatA gC) (DUnit.D-unit C D γ l em lM))
                                          (cong (λ F → flatA gC (outer (lin el F) em +m outer el (lin em (TCD.bL (sg (even (at 0 gC l)) γ))))) (bKL γ))))
        where
        bKL : ∀ γ → TCD.bK γ ≡ TBC.bL γ
        bKL true  = refl
        bKL false = refl
        bk : ∀ γ → lin E (TR.bL γ) ≡ flatA gC (TCD.D γ (unflat gC E))
        bk true  = LCD.d⊗ true E
        bk false = LCD.d⊗ false E

  ----------------------------------------------------------------------
  -- The associator as a map of shapes.

  private
    R = N * (M * P)
    Qα : Vec (Chn R) ((N * M) * P)
    Qα = mapV α (units ((N * M) * P))

    linα : ∀ c → lin c Qα ≡ α c
    linα c = trans (lin-hom α α-+ α-0 c (units _)) (cong α (lin-units c))

    Qα-at : ∀ i → i < (N * M) * P → at 0c Qα i ≡ α (unit i)
    Qα-at i l = trans (at-map α 0c 0c α-0 (units _) i) (cong α (at-units _ i l))

  assocM : ShapeMap ((S ⊗S T) ⊗S U) (S ⊗S (T ⊗S U))
  assocM = record { Q = Qα ; ch = ch ; dq = dq ; aq = aq }
    where
    ch : LinHom.ChainQ LL.B⊗ LR.B⊗ Qα
    ch i l =
      trans (cong₂ _+c_ (trans (linα _) (trans (cong α (sym (lin-unit i l (bdL true)))) (α-∂ true i l)))
                        (cong (λ v → lin v (bdR false)) (Qα-at i l)))
        (trans (cong (_+c lin (α (unit i)) (bdR false)) refl)
          (trans (+c-comm _ _)
            (sym (trans (cong₂ _+c_ (trans (linα _) (trans (cong α (sym (lin-unit i l (bdL false)))) (α-∂ false i l)))
                                    (cong (λ v → lin v (bdR true)) (Qα-at i l)))
                        refl))))
    dq : LinHom.DegQ LL.B⊗ LR.B⊗ Qα
    dq i il =
      trans (cong₂ (λ g v → prj g LR.gdeg⊗ v) (trans deg-i (+-assoc (at 0 gB k) (at 0 gC l) (at 0 gD m))) (trans (Qα-at i il) α-i))
        (trans (SupS→prj _ LR.gdeg⊗ _ (LR.supS-flat _ (outer (unit k) (flatA gC (outer (unit l) (unit m)))) supO))
               (sym (trans (Qα-at i il) α-i)))
      where
      open Gen3 i il
      +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
      +-assoc zero    b c = refl
      +-assoc (suc a) b c = cong suc (+-assoc a b c)
      supE : Sup (λ h → h ≡ at 0 gC l + at 0 gD m) gCD (flatA gC (outer (unit l) (unit m)))
      supE = SupS→Sup _ gCD _ (LCD.supS-flat _ (outer (unit l) (unit m))
               (supM-out gC gD _ _ (unit l) (unit m) (unit-sup gC l) (unit-sup gD m)))
      supO : SupM gB gCD (at 0 gB k + (at 0 gC l + at 0 gD m)) (outer (unit k) (flatA gC (outer (unit l) (unit m))))
      supO = supM-out gB gCD _ _ (unit k) _ (unit-sup gB k) supE
    aq : LinHom.AugQ LL.B⊗ LR.B⊗ Qα
    aq i il =
      trans (cong (augm LR.gdeg⊗) (trans (Qα-at i il) α-i))
        (trans (LR.augm-flat (outer (unit k) (flatA gC (outer (unit l) (unit m)))))
          (trans (augM-outer gB gCD (unit k) _)
            (trans (cong₂ _*_ (augm-unit gB k kN) (trans (LCD.augm-flat (outer (unit l) (unit m)))
                                                    (trans (augM-outer gC gD (unit l) (unit m))
                                                           (cong₂ _*_ (augm-unit gC l lM) (augm-unit gD m mP)))))
              (trans (if3 (at 0 gB k) (at 0 gC l) (at 0 gD m)) (cong (λ g → if g ==ℕ 0 then 1 else 0) (sym deg-i))))))
      where
      open Gen3 i il
      if3 : ∀ a b c → (if a ==ℕ 0 then 1 else 0) * ((if b ==ℕ 0 then 1 else 0) * (if c ==ℕ 0 then 1 else 0)) ≡
                      (if (a + b) + c ==ℕ 0 then 1 else 0)
      if3 zero    zero    zero    = refl
      if3 zero    zero    (suc c) = refl
      if3 zero    (suc b) c       = refl
      if3 (suc a) b       c       = refl
