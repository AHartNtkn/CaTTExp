------------------------------------------------------------------------
-- FULL's result types are scoped where the telescope is
-- (BinderLaws.res-sc): every free variable of a result comes from an
-- entry of the telescope, read off by base4/ext7/ext6, and the
-- constructions (composites, intro, the ε/η cylinders, identities and
-- vertical composites of the inverse laws) only combine such terms
-- with bound variables and closed coherences.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Full
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.CylLaws
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.FullScope where

module FullScopeGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : FKind → B) (top? : K → Bool) (topB? : B → Bool) (invH : B → Nat → Bool) where

  open Syntax K B
  open FullConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB? invH
  open CaTTExp.Binder.SyntaxLemmas K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound

  {-# INJECTIVE_FOR_INFERENCE _∧_ #-}

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q

  module CL = CaTTExp.Binder.CylLaws 𝕊c K₁

  ----------------------------------------------------------------------
  -- Scoping: the result type is scoped where the telescope is
  -- (BinderLaws.res-sc). Every free variable of a result comes from an
  -- entry of the telescope.

  open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)

  module Scp (n : Nat) where

    module CS = CL.Scope n K₁-scB

    ifj : ∀ {X : Set} c {x y : X} → (if c then just x else nothing) ≡ just y → T c × (x ≡ y)
    ifj true  refl = tt , refl
    ifj false ()

    -- Helpers at the level of Booleans (scTy? and friends are not
    -- injective, so their arguments are not inferable from types).
    arrA : ∀ A {b} → T (scTy? n A ∧ b) → T (scTy? n A)
    arrA A p = ∧-l {scTy? n A} p
    arrS : ∀ A t {c} → T (scTy? n A ∧ (scTm? n t ∧ c)) → T (scTm? n t)
    arrS A t p = ∧-l {scTm? n t} (∧-r {scTy? n A} p)
    arrT : ∀ A t {c} → T (scTy? n A ∧ (scTm? n t ∧ c)) → T c
    arrT A t p = ∧-r {scTm? n t} (∧-r {scTy? n A} p)
    mkArr : ∀ {a b c} → T a → T b → T c → T (a ∧ b ∧ c)
    mkArr {a} {b} pA pt pu = ∧-i {a} pA (∧-i {b} pt pu)
    snocS : ∀ {a b} → T a → T b → T (a ∧ b)
    snocS {a} p q = ∧-i {a} p q
    ext▸ : ∀ {a b} → T a → T b → T (a ∧ b)
    ext▸ {a} p q = ∧-i {a} p q
    telL : ∀ {a b} → T (a ∧ b) → T a
    telL {a} p = ∧-l {a} p
    telR : ∀ {a b} → T (a ∧ b) → T b
    telR {a} p = ∧-r {a} p
    bndS : ∀ {a} → T a → T (a ∧ true)
    bndS {a} p = ∧-i {a} p tt

    sph-sc : ∀ C → T (scTy? n C) → T (scSub? n (sph C))
    sph-sc ⋆           _ = tt
    sph-sc (arr C s t) p = snocS (snocS (sph-sc C (arrA C p)) (arrS C s p)) (arrT C s p)

    comp-sc : ∀ f C z g → T (scTm? n f) → T (scTy? n C) → T (scTm? n z) → T (scTm? n g) →
              T (scTm? n (comp f C z g))
    comp-sc f C z g pf pC pz pg = snocS (snocS (snocS (sph-sc C pC) pf) pz) pg

    mkOf-sc : ∀ ms A t → T (scTy? n A) → T (scTm? n t) → T (scTm? n (mkOf ms A t))
    mkOf-sc ms A t pA pt = ∧-i {scTel? n (mkTel ms)} tt (snocS (sph-sc A pA) pt)

    idCell-sc : ∀ X A → T (scTm? n X) → T (scTy? n A) → T (scTm? n (idCell X A))
    idCell-sc X A pX pA = snocS (sph-sc A pA) pX

    vcomp-sc : ∀ e E Z e′ → T (scTm? n e) → T (scTy? n E) → T (scTm? n Z) → T (scTm? n e′) →
               T (scTm? n (vcomp e E Z e′))
    vcomp-sc e E Z e′ pe pE pZ pe′ = snocS (snocS (snocS (CS.sph-sc E pE) pe) pZ) pe′

    lawL-sc : ∀ E e e⁻ → T (scTy? n E) → T (scTm? n e) → T (scTm? n e⁻) → T (scTy? n (lawL E e e⁻))
    lawL-sc ⋆           e e⁻ _ _ _ = tt
    lawL-sc (arr A X Y) e e⁻ p pe pe⁻ =
      mkArr (mkArr (arrA A p) (arrS A X p) (arrS A X p))
            (vcomp-sc e (arr A X Y) X e⁻ pe p (arrS A X p) pe⁻) (idCell-sc X A (arrS A X p) (arrA A p))

    lawR-sc : ∀ E e e⁻ → T (scTy? n E) → T (scTm? n e) → T (scTm? n e⁻) → T (scTy? n (lawR E e e⁻))
    lawR-sc ⋆           e e⁻ _ _ _ = tt
    lawR-sc (arr A X Y) e e⁻ p pe pe⁻ =
      mkArr (mkArr (arrA A p) (arrT A X p) (arrT A X p))
            (vcomp-sc e⁻ (arr A Y X) Y e pe⁻ (mkArr (arrA A p) (arrT A X p) (arrS A X p)) (arrT A X p) pe)
            (idCell-sc Y A (arrT A X p) (arrA A p))

    dtyB-sc : ∀ k → T (scTy? n (dtyB k))
    dtyB-sc zero    = tt
    dtyB-sc (suc k) = mkArr (dtyB-sc k) tt tt

    ------------------------------------------------------------------
    -- Reading the telescope.

    scEs : List (List Mark × Ty) → Bool
    scEs []             = true
    scEs ((_ , A) ∷ es) = scTy? n A ∧ scEs es

    scEs-++ : ∀ xs ys → T (scEs xs) → T (scEs ys) → T (scEs (xs ++ ys))
    scEs-++ []             ys _ q = q
    scEs-++ ((_ , A) ∷ xs) ys p q =
      ∧-i {scTy? n A} (∧-l {scTy? n A} p) (scEs-++ xs ys (∧-r {scTy? n A} p) q)

    entries-sc : ∀ Δ → T (scTel? n Δ) → T (scEs (entries Δ))
    entries-sc ε             _ = tt
    entries-sc (Δ ▸[ ms ] A) p =
      scEs-++ (entries Δ) ((ms , A) ∷ []) (entries-sc Δ (telL p)) (∧-i {scTy? n A} (telR {scTel? n Δ} p) tt)

    dropC-sc : ∀ k Δ → T (scTel? n Δ) → T (scTel? n (dropC k Δ))
    dropC-sc zero    Δ             p = p
    dropC-sc (suc k) ε             p = tt
    dropC-sc (suc k) (Δ ▸[ _ ] _) p = dropC-sc k Δ (telL p)

    takeC-sc : ∀ k Δ → T (scTel? n Δ) → T (scTel? n (takeC k Δ))
    takeC-sc k Δ p = dropC-sc (len Δ ∸ k) Δ p

    addAll-sc : ∀ Δ es → T (scTel? n Δ) → T (scEs es) → T (scTel? n (addAll Δ es))
    addAll-sc Δ []              p _ = p
    addAll-sc Δ ((ms , A) ∷ es) p q =
      addAll-sc (Δ ▸[ ms ] A) es (ext▸ p (∧-l {scTy? n A} q)) (∧-r {scTy? n A} q)

    untag-sc : ∀ A {B t} → T (scTy? n A) → untag A ≡ just (B , t) → T (scTy? n B) × T (scTm? n t)
    untag-sc ⋆ _ ()
    untag-sc (arr A t u) p e with t ==Tm u
    untag-sc (arr A t u) p refl | true = arrA A p , arrS A t p
    untag-sc (arr A t u) p () | false

    scB? : Base4 → Bool
    scB? (b4 T₀ L A c _) = scTm? n T₀ ∧ scTm? n L ∧ scTy? n A ∧ scTm? n c

    bT-sc : ∀ b → T (scB? b) → T (scTm? n (Base4.Tob b))
    bT-sc (b4 T₀ L A c _) p = ∧-l {scTm? n T₀} p
    bL-sc : ∀ b → T (scB? b) → T (scTm? n (Base4.Lob b))
    bL-sc (b4 T₀ L A c _) p = ∧-l {scTm? n L} (∧-r {scTm? n T₀} p)
    bA-sc : ∀ b → T (scB? b) → T (scTy? n (Base4.A b))
    bA-sc (b4 T₀ L A c _) p = ∧-l {scTy? n A} (∧-r {scTm? n L} (∧-r {scTm? n T₀} p))
    bc-sc : ∀ b → T (scB? b) → T (scTm? n (Base4.c b))
    bc-sc (b4 T₀ L A c _) p = ∧-r {scTy? n A} (∧-r {scTm? n L} (∧-r {scTm? n T₀} p))

    b4M-sc : ∀ mT mL xA mc ms tT tL tc {b} → untag tT ≡ mT → untag tL ≡ mL → untag tc ≡ mc →
             T (scTy? n tT) → T (scTy? n tL) → T (scTy? n tc) → b4M mT mL xA mc ms ≡ just b → T (scB? b)
    b4M-sc (just (⋆ , T′)) (just (⋆ , L′)) xA (just (A′ , c′)) ms tT tL tc eT eL ec pT pL pc e
      with ifj (isTop T′ ∧ overΓ L′ ∧ (xA ==Ty arr ⋆ T′ L′) ∧ bvTy 0 onlyX A′ ∧ bvTm 0 onlyX c′) e
    ... | _ , refl =
      ∧-i {scTm? n T′} (snd (untag-sc tT pT eT))
        (∧-i {scTm? n L′} (snd (untag-sc tL pL eL))
          (∧-i {scTy? n A′} (fst (untag-sc tc pc ec)) (snd (untag-sc tc pc ec))))
    b4M-sc nothing                    _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    b4M-sc (just (arr _ _ _ , _))     _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    b4M-sc (just (⋆ , _)) nothing                _ _ _ _ _ _ _ _ _ _ _ _ ()
    b4M-sc (just (⋆ , _)) (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ _ ()
    b4M-sc (just (⋆ , _)) (just (⋆ , _))         _ nothing _ _ _ _ _ _ _ _ _ _ ()

    base4E-sc : ∀ es {b} → T (scEs es) → base4E es ≡ just b → T (scB? b)
    base4E-sc (([] , tT) ∷ ([] , tL) ∷ ([] , xA) ∷ (ms , tc) ∷ es) p e =
      b4M-sc (untag tT) (untag tL) xA (untag tc) ms tT tL tc refl refl refl
        (∧-l {scTy? n tT} p) (∧-l {scTy? n tL} (∧-r {scTy? n tT} p))
        (∧-l {scTy? n tc} (∧-r {scTy? n xA} (∧-r {scTy? n tL} (∧-r {scTy? n tT} p)))) e
    base4E-sc [] _ ()
    base4E-sc ((_ ∷ _ , _) ∷ _) _ ()
    base4E-sc (([] , _) ∷ []) _ ()
    base4E-sc (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ ()
    base4E-sc (([] , _) ∷ ([] , _) ∷ []) _ ()
    base4E-sc (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ ()
    base4E-sc (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) _ ()

    base4-sc : ∀ Tel {b} → T (scTel? n Tel) → base4 Tel ≡ just b → T (scB? b)
    base4-sc Tel p e = base4E-sc (entries Tel) (entries-sc Tel p) e

    scX? : Ext → Bool
    scX? (ext b Tb W B h) = scB? b ∧ scTel? n Tb ∧ scTm? n W ∧ scTy? n B ∧ scTm? n h

    mkX : ∀ {a b c d e} → T a → T b → T c → T d → T e → T (a ∧ b ∧ c ∧ d ∧ e)
    mkX {a} {b} {c} {d} pb pTb pW pB ph = ∧-i {a} pb (∧-i {b} pTb (∧-i {c} pW (∧-i {d} pB ph)))

    record ScX (e : Ext) : Set where
      constructor scx
      field
        xTb : T (scTel? n (Ext.Tb e))
        xb  : T (scB? (Ext.b e))
        xW  : T (scTm? n (Ext.W e))
        xB  : T (scTy? n (Ext.Bh e))
        xh  : T (scTm? n (Ext.h e))

    unX : ∀ e → T (scX? e) → ScX e
    unX (ext b Tb W B h) p =
      scx (∧-l {scTel? n Tb} q1) (∧-l {scB? b} p) (∧-l {scTm? n W} q2) (∧-l {scTy? n B} q3)
          (∧-r {scTy? n B} q3)
      where
      q1 = ∧-r {scB? b} p
      q2 = ∧-r {scTel? n Tb} q1
      q3 = ∧-r {scTm? n W} q2

    ext7U-sc : ∀ b Tb mW mh wA πs tW th {e} → untag tW ≡ mW → untag th ≡ mh →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n th) →
               ext7U b Tb mW mh wA πs ≡ just e → T (scX? e)
    ext7U-sc b@(b4 T₀ L A c ms) Tb (just (⋆ , W′)) (just (B′ , h′)) wA πs tW th eW eh pb pTb pW ph e
      with ifj (overΓ W′ ∧ overΓTy B′ ∧ overΓ h′ ∧ (base1 B′ ==Ty arr ⋆ W′ L) ∧
                (wA ==Ty arr ⋆ T₀ W′) ∧ (πs ≈Es premEntries b W′ (baseMaps B′ h′))) e
    ... | _ , refl =
      mkX pb pTb (snd (untag-sc tW pW eW)) (fst (untag-sc th ph eh)) (snd (untag-sc th ph eh))
    ext7U-sc b Tb nothing                  _ _ _ _ _ _ _ _ _ _ _ ()
    ext7U-sc b Tb (just (arr _ _ _ , _))   _ _ _ _ _ _ _ _ _ _ _ ()
    ext7U-sc b Tb (just (⋆ , _)) nothing     _ _ _ _ _ _ _ _ _ _ ()

    ext7M-sc : ∀ b Tb es {e} → T (scB? b) → T (scTel? n Tb) → T (scEs es) →
               ext7M (just b) Tb es ≡ just e → T (scX? e)
    ext7M-sc b Tb ((_ , a1) ∷ (_ , a2) ∷ (_ , a3) ∷ (_ , a4) ∷ ([] , tW) ∷ ([] , th) ∷ ([] , wA) ∷ πs) pb pTb p e =
      ext7U-sc b Tb (untag tW) (untag th) wA πs tW th refl refl pb pTb
        (∧-l {scTy? n tW} p5) (∧-l {scTy? n th} (∧-r {scTy? n tW} p5)) e
      where
      p5 = ∧-r {scTy? n a4} (∧-r {scTy? n a3} (∧-r {scTy? n a2} (∧-r {scTy? n a1} p)))
    ext7M-sc b Tb [] _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ []) _ _ _ ()
    ext7M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()

    ext7-sc : ∀ Tel {e} → T (scTel? n Tel) → ext7 Tel ≡ just e → T (scX? e)
    ext7-sc Tel p e with base4 Tel in eb
    ... | just b = ext7M-sc b (takeC 4 Tel) (entries Tel) (base4-sc Tel p eb) (takeC-sc 4 Tel p) (entries-sc Tel p) e
    ... | nothing with e
    ...   | ()

    ext6U-sc : ∀ b Tb mW mf tW tf {e} → untag tW ≡ mW → untag tf ≡ mf →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n tf) →
               ext6U b Tb mW mf ≡ just e → T (scX? e)
    ext6U-sc b Tb (just (⋆ , W′)) (just (B′ , f′)) tW tf eW ef pb pTb pW pf e
      with ifj (overΓ W′ ∧ overΓTy B′ ∧ overΓ f′ ∧ (base1 B′ ==Ty arr ⋆ W′ (fullOf Tb))) e
    ... | _ , refl =
      mkX pb pTb (snd (untag-sc tW pW eW)) (fst (untag-sc tf pf ef)) (snd (untag-sc tf pf ef))
    ext6U-sc b Tb nothing                _ _ _ _ _ _ _ _ _ ()
    ext6U-sc b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ ()
    ext6U-sc b Tb (just (⋆ , _)) nothing   _ _ _ _ _ _ _ _ ()

    ext6M-sc : ∀ b Tb es {e} → T (scB? b) → T (scTel? n Tb) → T (scEs es) →
               ext6M (just b) Tb es ≡ just e → T (scX? e)
    ext6M-sc b Tb ((_ , a1) ∷ (_ , a2) ∷ (_ , a3) ∷ (_ , a4) ∷ ([] , tW) ∷ ([] , tf) ∷ []) pb pTb p e =
      ext6U-sc b Tb (untag tW) (untag tf) tW tf refl refl pb pTb
        (∧-l {scTy? n tW} p5) (∧-l {scTy? n tf} (∧-r {scTy? n tW} p5)) e
      where
      p5 = ∧-r {scTy? n a4} (∧-r {scTy? n a3} (∧-r {scTy? n a2} (∧-r {scTy? n a1} p)))
    ext6M-sc b Tb [] _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ []) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ []) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    ext6M-sc b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ _ ∷ _) _ _ _ ()

    ext6-sc : ∀ Tel {e} → T (scTel? n Tel) → ext6 Tel ≡ just e → T (scX? e)
    ext6-sc Tel p e with base4 Tel in eb
    ... | just b = ext6M-sc b (takeC 4 Tel) (entries Tel) (base4-sc Tel p eb) (takeC-sc 4 Tel p) (entries-sc Tel p) e
    ... | nothing with e
    ...   | ()

    ------------------------------------------------------------------
    -- The constructions.

    at-sc : ∀ b s → T (scB? b) → T (scTm? n s) → T (scTm? n (at b s))
    at-sc b s pb ps = sc-opTm 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) (Base4.c b) (snocS (snocS ps ps) ps) (bc-sc b pb)

    atTy-sc : ∀ b s → T (scB? b) → T (scTm? n s) → T (scTy? n (atTy b s))
    atTy-sc b s pb ps = sc-opTy 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) (Base4.A b) (snocS (snocS ps ps) ps) (bA-sc b pb)

    wThen-sc : ∀ b W g → T (scB? b) → T (scTm? n W) → T (scTm? n g) → T (scTm? n (wThen b W g))
    wThen-sc b W g pb pW pg =
      comp-sc wGen (arr ⋆ (Base4.Tob b) W) (Base4.Lob b) g tt (mkArr tt (bT-sc b pb) pW) (bL-sc b pb) pg

    premEntry-sc : ∀ b W g → T (scB? b) → T (scTm? n W) → T (scTm? n g) → T (scTy? n (premEntry b W g))
    premEntry-sc b W g pb pW pg = mkArr pA pm pm
      where
      w  = wThen b W g
      pw = wThen-sc b W g pb pW pg
      pA = atTy-sc b w pb pw
      pm = mkOf-sc (Base4.ms b) (atTy b w) (at b w) pA (at-sc b w pb pw)

    AllT : List Tm → Bool
    AllT []       = true
    AllT (t ∷ ts) = scTm? n t ∧ AllT ts

    premEntries-sc : ∀ b W gs → T (scB? b) → T (scTm? n W) → T (AllT gs) → T (scEs (premEntries b W gs))
    premEntries-sc b W []       _  _  _ = tt
    premEntries-sc b W (g ∷ gs) pb pW p =
      ∧-i {scTy? n (premEntry b W g)} (premEntry-sc b W g pb pW (∧-l {scTm? n g} p))
          (premEntries-sc b W gs pb pW (∧-r {scTm? n g} p))

    baseMaps-sc : ∀ B h → T (scTy? n B) → T (scTm? n h) → T (AllT (baseMaps B h))
    baseMaps-sc ⋆                               h _ _  = tt
    baseMaps-sc (arr ⋆ _ _)                     h _ ph = ∧-i {scTm? n h} ph tt
    baseMaps-sc (arr B₀@(arr ⋆ _ _) a b)       h p _  = ∧-i {scTm? n a} (arrS B₀ a p) (∧-i {scTm? n b} (arrT B₀ a p) tt)
    baseMaps-sc (arr (arr (arr A x y) a b) _ _) h p _  =
      baseMaps-sc (arr (arr A x y) a b) a (arrA (arr (arr A x y) a b) p) (arrS (arr A x y) a (arrA (arr (arr A x y) a b) p))

    introTelOf-sc : ∀ Tb b W B h → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B) → T (scTm? n h) →
                    T (scTel? n (introTelOf Tb b W B h))
    introTelOf-sc Tb b W B h pTb pb pW pB ph =
      addAll-sc (Tb ▸ tag ⋆ W ▸ tag B h ▸ wEntry b W) (premEntries b W (baseMaps B h))
        (ext▸ (ext▸ (ext▸ pTb (mkArr tt pW pW)) (mkArr pB ph ph)) (mkArr tt (bT-sc b pb) pW))
        (premEntries-sc b W (baseMaps B h) pb pW (baseMaps-sc B h pB ph))

    introOf-sc : ∀ Tb b W B h → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B) → T (scTm? n h) →
                 T (scTm? n (introOf Tb b W B h))
    introOf-sc Tb b W B h pTb pb pW pB ph = bndS (introTelOf-sc Tb b W B h pTb pb pW pB ph)

    liftF-sc : ∀ Tb b W B → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B) →
               T (scTy? n (liftF Tb b W B))
    liftF-sc Tb b W ⋆                       _   _  _  _ = tt
    liftF-sc Tb b W (arr ⋆ _ _)             pTb _  pW _ = mkArr tt pW (bndS pTb)
    liftF-sc Tb b W (arr (arr A a₁ a₂) s t) pTb pb pW p =
      mkArr (liftF-sc Tb b W (arr A a₁ a₂) pTb pb pW (arrA (arr A a₁ a₂) p))
            (introOf-sc Tb b W (arr A a₁ a₂) s pTb pb pW (arrA (arr A a₁ a₂) p) (arrS (arr A a₁ a₂) s p))
            (introOf-sc Tb b W (arr A a₁ a₂) t pTb pb pW (arrA (arr A a₁ a₂) p) (arrT (arr A a₁ a₂) s p))

    etaAt-sc : ∀ Tb W B f → T (scTel? n Tb) → T (scTm? n W) → T (scTy? n B) → T (scTm? n f) →
               T (scTm? n (etaAt Tb W B f))
    etaAt-sc Tb W B f pTb pW pB pf = bndS (ext▸ (ext▸ pTb (mkArr tt pW pW)) (mkArr pB pf pf))

    whTm-sc : ∀ Tb b g A → T (scTel? n Tb) → T (scB? b) → T (scTm? n g) → T (scTy? n A) →
              T (scTm? n (whTm Tb b g A))
    whTm-sc Tb b g ⋆           _   _  pg _  = pg
    whTm-sc Tb b g (arr ⋆ s t) pTb pb pg pA =
      comp-sc g (arr ⋆ s t) (Base4.Lob b) (iotaOf Tb) pg pA (bL-sc b pb) (bndS pTb)
    whTm-sc Tb b g A@(arr (arr _ _ _) _ _) pTb pb pg pA =
      snocS (snocS (snocS (CS.sph-sc A pA) pg) (bL-sc b pb)) (bndS pTb)

    whTy-sc : ∀ Tb b A → T (scTel? n Tb) → T (scB? b) → T (scTy? n A) → T (scTy? n (whTy Tb b A))
    whTy-sc Tb b ⋆                       _   _  _ = tt
    whTy-sc Tb b (arr ⋆ s _)             _   pb p = mkArr tt (arrS ⋆ s p) (bL-sc b pb)
    whTy-sc Tb b (arr A@(arr _ _ _) s t) pTb pb p =
      mkArr (whTy-sc Tb b A pTb pb (arrA A p))
            (whTm-sc Tb b s A pTb pb (arrS A s p) (arrA A p)) (whTm-sc Tb b t A pTb pb (arrT A s p) (arrA A p))

    ------------------------------------------------------------------
    -- The cylinders (CylLaws.Scope's induction with FULL's minus copy
    -- and cylinders).

    record ScAtR (P Lf : Nat → Tm → Ty → Tm) (TP TL : Nat → Ty → Ty) (k : Nat) : Set where
      field
        psc  : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (P k t A))
        tpsc : ∀ A → T (scTy? n A) → T (scTy? n (TP k A))
        lsc  : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (Lf k t A))
        tlsc : ∀ A → T (scTy? n A) → T (scTy? n (TL k A))

    module EpsSc (Tb : Ctx) (b : Base4) (W : Tm) (pTb : T (scTel? n Tb)) (pb : T (scB? b)) (pW : T (scTm? n W)) where
      module E = EpsCyl Tb b W

      cylOf-sc : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.cylOf t A))
      cylOf-sc t ⋆           _  _  = bndS pTb
      cylOf-sc t (arr B a c) pt pA = bndS (introTelOf-sc Tb b W (arr B a c) t pTb pb pW pA pt)

      mmT-sc : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.mmT t A))
      mmT-sc t ⋆           pt _  = pt
      mmT-sc t (arr B a c) pt pA = introOf-sc Tb b W (arr B a c) t pTb pb pW pA pt

      At = ScAtR E.Pε E.Lε E.TPε E.TLε

      scAt : ∀ k → At k
      scAt zero = record
        { psc  = mmT-sc
        ; tpsc = λ A pA → liftF-sc Tb b W A pTb pb pW pA
        ; lsc  = λ t A pt _ → pt
        ; tlsc = λ A pA → pA
        }
      scAt (suc k) = record { psc = pS ; tpsc = tpS ; lsc = lS ; tlsc = tlS }
        where
        open ScAtR (scAt k)

        pS : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.Pε (suc k) t A))
        pS t A pt pA =
          CS.rwI-sc k (dim A) (E.Pε k t A) (E.TPε k A) (E.Lε k (Cy.tgtAt k A) (Cy.baseAt k A))
            (E.cylOf (Cy.tgtAt k A) (Cy.baseAt k A)) true (psc t A pt pA) (tpsc A pA)
            (lsc (Cy.tgtAt k A) (Cy.baseAt k A) (CS.tgtAt-sc k A pA) (CS.baseAt-sc k A pA))
            (λ _ → cylOf-sc (Cy.tgtAt k A) (Cy.baseAt k A) (CS.tgtAt-sc k A pA) (CS.baseAt-sc k A pA))

        lS : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.Lε (suc k) t A))
        lS t A pt pA =
          CS.lwI-sc k (dim A) (E.cylOf (Cy.srcAt k A) (Cy.baseAt k A)) (E.Pε k (Cy.srcAt k A) (Cy.baseAt k A))
            (E.Lε k t A) (E.TLε k A) (not (k ==ℕ 0))
            (λ _ → cylOf-sc (Cy.srcAt k A) (Cy.baseAt k A) (CS.srcAt-sc′ k A pA) (CS.baseAt-sc k A pA))
            (psc (Cy.srcAt k A) (Cy.baseAt k A) (CS.srcAt-sc′ k A pA) (CS.baseAt-sc k A pA))
            (lsc t A pt pA) (tlsc A pA)

        tpS : ∀ A → T (scTy? n A) → T (scTy? n (E.TPε (suc k) A))
        tpS ⋆           _ = tt
        tpS (arr A s u) p with k ==ℕ dim A
        ... | true  = mkArr (tpsc A (arrA A p)) (psc s A (arrS A s p) (arrA A p)) (lsc u A (arrT A s p) (arrA A p))
        ... | false = mkArr (tpS A (arrA A p)) (pS s A (arrS A s p) (arrA A p)) (pS u A (arrT A s p) (arrA A p))

        tlS : ∀ A → T (scTy? n A) → T (scTy? n (E.TLε (suc k) A))
        tlS ⋆           _ = tt
        tlS (arr A s u) p with k ==ℕ dim A
        ... | true  = mkArr (tpsc A (arrA A p)) (psc s A (arrS A s p) (arrA A p)) (lsc u A (arrT A s p) (arrA A p))
        ... | false = mkArr (tlS A (arrA A p)) (lS s A (arrS A s p) (arrA A p)) (lS u A (arrT A s p) (arrA A p))

      epsTy-sc : ∀ h A → T (scTm? n h) → T (scTy? n A) → T (scTy? n (E.epsTy h A))
      epsTy-sc h A ph pA =
        mkArr (ScAtR.tpsc (scAt (dim A)) A pA) (ScAtR.psc (scAt (dim A)) h A ph pA) (ScAtR.lsc (scAt (dim A)) h A ph pA)

      epsITy-sc : ∀ h A → T (scTm? n h) → T (scTy? n A) → T (scTy? n (E.epsITy h A))
      epsITy-sc h A ph pA =
        mkArr (ScAtR.tpsc (scAt (dim A)) A pA) (ScAtR.lsc (scAt (dim A)) h A ph pA) (ScAtR.psc (scAt (dim A)) h A ph pA)

    module EtaSc (Tb : Ctx) (b : Base4) (W : Tm) (pTb : T (scTel? n Tb)) (pb : T (scB? b)) (pW : T (scTm? n W)) where
      module E = EtaCyl Tb b W

      cylOf-sc : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.cylOf t A))
      cylOf-sc t ⋆           pt _  = pt
      cylOf-sc t (arr B a c) pt pA = etaAt-sc Tb W (arr B a c) t pTb pW pA pt

      mmT-sc : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.mmT t A))
      mmT-sc t ⋆             pt _  = pt
      mmT-sc t A@(arr _ _ _) pt pA =
        introOf-sc Tb b W (whTy Tb b A) (whTm Tb b t A) pTb pb pW (whTy-sc Tb b A pTb pb pA) (whTm-sc Tb b t A pTb pb pt pA)

      At = ScAtR E.Pη E.Lη E.TPη E.TLη

      scAt : ∀ k → At k
      scAt zero = record
        { psc  = mmT-sc
        ; tpsc = λ A pA → liftF-sc Tb b W (whTy Tb b A) pTb pb pW (whTy-sc Tb b A pTb pb pA)
        ; lsc  = λ t A pt _ → pt
        ; tlsc = λ A pA → pA
        }
      scAt (suc k) = record { psc = pS ; tpsc = tpS ; lsc = lS ; tlsc = tlS }
        where
        open ScAtR (scAt k)

        pS : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.Pη (suc k) t A))
        pS t A pt pA =
          CS.rwI-sc k (dim A) (E.Pη k t A) (E.TPη k A) (E.Lη k (Cy.tgtAt k A) (Cy.baseAt k A))
            (E.cylOf (Cy.tgtAt k A) (Cy.baseAt k A)) (not (k ==ℕ 0)) (psc t A pt pA) (tpsc A pA)
            (lsc (Cy.tgtAt k A) (Cy.baseAt k A) (CS.tgtAt-sc k A pA) (CS.baseAt-sc k A pA))
            (λ _ → cylOf-sc (Cy.tgtAt k A) (Cy.baseAt k A) (CS.tgtAt-sc k A pA) (CS.baseAt-sc k A pA))

        lS : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTm? n (E.Lη (suc k) t A))
        lS t A pt pA =
          CS.lwI-sc k (dim A) (E.cylOf (Cy.srcAt k A) (Cy.baseAt k A)) (E.Pη k (Cy.srcAt k A) (Cy.baseAt k A))
            (E.Lη k t A) (E.TLη k A) (not (k ==ℕ 0))
            (λ _ → cylOf-sc (Cy.srcAt k A) (Cy.baseAt k A) (CS.srcAt-sc′ k A pA) (CS.baseAt-sc k A pA))
            (psc (Cy.srcAt k A) (Cy.baseAt k A) (CS.srcAt-sc′ k A pA) (CS.baseAt-sc k A pA))
            (lsc t A pt pA) (tlsc A pA)

        tpS : ∀ A → T (scTy? n A) → T (scTy? n (E.TPη (suc k) A))
        tpS ⋆           _ = tt
        tpS (arr A s u) p with k ==ℕ dim A
        ... | true  = mkArr (tpsc A (arrA A p)) (psc s A (arrS A s p) (arrA A p)) (lsc u A (arrT A s p) (arrA A p))
        ... | false = mkArr (tpS A (arrA A p)) (pS s A (arrS A s p) (arrA A p)) (pS u A (arrT A s p) (arrA A p))

        tlS : ∀ A → T (scTy? n A) → T (scTy? n (E.TLη (suc k) A))
        tlS ⋆           _ = tt
        tlS (arr A s u) p with k ==ℕ dim A
        ... | true  = mkArr (tpsc A (arrA A p)) (psc s A (arrS A s p) (arrA A p)) (lsc u A (arrT A s p) (arrA A p))
        ... | false = mkArr (tlS A (arrA A p)) (lS s A (arrS A s p) (arrA A p)) (lS u A (arrT A s p) (arrA A p))

      etaTy-sc : ∀ f A → T (scTm? n f) → T (scTy? n A) → T (scTy? n (E.etaTy f A))
      etaTy-sc f A pf pA =
        mkArr (ScAtR.tpsc (scAt (dim A)) A pA) (ScAtR.psc (scAt (dim A)) f A pf pA) (ScAtR.lsc (scAt (dim A)) f A pf pA)

    ------------------------------------------------------------------
    -- The cells and the results.

    CellSc : (Ctx → Base4 → Tm → Ty → Tm → Ty) → Set
    CellSc F = ∀ Tb b W B h → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B) → T (scTm? n h) →
               T (scTy? n (F Tb b W B h))

    epsCell-sc : CellSc epsCell
    epsCell-sc Tb b W B h pTb pb pW pB ph with 1 <ℕ dim B
    ... | true  = EpsSc.epsTy-sc Tb b W pTb pb pW h B ph pB
    ... | false =
      mkArr (mkArr tt pW (bL-sc b pb))
            (comp-sc (introOf Tb b W B h) (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb)
                     (introOf-sc Tb b W B h pTb pb pW pB ph) (mkArr tt pW (bndS pTb)) (bL-sc b pb) (bndS pTb))
            ph

    epsICell-sc : CellSc epsICell
    epsICell-sc Tb b W B h pTb pb pW pB ph with epsCell Tb b W B h | epsCell-sc Tb b W B h pTb pb pW pB ph
    ... | arr A s t | p = mkArr (arrA A p) (arrT A s p) (arrS A s p)
    ... | ⋆         | _ = tt

    etaCell-sc : CellSc etaCell
    etaCell-sc Tb b W B f pTb pb pW pB pf with 1 <ℕ dim B
    ... | true  = EtaSc.etaTy-sc Tb b W pTb pb pW f B pf pB
    ... | false =
      mkArr (mkArr tt pW (bndS pTb))
            (introOf-sc Tb b W (arr ⋆ W (Base4.Lob b)) (comp f (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb))
                        pTb pb pW (mkArr tt pW (bL-sc b pb))
                        (comp-sc f (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb) pf (mkArr tt pW (bndS pTb))
                                 (bL-sc b pb) (bndS pTb)))
            pf

    etaICell-sc : CellSc etaICell
    etaICell-sc Tb b W B f pTb pb pW pB pf with etaCell Tb b W B f | etaCell-sc Tb b W B f pTb pb pW pB pf
    ... | arr A s t | p = mkArr (arrA A p) (arrT A s p) (arrS A s p)
    ... | ⋆         | _ = tt

    onExt-sc : ∀ F → CellSc F → ∀ me → (∀ {e} → me ≡ just e → T (scX? e)) → T (scTy? n (onExt F me))
    onExt-sc F c nothing                  _ = tt
    onExt-sc F c (just e@(ext b Tb W B h)) q =
      let open ScX (unX e (q refl)) in c Tb b W B h xTb xb xW xB xh

    res-sc : ∀ k y Δ → T (scTel? n Δ) → T (scTy? n (res k y Δ))
    res-sc kFull  y Δ p = tt
    res-sc kIota  y Δ p with base4 Δ in eb
    ... | just b  = mkArr tt (bndS p) (bL-sc b (base4-sc Δ p eb))
    ... | nothing = tt
    res-sc kIntro y Δ p =
      onExt-sc liftF′ (λ Tb b W B h pTb pb pW pB _ → liftF-sc Tb b W B pTb pb pW pB) (ext7 Δ) (ext7-sc Δ p)
    res-sc kEps   y Δ p = onExt-sc epsCell  epsCell-sc  (ext7 Δ) (ext7-sc Δ p)
    res-sc kEpsI  y Δ p = onExt-sc epsICell epsICell-sc (ext7 Δ) (ext7-sc Δ p)
    res-sc kEpsL  y Δ p = lawL-sc (res kEps y Δ) _ _ (res-sc kEps y Δ p) (bndS p) (bndS p)
    res-sc kEpsR  y Δ p = lawR-sc (res kEps y Δ) _ _ (res-sc kEps y Δ p) (bndS p) (bndS p)
    res-sc kEta   y Δ p = onExt-sc etaCell  etaCell-sc  (ext6 Δ) (ext6-sc Δ p)
    res-sc kEtaI  y Δ p = onExt-sc etaICell etaICell-sc (ext6 Δ) (ext6-sc Δ p)
    res-sc kEtaL  y Δ p = lawL-sc (res kEta y Δ) _ _ (res-sc kEta y Δ p) (bndS p) (bndS p)
    res-sc kEtaR  y Δ p = lawR-sc (res kEta y Δ) _ _ (res-sc kEta y Δ p) (bndS p) (bndS p)
    res-sc kMk    y Δ p = dtyB-sc y
