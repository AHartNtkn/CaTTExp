------------------------------------------------------------------------
-- The stability laws (CaTTExp.Binder.Laws.BinderLaws) of SUB's binder
-- interface (CaTTExp.Binder.Sub), former by former, over any set B of
-- formers into which SUB's inject (ledger S64(c⁗)(ii″)). The scoping
-- law res-sc is in CaTTExp.Binder.SubScope, and the stability of
-- (SUB-mark) and the former marks under substitution in
-- CaTTExp.Binder.SubMarkStable.
--
-- Under a substitution σ of the parameters by locally closed terms:
--  * the side conditions are preserved: they are syntactic equality
--    tests (preserved since σ is a function), bound-variable checks
--    (unchanged, since σ's terms are locally closed), checks on the
--    marks (untouched by σ) and the shape of the telescope, read with
--    the level count n given by the selector. (With the count found by
--    matching L this fails: CaTTExp.Binder.SubSideUnstable.)
--  * the argument telescopes and result types commute with σ: they are
--    built from the telescope's data by the point composite, whiskers
--    (CaTTExp.Binder.Cyl, which commute with σ by CylLaws), generic
--    disks of bound variables, identity cells and vertical composites
--    (the inverse laws), and SUB's own heads.
--
-- `SubLawsGen` states each law at every SUB former, for any B; the
-- BinderLaws record for the signature whose formers are SUB's alone
-- is assembled in CaTTExp.Binder.SubOnly.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Sub
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.ComprehensionLaws

module CaTTExp.Binder.SubLaws where

module SubLawsGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : SKind → B) (top? : K → Bool) (topB? : B → Bool) where

  open Syntax K B
  open SubConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB?
  open CaTTExp.Binder.SyntaxLemmas K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound
  module CLw = CaTTExp.Binder.ComprehensionLaws.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj sMk)
  open CLw public hiding (module Stab; module Scp; module Subterms; T-≡; ≡-T)

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q

  dimT-[] : ∀ A σ → dimT (A [ σ ]ty) ≡ dimT A
  dimT-[] ⋆           σ = refl
  dimT-[] (arr A _ _) σ = cong suc (dimT-[] A σ)

  module Stab (σ : Sub) (lσ : LC σ) where

    open CLw.Stab σ lσ public
    open CL.Whisk σ using (σR-∘; σLp-∘)

    ------------------------------------------------------------------
    -- Whiskers, disks, premise entries.

    wh-[] : ∀ c C z h → wh c C z h [ σ ]tm ≡ wh (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
    wh-[] c C z h rewrite σR-∘ c C z h | dimT-[] C σ = refl

    whTy-[] : ∀ C z h → whTy C z h [ σ ]ty ≡ whTy (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
    whTy-[] ⋆                     z h = refl
    whTy-[] (arr ⋆ D W)           z h = refl
    whTy-[] (arr (arr A a b) s t) z h
      rewrite whTy-[] (arr A a b) z h | wh-[] s (arr A a b) z h | wh-[] t (arr A a b) z h = refl

    dtyAt-[] : ∀ M o i → dtyAt M o i [ σ ]ty ≡ dtyAt (M [ σ ]ty) o i
    dtyAt-[] M o zero    = refl
    dtyAt-[] M o (suc i) rewrite dtyAt-[] M o i = refl

    diskBd-[] : ∀ M o i → mapE (diskBd M o i) ≡ diskBd (M [ σ ]ty) o i
    diskBd-[] M o zero    = refl
    diskBd-[] M o (suc i)
      rewrite mapE-++ (diskBd M o i) (([] , dtyAt M o i) ∷ ([] , dtyAt M o i) ∷ [])
            | diskBd-[] M o i | dtyAt-[] M o i = refl

    diskEs-[] : ∀ M o j → mapE (diskEs M o j) ≡ diskEs (M [ σ ]ty) o j
    diskEs-[] M o j
      rewrite mapE-++ (diskBd M o j) (([] , dtyAt M o j) ∷ [])
            | diskBd-[] M o j | dtyAt-[] M o j = refl

    premE-ty-[] : ∀ ms α C z h → premE-ty ms α C z h [ σ ]ty
                  ≡ premE-ty ms (α [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
    premE-ty-[] ms α C z h
      rewrite mkOf-[] ms (whTy C z h) (wh α C z h) | whTy-[] C z h | wh-[] α C z h = refl

    baseσ : Base → Base
    baseσ (base T₀ L₀ ps τ n) = base (T₀ [ σ ]tm) (L₀ [ σ ]tm) ps τ n

    tailEs-[] : ∀ b W h o j → mapE (tailEs b W h o j) ≡ tailEs (baseσ b) (W [ σ ]tm) (h [ σ ]tm) o j
    tailEs-[] b W h o j
      rewrite mapE-++ (([] , ⋆) ∷ diskEs (arr ⋆ (bvar 0 o) W) (suc o) j)
                      (premE (minv ∷ []) (bvar 0 (suc o + (j + j))) (dtyAt (arr ⋆ (bvar 0 o) W) (suc o) j) (Base.Lob b) h ∷ [])
            | diskEs-[] (arr ⋆ (bvar 0 o) W) (suc o) j
            | premE-ty-[] (minv ∷ []) (bvar 0 (suc o + (j + j))) (dtyAt (arr ⋆ (bvar 0 o) W) (suc o) j) (Base.Lob b) h
            | dtyAt-[] (arr ⋆ (bvar 0 o) W) (suc o) j = refl

    levelEs-[] : ∀ b W h o j mss → mapE (levelEs b W h o j mss)
                 ≡ levelEs (baseσ b) (W [ σ ]tm) (h [ σ ]tm) o j mss
    levelEs-[] b W h o j [] with isInvTail (Base.tail b)
    ... | true  = tailEs-[] b W h o j
    ... | false = refl
    levelEs-[] b W h o j (ms ∷ mss)
      rewrite mapE-++ (diskEs (arr ⋆ (Base.Tob b) W) o j)
                      (premE ms (bvar 0 (o + (j + j))) (dtyAt (arr ⋆ (Base.Tob b) W) o j) (Base.Lob b) h
                       ∷ levelEs b W h (o + suc (suc (j + j))) (suc j) mss)
            | diskEs-[] (arr ⋆ (Base.Tob b) W) o j
            | premE-ty-[] ms (bvar 0 (o + (j + j))) (dtyAt (arr ⋆ (Base.Tob b) W) o j) (Base.Lob b) h
            | dtyAt-[] (arr ⋆ (Base.Tob b) W) o j
            | levelEs-[] b W h (o + suc (suc (j + j))) (suc j) mss = refl

    premEntriesOf-[] : ∀ b W h → mapE (premEntriesOf b W h) ≡ premEntriesOf (baseσ b) (W [ σ ]tm) (h [ σ ]tm)
    premEntriesOf-[] b W h = levelEs-[] b W h (Base.size b + 2) 1 (Base.prof b)

    ------------------------------------------------------------------
    -- The base telescope.

    isTop-[] : ∀ t → T (isTop t) → T (isTop (t [ σ ]tm))
    isTop-[] (cst k)                     p = p
    isTop-[] (bnd b zero ε ⟨⟩)           p = p
    isTop-[] (var _)                     ()
    isTop-[] (bvar _ _)                  ()
    isTop-[] (coh _ _ _)                 ()
    isTop-[] (bnd b (suc y) Δ τ)         ()
    isTop-[] (bnd b zero (Δ ▸[ _ ] A) τ) ()
    isTop-[] (bnd b zero ε (τ ,ₛ t))     ()

    ifm : ∀ {X : Set} c {m : Maybe X} {r} → (if c then m else nothing) ≡ just r → T c × (m ≡ just r)
    ifm true  e = tt , e
    ifm false ()

    ifm-t : ∀ {X : Set} c (m : Maybe X) → T c → (if c then m else nothing) ≡ m
    ifm-t true m _ = refl

    profσ : Prof → Prof
    profσ (ps , τ , rest) = ps , τ , mapE rest

    bpσ : Base × Es → Base × Es
    bpσ (b , rest) = baseσ b , mapE rest

    readProf-[] : ∀ n T₀ L₀ es {r} → readProf n T₀ L₀ es ≡ just r →
                  readProf n (T₀ [ σ ]tm) (L₀ [ σ ]tm) (mapE es) ≡ just (profσ r)
    readProf-[] n       T₀ L₀ [] ()
    readProf-[] zero    T₀ L₀ ((ms , A) ∷ es) e with if-just (A ==Ty tag ⋆ L₀) e
    ... | p , refl = if-true _ _ (==Ty-[] A (tag ⋆ L₀) σ p)
    readProf-[] (suc n) T₀ L₀ ((ms , A) ∷ es) e with ifm (A ==Ty tag ⋆ T₀) e
    ... | p , e′ with readProf n T₀ L₀ es in q
    ...   | just (ps , τ , rest) with e′
    ...     | refl =
      trans (ifm-t ((A [ σ ]ty) ==Ty tag ⋆ (T₀ [ σ ]tm))
                   (consP ms (readProf n (T₀ [ σ ]tm) (L₀ [ σ ]tm) (mapE es)))
                   (==Ty-[] A (tag ⋆ T₀) σ p))
            (cong (consP ms) (readProf-[] n T₀ L₀ es q))
    readProf-[] (suc n) T₀ L₀ ((ms , A) ∷ es) e | p , () | nothing

    baseR-[] : ∀ T₀ L₀ pr {r} → baseR T₀ L₀ (just pr) ≡ just r →
               baseR (T₀ [ σ ]tm) (L₀ [ σ ]tm) (just (profσ pr)) ≡ just (bpσ r)
    baseR-[] T₀ L₀ (ps , τ , rest) e
      with if-just (isTop T₀ ∧ overΓ L₀ ∧ allL closedMs ps ∧ closedMs τ) e
    ... | p , refl =
      if-true _ _ (∧-i (isTop-[] T₀ (∧-l p))
                  (∧-i (bv-[]tm 0 none L₀ (∧-l (∧-r {isTop T₀} p)))
                       (∧-r {overΓ L₀} (∧-r {isTop T₀} p))))

    baseU-[] : ∀ n mT mL es tT tL {r} → untag tT ≡ mT → untag tL ≡ mL → baseU n mT mL es ≡ just r →
               baseU n (untag (tT [ σ ]ty)) (untag (tL [ σ ]ty)) (mapE es) ≡ just (bpσ r)
    baseU-[] n (just (⋆ , T₀)) (just (⋆ , L₀)) es tT tL eT eL e with readProf n T₀ L₀ es in q
    ... | just pr rewrite untag-[] tT eT | untag-[] tL eL | readProf-[] n T₀ L₀ es q = baseR-[] T₀ L₀ pr e
    ... | nothing with e
    ...   | ()
    baseU-[] n nothing                _ _ _ _ _ _ ()
    baseU-[] n (just (arr _ _ _ , _)) _ _ _ _ _ _ ()
    baseU-[] n (just (⋆ , _)) nothing                _ _ _ _ _ ()
    baseU-[] n (just (⋆ , _)) (just (arr _ _ _ , _)) _ _ _ _ _ ()

    baseE-[] : ∀ n es {r} → baseE n es ≡ just r → baseE n (mapE es) ≡ just (bpσ r)
    baseE-[] n (([] , tT) ∷ ([] , tL) ∷ es) e = baseU-[] n (untag tT) (untag tL) es tT tL refl refl e
    baseE-[] n [] ()
    baseE-[] n ((_ ∷ _ , _) ∷ _) ()
    baseE-[] n (([] , _) ∷ []) ()
    baseE-[] n (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

    onlyB-σ : ∀ (m m′ : Maybe (Base × Es)) → (∀ {r} → m ≡ just r → m′ ≡ just (bpσ r)) →
              ∀ {b} → onlyB m ≡ just b → onlyB m′ ≡ just (baseσ b)
    onlyB-σ (just (b , []))    m′ f refl rewrite f refl = refl
    onlyB-σ (just (b , _ ∷ _)) m′ f ()
    onlyB-σ nothing            m′ f ()

    baseOf-[] : ∀ n Tel {b} → baseOf n Tel ≡ just b → baseOf n (Tel [ σ ]tel) ≡ just (baseσ b)
    baseOf-[] n Tel e rewrite entries-[] Tel =
      onlyB-σ (baseE n (entries Tel)) (baseE n (mapE (entries Tel))) (baseE-[] n (entries Tel)) e

    ------------------------------------------------------------------
    -- The extended telescopes.

    extσ : Ext → Ext
    extσ (ext b Tb W h) = ext (baseσ b) (Tb [ σ ]tel) (W [ σ ]tm) (h [ σ ]tm)

    ≈Es-sound : ∀ es fs → T (es ≈Es fs) → es ≡ fs
    ≈Es-sound []              []              _ = refl
    ≈Es-sound ((ms , A) ∷ es) ((ns , B) ∷ fs) p
      rewrite ==Ms-sound ms ns (∧-l p) | ==Ty-sound A B (∧-l (∧-r {ms ==Ms ns} p))
            | ≈Es-sound es fs (∧-r {A ==Ty B} (∧-r {ms ==Ms ns} p)) = refl

    ≈Es-refl : ∀ es → T (es ≈Es es)
    ≈Es-refl []              = tt
    ≈Es-refl ((ms , A) ∷ es) = ∧-i (==Ms-refl ms) (∧-i (==Ty-refl A) (≈Es-refl es))

    ≈Es-[] : ∀ es fs → T (es ≈Es fs) → T (mapE es ≈Es mapE fs)
    ≈Es-[] es fs p rewrite ≈Es-sound es fs p = ≈Es-refl (mapE fs)

    extIU-[] : ∀ b Tb mW mh ρs tW th {e} → untag tW ≡ mW → untag th ≡ mh →
               extIU b Tb mW mh ρs ≡ just e →
               extIU (baseσ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (th [ σ ]ty)) (mapE ρs) ≡ just (extσ e)
    extIU-[] b Tb (just (⋆ , W′)) (just (B′ , h′)) ρs tW th eW eh e
      with if-just (overΓ W′ ∧ overΓ h′ ∧ (B′ ==Ty arr ⋆ W′ (Base.Lob b)) ∧ (ρs ≈Es premEntriesOf b W′ h′)) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] th eh =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]tm 0 none h′ (∧-l p₁))
        (∧-i (==Ty-[] B′ (arr ⋆ W′ (Base.Lob b)) σ (∧-l p₂))
             (subst (λ X → T (mapE ρs ≈Es X)) (premEntriesOf-[] b W′ h′) (≈Es-[] ρs _ p₃)))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓ h′} p₁
      p₃ = ∧-r {B′ ==Ty arr ⋆ W′ (Base.Lob b)} p₂
    extIU-[] b Tb nothing                _ _ _ _ _ _ ()
    extIU-[] b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ ()
    extIU-[] b Tb (just (⋆ , _)) nothing   _ _ _ _ _ ()

    extIM-[] : ∀ Tel b rest {e} → extIM Tel (just (b , rest)) ≡ just e →
               extIM (Tel [ σ ]tel) (just (baseσ b , mapE rest)) ≡ just (extσ e)
    extIM-[] Tel b (([] , tW) ∷ ([] , th) ∷ ρs) p rewrite takeC-[] (Base.size b) Tel =
      extIU-[] b (takeC (Base.size b) Tel) (untag tW) (untag th) ρs tW th refl refl p
    extIM-[] Tel b [] ()
    extIM-[] Tel b ((_ ∷ _ , _) ∷ _) ()
    extIM-[] Tel b (([] , _) ∷ []) ()
    extIM-[] Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

    extI-[] : ∀ n Tel {e} → extI n Tel ≡ just e → extI n (Tel [ σ ]tel) ≡ just (extσ e)
    extI-[] n Tel p with baseE n (entries Tel) in q
    ... | just (b , rest) rewrite entries-[] Tel | baseE-[] n (entries Tel) q = extIM-[] Tel b rest p
    ... | nothing with p
    ...   | ()

    extEU-[] : ∀ b Tb mW mf tW tf {e} → untag tW ≡ mW → untag tf ≡ mf →
               extEU b Tb mW mf ≡ just e →
               extEU (baseσ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (tf [ σ ]ty)) ≡ just (extσ e)
    extEU-[] b Tb (just (⋆ , W′)) (just (B′ , f′)) tW tf eW ef e
      with if-just (overΓ W′ ∧ overΓ f′ ∧ (B′ ==Ty arr ⋆ W′ (subOf (nOf b) Tb))) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] tf ef =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]tm 0 none f′ (∧-l (∧-r {overΓ W′} p)))
             (==Ty-[] B′ (arr ⋆ W′ (subOf (nOf b) Tb)) σ (∧-r {overΓ f′} (∧-r {overΓ W′} p)))))
    extEU-[] b Tb nothing                _ _ _ _ _ ()
    extEU-[] b Tb (just (arr _ _ _ , _)) _ _ _ _ _ ()
    extEU-[] b Tb (just (⋆ , _)) nothing   _ _ _ _ ()

    extEM-[] : ∀ Tel b rest {e} → extEM Tel (just (b , rest)) ≡ just e →
               extEM (Tel [ σ ]tel) (just (baseσ b , mapE rest)) ≡ just (extσ e)
    extEM-[] Tel b (([] , tW) ∷ ([] , tf) ∷ []) p rewrite takeC-[] (Base.size b) Tel =
      extEU-[] b (takeC (Base.size b) Tel) (untag tW) (untag tf) tW tf refl refl p
    extEM-[] Tel b [] ()
    extEM-[] Tel b ((_ ∷ _ , _) ∷ _) ()
    extEM-[] Tel b (([] , _) ∷ []) ()
    extEM-[] Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extEM-[] Tel b (([] , _) ∷ ([] , _) ∷ _ ∷ _) ()

    extE-[] : ∀ n Tel {e} → extE n Tel ≡ just e → extE n (Tel [ σ ]tel) ≡ just (extσ e)
    extE-[] n Tel p with baseE n (entries Tel) in q
    ... | just (b , rest) rewrite entries-[] Tel | baseE-[] n (entries Tel) q = extEM-[] Tel b rest p
    ... | nothing with p
    ...   | ()

    ------------------------------------------------------------------
    -- Heads and result types.

    introTelOf-[] : ∀ Tb b W h → introTelOf Tb b W h [ σ ]tel
                    ≡ introTelOf (Tb [ σ ]tel) (baseσ b) (W [ σ ]tm) (h [ σ ]tm)
    introTelOf-[] Tb b W h
      rewrite addAll-[] (Tb ▸ tag ⋆ W ▸ tag (arr ⋆ W (Base.Lob b)) h) (premEntriesOf b W h)
            | premEntriesOf-[] b W h = refl

    introOf-[] : ∀ Tb b W h → introOf Tb b W h [ σ ]tm ≡ introOf (Tb [ σ ]tel) (baseσ b) (W [ σ ]tm) (h [ σ ]tm)
    introOf-[] Tb b W h rewrite introTelOf-[] Tb b W h = refl

    introTy-[] : ∀ e → introTy e [ σ ]ty ≡ introTy (extσ e)
    introTy-[] (ext b Tb W h) = refl

    epsTy-[] : ∀ e → epsTy e [ σ ]ty ≡ epsTy (extσ e)
    epsTy-[] (ext b Tb W h)
      rewrite comp-[] (introOf Tb b W h) (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb)
            | introOf-[] Tb b W h = refl

    etaTy-[] : ∀ e → etaTy e [ σ ]ty ≡ etaTy (extσ e)
    etaTy-[] (ext b Tb W f)
      rewrite introOf-[] Tb b W (comp f (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb))
            | comp-[] f (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb) = refl

    revTy-[] : ∀ A → revTy A [ σ ]ty ≡ revTy (A [ σ ]ty)
    revTy-[] ⋆           = refl
    revTy-[] (arr A s t) = refl

    onExt-[] : ∀ F m {e} → m ≡ just e → (∀ e → F e [ σ ]ty ≡ F (extσ e)) →
               onExt F (just (extσ e)) ≡ (onExt F m) [ σ ]ty
    onExt-[] F (just e) refl c = sym (c e)

    ------------------------------------------------------------------
    -- The higher clause.

    lwh-[] : ∀ D x c C → lwh D x c C [ σ ]tm ≡ lwh (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (C [ σ ]ty)
    lwh-[] D x c C rewrite σLp-∘ 0 (dimT C ∸ 1) x D C | dimT-[] C σ = refl

    lwhTy-[] : ∀ D x C → lwhTy D x C [ σ ]ty ≡ lwhTy (D [ σ ]tm) (x [ σ ]tm) (C [ σ ]ty)
    lwhTy-[] D x ⋆                     = refl
    lwhTy-[] D x (arr ⋆ W Z)           = refl
    lwhTy-[] D x (arr (arr A a b) s t)
      rewrite lwhTy-[] D x (arr A a b) | lwh-[] D x s (arr A a b) | lwh-[] D x t (arr A a b) = refl

    baseT-[] : ∀ A → baseT A [ σ ]ty ≡ baseT (A [ σ ]ty)
    baseT-[] ⋆                     = refl
    baseT-[] (arr ⋆ a c)           = refl
    baseT-[] (arr (arr A x y) _ _) = baseT-[] (arr A x y)

    -- the level-2 component premise
    idPre-∘ : ∀ p → idPre p ∘ σ ≡ idPre p
    idPre-∘ zero    = refl
    idPre-∘ (suc p) = cong (_,ₛ bvar 0 p) (idPre-∘ p)

    tySrc-[] : ∀ A → tySrc A [ σ ]tm ≡ tySrc (A [ σ ]ty)
    tySrc-[] ⋆           = refl
    tySrc-[] (arr _ _ _) = refl

    tyTgt-[] : ∀ A → tyTgt A [ σ ]tm ≡ tyTgt (A [ σ ]ty)
    tyTgt-[] ⋆           = refl
    tyTgt-[] (arr _ _ _) = refl

    compR : ∀ Bβ β p → CL.Subst.Rel σ lσ (compD Bβ β p) (compD (Bβ [ σ ]ty) (β [ σ ]tm) p)
    compR Bβ β p = record
      { mmR  = cong₂ _,ₛ_ (idPre-∘ p) (tySrc-[] Bβ)
      ; mpR  = cong₂ _,ₛ_ (idPre-∘ p) (tyTgt-[] Bβ)
      ; selR = λ _ → refl
      ; thR  = λ _ → refl }

    compT-[] : ∀ b W o → compT b W o [ σ ]tm ≡ compT (baseσ b) (W [ σ ]tm) o
    compT-[] b W o = wh-[] (bvar 0 (suc (suc o))) (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o))))

    cQ : Tm → Ctx
    cQ (coh Q _ _) = Q
    cQ _           = ε
    cB : Tm → Ty
    cB (coh _ B _) = B
    cB _           = ⋆
    cγ : Tm → Sub
    cγ (coh _ _ γ) = γ
    cγ _           = ⟨⟩

    opaque
      unfolding compTm compA
      compTm-[] : ∀ b W Bβ β o → compTm b W Bβ β o [ σ ]tm ≡ compTm (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
      compTm-[] b W Bβ β o =
        trans (CT.SubstT.cylT-[] σ lσ (compR Bβ β (suc (suc (suc o)))) (cQ (compT b W o)) (cB (compT b W o)) (cγ (compT b W o)))
              (cong (CT.cylT (compD (Bβ [ σ ]ty) (β [ σ ]tm) (suc (suc (suc o))))) (compT-[] b W o))

      compA-[] : ∀ b W Bβ β o → compA b W Bβ β o [ σ ]ty ≡ compA (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
      compA-[] b W Bβ β o =
        trans (CT.SubstT.cylTyT-[] σ lσ (compR Bβ β (suc (suc (suc o)))) (compT b W o)
                 (whTy (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o))))))
              (cong₂ (CT.cylTyT (compD (Bβ [ σ ]ty) (β [ σ ]tm) (suc (suc (suc o)))))
                     (compT-[] b W o) (whTy-[] (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o))))))

    compEs-[] : ∀ b W Bβ β o → mapE (compEs b W Bβ β o) ≡ compEs (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
    compEs-[] b W Bβ β o
      rewrite mkOf-[] (nthMs 1 (Base.prof b)) (compA b W Bβ β o) (compTm b W Bβ β o)
            | compA-[] b W Bβ β o | compTm-[] b W Bβ β o = refl

    ifE-[] : ∀ c (xs ys : Es) → mapE xs ≡ ys → mapE (if c then xs else []) ≡ (if c then ys else [])
    ifE-[] true  xs ys e = e
    ifE-[] false xs ys e = refl

    cellPremAt₀-[] : ∀ k b W Bβ β o → mapE (cellPremAt₀ k b W Bβ β o)
                    ≡ cellPremAt₀ k (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
    cellPremAt₀-[] k b W Bβ β o with k <ℕ suc (nOf b)
    ... | true
      rewrite mkOf-[] (nthMs (k ∸ 1) (Base.prof b)) (lwhTy (Base.Tob b) (bvar 0 o) Bβ)
                      (lwh (Base.Tob b) (bvar 0 o) β Bβ)
            | lwhTy-[] (Base.Tob b) (bvar 0 o) Bβ | lwh-[] (Base.Tob b) (bvar 0 o) β Bβ =
      cong (λ r → _ ∷ _ ∷ r) (ifE-[] (compOn b k) _ _ (compEs-[] b W Bβ β (suc (suc o))))
    ... | false with isInvTail (Base.tail b)
    ...   | true  rewrite mkOf-[] (minv ∷ []) Bβ β = refl
    ...   | false = refl

    cellPremAt-[] : ∀ k b W Bβ β o → mapE (cellPremAt k b W Bβ β o)
                    ≡ cellPremAt k (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
    cellPremAt-[] k b W Bβ β o with consCase b k
    ... | true  rewrite mkOf-[] (minv ∷ []) Bβ β = refl
    ... | false = cellPremAt₀-[] k b W Bβ β o

    cellPremEs-[] : ∀ b W Bβ β o → mapE (cellPremEs b W Bβ β o)
                    ≡ cellPremEs (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o
    cellPremEs-[] b W Bβ β o =
      trans (cellPremAt-[] (dimT Bβ ∸ 1) b W Bβ β o)
            (cong (λ d → cellPremAt (d ∸ 1) (baseσ b) (W [ σ ]tm) (Bβ [ σ ]ty) (β [ σ ]tm) o) (sym (dimT-[] Bβ σ)))

    cβTy-[] : ∀ b Tb B₀ s t → cβTy b Tb B₀ s t [ σ ]ty ≡ cβTy (baseσ b) (Tb [ σ ]tel) (B₀ [ σ ]ty) (s [ σ ]tm) (t [ σ ]tm)
    cβTy-[] b Tb B₀ s t = whTy-[] (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb)

    extcσ : ExtC → ExtC
    extcσ (extc b Tb W B₀ s t β) = extc (baseσ b) (Tb [ σ ]tel) (W [ σ ]tm) (B₀ [ σ ]ty) (s [ σ ]tm) (t [ σ ]tm) (β [ σ ]tm)

    extCU-[] : ∀ b Tb mW ms′ mt mβ ρs tW ts tt′ tβ {e} → untag tW ≡ mW → untag ts ≡ ms′ → untag tt′ ≡ mt → untag tβ ≡ mβ →
               extCU b Tb mW ms′ mt mβ ρs ≡ just e →
               extCU (baseσ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (ts [ σ ]ty)) (untag (tt′ [ σ ]ty)) (untag (tβ [ σ ]ty)) (mapE ρs)
               ≡ just (extcσ e)
    extCU-[] b Tb (just (⋆ , W′)) (just (B₀ , s′)) (just (B₁ , t′)) (just (Bβ , β′)) ρs tW ts tt′ tβ eW es et eβ e
      with if-just (overΓ W′ ∧ overΓTy B₀ ∧ overΓ s′ ∧ overΓ t′ ∧ overΓ β′ ∧ (B₁ ==Ty B₀) ∧
                    (baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)) ∧ (Bβ ==Ty cβTy b Tb B₀ s′ t′) ∧
                    cellOK b (dimT B₀) ∧ (ρs ≈Es cellPremEs b W′ Bβ β′ (Base.size b + 4))) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] ts es | untag-[] tt′ et | untag-[] tβ eβ =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]ty 0 none B₀ (∧-l p₁))
        (∧-i (bv-[]tm 0 none s′ (∧-l p₂))
        (∧-i (bv-[]tm 0 none t′ (∧-l p₃))
        (∧-i (bv-[]tm 0 none β′ (∧-l p₄))
        (∧-i (==Ty-[] B₁ B₀ σ (∧-l p₅))
        (∧-i (subst (λ X → T (X ==Ty arr ⋆ (W′ [ σ ]tm) (subOf (nOf b) (Tb [ σ ]tel)))) (baseT-[] B₀)
                    (==Ty-[] (baseT B₀) (arr ⋆ W′ (subOf (nOf b) Tb)) σ (∧-l p₆)))
        (∧-i (subst (λ X → T ((Bβ [ σ ]ty) ==Ty X)) (cβTy-[] b Tb B₀ s′ t′)
                    (==Ty-[] Bβ (cβTy b Tb B₀ s′ t′) σ (∧-l p₇)))
        (∧-i (subst (λ k → T (cellOK b k)) (sym (dimT-[] B₀ σ)) (∧-l p₈))
             (subst (λ X → T (mapE ρs ≈Es X)) (cellPremEs-[] b W′ Bβ β′ (Base.size b + 4)) (≈Es-[] ρs _ p₉)))))))))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓTy B₀} p₁
      p₃ = ∧-r {overΓ s′} p₂
      p₄ = ∧-r {overΓ t′} p₃
      p₅ = ∧-r {overΓ β′} p₄
      p₆ = ∧-r {B₁ ==Ty B₀} p₅
      p₇ = ∧-r {baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)} p₆
      p₈ = ∧-r {Bβ ==Ty cβTy b Tb B₀ s′ t′} p₇
      p₉ = ∧-r {cellOK b (dimT B₀)} p₈
    extCU-[] b Tb nothing _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-[] b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-[] b Tb (just (⋆ , _)) nothing _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-[] b Tb (just (⋆ , _)) (just _) nothing _ _ _ _ _ _ _ _ _ _ ()
    extCU-[] b Tb (just (⋆ , _)) (just _) (just _) nothing _ _ _ _ _ _ _ _ _ ()

    extCM-[] : ∀ Tel b rest {e} → extCM Tel (just (b , rest)) ≡ just e →
               extCM (Tel [ σ ]tel) (just (baseσ b , mapE rest)) ≡ just (extcσ e)
    extCM-[] Tel b (([] , tW) ∷ ([] , ts) ∷ ([] , tt′) ∷ ([] , tβ) ∷ ρs) p rewrite takeC-[] (Base.size b) Tel =
      extCU-[] b (takeC (Base.size b) Tel) (untag tW) (untag ts) (untag tt′) (untag tβ) ρs tW ts tt′ tβ refl refl refl refl p
    extCM-[] Tel b [] ()
    extCM-[] Tel b ((_ ∷ _ , _) ∷ _) ()
    extCM-[] Tel b (([] , _) ∷ []) ()
    extCM-[] Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extCM-[] Tel b (([] , _) ∷ ([] , _) ∷ []) ()
    extCM-[] Tel b (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extCM-[] Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) ()
    extCM-[] Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

    extC-[] : ∀ n Tel {e} → extC n Tel ≡ just e → extC n (Tel [ σ ]tel) ≡ just (extcσ e)
    extC-[] n Tel p with baseE n (entries Tel) in q
    ... | just (b , rest) rewrite entries-[] Tel | baseE-[] n (entries Tel) q = extCM-[] Tel b rest p
    ... | nothing with p
    ...   | ()

    extDU-[] : ∀ b Tb mW ms′ mt mθ tW ts tt′ tθ {e} → untag tW ≡ mW → untag ts ≡ ms′ → untag tt′ ≡ mt → untag tθ ≡ mθ →
               extDU b Tb mW ms′ mt mθ ≡ just e →
               extDU (baseσ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (ts [ σ ]ty)) (untag (tt′ [ σ ]ty)) (untag (tθ [ σ ]ty))
               ≡ just (extcσ e)
    extDU-[] b Tb (just (⋆ , W′)) (just (B₀ , s′)) (just (B₁ , t′)) (just (Bθ , θ′)) tW ts tt′ tθ eW es et eθ e
      with if-just (overΓ W′ ∧ overΓTy B₀ ∧ overΓ s′ ∧ overΓ t′ ∧ overΓ θ′ ∧ (B₁ ==Ty B₀) ∧
                    (baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)) ∧ (Bθ ==Ty arr B₀ s′ t′) ∧ cellOKc b (dimT B₀) ∧ not (compOn b (dimT B₀))) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] ts es | untag-[] tt′ et | untag-[] tθ eθ =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]ty 0 none B₀ (∧-l p₁))
        (∧-i (bv-[]tm 0 none s′ (∧-l p₂))
        (∧-i (bv-[]tm 0 none t′ (∧-l p₃))
        (∧-i (bv-[]tm 0 none θ′ (∧-l p₄))
        (∧-i (==Ty-[] B₁ B₀ σ (∧-l p₅))
        (∧-i (subst (λ X → T (X ==Ty arr ⋆ (W′ [ σ ]tm) (subOf (nOf b) (Tb [ σ ]tel)))) (baseT-[] B₀)
                    (==Ty-[] (baseT B₀) (arr ⋆ W′ (subOf (nOf b) Tb)) σ (∧-l p₆)))
             (∧-i (==Ty-[] Bθ (arr B₀ s′ t′) σ (∧-l p₇))
                  (subst (λ k → T (cellOKc b k ∧ not (compOn b k))) (sym (dimT-[] B₀ σ)) (∧-r {Bθ ==Ty arr B₀ s′ t′} p₇))))))))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓTy B₀} p₁
      p₃ = ∧-r {overΓ s′} p₂
      p₄ = ∧-r {overΓ t′} p₃
      p₅ = ∧-r {overΓ θ′} p₄
      p₆ = ∧-r {B₁ ==Ty B₀} p₅
      p₇ = ∧-r {baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)} p₆
    extDU-[] b Tb nothing _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-[] b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-[] b Tb (just (⋆ , _)) nothing _ _ _ _ _ _ _ _ _ _ ()
    extDU-[] b Tb (just (⋆ , _)) (just _) nothing _ _ _ _ _ _ _ _ _ ()
    extDU-[] b Tb (just (⋆ , _)) (just _) (just _) nothing _ _ _ _ _ _ _ _ ()

    extDM-[] : ∀ Tel b rest {e} → extDM Tel (just (b , rest)) ≡ just e →
               extDM (Tel [ σ ]tel) (just (baseσ b , mapE rest)) ≡ just (extcσ e)
    extDM-[] Tel b (([] , tW) ∷ ([] , ts) ∷ ([] , tt′) ∷ ([] , tθ) ∷ []) p rewrite takeC-[] (Base.size b) Tel =
      extDU-[] b (takeC (Base.size b) Tel) (untag tW) (untag ts) (untag tt′) (untag tθ) tW ts tt′ tθ refl refl refl refl p
    extDM-[] Tel b [] ()
    extDM-[] Tel b ((_ ∷ _ , _) ∷ _) ()
    extDM-[] Tel b (([] , _) ∷ []) ()
    extDM-[] Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extDM-[] Tel b (([] , _) ∷ ([] , _) ∷ []) ()
    extDM-[] Tel b (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extDM-[] Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) ()
    extDM-[] Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extDM-[] Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ ([] , _) ∷ _ ∷ _) ()

    extD-[] : ∀ n Tel {e} → extD n Tel ≡ just e → extD n (Tel [ σ ]tel) ≡ just (extcσ e)
    extD-[] n Tel p with baseE n (entries Tel) in q
    ... | just (b , rest) rewrite entries-[] Tel | baseE-[] n (entries Tel) q = extDM-[] Tel b rest p
    ... | nothing with p
    ...   | ()

    introCTelOf-[] : ∀ Tb b W B₀ s t β → introCTelOf Tb b W B₀ s t β [ σ ]tel
                     ≡ introCTelOf (Tb [ σ ]tel) (baseσ b) (W [ σ ]tm) (B₀ [ σ ]ty) (s [ σ ]tm) (t [ σ ]tm) (β [ σ ]tm)
    introCTelOf-[] Tb b W B₀ s t β
      rewrite addAll-[] (Tb ▸ tag ⋆ W ▸ tag B₀ s ▸ tag B₀ t ▸ tag (cβTy b Tb B₀ s t) β)
                        (cellPremEs b W (cβTy b Tb B₀ s t) β (Base.size b + 4))
            | cellPremEs-[] b W (cβTy b Tb B₀ s t) β (Base.size b + 4)
            | cβTy-[] b Tb B₀ s t = refl

    introCOf-[] : ∀ Tb b W B₀ s t β → introCOf Tb b W B₀ s t β [ σ ]tm
                  ≡ introCOf (Tb [ σ ]tel) (baseσ b) (W [ σ ]tm) (B₀ [ σ ]ty) (s [ σ ]tm) (t [ σ ]tm) (β [ σ ]tm)
    introCOf-[] Tb b W B₀ s t β rewrite introCTelOf-[] Tb b W B₀ s t β = refl

    introCTy-[] : ∀ e → introCTy e [ σ ]ty ≡ introCTy (extcσ e)
    introCTy-[] (extc b Tb W B₀ s t β) = refl

    epsCTy-[] : ∀ e → epsCTy e [ σ ]ty ≡ epsCTy (extcσ e)
    epsCTy-[] (extc b Tb W B₀ s t β)
      rewrite cβTy-[] b Tb B₀ s t
            | wh-[] (introCOf Tb b W B₀ s t β) (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb)
            | introCOf-[] Tb b W B₀ s t β = refl

    etaCTy-[] : ∀ e → etaCTy e [ σ ]ty ≡ etaCTy (extcσ e)
    etaCTy-[] (extc b Tb W B₀ s t θ)
      rewrite introCOf-[] Tb b W B₀ s t (wh θ (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb))
            | wh-[] θ (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb) = refl

    onExtC-[] : ∀ F m {e} → m ≡ just e → (∀ e → F e [ σ ]ty ≡ F (extcσ e)) →
                onExtC F (just (extcσ e)) ≡ (onExtC F m) [ σ ]ty
    onExtC-[] F (just e) refl c = sym (c e)

    sideC : ∀ y Tel → T (is-just (extC y Tel)) → T (is-just (extC y (Tel [ σ ]tel)))
    sideC y Tel p = is-just-intro (extC-[] y Tel (snd (is-just-elim (extC y Tel) p)))

    sideD : ∀ y Tel → T (is-just (extD y Tel)) → T (is-just (extD y (Tel [ σ ]tel)))
    sideD y Tel p = is-just-intro (extD-[] y Tel (snd (is-just-elim (extD y Tel) p)))

    resC : ∀ F → (∀ e → F e [ σ ]ty ≡ F (extcσ e)) → ∀ y Tel → T (is-just (extC y Tel)) →
           onExtC F (extC y (Tel [ σ ]tel)) ≡ (onExtC F (extC y Tel)) [ σ ]ty
    resC F c y Tel p =
      let (e , q) = is-just-elim (extC y Tel) p
      in trans (cong (onExtC F) (extC-[] y Tel q)) (onExtC-[] F (extC y Tel) q c)

    resD : ∀ F → (∀ e → F e [ σ ]ty ≡ F (extcσ e)) → ∀ y Tel → T (is-just (extD y Tel)) →
           onExtC F (extD y (Tel [ σ ]tel)) ≡ (onExtC F (extD y Tel)) [ σ ]ty
    resD F c y Tel p =
      let (e , q) = is-just-elim (extD y Tel) p
      in trans (cong (onExtC F) (extD-[] y Tel q)) (onExtC-[] F (extD y Tel) q c)

    ------------------------------------------------------------------
    -- The laws at a SUB former.

    sideB : ∀ y Tel → T (is-just (baseOf y Tel)) → T (is-just (baseOf y (Tel [ σ ]tel)))
    sideB y Tel p = is-just-intro (baseOf-[] y Tel (snd (is-just-elim (baseOf y Tel) p)))

    sideI : ∀ y Tel → T (is-just (extI y Tel)) → T (is-just (extI y (Tel [ σ ]tel)))
    sideI y Tel p = is-just-intro (extI-[] y Tel (snd (is-just-elim (extI y Tel) p)))

    sideE : ∀ y Tel → T (is-just (extE y Tel)) → T (is-just (extE y (Tel [ σ ]tel)))
    sideE y Tel p = is-just-intro (extE-[] y Tel (snd (is-just-elim (extE y Tel) p)))

    side-stable : ∀ k y Tel → T (side k y Tel) → T (side k y (Tel [ σ ]tel))
    side-stable sSub   y Tel p = sideB y Tel p
    side-stable sIota  y Tel p = sideB y Tel p
    side-stable sIntro y Tel p = sideI y Tel p
    side-stable sEps   y Tel p = sideI y Tel p
    side-stable sEpsI  y Tel p = sideI y Tel p
    side-stable sEpsL  y Tel p = sideI y Tel p
    side-stable sEpsR  y Tel p = sideI y Tel p
    side-stable sEta   y Tel p = sideE y Tel p
    side-stable sEtaI  y Tel p = sideE y Tel p
    side-stable sEtaL  y Tel p = sideE y Tel p
    side-stable sEtaR  y Tel p = sideE y Tel p
    side-stable sIntroC y Tel p = sideC y Tel p
    side-stable sEpsC   y Tel p = sideC y Tel p
    side-stable sEpsCI  y Tel p = sideC y Tel p
    side-stable sEpsCL  y Tel p = sideC y Tel p
    side-stable sEpsCR  y Tel p = sideC y Tel p
    side-stable sEtaC   y Tel p = sideD y Tel p
    side-stable sEtaCI  y Tel p = sideD y Tel p
    side-stable sEtaCL  y Tel p = sideD y Tel p
    side-stable sEtaCR  y Tel p = sideD y Tel p
    side-stable sMk    y Tel p rewrite marksOf-[] Tel = p

    args-stable : ∀ k y Tel → args k y (Tel [ σ ]tel) ≡ (args k y Tel) [ σ ]tel
    args-stable sMk y Tel rewrite marksOf-[] Tel with marksOf Tel
    ... | just ms = sym (diskArgs-[] y ms)
    ... | nothing = refl
    args-stable sSub   y Tel = refl
    args-stable sIota  y Tel = refl
    args-stable sIntro y Tel = refl
    args-stable sEps   y Tel = refl
    args-stable sEpsI  y Tel = refl
    args-stable sEpsL  y Tel = refl
    args-stable sEpsR  y Tel = refl
    args-stable sEta   y Tel = refl
    args-stable sEtaI  y Tel = refl
    args-stable sEtaL  y Tel = refl
    args-stable sEtaR  y Tel = refl
    args-stable sIntroC y Tel = refl
    args-stable sEpsC y Tel = refl
    args-stable sEpsCI y Tel = refl
    args-stable sEpsCL y Tel = refl
    args-stable sEpsCR y Tel = refl
    args-stable sEtaC y Tel = refl
    args-stable sEtaCI y Tel = refl
    args-stable sEtaCL y Tel = refl
    args-stable sEtaCR y Tel = refl

    resI : ∀ F → (∀ e → F e [ σ ]ty ≡ F (extσ e)) → ∀ y Tel → T (is-just (extI y Tel)) →
           onExt F (extI y (Tel [ σ ]tel)) ≡ (onExt F (extI y Tel)) [ σ ]ty
    resI F c y Tel p =
      let (e , q) = is-just-elim (extI y Tel) p
      in trans (cong (onExt F) (extI-[] y Tel q)) (onExt-[] F (extI y Tel) q c)

    resE : ∀ F → (∀ e → F e [ σ ]ty ≡ F (extσ e)) → ∀ y Tel → T (is-just (extE y Tel)) →
           onExt F (extE y (Tel [ σ ]tel)) ≡ (onExt F (extE y Tel)) [ σ ]ty
    resE F c y Tel p =
      let (e , q) = is-just-elim (extE y Tel) p
      in trans (cong (onExt F) (extE-[] y Tel q)) (onExt-[] F (extE y Tel) q c)

    res-stable : ∀ k y Tel → T (side k y Tel) → res k y (Tel [ σ ]tel) ≡ (res k y Tel) [ σ ]ty
    res-stable sSub   y Tel p = refl
    res-stable sIota  y Tel p =
      let (b , q) = is-just-elim (baseOf y Tel) p
      in trans (cong (resIota (Tel [ σ ]tel)) (baseOf-[] y Tel q))
               (cong (λ m → resIota Tel m [ σ ]ty) (sym q))
    res-stable sIntro y Tel p = resI introTy introTy-[] y Tel p
    res-stable sEps   y Tel p = resI epsTy epsTy-[] y Tel p
    res-stable sEpsI  y Tel p =
      trans (cong revTy (res-stable sEps y Tel p)) (sym (revTy-[] (res sEps y Tel)))
    res-stable sEpsL  y Tel p
      rewrite lawL-[] (res sEps y Tel) (bnd (inj sEps) y Tel ⟨⟩) (bnd (inj sEpsI) y Tel ⟨⟩)
            | res-stable sEps y Tel p = refl
    res-stable sEpsR  y Tel p
      rewrite lawR-[] (res sEps y Tel) (bnd (inj sEps) y Tel ⟨⟩) (bnd (inj sEpsI) y Tel ⟨⟩)
            | res-stable sEps y Tel p = refl
    res-stable sEta   y Tel p = resE etaTy etaTy-[] y Tel p
    res-stable sEtaI  y Tel p =
      trans (cong revTy (res-stable sEta y Tel p)) (sym (revTy-[] (res sEta y Tel)))
    res-stable sEtaL  y Tel p
      rewrite lawL-[] (res sEta y Tel) (bnd (inj sEta) y Tel ⟨⟩) (bnd (inj sEtaI) y Tel ⟨⟩)
            | res-stable sEta y Tel p = refl
    res-stable sEtaR  y Tel p
      rewrite lawR-[] (res sEta y Tel) (bnd (inj sEta) y Tel ⟨⟩) (bnd (inj sEtaI) y Tel ⟨⟩)
            | res-stable sEta y Tel p = refl
    res-stable sIntroC y Tel p = resC introCTy introCTy-[] y Tel p
    res-stable sEpsC   y Tel p = resC epsCTy epsCTy-[] y Tel p
    res-stable sEpsCI  y Tel p =
      trans (cong revTy (res-stable sEpsC y Tel p)) (sym (revTy-[] (res sEpsC y Tel)))
    res-stable sEpsCL  y Tel p
      rewrite lawL-[] (res sEpsC y Tel) (bnd (inj sEpsC) y Tel ⟨⟩) (bnd (inj sEpsCI) y Tel ⟨⟩)
            | res-stable sEpsC y Tel p = refl
    res-stable sEpsCR  y Tel p
      rewrite lawR-[] (res sEpsC y Tel) (bnd (inj sEpsC) y Tel ⟨⟩) (bnd (inj sEpsCI) y Tel ⟨⟩)
            | res-stable sEpsC y Tel p = refl
    res-stable sEtaC   y Tel p = resD etaCTy etaCTy-[] y Tel p
    res-stable sEtaCI  y Tel p =
      trans (cong revTy (res-stable sEtaC y Tel p)) (sym (revTy-[] (res sEtaC y Tel)))
    res-stable sEtaCL  y Tel p
      rewrite lawL-[] (res sEtaC y Tel) (bnd (inj sEtaC) y Tel ⟨⟩) (bnd (inj sEtaCI) y Tel ⟨⟩)
            | res-stable sEtaC y Tel p = refl
    res-stable sEtaCR  y Tel p
      rewrite lawR-[] (res sEtaC y Tel) (bnd (inj sEtaC) y Tel ⟨⟩) (bnd (inj sEtaCI) y Tel ⟨⟩)
            | res-stable sEtaC y Tel p = refl
    res-stable sMk    y Tel p = sym (dtyB-[] y)
