------------------------------------------------------------------------
-- SUB's result types are scoped where the telescope is
-- (BinderLaws.res-sc, ledger S64(c⁗)(ii″)): every free variable of a
-- result comes from an entry of the telescope, read off by baseOf,
-- extI and extE, and the constructions (composites, intro and its
-- premise entries, whiskers, identities and vertical composites of the
-- inverse laws) only combine such terms with bound variables and
-- closed coherences.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Sub
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.ComprehensionLaws

module CaTTExp.Binder.SubScope where

module SubScopeGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : SKind → B) (top? : K → Bool) (topB? : B → Bool) where

  open Syntax K B
  open SubConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB?
  open CaTTExp.Binder.SyntaxLemmas K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound
  module CLw = CaTTExp.Binder.ComprehensionLaws.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj sMk)

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q

  module Scp (n : Nat) where

    open CLw.Scp n public

    ifm : ∀ {X : Set} c {m : Maybe X} {r} → (if c then m else nothing) ≡ just r → T c × (m ≡ just r)
    ifm true  e = tt , e
    ifm false ()

    ------------------------------------------------------------------
    -- Reading the telescope.

    scB? : Base → Bool
    scB? b = scTm? n (Base.Tob b) ∧ scTm? n (Base.Lob b)

    bT-sc : ∀ b → T (scB? b) → T (scTm? n (Base.Tob b))
    bT-sc b p = ∧-l {scTm? n (Base.Tob b)} p

    bL-sc : ∀ b → T (scB? b) → T (scTm? n (Base.Lob b))
    bL-sc b p = ∧-r {scTm? n (Base.Tob b)} p

    profRest : Prof → Es
    profRest (_ , _ , rest) = rest

    readProf-sc : ∀ m T₀ L₀ es {r} → T (scEs es) → readProf m T₀ L₀ es ≡ just r → T (scEs (profRest r))
    readProf-sc m       T₀ L₀ [] _ ()
    readProf-sc zero    T₀ L₀ ((ms , A) ∷ es) p e with ifj (A ==Ty tag ⋆ L₀) e
    ... | _ , refl = ∧-r {scTy? n A} p
    readProf-sc (suc m) T₀ L₀ ((ms , A) ∷ es) p e with ifm (A ==Ty tag ⋆ T₀) e
    ... | _ , e′ with readProf m T₀ L₀ es in q
    ...   | just (ps , τ , rest) with e′
    ...     | refl = readProf-sc m T₀ L₀ es (∧-r {scTy? n A} p) q
    readProf-sc (suc m) T₀ L₀ ((ms , A) ∷ es) p e | _ , () | nothing

    baseR-sc : ∀ T₀ L₀ pr {r} → T (scTm? n T₀) → T (scTm? n L₀) → T (scEs (profRest pr)) →
               baseR T₀ L₀ (just pr) ≡ just r → T (scB? (fst r)) × T (scEs (snd r))
    baseR-sc T₀ L₀ (ps , τ , rest) pT pL pr e
      with ifj (isTop T₀ ∧ overΓ L₀ ∧ allL closedMs ps ∧ closedMs τ) e
    ... | _ , refl = ∧-i {scTm? n T₀} pT pL , pr

    baseU-sc : ∀ m mT mL es tT tL {r} → untag tT ≡ mT → untag tL ≡ mL →
               T (scTy? n tT) → T (scTy? n tL) → T (scEs es) →
               baseU m mT mL es ≡ just r → T (scB? (fst r)) × T (scEs (snd r))
    baseU-sc m (just (⋆ , T₀)) (just (⋆ , L₀)) es tT tL eT eL pT pL pes e with readProf m T₀ L₀ es in q
    ... | just pr = baseR-sc T₀ L₀ pr (snd (untag-sc tT pT eT)) (snd (untag-sc tL pL eL)) (readProf-sc m T₀ L₀ es pes q) e
    ... | nothing with e
    ...   | ()
    baseU-sc m nothing                _ _ _ _ _ _ _ _ _ ()
    baseU-sc m (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ ()
    baseU-sc m (just (⋆ , _)) nothing                _ _ _ _ _ _ _ _ ()
    baseU-sc m (just (⋆ , _)) (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ ()

    baseE-sc : ∀ m es {r} → T (scEs es) → baseE m es ≡ just r → T (scB? (fst r)) × T (scEs (snd r))
    baseE-sc m (([] , tT) ∷ ([] , tL) ∷ es) p e =
      baseU-sc m (untag tT) (untag tL) es tT tL refl refl
        (∧-l {scTy? n tT} p) (∧-l {scTy? n tL} (∧-r {scTy? n tT} p)) (∧-r {scTy? n tL} (∧-r {scTy? n tT} p)) e
    baseE-sc m [] _ ()
    baseE-sc m ((_ ∷ _ , _) ∷ _) _ ()
    baseE-sc m (([] , _) ∷ []) _ ()
    baseE-sc m (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ ()

    baseOf-sc : ∀ m Tel {b} → T (scTel? n Tel) → baseOf m Tel ≡ just b → T (scB? b)
    baseOf-sc m Tel p e with baseE m (entries Tel) in q
    ... | just (b , []) with e
    ...   | refl = fst (baseE-sc m (entries Tel) (entries-sc Tel p) q)
    baseOf-sc m Tel p e | just (b , _ ∷ _) with e
    ...   | ()
    baseOf-sc m Tel p e | nothing with e
    ...   | ()

    scX? : Ext → Bool
    scX? (ext b Tb W h) = scB? b ∧ scTel? n Tb ∧ scTm? n W ∧ scTm? n h

    mkX : ∀ {a b c d} → T a → T b → T c → T d → T (a ∧ b ∧ c ∧ d)
    mkX {a} {b} {c} pb pTb pW ph = ∧-i {a} pb (∧-i {b} pTb (∧-i {c} pW ph))

    record ScX (e : Ext) : Set where
      constructor scx
      field
        xTb : T (scTel? n (Ext.Tb e))
        xb  : T (scB? (Ext.b e))
        xW  : T (scTm? n (Ext.W e))
        xh  : T (scTm? n (Ext.h e))

    unX : ∀ e → T (scX? e) → ScX e
    unX (ext b Tb W h) p =
      scx (∧-l {scTel? n Tb} q1) (∧-l {scB? b} p) (∧-l {scTm? n W} q2) (∧-r {scTm? n W} q2)
      where
      q1 = ∧-r {scB? b} p
      q2 = ∧-r {scTel? n Tb} q1

    extIU-sc : ∀ b Tb mW mh ρs tW th {e} → untag tW ≡ mW → untag th ≡ mh →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n th) →
               extIU b Tb mW mh ρs ≡ just e → T (scX? e)
    extIU-sc b Tb (just (⋆ , W′)) (just (B′ , h′)) ρs tW th eW eh pb pTb pW ph e
      with ifj (overΓ W′ ∧ overΓ h′ ∧ (B′ ==Ty arr ⋆ W′ (Base.Lob b)) ∧ (ρs ≈Es premEntriesOf b W′ h′)) e
    ... | _ , refl = mkX pb pTb (snd (untag-sc tW pW eW)) (snd (untag-sc th ph eh))
    extIU-sc b Tb nothing                _ _ _ _ _ _ _ _ _ _ ()
    extIU-sc b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ ()
    extIU-sc b Tb (just (⋆ , _)) nothing   _ _ _ _ _ _ _ _ _ ()

    extIM-sc : ∀ Tel b rest {e} → T (scTel? n Tel) → T (scB? b) → T (scEs rest) →
               extIM Tel (just (b , rest)) ≡ just e → T (scX? e)
    extIM-sc Tel b (([] , tW) ∷ ([] , th) ∷ ρs) pT pb p e =
      extIU-sc b (takeC (Base.size b) Tel) (untag tW) (untag th) ρs tW th refl refl pb
        (takeC-sc (Base.size b) Tel pT) (∧-l {scTy? n tW} p) (∧-l {scTy? n th} (∧-r {scTy? n tW} p)) e
    extIM-sc Tel b [] _ _ _ ()
    extIM-sc Tel b ((_ ∷ _ , _) ∷ _) _ _ _ ()
    extIM-sc Tel b (([] , _) ∷ []) _ _ _ ()
    extIM-sc Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()

    extI-sc : ∀ m Tel {e} → T (scTel? n Tel) → extI m Tel ≡ just e → T (scX? e)
    extI-sc m Tel p e with baseE m (entries Tel) in q
    ... | just (b , rest) =
      let r = baseE-sc m (entries Tel) (entries-sc Tel p) q in extIM-sc Tel b rest p (fst r) (snd r) e
    ... | nothing with e
    ...   | ()

    extEU-sc : ∀ b Tb mW mf tW tf {e} → untag tW ≡ mW → untag tf ≡ mf →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n tf) →
               extEU b Tb mW mf ≡ just e → T (scX? e)
    extEU-sc b Tb (just (⋆ , W′)) (just (B′ , f′)) tW tf eW ef pb pTb pW pf e
      with ifj (overΓ W′ ∧ overΓ f′ ∧ (B′ ==Ty arr ⋆ W′ (subOf (nOf b) Tb))) e
    ... | _ , refl = mkX pb pTb (snd (untag-sc tW pW eW)) (snd (untag-sc tf pf ef))
    extEU-sc b Tb nothing                _ _ _ _ _ _ _ _ _ ()
    extEU-sc b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ ()
    extEU-sc b Tb (just (⋆ , _)) nothing   _ _ _ _ _ _ _ _ ()

    extEM-sc : ∀ Tel b rest {e} → T (scTel? n Tel) → T (scB? b) → T (scEs rest) →
               extEM Tel (just (b , rest)) ≡ just e → T (scX? e)
    extEM-sc Tel b (([] , tW) ∷ ([] , tf) ∷ []) pT pb p e =
      extEU-sc b (takeC (Base.size b) Tel) (untag tW) (untag tf) tW tf refl refl pb
        (takeC-sc (Base.size b) Tel pT) (∧-l {scTy? n tW} p) (∧-l {scTy? n tf} (∧-r {scTy? n tW} p)) e
    extEM-sc Tel b [] _ _ _ ()
    extEM-sc Tel b ((_ ∷ _ , _) ∷ _) _ _ _ ()
    extEM-sc Tel b (([] , _) ∷ []) _ _ _ ()
    extEM-sc Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extEM-sc Tel b (([] , _) ∷ ([] , _) ∷ _ ∷ _) _ _ _ ()

    extE-sc : ∀ m Tel {e} → T (scTel? n Tel) → extE m Tel ≡ just e → T (scX? e)
    extE-sc m Tel p e with baseE m (entries Tel) in q
    ... | just (b , rest) =
      let r = baseE-sc m (entries Tel) (entries-sc Tel p) q in extEM-sc Tel b rest p (fst r) (snd r) e
    ... | nothing with e
    ...   | ()

    ------------------------------------------------------------------
    -- The constructions.

    wh-sc : ∀ c C z h → T (scTm? n c) → T (scTy? n C) → T (scTm? n z) → T (scTm? n h) →
            T (scTm? n (wh c C z h))
    wh-sc c C z h pc pC pz ph = snocS (snocS (snocS (CS.sph-sc C pC) pc) pz) ph

    whTy-sc : ∀ C z h → T (scTy? n C) → T (scTm? n z) → T (scTm? n h) → T (scTy? n (whTy C z h))
    whTy-sc ⋆                     z h _ _  _  = tt
    whTy-sc (arr ⋆ D W)           z h p pz _  = mkArr tt (arrS ⋆ D p) pz
    whTy-sc (arr (arr A a b) s t) z h p pz ph =
      mkArr (whTy-sc (arr A a b) z h (arrA (arr A a b) p) pz ph)
            (wh-sc s (arr A a b) z h (arrS (arr A a b) s p) (arrA (arr A a b) p) pz ph)
            (wh-sc t (arr A a b) z h (arrT (arr A a b) s p) (arrA (arr A a b) p) pz ph)

    dtyAt-sc : ∀ M o i → T (scTy? n M) → T (scTy? n (dtyAt M o i))
    dtyAt-sc M o zero    p = p
    dtyAt-sc M o (suc i) p = mkArr (dtyAt-sc M o i p) tt tt

    diskBd-sc : ∀ M o i → T (scTy? n M) → T (scEs (diskBd M o i))
    diskBd-sc M o zero    _ = tt
    diskBd-sc M o (suc i) p =
      scEs-++ (diskBd M o i) (([] , dtyAt M o i) ∷ ([] , dtyAt M o i) ∷ []) (diskBd-sc M o i p)
        (∧-i {scTy? n (dtyAt M o i)} (dtyAt-sc M o i p) (∧-i {scTy? n (dtyAt M o i)} (dtyAt-sc M o i p) tt))

    diskEs-sc : ∀ M o j → T (scTy? n M) → T (scEs (diskEs M o j))
    diskEs-sc M o j p =
      scEs-++ (diskBd M o j) (([] , dtyAt M o j) ∷ []) (diskBd-sc M o j p)
        (∧-i {scTy? n (dtyAt M o j)} (dtyAt-sc M o j p) tt)

    premE-ty-sc : ∀ ms α C z h → T (scTm? n α) → T (scTy? n C) → T (scTm? n z) → T (scTm? n h) →
                  T (scTy? n (premE-ty ms α C z h))
    premE-ty-sc ms α C z h pα pC pz ph = mkArr pA pm pm
      where
      pA = whTy-sc C z h pC pz ph
      pm = mkOf-sc ms (whTy C z h) (wh α C z h) pA (wh-sc α C z h pα pC pz ph)

    tailEs-sc : ∀ b W h o j → T (scB? b) → T (scTm? n W) → T (scTm? n h) → T (scEs (tailEs b W h o j))
    tailEs-sc b W h o j pb pW ph =
      scEs-++ (([] , ⋆) ∷ diskEs M (suc o) j)
              (premE (minv ∷ []) (bvar 0 (suc o + (j + j))) (dtyAt M (suc o) j) (Base.Lob b) h ∷ [])
        (∧-i {true} tt (diskEs-sc M (suc o) j pM))
        (∧-i {scTy? n (premE-ty (minv ∷ []) (bvar 0 (suc o + (j + j))) (dtyAt M (suc o) j) (Base.Lob b) h)}
             (premE-ty-sc (minv ∷ []) (bvar 0 (suc o + (j + j))) (dtyAt M (suc o) j) (Base.Lob b) h
                          tt (dtyAt-sc M (suc o) j pM) (bL-sc b pb) ph) tt)
      where
      M  = arr ⋆ (bvar 0 o) W
      pM : T (scTy? n M)
      pM = mkArr tt tt pW

    levelEs-sc : ∀ b W h o j mss → T (scB? b) → T (scTm? n W) → T (scTm? n h) →
                 T (scEs (levelEs b W h o j mss))
    levelEs-sc b W h o j [] pb pW ph with isInvTail (Base.tail b)
    ... | true  = tailEs-sc b W h o j pb pW ph
    ... | false = tt
    levelEs-sc b W h o j (ms ∷ mss) pb pW ph =
      scEs-++ (diskEs M o j)
              (premE ms (bvar 0 (o + (j + j))) (dtyAt M o j) (Base.Lob b) h
               ∷ levelEs b W h (o + suc (suc (j + j))) (suc j) mss)
        (diskEs-sc M o j pM)
        (∧-i {scTy? n (premE-ty ms (bvar 0 (o + (j + j))) (dtyAt M o j) (Base.Lob b) h)}
             (premE-ty-sc ms (bvar 0 (o + (j + j))) (dtyAt M o j) (Base.Lob b) h
                          tt (dtyAt-sc M o j pM) (bL-sc b pb) ph)
             (levelEs-sc b W h (o + suc (suc (j + j))) (suc j) mss pb pW ph))
      where
      M  = arr ⋆ (Base.Tob b) W
      pM : T (scTy? n M)
      pM = mkArr tt (bT-sc b pb) pW

    premEntriesOf-sc : ∀ b W h → T (scB? b) → T (scTm? n W) → T (scTm? n h) → T (scEs (premEntriesOf b W h))
    premEntriesOf-sc b W h = levelEs-sc b W h (Base.size b + 2) 1 (Base.prof b)

    introTelOf-sc : ∀ Tb b W h → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTm? n h) →
                    T (scTel? n (introTelOf Tb b W h))
    introTelOf-sc Tb b W h pTb pb pW ph =
      addAll-sc (Tb ▸ tag ⋆ W ▸ tag (arr ⋆ W (Base.Lob b)) h) (premEntriesOf b W h)
        (ext▸ (ext▸ pTb (mkArr tt pW pW)) (mkArr (mkArr tt pW (bL-sc b pb)) ph ph))
        (premEntriesOf-sc b W h pb pW ph)

    introOf-sc : ∀ Tb b W h → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTm? n h) →
                 T (scTm? n (introOf Tb b W h))
    introOf-sc Tb b W h pTb pb pW ph = bndS (introTelOf-sc Tb b W h pTb pb pW ph)

    introTy-sc : ∀ e → T (scX? e) → T (scTy? n (introTy e))
    introTy-sc e@(ext b Tb W h) p = let open ScX (unX e p) in mkArr tt xW (bndS xTb)

    epsTy-sc : ∀ e → T (scX? e) → T (scTy? n (epsTy e))
    epsTy-sc e@(ext b Tb W h) p =
      let open ScX (unX e p) in
      mkArr (mkArr tt xW (bL-sc b xb))
            (comp-sc (introOf Tb b W h) (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb)
                     (introOf-sc Tb b W h xTb xb xW xh) (mkArr tt xW (bndS xTb)) (bL-sc b xb) (bndS xTb))
            xh

    etaTy-sc : ∀ e → T (scX? e) → T (scTy? n (etaTy e))
    etaTy-sc e@(ext b Tb W f) p =
      let open ScX (unX e p) in
      mkArr (mkArr tt xW (bndS xTb))
            (introOf-sc Tb b W (comp f (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb)) xTb xb xW
                        (comp-sc f (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb)
                                 xh (mkArr tt xW (bndS xTb)) (bL-sc b xb) (bndS xTb)))
            xh

    revTy-sc : ∀ A → T (scTy? n A) → T (scTy? n (revTy A))
    revTy-sc ⋆           _ = tt
    revTy-sc (arr A s t) p = mkArr (arrA A p) (arrT A s p) (arrS A s p)

    onExt-sc : ∀ F m → (∀ e → T (scX? e) → T (scTy? n (F e))) → (∀ {e} → m ≡ just e → T (scX? e)) →
               T (scTy? n (onExt F m))
    onExt-sc F (just e) f g = f e (g refl)
    onExt-sc F nothing  f g = tt

    res-sc : ∀ k y Δ → T (scTel? n Δ) → T (scTy? n (res k y Δ))
    res-sc sSub   y Δ p = tt
    res-sc sIota  y Δ p with baseOf y Δ in q
    ... | just b  = mkArr tt (bndS p) (bL-sc b (baseOf-sc y Δ p q))
    ... | nothing = tt
    res-sc sIntro y Δ p = onExt-sc introTy (extI y Δ) introTy-sc (extI-sc y Δ p)
    res-sc sEps   y Δ p = onExt-sc epsTy (extI y Δ) epsTy-sc (extI-sc y Δ p)
    res-sc sEpsI  y Δ p = revTy-sc (res sEps y Δ) (res-sc sEps y Δ p)
    res-sc sEpsL  y Δ p = lawL-sc (res sEps y Δ) _ _ (res-sc sEps y Δ p) (bndS p) (bndS p)
    res-sc sEpsR  y Δ p = lawR-sc (res sEps y Δ) _ _ (res-sc sEps y Δ p) (bndS p) (bndS p)
    res-sc sEta   y Δ p = onExt-sc etaTy (extE y Δ) etaTy-sc (extE-sc y Δ p)
    res-sc sEtaI  y Δ p = revTy-sc (res sEta y Δ) (res-sc sEta y Δ p)
    res-sc sEtaL  y Δ p = lawL-sc (res sEta y Δ) _ _ (res-sc sEta y Δ p) (bndS p) (bndS p)
    res-sc sEtaR  y Δ p = lawR-sc (res sEta y Δ) _ _ (res-sc sEta y Δ p) (bndS p) (bndS p)
    res-sc sMk    y Δ p = dtyB-sc y
