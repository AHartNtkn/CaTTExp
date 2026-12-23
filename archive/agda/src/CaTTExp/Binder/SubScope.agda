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

    ------------------------------------------------------------------
    -- The higher clause.

    lwh-sc : ∀ D x c C → T (scTm? n D) → T (scTm? n x) → T (scTm? n c) → T (scTy? n C) →
             T (scTm? n (lwh D x c C))
    lwh-sc D x c C pD px pc pC = CS.lwI-sc 0 (dimT C) x D c C true (λ _ → px) pD pc pC

    lwhTy-sc : ∀ D x C → T (scTm? n D) → T (scTm? n x) → T (scTy? n C) → T (scTy? n (lwhTy D x C))
    lwhTy-sc D x ⋆                     _  _  _ = tt
    lwhTy-sc D x (arr ⋆ W Z)           pD _  p = mkArr tt pD (arrT ⋆ W p)
    lwhTy-sc D x (arr (arr A a b) s t) pD px p =
      mkArr (lwhTy-sc D x (arr A a b) pD px (arrA (arr A a b) p))
            (lwh-sc D x s (arr A a b) pD px (arrS (arr A a b) s p) (arrA (arr A a b) p))
            (lwh-sc D x t (arr A a b) pD px (arrT (arr A a b) s p) (arrA (arr A a b) p))

    -- the level-2 component premise
    idPre-sc : ∀ p → T (scSub? n (idPre p))
    idPre-sc zero    = tt
    idPre-sc (suc p) = snocS (idPre-sc p) tt

    tySrc-sc : ∀ A → T (scTy? n A) → T (scTm? n (tySrc A))
    tySrc-sc ⋆           _ = tt
    tySrc-sc (arr A a c) p = ∧-l {scTm? n a} (∧-r {scTy? n A} p)

    tyTgt-sc : ∀ A → T (scTy? n A) → T (scTm? n (tyTgt A))
    tyTgt-sc ⋆           _ = tt
    tyTgt-sc (arr A a c) p = ∧-r {scTm? n a} (∧-r {scTy? n A} p)

    compC-sc : ∀ b W o → T (scB? b) → T (scTm? n W) → T (scTy? n (compC b W o))
    compC-sc b W o pb pW = mkArr (mkArr tt (bT-sc b pb) pW) tt tt

    compT-sc : ∀ b W o → T (scB? b) → T (scTm? n W) → T (scTm? n (compT b W o))
    compT-sc b W o pb pW =
      wh-sc (bvar 0 (suc (suc o))) (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o)))) tt (compC-sc b W o pb pW) (bL-sc b pb) tt

    opaque
      unfolding compTm compA
      compA-sc : ∀ b W Bβ β o → T (scB? b) → T (scTm? n W) → T (scTy? n Bβ) → T (scTm? n β) →
                 T (scTy? n (compA b W Bβ β o))
      compA-sc b W Bβ β o pb pW pB pβ =
        CT.ScopeT.cylTyT-sc n (compD Bβ β (suc (suc (suc o))))
          (snocS (idPre-sc (suc (suc (suc o)))) (tySrc-sc Bβ pB)) (snocS (idPre-sc (suc (suc (suc o)))) (tyTgt-sc Bβ pB)) (λ _ → pβ)
          (compT b W o) (whTy (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o)))))
          (compT-sc b W o pb pW)
          (whTy-sc (compC b W o) (Base.Lob b) (bvar 0 (suc (suc (suc o)))) (compC-sc b W o pb pW) (bL-sc b pb) tt)

      compTm-sc : ∀ b W Bβ β o → T (scB? b) → T (scTm? n W) → T (scTy? n Bβ) → T (scTm? n β) →
                  T (scTm? n (compTm b W Bβ β o))
      compTm-sc b W Bβ β o pb pW pB pβ =
        CT.ScopeT.cylT-sc n (compD Bβ β (suc (suc (suc o))))
          (snocS (idPre-sc (suc (suc (suc o)))) (tySrc-sc Bβ pB)) (snocS (idPre-sc (suc (suc (suc o)))) (tyTgt-sc Bβ pB)) (λ _ → pβ)
          (compT b W o) (compT-sc b W o pb pW)

    compEs-sc : ∀ b W Bβ β o → T (scB? b) → T (scTm? n W) → T (scTy? n Bβ) → T (scTm? n β) →
                T (scEs (compEs b W Bβ β o))
    compEs-sc b W Bβ β o pb pW pB pβ =
      ∧-i {scTy? n (arr ⋆ (Base.Tob b) W)} pTW
        (∧-i {scTy? n (arr ⋆ (Base.Tob b) W)} pTW
          (∧-i {scTy? n (compC b W o)} (compC-sc b W o pb pW)
            (∧-i {scTy? n (arr ⋆ W (Base.Lob b))} (mkArr tt pW (bL-sc b pb))
              (∧-i {scTy? n (tag (compA b W Bβ β o) (mkOf (nthMs 1 (Base.prof b)) (compA b W Bβ β o) (compTm b W Bβ β o)))}
                   (mkArr pA pm pm) tt))))
      where
      pTW = mkArr tt (bT-sc b pb) pW
      pA = compA-sc b W Bβ β o pb pW pB pβ
      pm = mkOf-sc (nthMs 1 (Base.prof b)) (compA b W Bβ β o) (compTm b W Bβ β o) pA (compTm-sc b W Bβ β o pb pW pB pβ)

    ifE-sc : ∀ c (xs : Es) → T (scEs xs) → T (scEs (if c then xs else []))
    ifE-sc true  xs p = p
    ifE-sc false xs p = tt

    cellPremAt₀-sc : ∀ k b W Bβ β o → T (scB? b) → T (scTm? n W) → T (scTy? n Bβ) → T (scTm? n β) →
                    T (scEs (cellPremAt₀ k b W Bβ β o))
    cellPremAt₀-sc k b W Bβ β o pb pW pB pβ with k <ℕ suc (nOf b)
    ... | true =
      ∧-i {scTy? n (arr ⋆ (Base.Tob b) W)} (mkArr tt (bT-sc b pb) pW)
        (∧-i {scTy? n (let A = lwhTy (Base.Tob b) (bvar 0 o) Bβ
                       in tag A (mkOf (nthMs (k ∸ 1) (Base.prof b)) A (lwh (Base.Tob b) (bvar 0 o) β Bβ)))}
             (mkArr pA pm pm) (ifE-sc (compOn b k) _ (compEs-sc b W Bβ β (suc (suc o)) pb pW pB pβ)))
      where
      pA = lwhTy-sc (Base.Tob b) (bvar 0 o) Bβ (bT-sc b pb) tt pB
      pm = mkOf-sc (nthMs (k ∸ 1) (Base.prof b)) (lwhTy (Base.Tob b) (bvar 0 o) Bβ) (lwh (Base.Tob b) (bvar 0 o) β Bβ)
                   pA (lwh-sc (Base.Tob b) (bvar 0 o) β Bβ (bT-sc b pb) tt pβ pB)
    ... | false with isInvTail (Base.tail b)
    ...   | true  = ∧-i {scTy? n (tag Bβ (mkOf (minv ∷ []) Bβ β))}
                        (mkArr pB (mkOf-sc (minv ∷ []) Bβ β pB pβ) (mkOf-sc (minv ∷ []) Bβ β pB pβ)) tt
    ...   | false = tt

    cellPremAt-sc : ∀ k b W Bβ β o → T (scB? b) → T (scTm? n W) → T (scTy? n Bβ) → T (scTm? n β) →
                    T (scEs (cellPremAt k b W Bβ β o))
    cellPremAt-sc k b W Bβ β o pb pW pB pβ with consCase b k
    ... | true  = ∧-i {scTy? n (tag Bβ (mkOf (minv ∷ []) Bβ β))}
                      (mkArr pB (mkOf-sc (minv ∷ []) Bβ β pB pβ) (mkOf-sc (minv ∷ []) Bβ β pB pβ)) tt
    ... | false = cellPremAt₀-sc k b W Bβ β o pb pW pB pβ

    cβTy-sc : ∀ b Tb B₀ s t → T (scB? b) → T (scTel? n Tb) → T (scTy? n B₀) → T (scTm? n s) → T (scTm? n t) →
              T (scTy? n (cβTy b Tb B₀ s t))
    cβTy-sc b Tb B₀ s t pb pTb pB ps pt =
      whTy-sc (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb) (mkArr pB ps pt) (bL-sc b pb) (bndS pTb)

    scC? : ExtC → Bool
    scC? (extc b Tb W B₀ s t β) = scB? b ∧ scTel? n Tb ∧ scTm? n W ∧ scTy? n B₀ ∧ scTm? n s ∧ scTm? n t ∧ scTm? n β

    record ScC (e : ExtC) : Set where
      constructor scc
      field
        cb  : T (scB? (ExtC.b e))
        cTb : T (scTel? n (ExtC.Tb e))
        cW  : T (scTm? n (ExtC.W e))
        cB  : T (scTy? n (ExtC.B₀ e))
        cs  : T (scTm? n (ExtC.s e))
        ct  : T (scTm? n (ExtC.t e))
        cβ  : T (scTm? n (ExtC.β e))

    unC : ∀ e → T (scC? e) → ScC e
    unC (extc b Tb W B₀ s t β) p =
      scc (∧-l {scB? b} p) (∧-l {scTel? n Tb} q1) (∧-l {scTm? n W} q2) (∧-l {scTy? n B₀} q3)
          (∧-l {scTm? n s} q4) (∧-l {scTm? n t} q5) (∧-r {scTm? n t} q5)
      where
      q1 = ∧-r {scB? b} p
      q2 = ∧-r {scTel? n Tb} q1
      q3 = ∧-r {scTm? n W} q2
      q4 = ∧-r {scTy? n B₀} q3
      q5 = ∧-r {scTm? n s} q4

    mkC : ∀ {a b c d e f g} → T a → T b → T c → T d → T e → T f → T g → T (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g)
    mkC {a} {b} {c} {d} {e} {f} pa pb pc pd pe pf pg =
      ∧-i {a} pa (∧-i {b} pb (∧-i {c} pc (∧-i {d} pd (∧-i {e} pe (∧-i {f} pf pg)))))

    extCU-sc : ∀ b Tb mW ms′ mt mβ ρs tW ts tt′ tβ {e} → untag tW ≡ mW → untag ts ≡ ms′ → untag tt′ ≡ mt → untag tβ ≡ mβ →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n ts) → T (scTy? n tt′) → T (scTy? n tβ) →
               extCU b Tb mW ms′ mt mβ ρs ≡ just e → T (scC? e)
    extCU-sc b Tb (just (⋆ , W′)) (just (B₀ , s′)) (just (B₁ , t′)) (just (Bβ , β′)) ρs tW ts tt′ tβ eW es et eβ pb pTb pW ps pt pβ e
      with ifj (overΓ W′ ∧ overΓTy B₀ ∧ overΓ s′ ∧ overΓ t′ ∧ overΓ β′ ∧ (B₁ ==Ty B₀) ∧
                (baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)) ∧ (Bβ ==Ty cβTy b Tb B₀ s′ t′) ∧
                cellOK b (dimT B₀) ∧ (ρs ≈Es cellPremEs b W′ Bβ β′ (Base.size b + 4))) e
    ... | _ , refl =
      mkC pb pTb (snd (untag-sc tW pW eW)) (fst (untag-sc ts ps es)) (snd (untag-sc ts ps es))
          (snd (untag-sc tt′ pt et)) (snd (untag-sc tβ pβ eβ))
    extCU-sc b Tb nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-sc b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-sc b Tb (just (⋆ , _)) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-sc b Tb (just (⋆ , _)) (just _) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extCU-sc b Tb (just (⋆ , _)) (just _) (just _) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()

    extCM-sc : ∀ Tel b rest {e} → T (scTel? n Tel) → T (scB? b) → T (scEs rest) →
               extCM Tel (just (b , rest)) ≡ just e → T (scC? e)
    extCM-sc Tel b (([] , tW) ∷ ([] , ts) ∷ ([] , tt′) ∷ ([] , tβ) ∷ ρs) pT pb p e =
      extCU-sc b (takeC (Base.size b) Tel) (untag tW) (untag ts) (untag tt′) (untag tβ) ρs tW ts tt′ tβ refl refl refl refl pb
        (takeC-sc (Base.size b) Tel pT) (∧-l {scTy? n tW} p) (∧-l {scTy? n ts} p1) (∧-l {scTy? n tt′} p2) (∧-l {scTy? n tβ} p3) e
      where
      p1 = ∧-r {scTy? n tW} p
      p2 = ∧-r {scTy? n ts} p1
      p3 = ∧-r {scTy? n tt′} p2
    extCM-sc Tel b [] _ _ _ ()
    extCM-sc Tel b ((_ ∷ _ , _) ∷ _) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ []) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ ([] , _) ∷ []) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) _ _ _ ()
    extCM-sc Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()

    extC-sc : ∀ m Tel {e} → T (scTel? n Tel) → extC m Tel ≡ just e → T (scC? e)
    extC-sc m Tel p e with baseE m (entries Tel) in q
    ... | just (b , rest) =
      let r = baseE-sc m (entries Tel) (entries-sc Tel p) q in extCM-sc Tel b rest p (fst r) (snd r) e
    ... | nothing with e
    ...   | ()

    extDU-sc : ∀ b Tb mW ms′ mt mθ tW ts tt′ tθ {e} → untag tW ≡ mW → untag ts ≡ ms′ → untag tt′ ≡ mt → untag tθ ≡ mθ →
               T (scB? b) → T (scTel? n Tb) → T (scTy? n tW) → T (scTy? n ts) → T (scTy? n tt′) → T (scTy? n tθ) →
               extDU b Tb mW ms′ mt mθ ≡ just e → T (scC? e)
    extDU-sc b Tb (just (⋆ , W′)) (just (B₀ , s′)) (just (B₁ , t′)) (just (Bθ , θ′)) tW ts tt′ tθ eW es et eθ pb pTb pW ps pt pθ e
      with ifj (overΓ W′ ∧ overΓTy B₀ ∧ overΓ s′ ∧ overΓ t′ ∧ overΓ θ′ ∧ (B₁ ==Ty B₀) ∧
                (baseT B₀ ==Ty arr ⋆ W′ (subOf (nOf b) Tb)) ∧ (Bθ ==Ty arr B₀ s′ t′) ∧ cellOKc b (dimT B₀) ∧ not (compOn b (dimT B₀))) e
    ... | _ , refl =
      mkC pb pTb (snd (untag-sc tW pW eW)) (fst (untag-sc ts ps es)) (snd (untag-sc ts ps es))
          (snd (untag-sc tt′ pt et)) (snd (untag-sc tθ pθ eθ))
    extDU-sc b Tb nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-sc b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-sc b Tb (just (⋆ , _)) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-sc b Tb (just (⋆ , _)) (just _) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()
    extDU-sc b Tb (just (⋆ , _)) (just _) (just _) nothing _ _ _ _ _ _ _ _ _ _ _ _ _ _ ()

    extDM-sc : ∀ Tel b rest {e} → T (scTel? n Tel) → T (scB? b) → T (scEs rest) →
               extDM Tel (just (b , rest)) ≡ just e → T (scC? e)
    extDM-sc Tel b (([] , tW) ∷ ([] , ts) ∷ ([] , tt′) ∷ ([] , tθ) ∷ []) pT pb p e =
      extDU-sc b (takeC (Base.size b) Tel) (untag tW) (untag ts) (untag tt′) (untag tθ) tW ts tt′ tθ refl refl refl refl pb
        (takeC-sc (Base.size b) Tel pT) (∧-l {scTy? n tW} p) (∧-l {scTy? n ts} p1) (∧-l {scTy? n tt′} p2) (∧-l {scTy? n tθ} p3) e
      where
      p1 = ∧-r {scTy? n tW} p
      p2 = ∧-r {scTy? n ts} p1
      p3 = ∧-r {scTy? n tt′} p2
    extDM-sc Tel b [] _ _ _ ()
    extDM-sc Tel b ((_ ∷ _ , _) ∷ _) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ []) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ ([] , _) ∷ []) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) _ _ _ ()
    extDM-sc Tel b (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ ([] , _) ∷ _ ∷ _) _ _ _ ()

    extD-sc : ∀ m Tel {e} → T (scTel? n Tel) → extD m Tel ≡ just e → T (scC? e)
    extD-sc m Tel p e with baseE m (entries Tel) in q
    ... | just (b , rest) =
      let r = baseE-sc m (entries Tel) (entries-sc Tel p) q in extDM-sc Tel b rest p (fst r) (snd r) e
    ... | nothing with e
    ...   | ()

    introCTelOf-sc : ∀ Tb b W B₀ s t β → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B₀) →
                     T (scTm? n s) → T (scTm? n t) → T (scTm? n β) → T (scTel? n (introCTelOf Tb b W B₀ s t β))
    introCTelOf-sc Tb b W B₀ s t β pTb pb pW pB ps pt pβ =
      addAll-sc (Tb ▸ tag ⋆ W ▸ tag B₀ s ▸ tag B₀ t ▸ tag (cβTy b Tb B₀ s t) β)
                (cellPremEs b W (cβTy b Tb B₀ s t) β (Base.size b + 4))
        (ext▸ (ext▸ (ext▸ (ext▸ pTb (mkArr tt pW pW)) (mkArr pB ps ps)) (mkArr pB pt pt)) (mkArr pc pβ pβ))
        (cellPremAt-sc (dimT (cβTy b Tb B₀ s t) ∸ 1) b W (cβTy b Tb B₀ s t) β (Base.size b + 4) pb pW pc pβ)
      where
      pc = cβTy-sc b Tb B₀ s t pb pTb pB ps pt

    introCOf-sc : ∀ Tb b W B₀ s t β → T (scTel? n Tb) → T (scB? b) → T (scTm? n W) → T (scTy? n B₀) →
                  T (scTm? n s) → T (scTm? n t) → T (scTm? n β) → T (scTm? n (introCOf Tb b W B₀ s t β))
    introCOf-sc Tb b W B₀ s t β pTb pb pW pB ps pt pβ = bndS (introCTelOf-sc Tb b W B₀ s t β pTb pb pW pB ps pt pβ)

    introCTy-sc : ∀ e → T (scC? e) → T (scTy? n (introCTy e))
    introCTy-sc e@(extc b Tb W B₀ s t β) p = let open ScC (unC e p) in mkArr cB cs ct

    epsCTy-sc : ∀ e → T (scC? e) → T (scTy? n (epsCTy e))
    epsCTy-sc e@(extc b Tb W B₀ s t β) p =
      let open ScC (unC e p) in
      mkArr (cβTy-sc b Tb B₀ s t cb cTb cB cs ct)
            (wh-sc (introCOf Tb b W B₀ s t β) (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb)
                   (introCOf-sc Tb b W B₀ s t β cTb cb cW cB cs ct cβ) (mkArr cB cs ct) (bL-sc b cb) (bndS cTb))
            cβ

    etaCTy-sc : ∀ e → T (scC? e) → T (scTy? n (etaCTy e))
    etaCTy-sc e@(extc b Tb W B₀ s t θ) p =
      let open ScC (unC e p) in
      mkArr (mkArr cB cs ct)
            (introCOf-sc Tb b W B₀ s t (wh θ (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb)) cTb cb cW cB cs ct
               (wh-sc θ (arr B₀ s t) (Base.Lob b) (iotaOf (nOf b) Tb) cβ (mkArr cB cs ct) (bL-sc b cb) (bndS cTb)))
            cβ

    onExtC-sc : ∀ F m → (∀ e → T (scC? e) → T (scTy? n (F e))) → (∀ {e} → m ≡ just e → T (scC? e)) →
                T (scTy? n (onExtC F m))
    onExtC-sc F (just e) f g = f e (g refl)
    onExtC-sc F nothing  f g = tt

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
    res-sc sIntroC y Δ p = onExtC-sc introCTy (extC y Δ) introCTy-sc (extC-sc y Δ p)
    res-sc sEpsC   y Δ p = onExtC-sc epsCTy (extC y Δ) epsCTy-sc (extC-sc y Δ p)
    res-sc sEpsCI  y Δ p = revTy-sc (res sEpsC y Δ) (res-sc sEpsC y Δ p)
    res-sc sEpsCL  y Δ p = lawL-sc (res sEpsC y Δ) _ _ (res-sc sEpsC y Δ p) (bndS p) (bndS p)
    res-sc sEpsCR  y Δ p = lawR-sc (res sEpsC y Δ) _ _ (res-sc sEpsC y Δ p) (bndS p) (bndS p)
    res-sc sEtaC   y Δ p = onExtC-sc etaCTy (extD y Δ) etaCTy-sc (extD-sc y Δ p)
    res-sc sEtaCI  y Δ p = revTy-sc (res sEtaC y Δ) (res-sc sEtaC y Δ p)
    res-sc sEtaCL  y Δ p = lawL-sc (res sEtaC y Δ) _ _ (res-sc sEtaC y Δ p) (bndS p) (bndS p)
    res-sc sEtaCR  y Δ p = lawR-sc (res sEtaC y Δ) _ _ (res-sc sEtaC y Δ p) (bndS p) (bndS p)
    res-sc sMk    y Δ p = dtyB-sc y
