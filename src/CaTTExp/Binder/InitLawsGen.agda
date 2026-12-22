------------------------------------------------------------------------
-- The stability laws of INIT's binder interface, former by former,
-- over any set B of formers into which INIT's inject (`inj`); they are
-- the fields of CaTTExp.Binder.Laws.BinderLaws for INIT
-- (CaTTExp.Binder.InitLaws) and for INIT beside DES
-- (CaTTExp.Binder.InitDes).
--
-- Under a substitution σ of the parameters by locally closed terms:
--  * positivity is preserved (a sort stays that sort, and a parameter-only object
--    stays parameter-only; a non-⊤ target may become ⊤, never the
--    reverse), and the selector conditions are unchanged;
--  * the argument telescopes and result types commute with σ, because
--    each is built from Δ by opening and the naturality cylinders of
--    CaTTExp.Binder.Cyl, which commute with σ (CaTTExp.Binder.CylLaws:
--    σ acts on free variables only, and the cylinders' data commute
--    with it); σ does not change the number of sorts, nor which entries
--    the dimension-1 fillers cover (CaTTExp.Binder.CylOK.goodTy-[]).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init

module CaTTExp.Binder.InitLawsGen (K B : Set) (inj : Former → B) (top? : K → Bool) (topB? : B → Bool) where

open import CaTTExp.Binder.Syntax K B
open ConstructionT K B inj top? topB?
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)
open import CaTTExp.Binder.CylOK 𝕊c using (goodTy-[])
import CaTTExp.Binder.CylLaws 𝕊c K₁ as CL

------------------------------------------------------------------------
-- Generic helpers.

if-[]tm : ∀ c x y σ → (if c then x else y) [ σ ]tm ≡ (if c then (x [ σ ]tm) else (y [ σ ]tm))
if-[]tm true  x y σ = refl
if-[]tm false x y σ = refl

⧺-[] : ∀ Γ Ξ σ → (Γ ⧺ Ξ) [ σ ]tel ≡ (Γ [ σ ]tel) ⧺ (Ξ [ σ ]tel)
⧺-[] Γ ε       σ = refl
⧺-[] Γ (Ξ ▸[ ms ] A) σ = cong (_▸[ ms ] (A [ σ ]ty)) (⧺-[] Γ Ξ σ)

dim-[] : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-[] ⋆           σ = refl
dim-[] (arr A _ _) σ = cong suc (dim-[] A σ)

-- Locally closed terms are not sorts and mention no bound variable.
srt-lc : ∀ m t → T (lcTm? 0 t) → srt m t ≡ nothing
srt-lc m (var _)       _ = refl
srt-lc m (bvar e j)    ()
srt-lc m (coh _ _ _)   _ = refl
srt-lc m (cst _)       _ = refl
srt-lc m (bnd _ _ _ _) _ = refl

∨-mono : ∀ a {b b′} → (T b → T b′) → T (a ∨ b) → T (a ∨ b′)
∨-mono true  f p = p
∨-mono false f p = f p

bv0?-lc : ∀ t → T (lcTm? 0 t) → bv0? t ≡ nothing
bv0?-lc (var _)       _ = refl
bv0?-lc (bvar e j)    ()
bv0?-lc (coh _ _ _)   _ = refl
bv0?-lc (cst _)       _ = refl
bv0?-lc (bnd _ _ _ _) _ = refl

private
  ∨ff : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
  ∨ff refl refl = refl

mutual
  mTy-lc : ∀ d A → T (lcTy? d A) → mTy d A ≡ false
  mTy-lc d ⋆ _ = refl
  mTy-lc d (arr A t u) p =
    let (a , q) = T∧ {lcTy? d A} p ; (b , c) = T∧ {lcTm? d t} q in
    ∨ff (mTy-lc d A a) (∨ff (mTm-lc d t b) (mTm-lc d u c))

  mTm-lc : ∀ d t → T (lcTm? d t) → mTm d t ≡ false
  mTm-lc d (var _) _ = refl
  mTm-lc d (bvar e _) p = <→≢ e d p
  mTm-lc d (coh _ _ σ) p = mSub-lc d σ p
  mTm-lc d (cst _) _ = refl
  mTm-lc d (bnd _ _ Δ σ) p =
    let (a , c) = T∧ {lcTel? (suc d) Δ} p in ∨ff (mTel-lc (suc d) Δ a) (mSub-lc d σ c)

  mTel-lc : ∀ d Δ → T (lcTel? d Δ) → mTel d Δ ≡ false
  mTel-lc d ε _ = refl
  mTel-lc d (Δ ▸[ _ ] A) p = let (a , b) = T∧ {lcTel? d Δ} p in ∨ff (mTel-lc d Δ a) (mTy-lc d A b)

  mSub-lc : ∀ d σ → T (lcSub? d σ) → mSub d σ ≡ false
  mSub-lc d ⟨⟩ _ = refl
  mSub-lc d (σ ,ₛ t) p = let (a , b) = T∧ {lcSub? d σ} p in ∨ff (mSub-lc d σ a) (mTm-lc d t b)

------------------------------------------------------------------------
-- Sorts over bases: `basedOK` only reads per-entry data (`Info`), and
-- is monotone in it.

record Rel (I I′ : Info) : Set where
  field
    hs≡ : ∀ j → Info.hs I j ≡ Info.hs I′ j
    ts≡ : ∀ j → Info.ts I j ≡ Info.ts I′ j
    tp→ : ∀ j → T (Info.tp I j) → T (Info.tp I′ j)
    dm≡ : ∀ j → Info.dm I j ≡ Info.dm I′ j
    cm→ : ∀ j x → Info.cm I j ≡ just x → Info.cm I′ j ≡ just x
    iv≡ : ∀ j → Info.iv I j ≡ Info.iv I′ j

hdrGo-ext : ∀ hs hs′ → (∀ j → hs j ≡ hs′ j) → ∀ f j lo → hdrGo hs f j lo ≡ hdrGo hs′ f j lo
hdrGo-ext hs hs′ e zero    j lo = refl
hdrGo-ext hs hs′ e (suc f) j lo rewrite e j with hs′ j
... | nothing = refl
... | just k  = cong (λ z → if k <ℕ lo then 0 else suc z) (hdrGo-ext hs hs′ e f (suc j) (suc k))

findHdr-ext : ∀ hs hs′ → (∀ j → hs j ≡ hs′ j) → ∀ k c j → findHdr hs k c j ≡ findHdr hs′ k c j
findHdr-ext hs hs′ e k zero    j = refl
findHdr-ext hs hs′ e k (suc c) j rewrite e j =
  cong (if eqMN (hs′ j) k then just j else_) (findHdr-ext hs hs′ e k c (suc j))

cmpIs-mono : ∀ m m′ k j p → (∀ x → m ≡ just x → m′ ≡ just x) → T (cmpIs m k j p) → T (cmpIs m′ k j p)
cmpIs-mono (just x) m′ k j p f q rewrite f x refl = q

okB-mono : ∀ {I I′} → Rel I I′ → ∀ n L j → T (okB n L I j) → T (okB n L I′ j)
okB-mono {I} {I′} R n L j p
  rewrite sym (hdrGo-ext (Info.hs I) (Info.hs I′) (Rel.hs≡ R) L n 0)
  with j <ℕ (n + hdrGo (Info.hs I) L n 0)
... | true  = tt
... | false = tgt (Info.ts I j) (Info.ts I′ j) (Rel.ts≡ R j) p
  where
  h = hdrGo (Info.hs I) L n 0
  fh : ∀ k → findHdr (Info.hs I) k h n ≡ findHdr (Info.hs I′) k h n
  fh k = findHdr-ext (Info.hs I) (Info.hs I′) (Rel.hs≡ R) k h n

  based : ∀ k mp → T (okBased I j k h mp) → T (okBased I′ j k h mp)
  based k nothing  q = tt
  based k (just q₀) q rewrite sym (Rel.dm≡ R j) | sym (Rel.dm≡ R (suc j)) | sym (Rel.iv≡ R (suc j)) =
    let (a , r) = T∧ {(0 <ℕ Info.dm I j) ∧ (Info.dm I (suc j) ==ℕ suc (Info.dm I j))} q
        (b , c) = T∧ {cmpIs (Info.cm I (suc j)) k j q₀} r
    in ∧T a (∧T (cmpIs-mono _ _ k j q₀ (Rel.cm→ R (suc j)) b) c)

  comp : ∀ m → (∀ x → m ≡ just x → Info.cm I′ j ≡ just x) → T (okComp I n h j m) → T (okComp I′ n h j (Info.cm I′ j))
  comp (just (k , j′ , q₀)) f q rewrite f (k , j′ , q₀) refl | sym (fh k) = q

  tgt : ∀ m m′ → m ≡ m′ → T (okTgt I n h j m) → T (okTgt I′ n h j m′)
  tgt (just k) .(just k) refl q rewrite sym (fh k) = based k (findHdr (Info.hs I) k h n) q
  tgt nothing  .nothing  refl q with Info.tp I j in e
  ... | true  = subst (λ z → T (z ∨ okComp I′ n h j (Info.cm I′ j))) (sym (T→≡ (Rel.tp→ R j (subst T (sym e) tt)))) tt
  ... | false = ∨-mono (Info.tp I′ j) (comp (Info.cm I j) (Rel.cm→ R j)) (T∨ʳ (Info.tp I′ j) q)
    where
    T∨ʳ : ∀ a {b} → T b → T (a ∨ b)
    T∨ʳ true  _ = tt
    T∨ʳ false q = q

allBelow-mono : ∀ L f g → (∀ j → T (f j) → T (g j)) → T (allBelow L f) → T (allBelow L g)
allBelow-mono zero    f g h p = tt
allBelow-mono (suc L) f g h p =
  let (a , b) = T∧ {allBelow L f} p in ∧T (allBelow-mono L f g h a) (h L b)

------------------------------------------------------------------------
-- Substitution by a locally closed σ.

module _ (σ : Sub) (l : LC σ) where

  module CS = CL.Subst σ l

  srt-[] : ∀ m t → srt m (t [ σ ]tm) ≡ srt m t
  srt-[] m (var i)       = srt-lc m (lookupₛ σ i) (lc-lookup σ i l)
  srt-[] m (bvar _ _)    = refl
  srt-[] m (coh _ _ _)   = refl
  srt-[] m (cst _)       = refl
  srt-[] m (bnd _ _ _ _) = refl

  isStar-[] : ∀ A → isStar (A [ σ ]ty) ≡ isStar A
  isStar-[] ⋆           = refl
  isStar-[] (arr _ _ _) = refl

  sorts-[] : ∀ Δ → sorts (Δ [ σ ]tel) ≡ sorts Δ
  sorts-[] ε       = refl
  sorts-[] (Δ ▸[ _ ] A) rewrite sorts-[] Δ | len-tel[] Δ σ | isStar-[] A = refl

  mutual
    mTy-[] : ∀ d A → mTy d (A [ σ ]ty) ≡ mTy d A
    mTy-[] d ⋆ = refl
    mTy-[] d (arr A t u) = cong₂ _∨_ (mTy-[] d A) (cong₂ _∨_ (mTm-[] d t) (mTm-[] d u))

    mTm-[] : ∀ d t → mTm d (t [ σ ]tm) ≡ mTm d t
    mTm-[] d (var i) = mTm-lc d (lookupₛ σ i) (lcTm-mono d (lookupₛ σ i) (lc-lookup σ i l))
    mTm-[] d (bvar _ _) = refl
    mTm-[] d (coh _ _ τ) = mSub-[] d τ
    mTm-[] d (cst _) = refl
    mTm-[] d (bnd _ _ Δ τ) = cong₂ _∨_ (mTel-[] (suc d) Δ) (mSub-[] d τ)

    mTel-[] : ∀ d Δ → mTel d (Δ [ σ ]tel) ≡ mTel d Δ
    mTel-[] d ε = refl
    mTel-[] d (Δ ▸[ _ ] A) = cong₂ _∨_ (mTel-[] d Δ) (mTy-[] d A)

    mSub-[] : ∀ d τ → mSub d (τ ∘ σ) ≡ mSub d τ
    mSub-[] d ⟨⟩ = refl
    mSub-[] d (τ ,ₛ t) = cong₂ _∨_ (mSub-[] d τ) (mTm-[] d t)

  srcOK-[] : ∀ m S → srcOK m (S [ σ ]tm) ≡ srcOK m S
  srcOK-[] m S = cong₂ _∨_ (cong is-just (srt-[] m S)) (cong not (mTm-[] 0 S))

  tgt-stable : ∀ m T₀ → T (tgtOK m T₀) → T (tgtOK m (T₀ [ σ ]tm))
  tgt-stable m T₀ p = subst T (sym (srcOK-[] m T₀)) p

  mapP : Maybe (Tm × Tm) → Maybe (Tm × Tm)
  mapP nothing        = nothing
  mapP (just (S , T)) = just (S [ σ ]tm , T [ σ ]tm)

  mapT : Maybe Ty → Maybe Ty
  mapT nothing  = nothing
  mapT (just A) = just (A [ σ ]ty)

  base-[] : ∀ A → base (A [ σ ]ty) ≡ mapP (base A)
  base-[] ⋆                     = refl
  base-[] (arr ⋆ s t)           = refl
  base-[] (arr (arr A a c) _ _) = base-[] (arr A a c)

  okBase-stable : ∀ m mb → T (okBase m mb) → T (okBase m (mapP mb))
  okBase-stable m nothing        ()
  okBase-stable m (just (S , T₀)) p =
    let (a , c) = T∧ {srcOK m S} p in
    ∧T (subst T (sym (srcOK-[] m S)) a) (tgt-stable m T₀ c)

  entryOK-stable : ∀ m A → T (entryOK m A) → T (entryOK m (A [ σ ]ty))
  entryOK-stable m A p = subst (λ z → T (okBase m z)) (sym (base-[] A)) (okBase-stable m (base A) p)

  bv0?-[] : ∀ t → bv0? (t [ σ ]tm) ≡ bv0? t
  bv0?-[] (var i)       = bv0?-lc (lookupₛ σ i) (lc-lookup σ i l)
  bv0?-[] (bvar zero _)    = refl
  bv0?-[] (bvar (suc _) _) = refl
  bv0?-[] (coh _ _ _)   = refl
  bv0?-[] (cst _)       = refl
  bv0?-[] (bnd _ _ _ _) = refl

  lookup-[] : ∀ Δ y → lookup (Δ [ σ ]tel) y ≡ mapT (lookup Δ y)
  lookup-[] ε       y = refl
  lookup-[] (Δ ▸[ _ ] A) y rewrite len-tel[] Δ σ with y ==ℕ len Δ
  ... | true  = refl
  ... | false = lookup-[] Δ y

  inner-[] : ∀ y Δ → inner y (Δ [ σ ]tel) ≡ inner y Δ
  inner-[] y Δ rewrite len-tel[] Δ σ | sorts-[] Δ = refl

  isSortIx-[] : ∀ y Δ → isSortIx y (Δ [ σ ]tel) ≡ isSortIx y Δ
  isSortIx-[] y Δ rewrite sorts-[] Δ = refl

  ----------------------------------------------------------------------
  -- The pieces of the argument telescopes and result types.

  ηAt-[] : ∀ Δ j → (ηAt Δ j) [ σ ]tm ≡ ηAt (Δ [ σ ]tel) j
  ηAt-[] Δ j rewrite if-[]tm (j <ℕ sorts Δ) (bnd (inj μ) j Δ ⟨⟩) (bnd (inj η) j Δ ⟨⟩) σ | sorts-[] Δ with j <ℕ sorts Δ
  ... | true  = refl
  ... | false = refl

  ηPre-∘ : ∀ Δ k → ηPre Δ k ∘ σ ≡ ηPre (Δ [ σ ]tel) k
  ηPre-∘ Δ zero    = refl
  ηPre-∘ Δ (suc k) = cong₂ _,ₛ_ (ηPre-∘ Δ k) (ηAt-[] Δ k)

  bvPre-∘ : ∀ k → bvPre k ∘ σ ≡ bvPre k
  bvPre-∘ zero    = refl
  bvPre-∘ (suc k) = cong (_,ₛ bvar 0 k) (bvPre-∘ k)

  entryBase-[] : ∀ Δ y → entryBase (Δ [ σ ]tel) y ≡ mapP (entryBase Δ y)
  entryBase-[] Δ y rewrite lookup-[] Δ y with lookup Δ y
  ... | nothing = refl
  ... | just A  = base-[] A

  -- Sorts over bases: the per-entry data of `basedOK`.
  hdrShape-[] : ∀ n A → hdrShape n (A [ σ ]ty) ≡ hdrShape n A
  hdrShape-[] n ⋆                     = refl
  hdrShape-[] n (arr ⋆ S B)           rewrite mTm-[] 0 B | srt-[] n S = refl
  hdrShape-[] n (arr (arr _ _ _) _ _) = refl

  cmpSub-[] : ∀ τ → cmpSub (τ ∘ σ) ≡ cmpSub τ
  cmpSub-[] ⟨⟩ = refl
  cmpSub-[] (⟨⟩ ,ₛ _) = refl
  cmpSub-[] (⟨⟩ ,ₛ _ ,ₛ _) = refl
  cmpSub-[] (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _) = refl
  cmpSub-[] (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _) = refl
  cmpSub-[] (⟨⟩ ,ₛ _ ,ₛ x ,ₛ a ,ₛ _ ,ₛ q) rewrite bv0?-[] x | bv0?-[] a | bv0?-[] q = refl
  cmpSub-[] ((_ ,ₛ _) ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _) = refl

  sndBv-[] : ∀ τ → sndBv (τ ∘ σ) ≡ sndBv τ
  sndBv-[] ⟨⟩                   = refl
  sndBv-[] (⟨⟩ ,ₛ _)            = refl
  sndBv-[] (⟨⟩ ,ₛ _ ,ₛ x)       = bv0?-[] x
  sndBv-[] ((τ ,ₛ a ,ₛ b) ,ₛ _) = sndBv-[] (τ ,ₛ a ,ₛ b)

  whSub-[] : ∀ τ → whSub (τ ∘ σ) ≡ whSub τ
  whSub-[] ⟨⟩                 = refl
  whSub-[] (⟨⟩ ,ₛ _)          = refl
  whSub-[] (⟨⟩ ,ₛ _ ,ₛ _)     = refl
  whSub-[] (τ ,ₛ r ,ₛ _ ,ₛ q) rewrite sndBv-[] τ | bv0?-[] r | bv0?-[] q = refl

  cmpShape₀-[] : ∀ A x → cmpShape₀ A ≡ just x → cmpShape₀ (A [ σ ]ty) ≡ just x
  cmpShape₀-[] ⋆ x ()
  cmpShape₀-[] (arr ⋆ _ _) x ()
  cmpShape₀-[] (arr (arr ⋆ _ _) (coh Γ A τ) _) x e rewrite cmpSub-[] τ = e
  cmpShape₀-[] (arr (arr ⋆ _ _) (var _) _) x ()
  cmpShape₀-[] (arr (arr ⋆ _ _) (bvar _ _) _) x ()
  cmpShape₀-[] (arr (arr ⋆ _ _) (cst _) _) x ()
  cmpShape₀-[] (arr (arr ⋆ _ _) (bnd _ _ _ _) _) x ()
  cmpShape₀-[] (arr (arr (arr A₀ _ _) _ _) (coh Γ A τ) _) x e rewrite whSub-[] τ | dim-[] A₀ σ = e
  cmpShape₀-[] (arr (arr (arr _ _ _) _ _) (var _) _) x ()
  cmpShape₀-[] (arr (arr (arr _ _ _) _ _) (bvar _ _) _) x ()
  cmpShape₀-[] (arr (arr (arr _ _ _) _ _) (cst _) _) x ()
  cmpShape₀-[] (arr (arr (arr _ _ _) _ _) (bnd _ _ _ _) _) x ()

  -- Mentions of one entry: as mentions at all, stable under σ.
  ∨-elim : ∀ a {b c} → (T a → T c) → (T b → T c) → T (a ∨ b) → T c
  ∨-elim true  f g p = f tt
  ∨-elim false f g p = g p

  ∨-l′ : ∀ a {c} → T a → T (a ∨ c)
  ∨-l′ true _ = tt

  ∨-r′ : ∀ a {c} → T c → T (a ∨ c)
  ∨-r′ true  _ = tt
  ∨-r′ false p = p

  mutual
    mIxTy⇒ : ∀ d j A → T (mIxTy d j A) → T (mTy d A)
    mIxTy⇒ d j ⋆ ()
    mIxTy⇒ d j (arr A t u) =
      ∨-elim (mIxTy d j A) (λ q → ∨-l′ (mTy d A) (mIxTy⇒ d j A q))
        (∨-elim (mIx d j t) (λ r → ∨-r′ (mTy d A) (∨-l′ (mTm d t) (mIx⇒ d j t r)))
                            (λ r → ∨-r′ (mTy d A) (∨-r′ (mTm d t) (mIx⇒ d j u r))))

    mIx⇒ : ∀ d j t → T (mIx d j t) → T (mTm d t)
    mIx⇒ d j (var _) ()
    mIx⇒ d j (bvar e i) p = ∧-fst {e ==ℕ d} p
    mIx⇒ d j (coh _ _ τ) p = mIxSub⇒ d j τ p
    mIx⇒ d j (cst _) ()
    mIx⇒ d j (bnd _ _ Δ τ) =
      ∨-elim (mIxTel (suc d) j Δ) (λ q → ∨-l′ (mTel (suc d) Δ) (mIxTel⇒ (suc d) j Δ q))
                                  (λ q → ∨-r′ (mTel (suc d) Δ) (mIxSub⇒ d j τ q))

    mIxTel⇒ : ∀ d j Δ → T (mIxTel d j Δ) → T (mTel d Δ)
    mIxTel⇒ d j ε ()
    mIxTel⇒ d j (Δ ▸[ _ ] A) =
      ∨-elim (mIxTel d j Δ) (λ q → ∨-l′ (mTel d Δ) (mIxTel⇒ d j Δ q)) (λ q → ∨-r′ (mTel d Δ) (mIxTy⇒ d j A q))

    mIxSub⇒ : ∀ d j τ → T (mIxSub d j τ) → T (mSub d τ)
    mIxSub⇒ d j ⟨⟩ ()
    mIxSub⇒ d j (τ ,ₛ t) =
      ∨-elim (mIxSub d j τ) (λ q → ∨-l′ (mSub d τ) (mIxSub⇒ d j τ q)) (λ q → ∨-r′ (mSub d τ) (mIx⇒ d j t q))

  mIx-false : ∀ d j t → mTm d t ≡ false → mIx d j t ≡ false
  mIx-false d j t e with mIx d j t in e′
  ... | true  = ⊥-elim (subst T e (mIx⇒ d j t (subst T (sym e′) tt)))
  ... | false = refl

  mutual
    mIxTy-[] : ∀ d j A → mIxTy d j (A [ σ ]ty) ≡ mIxTy d j A
    mIxTy-[] d j ⋆ = refl
    mIxTy-[] d j (arr A t u) = cong₂ _∨_ (mIxTy-[] d j A) (cong₂ _∨_ (mIx-[] d j t) (mIx-[] d j u))

    mIx-[] : ∀ d j t → mIx d j (t [ σ ]tm) ≡ mIx d j t
    mIx-[] d j (var i) = mIx-false d j (lookupₛ σ i) (mTm-[] d (var i))
    mIx-[] d j (bvar _ _) = refl
    mIx-[] d j (coh _ _ τ) = mIxSub-[] d j τ
    mIx-[] d j (cst _) = refl
    mIx-[] d j (bnd _ _ Δ τ) = cong₂ _∨_ (mIxTel-[] (suc d) j Δ) (mIxSub-[] d j τ)

    mIxTel-[] : ∀ d j Δ → mIxTel d j (Δ [ σ ]tel) ≡ mIxTel d j Δ
    mIxTel-[] d j ε = refl
    mIxTel-[] d j (Δ ▸[ _ ] A) = cong₂ _∨_ (mIxTel-[] d j Δ) (mIxTy-[] d j A)

    mIxSub-[] : ∀ d j τ → mIxSub d j (τ ∘ σ) ≡ mIxSub d j τ
    mIxSub-[] d j ⟨⟩ = refl
    mIxSub-[] d j (τ ,ₛ t) = cong₂ _∨_ (mIxSub-[] d j τ) (mIx-[] d j t)

  cmpShape-[] : ∀ A x → cmpShape A ≡ just x → cmpShape (A [ σ ]ty) ≡ just x
  cmpShape-[] ⋆ x ()
  cmpShape-[] (arr B u w) x e with cmpShape₀ (arr B u w) in e₀
  cmpShape-[] (arr B u w) x () | nothing
  cmpShape-[] (arr B u w) x e  | just (k , j , p) with mIx 0 j w in eₓ
  cmpShape-[] (arr B u w) x () | just (k , j , p) | true
  cmpShape-[] (arr B u w) x refl | just (k , j , p) | false
    rewrite cmpShape₀-[] (arr B u w) (k , j , p) e₀ | mIx-[] 0 j w | eₓ = refl

  isTop-[] : ∀ t → T (isTop? t) → T (isTop? (t [ σ ]tm))
  isTop-[] (cst _) p = p
  isTop-[] (bnd _ zero ε ⟨⟩) p = p

  -- The inv-source condition (kernel-soundness.md §34.5) is stable:
  -- ⊤, sorts and structure maps are preserved by σ.
  hdrIs-[] : ∀ m k A → hdrIs m k (A [ σ ]ty) ≡ hdrIs m k A
  hdrIs-[] m k ⋆                     = refl
  hdrIs-[] m k (arr ⋆ S B)           rewrite mTm-[] 0 B | srt-[] m S = refl
  hdrIs-[] m k (arr (arr _ _ _) _ _) = refl

  basedIn-[] : ∀ m Δ k → basedIn m (Δ [ σ ]tel) k ≡ basedIn m Δ k
  basedIn-[] m ε            k = refl
  basedIn-[] m (Δ ▸[ _ ] A) k rewrite basedIn-[] m Δ k | hdrIs-[] m k A = refl

  freeSort-[] : ∀ m Δ mk → freeSort m (Δ [ σ ]tel) mk ≡ freeSort m Δ mk
  freeSort-[] m Δ nothing  = refl
  freeSort-[] m Δ (just k) = cong not (basedIn-[] m Δ k)

  invEnd-stable : ∀ m Δ t → T (invEnd m Δ t) → T (invEnd m (Δ [ σ ]tel) (t [ σ ]tm))
  invEnd-stable m Δ t p rewrite srt-[] m t | freeSort-[] m Δ (srt m t) =
    ∨-map′ (isTop? t) (isTop-[] t) p
    where
    ∨-map′ : ∀ a {a′ b} → (T a → T a′) → T (a ∨ b) → T (a′ ∨ b)
    ∨-map′ true  {true}  f p = tt
    ∨-map′ true  {false} f p = ⊥-elim (f tt)
    ∨-map′ false {true}  f p = tt
    ∨-map′ false {false} f p = p

  notBased-[] : ∀ m Δ mk → notBased m (Δ [ σ ]tel) mk ≡ notBased m Δ mk
  notBased-[] m Δ nothing  = refl
  notBased-[] m Δ (just k) = cong not (basedIn-[] m Δ k)

  cellTgt-stable : ∀ m Δ mb → T (cellTgt m Δ mb) → T (cellTgt m (Δ [ σ ]tel) (mapP mb))
  cellTgt-stable m Δ nothing         p = p
  cellTgt-stable m Δ (just (S , T₀)) p rewrite srt-[] m T₀ | notBased-[] m Δ (srt m T₀) = p

  invSrc-stable : ∀ m Δ A → T (invSrc m Δ A) → T (invSrc m (Δ [ σ ]tel) (A [ σ ]ty))
  invSrc-stable m Δ ⋆ p = p
  invSrc-stable m Δ (arr ⋆ S T₀) p =
    let (a , b) = T∧ {invEnd m Δ S} p in ∧T (invEnd-stable m Δ S a) (invEnd-stable m Δ T₀ b)
  invSrc-stable m Δ (arr (arr A a b) _ _) p =
    subst (λ z → T (cellTgt m (Δ [ σ ]tel) z)) (sym (base-[] (arr A a b))) (cellTgt-stable m Δ (base (arr A a b)) p)

  invOK-stable : ∀ m Δ ms A → T (invOK m Δ ms A) → T (invOK m (Δ [ σ ]tel) ms (A [ σ ]ty))
  invOK-stable m Δ ms A = ∨-mono (not (hasInv ms)) (invSrc-stable m Δ A)

  marksAt-[] : ∀ Δ j → marksAt (Δ [ σ ]tel) j ≡ marksAt Δ j
  marksAt-[] ε j = refl
  marksAt-[] (Δ ▸[ _ ] A) j rewrite len-tel[] Δ σ with j ==ℕ len Δ
  ... | true  = refl
  ... | false = marksAt-[] Δ j

  unmarked-[] : ∀ Δ mk → unmarked (Δ [ σ ]tel) mk ≡ unmarked Δ mk
  unmarked-[] Δ nothing  = refl
  unmarked-[] Δ (just k) = cong noMarks (marksAt-[] Δ k)

  hdrOK-stable : ∀ m Δ A → T (hdrOK m Δ A) → T (hdrOK m (Δ [ σ ]tel) (A [ σ ]ty))
  hdrOK-stable m Δ ⋆ p = p
  hdrOK-stable m Δ (arr ⋆ S B) p
    rewrite mTm-[] 0 B | srt-[] m S | unmarked-[] Δ (srt m S) = p
  hdrOK-stable m Δ (arr (arr _ _ _) _ _) p = p

  posFrom-stable : ∀ m Δ → T (posFrom m Δ) → T (posFrom m (Δ [ σ ]tel))
  posFrom-stable m ε       _ = tt
  posFrom-stable m (Δ ▸[ ms ] A) p rewrite len-tel[] Δ σ =
    let (a , c) = T∧ {posFrom m Δ} p
        (b , c′) = T∧ {marksOKAt m (len Δ) ms} c
        (e , d) = T∧ {invOK m Δ ms A ∧ hdrOK m Δ A} c′
        (e₁ , e₂) = T∧ {invOK m Δ ms A} e in
    ∧T (posFrom-stable m Δ a) (∧T b (∧T (∧T (invOK-stable m Δ ms A e₁) (hdrOK-stable m Δ A e₂)) (∨-mono (len Δ <ℕ m) (entryOK-stable m A) d)))


  info-[] : ∀ Δ → Rel (infoOf Δ) (infoOf (Δ [ σ ]tel))
  info-[] Δ = record
    { hs≡ = λ j → sym (hs-eq j)
    ; ts≡ = λ j → sym (ts-eq j)
    ; tp→ = tp-imp
    ; dm≡ = λ j → sym (dm-eq j)
    ; cm→ = cm-imp
    ; iv≡ = λ j → cong (minv ∈M_) (sym (marksAt-[] Δ j))
    }
    where
    hs-eq : ∀ j → mapMT (hdrShape (sorts (Δ [ σ ]tel))) nothing (lookup (Δ [ σ ]tel) j)
                ≡ mapMT (hdrShape (sorts Δ)) nothing (lookup Δ j)
    hs-eq j rewrite sorts-[] Δ | lookup-[] Δ j with lookup Δ j
    ... | nothing = refl
    ... | just A  = hdrShape-[] (sorts Δ) A

    ts-eq : ∀ j → tgtSrtB (sorts (Δ [ σ ]tel)) (entryBase (Δ [ σ ]tel) j) ≡ tgtSrtB (sorts Δ) (entryBase Δ j)
    ts-eq j rewrite sorts-[] Δ | entryBase-[] Δ j with entryBase Δ j
    ... | nothing       = refl
    ... | just (_ , T₀) = srt-[] (sorts Δ) T₀

    tp-imp : ∀ j → T (tgtTopB (entryBase Δ j)) → T (tgtTopB (entryBase (Δ [ σ ]tel) j))
    tp-imp j p rewrite entryBase-[] Δ j with entryBase Δ j
    ... | just (_ , T₀) = isTop-[] T₀ p

    dm-eq : ∀ j → mapMT dim 0 (lookup (Δ [ σ ]tel) j) ≡ mapMT dim 0 (lookup Δ j)
    dm-eq j rewrite lookup-[] Δ j with lookup Δ j
    ... | nothing = refl
    ... | just A  = dim-[] A σ

    cm-imp : ∀ j x → mapMT cmpShape nothing (lookup Δ j) ≡ just x →
             mapMT cmpShape nothing (lookup (Δ [ σ ]tel) j) ≡ just x
    cm-imp j x e rewrite lookup-[] Δ j with lookup Δ j
    ... | just A = cmpShape-[] A x e

  basedOK-stable : ∀ Δ → T (basedOK Δ) → T (basedOK (Δ [ σ ]tel))
  basedOK-stable Δ p =
    tr (sorts-[] Δ) (len-tel[] Δ σ)
      (allBelow-mono (len Δ) (okB (sorts Δ) (len Δ) (infoOf Δ))
         (okB (sorts Δ) (len Δ) (infoOf (Δ [ σ ]tel)))
         (okB-mono (info-[] Δ) (sorts Δ) (len Δ)) p)
    where
    tr : ∀ {n n′ L L′} → n′ ≡ n → L′ ≡ L
       → T (allBelow L (okB n L (infoOf (Δ [ σ ]tel))))
       → T (allBelow L′ (okB n′ L′ (infoOf (Δ [ σ ]tel))))
    tr refl refl q = q

  positive-stable : ∀ Δ → T (positive Δ) → T (positive (Δ [ σ ]tel))
  positive-stable Δ p =
    let (ab , c) = T∧ {(0 <ℕ sorts Δ) ∧ posFrom (sorts Δ) Δ} p
        (a , b)  = T∧ {0 <ℕ sorts Δ} ab
    in ∧T (∧T (subst (λ n → T (0 <ℕ n)) (sym (sorts-[] Δ)) a)
              (subst (λ n → T (posFrom n (Δ [ σ ]tel))) (sym (sorts-[] Δ)) (posFrom-stable (sorts Δ) Δ b)))
          (basedOK-stable Δ c)

  ----------------------------------------------------------------------
  -- The arrow context and the results, as cylinders (CaTTExp.Binder.
  -- CylLaws: cylinders commute with σ when the datum does).

  okBelow-[] : ∀ m Δ → okBelow m (Δ [ σ ]tel) ≡ okBelow m Δ
  okBelow-[] m ε             = refl
  okBelow-[] m (Δ ▸[ _ ] A) rewrite len-tel[] Δ σ | okBelow-[] m Δ | goodTy-[] σ l allSel A = refl

  entryTy-[] : ∀ Δ j → entryTy (Δ [ σ ]tel) j ≡ entryTy Δ j [ σ ]ty
  entryTy-[] Δ j rewrite lookup-[] Δ j with lookup Δ j
  ... | nothing = refl
  ... | just A  = refl

  len≡ : ∀ Δ → len (Δ [ σ ]tel) ≡ len Δ
  len≡ Δ = len-tel[] Δ σ

  θTy-[] : ∀ Δ k th th′ → (∀ i → th i [ σ ]tm ≡ th′ i) → θTy Δ k th [ σ ]ty ≡ θTy (Δ [ σ ]tel) k th′
  θTy-[] Δ k th th′ e =
    trans (CS.cylTy-[] K₁-scB R (bvar 0 k) (entryTy Δ k))
          (cong (cylTy (morD (Δ [ σ ]tel) th′) (bvar 0 k)) (sym (entryTy-[] Δ k)))
    where
    R : CS.Rel (morD Δ th) (morD (Δ [ σ ]tel) th′)
    R = record { mmR  = trans (ηPre-∘ Δ (len Δ)) (cong (ηPre (Δ [ σ ]tel)) (sym (len≡ Δ)))
               ; mpR  = trans (bvPre-∘ (len Δ)) (cong bvPre (sym (len≡ Δ)))
               ; selR = λ _ → refl
               ; thR  = e }

  morEntry-[] : ∀ Δ o k → (morEntry Δ o k) [ σ ]ty ≡ morEntry (Δ [ σ ]tel) o k
  morEntry-[] Δ o k = θTy-[] Δ k _ _ (λ _ → refl)

  morPre-[] : ∀ Δ o k → (morPre Δ o k) [ σ ]tel ≡ morPre (Δ [ σ ]tel) o k
  morPre-[] Δ o zero    = refl
  morPre-[] Δ o (suc k) = cong₂ _▸_ (morPre-[] Δ o k) (morEntry-[] Δ o k)

  morTel-[] : ∀ Δ o → (morTel Δ o) [ σ ]tel ≡ morTel (Δ [ σ ]tel) o
  morTel-[] Δ o = trans (morPre-[] Δ o (len Δ)) (cong (morPre (Δ [ σ ]tel) o) (sym (len-tel[] Δ σ)))

  recTh-[] : ∀ Δ i → recTh Δ i [ σ ]tm ≡ recTh (Δ [ σ ]tel) i
  recTh-[] Δ i
    rewrite if-[]tm (i <ℕ sorts Δ) (bnd (inj rec) i Δ (bvPre (len Δ))) (bnd (inj recY) i Δ (bvPre (len Δ))) σ
          | sorts-[] Δ | len≡ Δ | bvPre-∘ (len Δ) with i <ℕ sorts Δ
  ... | true  = refl
  ... | false = refl

  uniTh-[] : ∀ Δ i → uniTh Δ i [ σ ]tm ≡ uniTh (Δ [ σ ]tel) i
  uniTh-[] Δ i
    rewrite if-[]tm (i <ℕ sorts Δ) (bnd (inj uni) i Δ (bvPre (len Δ + len Δ + len Δ)))
                    (bnd (inj uniY) i Δ (bvPre (len Δ + len Δ + len Δ))) σ
          | sorts-[] Δ | len≡ Δ | bvPre-∘ (len Δ + len Δ + len Δ) with i <ℕ sorts Δ
  ... | true  = refl
  ... | false = refl

  bvFrom-∘ : ∀ o k → bvFrom o k ∘ σ ≡ bvFrom o k
  bvFrom-∘ o zero    = refl
  bvFrom-∘ o (suc k) = cong (_,ₛ bvar 0 (o + k)) (bvFrom-∘ o k)

  ++-∘ : ∀ ρ τ → (ρ ++ₛ τ) ∘ σ ≡ (ρ ∘ σ) ++ₛ (τ ∘ σ)
  ++-∘ ρ ⟨⟩       = refl
  ++-∘ ρ (τ ,ₛ t) = cong (_,ₛ (t [ σ ]tm)) (++-∘ ρ τ)

  modR : ∀ Δ → CS.Rel (modD Δ) (modD (Δ [ σ ]tel))
  modR Δ = record
    { mmR  = trans (bvPre-∘ (len Δ + len Δ)) (cong (λ m → bvPre (m + m)) (sym (len≡ Δ)))
    ; mpR  = trans (++-∘ (bvPre (len Δ)) (bvFrom (len Δ + len Δ) (len Δ)))
                   (trans (cong₂ _++ₛ_ (bvPre-∘ (len Δ)) (bvFrom-∘ (len Δ + len Δ) (len Δ)))
                          (cong (λ m → bvPre m ++ₛ bvFrom (m + m) m) (sym (len≡ Δ))))
    ; selR = λ j → cong (λ m → modSel m j) (sym (len≡ Δ))
    ; thR  = λ j → trans (uniTh-[] Δ (j ∸ len Δ)) (cong (λ m → uniTh (Δ [ σ ]tel) (j ∸ m)) (sym (len≡ Δ)))
    }

  uniYTy-[] : ∀ Δ y → (uniYTy Δ y) [ σ ]ty ≡ uniYTy (Δ [ σ ]tel) y
  uniYTy-[] Δ y =
    trans (CS.cylTy-[] K₁-scB (modR Δ) (bvar 0 (len Δ + y)) (morEntry Δ (len Δ) y))
          (trans (cong (cylTy (modD (Δ [ σ ]tel)) (bvar 0 (len Δ + y))) (morEntry-[] Δ (len Δ) y))
                 (cong (λ m → cylTy (modD (Δ [ σ ]tel)) (bvar 0 (m + y)) (morEntry (Δ [ σ ]tel) m y)) (sym (len≡ Δ))))

  good2-[] : ∀ Δ y → good2 (Δ [ σ ]tel) y ≡ good2 Δ y
  good2-[] Δ y =
    trans (cong₂ (λ m A → goodTy (modSel m) A) (len≡ Δ)
                 (trans (cong (λ m → morEntry (Δ [ σ ]tel) m y) (len≡ Δ)) (sym (morEntry-[] Δ (len Δ) y))))
          (goodTy-[] σ l (modSel (len Δ)) (morEntry Δ (len Δ) y))

  sel-[] : ∀ b y Δ → sel b y (Δ [ σ ]tel) ≡ sel b y Δ
  sel-[] μ    y Δ = isSortIx-[] y Δ
  sel-[] η    y Δ = inner-[] y Δ
  sel-[] rec  y Δ = isSortIx-[] y Δ
  sel-[] recY y Δ = cong₂ _∧_ (inner-[] y Δ) (okBelow-[] (suc y) Δ)
  sel-[] uni  y Δ = cong₂ _∧_ (isSortIx-[] y Δ) lf
    where lf = trans (cong (λ z → okBelow z (Δ [ σ ]tel)) (len≡ Δ)) (okBelow-[] (len Δ) Δ)
  sel-[] uniY y Δ = cong₂ _∧_ (cong₂ _∧_ (inner-[] y Δ) lf) (good2-[] Δ y)
    where lf = trans (cong (λ z → okBelow z (Δ [ σ ]tel)) (len≡ Δ)) (okBelow-[] (len Δ) Δ)


------------------------------------------------------------------------
-- Scoping of the result types.

module _ (n : Nat) where

  private
    sc∧ : ∀ {a b} → T a → T b → T (a ∧ b)
    sc∧ = ∧T

  sc-arr : ∀ A t u → T (scTy? n A) → T (scTm? n t) → T (scTm? n u) → T (scTy? n (arr A t u))
  sc-arr A t u pA pt pu = ∧T {scTy? n A} pA (∧T {scTm? n t} pt pu)

  sc-ηAt : ∀ Δ j → T (scTel? n Δ) → T (scTm? n (ηAt Δ j))
  sc-ηAt Δ j p with j <ℕ sorts Δ
  ... | true  = ∧T p tt
  ... | false = ∧T p tt

  sc-ηPre : ∀ Δ k → T (scTel? n Δ) → T (scSub? n (ηPre Δ k))
  sc-ηPre Δ zero    p = tt
  sc-ηPre Δ (suc k) p = ∧T (sc-ηPre Δ k p) (sc-ηAt Δ k p)

  sc-bvPre : ∀ k → T (scSub? n (bvPre k))
  sc-bvPre zero    = tt
  sc-bvPre (suc k) = ∧T (sc-bvPre k) tt

  sc-lookupTel : ∀ Δ y {A} → T (scTel? n Δ) → lookup Δ y ≡ just A → T (scTy? n A)
  sc-lookupTel (Δ ▸[ _ ] A′) y p e with y ==ℕ len Δ
  ... | true  = subst (λ z → T (scTy? n z)) (just-inj e) (snd (T∧ {scTel? n Δ} p))
  ... | false = sc-lookupTel Δ y (fst (T∧ {scTel? n Δ} p)) e

  sc-if : ∀ c {x y : Tm} → T (scTm? n x) → T (scTm? n y) → T (scTm? n (if c then x else y))
  sc-if true  px _ = px
  sc-if false _ py = py

  sc-entryTy : ∀ Δ k → T (scTel? n Δ) → T (scTy? n (entryTy Δ k))
  sc-entryTy Δ k p with lookup Δ k in e
  ... | nothing = tt
  ... | just A  = sc-lookupTel Δ k p e

  sc-θTy : ∀ Δ k th → T (scTel? n Δ) → (∀ i → T (scTm? n (th i))) → T (scTy? n (θTy Δ k th))
  sc-θTy Δ k th p pth =
    CL.Scope.cylTy-sc n K₁-scB (morD Δ th) (sc-ηPre Δ (len Δ) p) (sc-bvPre (len Δ)) pth
      (bvar 0 k) (entryTy Δ k) tt (sc-entryTy Δ k p)

  sc-bvFrom : ∀ o k → T (scSub? n (bvFrom o k))
  sc-bvFrom o zero    = tt
  sc-bvFrom o (suc k) = ∧T (sc-bvFrom o k) tt

  sc-++ : ∀ ρ τ → T (scSub? n ρ) → T (scSub? n τ) → T (scSub? n (ρ ++ₛ τ))
  sc-++ ρ ⟨⟩       p _ = p
  sc-++ ρ (τ ,ₛ t) p q = let (a , b) = T∧ {scSub? n τ} q in ∧T (sc-++ ρ τ p a) b

  sc-uniYTy : ∀ Δ y → T (scTel? n Δ) → T (scTy? n (uniYTy Δ y))
  sc-uniYTy Δ y p =
    CL.Scope.cylTy-sc n K₁-scB (modD Δ) (sc-bvPre (len Δ + len Δ))
      (sc-++ (bvPre (len Δ)) (bvFrom (len Δ + len Δ) (len Δ)) (sc-bvPre (len Δ)) (sc-bvFrom (len Δ + len Δ) (len Δ)))
      (λ j → sc-if (j ∸ len Δ <ℕ sorts Δ) (∧T p (sc-bvPre (len Δ + len Δ + len Δ))) (∧T p (sc-bvPre (len Δ + len Δ + len Δ))))
      (bvar 0 (len Δ + y)) (morEntry Δ (len Δ) y) tt (sc-θTy Δ y _ p (λ _ → tt))

  sc-res : ∀ b y Δ → T (scTel? n Δ) → T (scTy? n (res b y Δ))
  sc-res μ    y Δ p = tt
  sc-res η    y Δ p with lookup Δ y in e
  ... | nothing = tt
  ... | just A  = sc-opTy 0 (ηPre Δ y) A (sc-ηPre Δ y p) (sc-lookupTel Δ y p e)
  sc-res rec  y Δ p = ∧T tt (∧T (∧T p tt) tt)
  sc-res recY y Δ p =
    sc-θTy Δ y (recTh Δ) p (λ i → sc-if (i <ℕ sorts Δ) (∧T {scTel? n Δ} p (sc-bvPre (len Δ))) (∧T {scTel? n Δ} p (sc-bvPre (len Δ))))
  sc-res uni  y Δ p = ∧T (∧T tt (∧T (∧T p tt) tt)) (∧T tt tt)
  sc-res uniY y Δ p = sc-uniYTy Δ y p

------------------------------------------------------------------------
-- The laws, former by former.

side-stableI : ∀ b y Δ σ → LC σ → T (side b y Δ) → T (side b y (Δ [ σ ]tel))
side-stableI b y Δ σ l p =
  let (a , c) = T∧ {positive Δ} p in
  ∧T (positive-stable σ l Δ a) (subst T (sym (sel-[] σ l b y Δ)) c)

args-stableI : ∀ b y Δ σ → LC σ → T (side b y Δ) → args b y (Δ [ σ ]tel) ≡ (args b y Δ) [ σ ]tel
args-stableI μ    y Δ σ l _ = refl
args-stableI η    y Δ σ l _ = refl
args-stableI rec  y Δ σ l _ = refl
args-stableI recY y Δ σ l _ = refl
args-stableI uni  y Δ σ l _
  rewrite ⧺-[] (Δ ⧺ morTel Δ (len Δ)) (morTel Δ (len Δ + len Δ)) σ | ⧺-[] Δ (morTel Δ (len Δ)) σ
        | morTel-[] σ l Δ (len Δ) | morTel-[] σ l Δ (len Δ + len Δ) | len-tel[] Δ σ = refl
args-stableI uniY y Δ σ l _
  rewrite ⧺-[] (Δ ⧺ morTel Δ (len Δ)) (morTel Δ (len Δ + len Δ)) σ | ⧺-[] Δ (morTel Δ (len Δ)) σ
        | morTel-[] σ l Δ (len Δ) | morTel-[] σ l Δ (len Δ + len Δ) | len-tel[] Δ σ = refl

res-stableI : ∀ b y Δ σ → LC σ → T (side b y Δ) → res b y (Δ [ σ ]tel) ≡ (res b y Δ) [ σ ]ty
res-stableI μ    y Δ σ l _ = refl
res-stableI η    y Δ σ l _ rewrite lookup-[] σ l Δ y with lookup Δ y
... | nothing = refl
... | just A  = sym (trans (op-[]ty 0 (ηPre Δ y) A σ l) (cong (λ z → opTy 0 z (A [ σ ]ty)) (ηPre-∘ σ l Δ y)))
res-stableI rec  y Δ σ l _ = refl
res-stableI recY y Δ σ l _ = sym (θTy-[] σ l Δ y (recTh Δ) (recTh (Δ [ σ ]tel)) (recTh-[] σ l Δ))
res-stableI uni  y Δ σ l _ rewrite len-tel[] Δ σ = refl
res-stableI uniY y Δ σ l _ = sym (uniYTy-[] σ l Δ y)

res-scI : ∀ b y Δ n → T (side b y Δ) → T (scTel? n Δ) → T (scTy? n (res b y Δ))
res-scI b y Δ n _ p = sc-res n b y Δ p
