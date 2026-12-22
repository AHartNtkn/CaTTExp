------------------------------------------------------------------------
-- SUB's marks are stable under substitution (ledger S64(c⁗)(ii″)):
--
--  * the term hook (SUB-mark and the tail's use rule, `subMarksOf`):
--    the marks of t are among those of t[σ], for σ locally closed
--    (MarksBGSubst.TermStable). The clause reads t as a whisker
--    c ▹ v along 0 (the last three terms of t's substitution and the
--    sphere before them), with v the ι of a sub or a composite ending
--    in one; σ maps each piece to the corresponding piece of t[σ]
--    (ComprehensionLaws' generic EndsIn at SUB's head isIotaS), and
--    the tests that decide the marks (t is that whisker, the level,
--    the domain check D = T) are equalities that σ preserves. The
--    reassociation clause (`subAtW`: t = x ▹ (c ▹ v), read from the
--    first three and the last term of t's substitution) is stable in
--    the same way;
--  * the former marks (`subFormerMarks`) do not change under σ
--    (MarksBGSubst.FormerStable, as an equation), and on an occurrence
--    whose side condition holds they are SUB-grpd for the tail read by
--    baseOf (`grpd-agrees`).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Sub
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.ComprehensionLaws
open import CaTTExp.Binder.SubLaws

module CaTTExp.Binder.SubMarkStable where

module SubMarkStableGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : SKind → B) (top? : K → Bool) (topB? : B → Bool) where

  open Syntax K B
  open SubConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB?
  open CaTTExp.Binder.SyntaxLemmas K B using (LC)
  open Equality _==K_ ==K-sound _==B_ ==B-sound
  open SubLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl inj top? topB?
    using (module Stab; ==Tm-≡; ==Tm-[]; dimT-[])
  module CLw = CaTTExp.Binder.ComprehensionLaws.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj sMk)

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q
    absurdT : ∀ {X : Set} → T false → X
    absurdT ()
    ≡-T : ∀ {c} → c ≡ true → T c
    ≡-T refl = tt
    ifT : ∀ c (xs : List Mark) → T c → (if c then xs else []) ≡ xs
    ifT true xs _ = refl
    ifj : ∀ {X : Set} c {x y : X} → (if c then just x else nothing) ≡ just y → T c × (x ≡ y)
    ifj true  refl = tt , refl
    ifj false ()
    ifm : ∀ {X : Set} c {m : Maybe X} {r} → (if c then m else nothing) ≡ just r → T c × (m ≡ just r)
    ifm true  e = tt , e
    ifm false ()

  ----------------------------------------------------------------------
  -- Former marks.

  -- the marks of the k-th entry
  entMarks : Nat → Es → List Mark
  entMarks _       []              = []
  entMarks zero    ((ms , _) ∷ _)  = ms
  entMarks (suc k) (_ ∷ es)        = entMarks k es

  -- the tail read by baseOf is the marks of entry 2 + n, and the
  -- profile has n levels
  readProf-tail : ∀ n T₀ L₀ es {ps τ rest} → readProf n T₀ L₀ es ≡ just (ps , τ , rest) →
                  (entMarks n es ≡ τ) × (lenE ps ≡ n)
  readProf-tail n       T₀ L₀ [] ()
  readProf-tail zero    T₀ L₀ ((ms , A) ∷ es) e with ifj (A ==Ty tag ⋆ L₀) e
  ... | _ , refl = refl , refl
  readProf-tail (suc n) T₀ L₀ ((ms , A) ∷ es) e with ifm (A ==Ty tag ⋆ T₀) e
  ... | _ , e′ with readProf n T₀ L₀ es in q
  ...   | just (ps , τ , rest) with e′
  ...     | refl = fst (readProf-tail n T₀ L₀ es q) , cong suc (snd (readProf-tail n T₀ L₀ es q))
  readProf-tail (suc n) T₀ L₀ ((ms , A) ∷ es) e | _ , () | nothing

  baseU-tail : ∀ n mT mL es {b rest} → baseU n mT mL es ≡ just (b , rest) →
               (entMarks n es ≡ Base.tail b) × (nOf b ≡ n)
  baseU-tail n (just (⋆ , T₀)) (just (⋆ , L₀)) es e with readProf n T₀ L₀ es in q
  ... | just (ps , τ , r) with ifj (isTop T₀ ∧ overΓ L₀ ∧ allL closedMs ps ∧ closedMs τ) e
  ...   | _ , refl = readProf-tail n T₀ L₀ es q
  baseU-tail n (just (⋆ , T₀)) (just (⋆ , L₀)) es () | nothing
  baseU-tail n nothing                _ _ ()
  baseU-tail n (just (arr _ _ _ , _)) _ _ ()
  baseU-tail n (just (⋆ , _)) nothing                _ ()
  baseU-tail n (just (⋆ , _)) (just (arr _ _ _ , _)) _ ()

  baseE-tail : ∀ n es {b rest} → baseE n es ≡ just (b , rest) →
               (entMarks (suc (suc n)) es ≡ Base.tail b) × (nOf b ≡ n)
  baseE-tail n (([] , tT) ∷ ([] , tL) ∷ es) e = baseU-tail n (untag tT) (untag tL) es e
  baseE-tail n [] ()
  baseE-tail n ((_ ∷ _ , _) ∷ _) ()
  baseE-tail n (([] , _) ∷ []) ()
  baseE-tail n (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

  fstL : Es → List (List Mark)
  fstL []              = []
  fstL ((ms , _) ∷ es) = ms ∷ fstL es

  fstL-++ : ∀ xs ys → fstL (xs ++ ys) ≡ fstL xs ++ fstL ys
  fstL-++ []              ys = refl
  fstL-++ ((ms , _) ∷ xs) ys = cong (ms ∷_) (fstL-++ xs ys)

  telMarks-entries : ∀ Tel → telMarks Tel ≡ fstL (entries Tel)
  telMarks-entries ε             = refl
  telMarks-entries (Δ ▸[ ms ] A) rewrite telMarks-entries Δ | fstL-++ (entries Δ) ((ms , A) ∷ []) = refl

  nth-fstL : ∀ k es → nthMs k (fstL es) ≡ entMarks k es
  nth-fstL _       []       = refl
  nth-fstL zero    (_ ∷ _)  = refl
  nth-fstL (suc k) (_ ∷ es) = nth-fstL k es

  -- substitution does not touch marks
  telMarks-[] : ∀ Tel σ → telMarks (Tel [ σ ]tel) ≡ telMarks Tel
  telMarks-[] ε             σ = refl
  telMarks-[] (Δ ▸[ ms ] A) σ rewrite telMarks-[] Δ σ = refl

  -- FormerStable, as an equation (for every σ)
  formerMarks-[] : ∀ k y Tel σ → subFormerMarks k y (Tel [ σ ]tel) ≡ subFormerMarks k y Tel
  formerMarks-[] sSub   y Tel σ rewrite telMarks-[] Tel σ = refl
  formerMarks-[] sIota  y Tel σ = refl
  formerMarks-[] sIntro y Tel σ = refl
  formerMarks-[] sEps   y Tel σ = refl
  formerMarks-[] sEpsI  y Tel σ = refl
  formerMarks-[] sEpsL  y Tel σ = refl
  formerMarks-[] sEpsR  y Tel σ = refl
  formerMarks-[] sEta   y Tel σ = refl
  formerMarks-[] sEtaI  y Tel σ = refl
  formerMarks-[] sEtaL  y Tel σ = refl
  formerMarks-[] sEtaR  y Tel σ = refl
  formerMarks-[] sIntroC y Tel σ rewrite telMarks-[] Tel σ = refl
  formerMarks-[] sEpsC y Tel σ = refl
  formerMarks-[] sEpsCI y Tel σ = refl
  formerMarks-[] sEpsCL y Tel σ = refl
  formerMarks-[] sEpsCR y Tel σ = refl
  formerMarks-[] sEtaC y Tel σ = refl
  formerMarks-[] sEtaCI y Tel σ = refl
  formerMarks-[] sEtaCL y Tel σ = refl
  formerMarks-[] sEtaCR y Tel σ = refl
  formerMarks-[] sMk    y Tel σ = refl

  grpd-agrees : ∀ y Tel {b} → baseOf y Tel ≡ just b →
                subFormerMarks sSub y Tel ≡ (if isInvTail (Base.tail b) then mgrpd (suc (nOf b)) ∷ [] else [])
  grpd-agrees y Tel e with baseE y (entries Tel) in q
  ... | just (b , []) with e
  ...   | refl rewrite telMarks-entries Tel | nth-fstL (suc (suc y)) (entries Tel)
                     | fst (baseE-tail y (entries Tel) q) | snd (baseE-tail y (entries Tel) q) = refl
  grpd-agrees y Tel () | just (b , _ ∷ _)
  grpd-agrees y Tel () | nothing

  -- membership in a concatenation
  ∈M-++-l : ∀ m xs ys → T (m ∈M xs) → T (m ∈M (xs ++ ys))
  ∈M-++-l m []       ys ()
  ∈M-++-l m (n ∷ ns) ys p with m ==M n
  ... | true  = tt
  ... | false = ∈M-++-l m ns ys p

  ∈M-++-r : ∀ m xs ys → T (m ∈M ys) → T (m ∈M (xs ++ ys))
  ∈M-++-r m []       ys p = p
  ∈M-++-r m (n ∷ ns) ys p with m ==M n
  ... | true  = tt
  ... | false = ∈M-++-r m ns ys p

  ∈M-++-not : ∀ m xs ys → m ∈M xs ≡ false → T (m ∈M (xs ++ ys)) → T (m ∈M ys)
  ∈M-++-not m []       ys e p = p
  ∈M-++-not m (n ∷ ns) ys e p with m ==M n
  ∈M-++-not m (n ∷ ns) ys () p | true
  ... | false = ∈M-++-not m ns ys e p

  ∈M-++-mono : ∀ m xs ys xs′ ys′ → (T (m ∈M xs) → T (m ∈M xs′)) → (T (m ∈M ys) → T (m ∈M ys′)) →
               T (m ∈M (xs ++ ys)) → T (m ∈M (xs′ ++ ys′))
  ∈M-++-mono m xs ys xs′ ys′ f g p with m ∈M xs in e
  ... | true  = ∈M-++-l m xs′ ys′ (f tt)
  ... | false = ∈M-++-r m xs′ ys′ (g (∈M-++-not m xs ys e p))

  module _ (σ : Sub) (lσ : LC σ) where
    open Stab σ lσ using (baseσ; baseOf-[]; wh-[]; whTy-[]; lwh-[]; lwhTy-[]; mapT)

    ------------------------------------------------------------------
    -- The term hook.

    isIotaS-[] : ∀ v {b} → isIotaS v ≡ just b → isIotaS (v [ σ ]tm) ≡ just (baseσ b)
    isIotaS-[] (bnd c y Tb ⟨⟩) e with c ==B inj sIota
    isIotaS-[] (bnd c y Tb ⟨⟩) e  | true  = baseOf-[] y Tb e
    isIotaS-[] (bnd c y Tb ⟨⟩) () | false
    isIotaS-[] (var _) ()
    isIotaS-[] (bvar _ _) ()
    isIotaS-[] (cst _) ()
    isIotaS-[] (coh _ _ _) ()
    isIotaS-[] (bnd _ _ _ (_ ,ₛ _)) ()

    open CLw.Subterms.EndsIn σ lσ isIotaS baseσ isIotaS-[] (λ _ _ _ → refl) (λ _ → refl) using (stepV)

    mapT-++ : ∀ xs ys → mapT (xs ++ ys) ≡ mapT xs ++ mapT ys
    mapT-++ []       ys = refl
    mapT-++ (x ∷ xs) ys = cong (x [ σ ]tm ∷_) (mapT-++ xs ys)

    subList-∘ : ∀ τ → subList (τ ∘ σ) ≡ mapT (subList τ)
    subList-∘ ⟨⟩       = refl
    subList-∘ (τ ,ₛ t) rewrite subList-∘ τ | mapT-++ (subList τ) (t ∷ []) = refl

    l3σ : List Tm × Tm × Tm × Tm → List Tm × Tm × Tm × Tm
    l3σ (sp , c , z , v) = mapT sp , c [ σ ]tm , z [ σ ]tm , v [ σ ]tm

    l3Go-[] : ∀ acc xs {r} → l3Go acc xs ≡ just r → l3Go (mapT acc) (mapT xs) ≡ just (l3σ r)
    l3Go-[] acc (a ∷ b ∷ c ∷ []) refl = refl
    l3Go-[] acc [] ()
    l3Go-[] acc (a ∷ []) ()
    l3Go-[] acc (a ∷ b ∷ []) ()
    l3Go-[] acc (a ∷ b ∷ c ∷ d ∷ rest) {r} e =
      subst (λ X → l3Go X (mapT (b ∷ c ∷ d ∷ rest)) ≡ just (l3σ r)) (mapT-++ acc (a ∷ []))
            (l3Go-[] (acc ++ (a ∷ [])) (b ∷ c ∷ d ∷ rest) e)

    tyGo-[] : ∀ A ts {C} → tyGo A ts ≡ just C → tyGo (A [ σ ]ty) (mapT ts) ≡ just (C [ σ ]ty)
    tyGo-[] A []             refl = refl
    tyGo-[] A (s ∷ t ∷ rest) e    = tyGo-[] (arr A s t) rest e
    tyGo-[] A (_ ∷ [])       ()

    baseDom-[] : ∀ C {D} → baseDom C ≡ just D → baseDom (C [ σ ]ty) ≡ just (D [ σ ]tm)
    baseDom-[] ⋆                     ()
    baseDom-[] (arr ⋆ D _)           refl = refl
    baseDom-[] (arr (arr A a b) _ _) e    = baseDom-[] (arr A a b) e

    domMs-[] : ∀ C b j m → T (m ∈M domMs (baseDom C) b j) → T (m ∈M domMs (baseDom (C [ σ ]ty)) (baseσ b) j)
    domMs-[] C b j m p with baseDom C in eD
    ... | nothing = absurdT p
    ... | just D with D ==Tm Base.Tob b in q
    ...   | false = absurdT p
    ...   | true rewrite baseDom-[] C eD
                       | ifT ((D [ σ ]tm) ==Tm (Base.Tob b [ σ ]tm)) (nthMs (j ∸ 1) (Base.prof b))
                             (==Tm-[] D (Base.Tob b) σ (≡-T q)) = p

    levelMs-[] : ∀ C b m → T (m ∈M levelMs C b) → T (m ∈M levelMs (C [ σ ]ty) (baseσ b))
    levelMs-[] C b m p rewrite dimT-[] C σ with (dimT C ∸ 1) <ℕ suc (nOf b)
    ... | true  = domMs-[] C b (dimT C ∸ 1) m p
    ... | false = p

    subCond : ∀ t c z v C → T ((t ==Tm wh c C z v) ∧ (0 <ℕ (dimT C ∸ 1))) →
              T (((t [ σ ]tm) ==Tm wh (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)) ∧ (0 <ℕ (dimT (C [ σ ]ty) ∸ 1)))
    subCond t c z v C c0 =
      ∧-i {(t [ σ ]tm) ==Tm wh (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)}
        (==Tm-≡ (trans (cong (_[ σ ]tm) (==Tm-sound t (wh c C z v) (∧-l {t ==Tm wh c C z v} c0))) (wh-[] c C z v)))
        (subst (λ k → T (0 <ℕ (k ∸ 1))) (sym (dimT-[] C σ)) (∧-r {t ==Tm wh c C z v} c0))

    subB-[] : ∀ t c z v C b m → T (m ∈M subAtB t c z v (just C) (just b)) →
              T (m ∈M subAtB (t [ σ ]tm) (c [ σ ]tm) (z [ σ ]tm) (v [ σ ]tm) (just (C [ σ ]ty)) (just (baseσ b)))
    subB-[] t c z v C b m p with (t ==Tm wh c C z v) ∧ (0 <ℕ (dimT C ∸ 1)) in ec
    ... | false = absurdT p
    ... | true
      rewrite ifT (((t [ σ ]tm) ==Tm wh (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)) ∧ (0 <ℕ (dimT (C [ σ ]ty) ∸ 1)))
                  (levelMs (C [ σ ]ty) (baseσ b)) (subCond t c z v C (≡-T ec)) = levelMs-[] C b m p

    subHit : ∀ Q A τ sp c z v C b m → last3 (subList τ) ≡ just (sp , c , z , v) → tyOfSph sp ≡ just C →
             orElse (isIotaS v) (endsIn isIotaS v) ≡ just b →
             T (m ∈M subAtB (coh Q A τ) c z v (just C) (just b)) → T (m ∈M subAt (coh Q A (τ ∘ σ)))
    subHit Q A τ sp c z v C b m e3 eC eb p
      rewrite subList-∘ τ | l3Go-[] [] (subList τ) e3 | tyGo-[] ⋆ sp eC | stepV v eb =
      subB-[] (coh Q A τ) c z v C b m p

    subAt-[] : ∀ t m → T (m ∈M subAt t) → T (m ∈M subAt (t [ σ ]tm))
    subAt-[] (coh Q A τ) m p with last3 (subList τ) in e3
    ... | nothing = absurdT p
    ... | just (sp , c , z , v) with tyOfSph sp in eC | orElse (isIotaS v) (endsIn isIotaS v) in eb
    ...   | just C  | just b  = subHit Q A τ sp c z v C b m e3 eC eb p
    ...   | just C  | nothing = absurdT p
    ...   | nothing | _       = absurdT p
    subAt-[] (var _)       m ()
    subAt-[] (bvar _ _)    m ()
    subAt-[] (cst _)       m ()
    subAt-[] (bnd _ _ _ _) m ()

    -- the reassociated whisker x ▹ (θ ▹ v)
    subWCond : ∀ t D x c θ z v Cθ →
      T ((c ==Tm wh θ Cθ z v) ∧ (t ==Tm lwh D x c (whTy Cθ z v)) ∧ (0 <ℕ (dimT Cθ ∸ 1))) →
      T (((c [ σ ]tm) ==Tm wh (θ [ σ ]tm) (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)) ∧
         ((t [ σ ]tm) ==Tm lwh (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (whTy (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm))) ∧
         (0 <ℕ (dimT (Cθ [ σ ]ty) ∸ 1)))
    subWCond t D x c θ z v Cθ q =
      ∧-i {(c [ σ ]tm) ==Tm wh (θ [ σ ]tm) (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)}
        (==Tm-≡ (trans (cong (_[ σ ]tm) (==Tm-sound c (wh θ Cθ z v) q₁)) (wh-[] θ Cθ z v)))
        (∧-i {(t [ σ ]tm) ==Tm lwh (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (whTy (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm))}
          (==Tm-≡ (trans (cong (_[ σ ]tm) (==Tm-sound t (lwh D x c (whTy Cθ z v)) q₂))
                  (trans (lwh-[] D x c (whTy Cθ z v))
                         (cong (lwh (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm)) (whTy-[] Cθ z v)))))
          (subst (λ k → T (0 <ℕ (k ∸ 1))) (sym (dimT-[] Cθ σ)) q₃))
      where
      q₁ = ∧-l {c ==Tm wh θ Cθ z v} q
      q₂ = ∧-l {t ==Tm lwh D x c (whTy Cθ z v)} (∧-r {c ==Tm wh θ Cθ z v} q)
      q₃ = ∧-r {t ==Tm lwh D x c (whTy Cθ z v)} (∧-r {c ==Tm wh θ Cθ z v} q)

    subWB-[] : ∀ t D x c θ z v Cθ b m → T (m ∈M subAtWB t D x c θ z v (just Cθ) (just b)) →
      T (m ∈M subAtWB (t [ σ ]tm) (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (θ [ σ ]tm) (z [ σ ]tm) (v [ σ ]tm)
                      (just (Cθ [ σ ]ty)) (just (baseσ b)))
    subWB-[] t D x c θ z v Cθ b m p
      with (c ==Tm wh θ Cθ z v) ∧ (t ==Tm lwh D x c (whTy Cθ z v)) ∧ (0 <ℕ (dimT Cθ ∸ 1)) in ec
    ... | false = absurdT p
    ... | true
      rewrite ifT (((c [ σ ]tm) ==Tm wh (θ [ σ ]tm) (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm)) ∧
                   ((t [ σ ]tm) ==Tm lwh (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm) (whTy (Cθ [ σ ]ty) (z [ σ ]tm) (v [ σ ]tm))) ∧
                   (0 <ℕ (dimT (Cθ [ σ ]ty) ∸ 1)))
                  (levelMs (lwhTy (D [ σ ]tm) (x [ σ ]tm) (Cθ [ σ ]ty)) (baseσ b))
                  (subWCond t D x c θ z v Cθ (≡-T ec)) =
      subst (λ X → T (m ∈M levelMs X (baseσ b))) (lwhTy-[] D x Cθ) (levelMs-[] (lwhTy D x Cθ) b m p)

    subWC-[] : ∀ t D x c m → T (m ∈M subAtWC t D x c) →
               T (m ∈M subAtWC (t [ σ ]tm) (D [ σ ]tm) (x [ σ ]tm) (c [ σ ]tm))
    subWC-[] t D x (coh Q A τc) m p with last3 (subList τc) in e3
    ... | nothing = absurdT p
    ... | just (sp , θ , z , v) with tyOfSph sp in eC | orElse (isIotaS v) (endsIn isIotaS v) in eb
    ...   | just Cθ | just b
      rewrite subList-∘ τc | l3Go-[] [] (subList τc) e3 | tyGo-[] ⋆ sp eC | stepV v eb =
      subWB-[] t D x (coh Q A τc) θ z v Cθ b m p
    ...   | just Cθ | nothing = absurdT p
    ...   | nothing | _       = absurdT p
    subWC-[] t D x (var _)       m ()
    subWC-[] t D x (bvar _ _)    m ()
    subWC-[] t D x (cst _)       m ()
    subWC-[] t D x (bnd _ _ _ _) m ()

    subWL-[] : ∀ t l m {r} → last3 l ≡ just r → T (m ∈M subAtWL t (just r) l) →
               T (m ∈M subAtWL (t [ σ ]tm) (just (l3σ r)) (mapT l))
    subWL-[] t (D ∷ W′ ∷ x ∷ rest) m {sp , a , b′ , c} e p = subWC-[] t D x c m p
    subWL-[] t [] m () p
    subWL-[] t (_ ∷ []) m () p
    subWL-[] t (_ ∷ _ ∷ []) m () p

    subW-[] : ∀ t m → T (m ∈M subAtW t) → T (m ∈M subAtW (t [ σ ]tm))
    subW-[] (coh Q A τ) m p with last3 (subList τ) in e3
    ... | nothing = absurdT p
    ... | just r rewrite subList-∘ τ | l3Go-[] [] (subList τ) e3 = subWL-[] (coh Q A τ) (subList τ) m e3 p
    subW-[] (var _)       m ()
    subW-[] (bvar _ _)    m ()
    subW-[] (cst _)       m ()
    subW-[] (bnd _ _ _ _) m ()

    -- TermStable for the hook
    subMarks-[] : ∀ t m → T (m ∈M subMarksOf t) → T (m ∈M subMarksOf (t [ σ ]tm))
    subMarks-[] t m = ∈M-++-mono m (subAt t) (subAtW t) (subAt (t [ σ ]tm)) (subAtW (t [ σ ]tm)) (subAt-[] t m) (subW-[] t m)
