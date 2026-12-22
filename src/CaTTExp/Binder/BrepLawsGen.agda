------------------------------------------------------------------------
-- The stability laws of BREP's binder interface (CaTTExp.Binder.Brep),
-- former by former, over any set B of formers into which BREP's inject
-- (`inj`); they are the fields of CaTTExp.Binder.Laws.BinderLaws for
-- BREP's formers (ledger S52 (b1′)): side and result stability for any
-- source oracle, argument stability given `ActComm` (outright for a
-- source oracle that proposes nothing, `NoSrc`).
--
-- Under a substitution σ of the parameters by locally closed terms,
-- when the side condition holds:
--  * the telescope's parts commute with σ (tags stay tags, since t ≡ u
--    implies t[σ] ≡ u[σ]; this needs syntactic equality to be
--    reflexive, so constants and formers have reflexive equality tests);
--  * every check of the side condition survives: syntactic equalities
--    by the same argument, positivity and okBelow by
--    CaTTExp.Binder.InitLawsGen, the Δ-freeness checks because σ's terms
--    mention no bound variable, and the comparisons with pure types
--    instantiated at the θ-tags because those pure types are scoped
--    (the cone shape is a well-formed context, `shapeOK`);
--  * the operation sources and the cone's check of their actions, for
--    any source oracle `src` (lims, colimits, lists, cotensors; S77(k),
--    S77(m)): every check only gets easier under σ (`srcK-st`,
--    `actEntry-st`), since at a parameter, where σ may put a source,
--    the check already passes (a parameter mentions no variable of Δ);
--  * the cone's argument telescope: at an entry with INIT's cylinder
--    (goodTy) the cylinder commutes with σ for any `src`; the cone's
--    side condition says every entry has INIT's cylinder or a source
--    action, and goodTy excludes a source action before and after σ
--    (`good-noAct`). At an entry with a source action the cylinder
--    carries S(h); that it commutes with σ is the hypothesis `ActComm`
--    of `args-stableH`, open, ledger S52 (b1′). With a source oracle
--    that proposes nothing (`NoSrc`, CaTTExp.Binder.BrepCoh's
--    `noSrcO`) no entry has a source action, and `NoSrc.args-stable`
--    needs no hypothesis;
--  * the argument telescopes (for the cone kinds, given ActComm) and
--    the result types commute with σ:
--    each is built from the parts by constructors, opening, the
--    naturality cylinders and whiskers of CaTTExp.Binder.Cyl
--    (CaTTExp.Binder.CylLaws) and pure types at the θ-tags.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Binder.LimHeads using (module PureEmb)
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Naturality.Raw using (anyL)
import CaTTExp.Binder.InitLawsGen as ILG
import CaTTExp.Binder.ComprehensionLaws as CLs
import CaTTExp.Subst P.∅ P.cattSide as Sb

module CaTTExp.Binder.BrepLawsGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) (src : SrcO B) where

open Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B
open PureEmb K B
open SrcO src
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape src
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (𝕊c; positive; sorts; base; marksOKAt; isTop?; hasInv; hdrOK; basedOK; goodTy; srt; mTm; mTy; mTel; mSub; tgtOK; okBelow; entryTy; bvPre; bvFrom; ⟪go⟫; ⟪_⟫; allSel; Datum; datum; cylTy)
module IL = ILG K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
open CLs.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj (brep kAll badΘ))
  using (==Ty-[]; ==Tm-[]; ==Ty-refl; ==Tm-refl)
open Equality _==K_ ==K-sound _==B_ ==B-sound
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylLaws 𝕊c K₁ as CL
open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)
open import CaTTExp.Binder.CylOK 𝕊c using (goodTy-[]; goodTm)

------------------------------------------------------------------------
-- Booleans.

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-i {true} _ q = q

  not-≡ : ∀ {a b} → a ≡ b → T (not a) → T (not b)
  not-≡ refl p = p

  T-≡ : ∀ {a b} → a ≡ b → T a → T b
  T-≡ refl p = p

  l∧ : ∀ a {b} → T (a ∧ b) → T a
  l∧ true _ = tt
  r∧ : ∀ a {b} → T (a ∧ b) → T b
  r∧ true p = p
  i∧ : ∀ a {b} → T a → T b → T (a ∧ b)
  i∧ true _ q = q

------------------------------------------------------------------------
-- Pure scoping: an entry of a well-formed pure context is scoped by its
-- position, and embedding keeps scoping.

lookup-sc : ∀ {Γ i A} → Γ P.⊢ctx → P.lookup Γ i ≡ just A → Sb.ScTy i A
lookup-sc {Γ P.▸ B} {i} (P.▸-wf w b) eq with i ==ℕ P.len Γ in e
... | true  = subst (λ n → Sb.ScTy n _) (sym (==ℕ-sound i (P.len Γ) (subst T (sym e) tt)))
                    (subst (Sb.ScTy (P.len Γ)) (just-inj eq) (Sb.ty-sc (λ ()) b))
... | false = lookup-sc w eq

mutual
  sc-peTy : ∀ n A → Sb.ScTy n A → T (scTy? n (peTy A))
  sc-peTy n P.⋆           _           = tt
  sc-peTy n (P.arr A t u) (a , b , c) = ∧-i (sc-peTy n A a) (∧-i (sc-peTm n t b) (sc-peTm n u c))

  sc-peTm : ∀ n t → Sb.ScTm n t → T (scTm? n (peTm t))
  sc-peTm n (P.var i)     p = p
  sc-peTm n (P.coh Θ A τ) p = sc-peSub n τ p
  sc-peTm n (P.cst ())

  sc-peSub : ∀ n τ → Sb.ScSub n τ → T (scSub? n (peSub τ))
  sc-peSub n P.⟨⟩       _       = tt
  sc-peSub n (τ P.,ₛ t) (a , b) = ∧-i (sc-peSub n τ a) (sc-peTm n t b)

checkCtx-ok : ∀ Γ → T (is-just (P.checkCtx Γ)) → Γ P.⊢ctx
checkCtx-ok Γ p with P.checkCtx Γ
... | just w = w

------------------------------------------------------------------------
-- Lists.

lengthL-map : ∀ {A C : Set} (f : A → C) xs → lengthL (mapL f xs) ≡ lengthL xs
lengthL-map f []       = refl
lengthL-map f (x ∷ xs) = cong suc (lengthL-map f xs)

map-take : ∀ {A C : Set} (f : A → C) n xs → mapL f (take n xs) ≡ take n (mapL f xs)
map-take f zero    xs       = refl
map-take f (suc n) []       = refl
map-take f (suc n) (x ∷ xs) = cong (f x ∷_) (map-take f n xs)

map-drop : ∀ {A C : Set} (f : A → C) n xs → mapL f (drop n xs) ≡ drop n (mapL f xs)
map-drop f zero    xs       = refl
map-drop f (suc n) []       = refl
map-drop f (suc n) (x ∷ xs) = map-drop f n xs

map-map : ∀ {A C D : Set} (f : A → C) (g : C → D) (h : A → D) → (∀ x → g (f x) ≡ h x) →
          ∀ xs → mapL g (mapL f xs) ≡ mapL h xs
map-map f g h e []       = refl
map-map f g h e (x ∷ xs) = cong₂ _∷_ (e x) (map-map f g h e xs)

map-++ : ∀ {A C : Set} (f : A → C) xs ys → mapL f (xs ++ ys) ≡ mapL f xs ++ mapL f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

nth-map : ∀ {A C : Set} (f : A → C) n xs → nth n (mapL f xs) ≡ (nth n xs >>= λ x → just (f x))
nth-map f n       []       = refl
nth-map f zero    (x ∷ xs) = refl
nth-map f (suc n) (x ∷ xs) = nth-map f n xs

length-take : ∀ {A : Set} i (xs : List A) {x} → nth i xs ≡ just x → lengthL (take i xs) ≡ i
length-take zero    (x ∷ xs) e = refl
length-take (suc i) (x ∷ xs) e = cong suc (length-take i xs e)

lengthL-++ : ∀ {A : Set} (xs ys : List A) → lengthL (xs ++ ys) ≡ lengthL xs + lengthL ys
lengthL-++ []       ys = refl
lengthL-++ (x ∷ xs) ys = cong suc (lengthL-++ xs ys)

------------------------------------------------------------------------
-- Substitution by a locally closed σ.

module Stab (σ : Sub) (l : LC σ) where

  ----------------------------------------------------------------------
  -- Entries, tags and parts.

  sE : List Mark × Ty → List Mark × Ty
  sE (ms , A) = ms , A [ σ ]ty

  sP : Ty × Tm → Ty × Tm
  sP (A , t) = A [ σ ]ty , t [ σ ]tm

  mapE : List (List Mark × Ty) → List (List Mark × Ty)
  mapE = mapL sE

  mapP : List (Ty × Tm) → List (Ty × Tm)
  mapP = mapL sP

  mapT : List Tm → List Tm
  mapT = mapL (_[ σ ]tm)

  dropR-[] : ∀ n Δ → dropR n (Δ [ σ ]tel) ≡ dropR n Δ [ σ ]tel
  dropR-[] zero    Δ             = refl
  dropR-[] (suc n) ε             = refl
  dropR-[] (suc n) (Δ ▸[ _ ] _) = dropR-[] n Δ

  lastN-[] : ∀ n Δ → lastN n (Δ [ σ ]tel) ≡ mapE (lastN n Δ)
  lastN-[] zero    Δ             = refl
  lastN-[] (suc n) ε             = refl
  lastN-[] (suc n) (Δ ▸[ ms ] A) = trans (cong (_++ _) (lastN-[] n Δ)) (sym (map-++ _ (lastN n Δ) _))

  untag-[] : ∀ A {B t} → untag A ≡ just (B , t) → untag (A [ σ ]ty) ≡ just (B [ σ ]ty , t [ σ ]tm)
  untag-[] ⋆ ()
  untag-[] (arr A t u) e with t ==Tm u in q
  untag-[] (arr A t u) refl | true rewrite T→≡ (==Tm-[] t u σ (subst T (sym q) tt)) = refl

  untagAll-[] : ∀ es {ts} → untagAll es ≡ just ts → untagAll (mapE es) ≡ just (mapP ts)
  untagAll-[] [] refl = refl
  untagAll-[] (([] , A) ∷ es) e with untag A in q
  ... | just (B , t) with untagAll es in r
  untagAll-[] (([] , A) ∷ es) refl | just (B , t) | just ts
    rewrite untag-[] A q | untagAll-[] es r = refl
  untagAll-[] ((_ ∷ _ , _) ∷ es) ()

  mapParts : Parts → Parts
  mapParts p = record
    { Δ = Parts.Δ p [ σ ]tel ; Tθ = Parts.Tθ p [ σ ]tel ; m = Parts.m p
    ; θs = mapT (Parts.θs p) ; θA = mapL (_[ σ ]ty) (Parts.θA p)
    ; rest = mapP (Parts.rest p) ; tags = mapP (Parts.tags p) }

  mkParts : Ctx → Ctx → Nat → Nat → List (Ty × Tm) → Parts
  mkParts Δ Tθ m n ts = record
    { Δ = Δ ; Tθ = Tθ ; m = m
    ; θs = mapL snd (take n ts) ; θA = mapL fst (take n ts)
    ; rest = drop n ts ; tags = ts }

  mkParts-[] : ∀ Δ Tθ m n ts →
    mkParts (Δ [ σ ]tel) (Tθ [ σ ]tel) m n (mapP ts) ≡ mapParts (mkParts Δ Tθ m n ts)
  mkParts-[] Δ Tθ m n ts =
    cong₄′ (sym (map-drop sP n ts))
           (trans (cong (mapL snd) (sym (map-take sP n ts)))
                  (map-map sP snd (λ x → snd x [ σ ]tm) (λ _ → refl) (take n ts)))
           (trans (cong (mapL fst) (sym (map-take sP n ts)))
                  (map-map sP fst (λ x → fst x [ σ ]ty) (λ _ → refl) (take n ts)))
           (sym (map-map snd (_[ σ ]tm) (λ x → snd x [ σ ]tm) (λ _ → refl) (take n ts)))
           (sym (map-map fst (_[ σ ]ty) (λ x → fst x [ σ ]ty) (λ _ → refl) (take n ts)))
    where
    cong₄′ : ∀ {r r′ : List (Ty × Tm)} {a a′ c′ : List Tm} {b b′ d′ : List Ty} →
             r ≡ r′ → a ≡ a′ → b ≡ b′ → a′ ≡ c′ → b′ ≡ d′ →
             record { Δ = Δ [ σ ]tel ; Tθ = Tθ [ σ ]tel ; m = m ; θs = a ; θA = b ; rest = r ; tags = mapP ts }
             ≡ record { Δ = Δ [ σ ]tel ; Tθ = Tθ [ σ ]tel ; m = m ; θs = c′ ; θA = d′ ; rest = r′ ; tags = mapP ts }
    cong₄′ refl refl refl refl refl = refl

  parts-[] : ∀ k Θ Tel {p} → parts k Θ Tel ≡ just p → parts k Θ (Tel [ σ ]tel) ≡ just (mapParts p)
  parts-[] k Θ Tel e rewrite len-tel[] Tel σ with ntags k Θ <ℕ suc (len Tel)
  ... | true with untagAll (lastN (ntags k Θ) Tel) in q
  parts-[] k Θ Tel refl | true | just ts
    rewrite lastN-[] (ntags k Θ) Tel | untagAll-[] (lastN (ntags k Θ) Tel) q
          | dropR-[] (ntags k Θ) Tel | dropR-[] (ntags k Θ ∸ P.len Θ) Tel
    = cong just (mkParts-[] (dropR (ntags k Θ) Tel) (dropR (ntags k Θ ∸ P.len Θ) Tel)
                            (len Tel ∸ ntags k Θ) (P.len Θ) ts)

  ----------------------------------------------------------------------
  -- Lists of terms as substitutions.

  ⟪go⟫-∘ : ∀ ρ ts → ⟪go⟫ ρ ts ∘ σ ≡ ⟪go⟫ (ρ ∘ σ) (mapT ts)
  ⟪go⟫-∘ ρ []       = refl
  ⟪go⟫-∘ ρ (t ∷ ts) = ⟪go⟫-∘ (ρ ,ₛ t) ts

  ⟪⟫-∘ : ∀ ts → ⟪ ts ⟫ ∘ σ ≡ ⟪ mapT ts ⟫
  ⟪⟫-∘ ts = ⟪go⟫-∘ ⟨⟩ ts

  lenₛ-⟪go⟫ : ∀ ρ ts → lenₛ (⟪go⟫ ρ ts) ≡ lenₛ ρ + lengthL ts
  lenₛ-⟪go⟫ ρ []       = sym (+-zero (lenₛ ρ))
  lenₛ-⟪go⟫ ρ (t ∷ ts) = trans (lenₛ-⟪go⟫ (ρ ,ₛ t) ts) (sym (+-suc (lenₛ ρ) (lengthL ts)))

  lenₛ-⟪⟫ : ∀ ts → lenₛ ⟪ ts ⟫ ≡ lengthL ts
  lenₛ-⟪⟫ ts = lenₛ-⟪go⟫ ⟨⟩ ts

  -- A pure type scoped by the length of ts, instantiated at ts.
  pe-[] : ∀ A ts → T (scTy? (lengthL ts) (peTy A)) → peTy A [ ⟪ ts ⟫ ]ty [ σ ]ty ≡ peTy A [ ⟪ mapT ts ⟫ ]ty
  pe-[] A ts sc =
    trans (assoc-ty (peTy A) ⟪ ts ⟫ σ (subst (λ n → T (scTy? n (peTy A))) (sym (lenₛ-⟪⟫ ts)) sc))
          (cong (peTy A [_]ty) (⟪⟫-∘ ts))

  ----------------------------------------------------------------------
  -- The bound-variable checks.

  mutual
    bbTy-lc : ∀ d m A → T (lcTy? d A) → bbTy d m A ≡ true
    bbTy-lc d m ⋆ _ = refl
    bbTy-lc d m (arr A t u) p rewrite bbTy-lc d m A (∧-l p) | bbTm-lc d m t (∧-l (∧-r {lcTy? d A} p))
                                    | bbTm-lc d m u (∧-r (∧-r {lcTy? d A} p)) = refl

    bbTm-lc : ∀ d m t → T (lcTm? d t) → bbTm d m t ≡ true
    bbTm-lc d m (var _) _ = refl
    bbTm-lc d m (bvar e j) p rewrite <→≢ e d p = refl
    bbTm-lc d m (coh _ _ τ) p = bbSub-lc d m τ p
    bbTm-lc d m (cst _) _ = refl
    bbTm-lc d m (bnd _ _ Δ τ) p rewrite bbTel-lc (suc d) m Δ (∧-l p) | bbSub-lc d m τ (∧-r {lcTel? (suc d) Δ} p) = refl

    bbTel-lc : ∀ d m Δ → T (lcTel? d Δ) → bbTel d m Δ ≡ true
    bbTel-lc d m ε _ = refl
    bbTel-lc d m (Δ ▸[ _ ] A) p rewrite bbTel-lc d m Δ (∧-l p) | bbTy-lc d m A (∧-r {lcTel? d Δ} p) = refl

    bbSub-lc : ∀ d m τ → T (lcSub? d τ) → bbSub d m τ ≡ true
    bbSub-lc d m ⟨⟩ _ = refl
    bbSub-lc d m (τ ,ₛ t) p rewrite bbSub-lc d m τ (∧-l p) | bbTm-lc d m t (∧-r {lcSub? d τ} p) = refl

  mutual
    bbTy-[] : ∀ d m A → bbTy d m (A [ σ ]ty) ≡ bbTy d m A
    bbTy-[] d m ⋆ = refl
    bbTy-[] d m (arr A t u) rewrite bbTy-[] d m A | bbTm-[] d m t | bbTm-[] d m u = refl

    bbTm-[] : ∀ d m t → bbTm d m (t [ σ ]tm) ≡ bbTm d m t
    bbTm-[] d m (var i) = bbTm-lc d m (lookupₛ σ i) (lcTm-mono d (lookupₛ σ i) (lc-lookup σ i l))
    bbTm-[] d m (bvar _ _) = refl
    bbTm-[] d m (coh _ _ τ) = bbSub-[] d m τ
    bbTm-[] d m (cst _) = refl
    bbTm-[] d m (bnd _ _ Δ τ) rewrite bbTel-[] (suc d) m Δ | bbSub-[] d m τ = refl

    bbTel-[] : ∀ d m Δ → bbTel d m (Δ [ σ ]tel) ≡ bbTel d m Δ
    bbTel-[] d m ε = refl
    bbTel-[] d m (Δ ▸[ _ ] A) rewrite bbTel-[] d m Δ | bbTy-[] d m A = refl

    bbSub-[] : ∀ d m τ → bbSub d m (τ ∘ σ) ≡ bbSub d m τ
    bbSub-[] d m ⟨⟩ = refl
    bbSub-[] d m (τ ,ₛ t) rewrite bbSub-[] d m τ | bbTm-[] d m t = refl

  bbTags-[] : ∀ m ts → allL (bbTag m) (mapP ts) ≡ allL (bbTag m) ts
  bbTags-[] m []             = refl
  bbTags-[] m ((A , t) ∷ ts) rewrite bbTy-[] 0 m A | bbTm-[] 0 m t | bbTags-[] m ts = refl

  ----------------------------------------------------------------------
  -- The side condition's pieces.

  ----------------------------------------------------------------------
  -- Operation sources that are limits (positiveK), and the cone's
  -- check of their actions (okBelowK): the checks only get easier
  -- under σ (a parameter mentions no bound variable).

  ∧-map : ∀ a b {a′ b′} → (T a → T a′) → (T b → T b′) → T (a ∧ b) → T (a′ ∧ b′)
  ∧-map true b {a′} f g p = i∧ a′ (f tt) (g p)

  isSortAt-lc : ∀ d m u → T (lcTm? 0 u) → isSortAt d m u ≡ false
  isSortAt-lc d m (var _)       _ = refl
  isSortAt-lc d m (bvar e j)    ()
  isSortAt-lc d m (coh _ _ _)   _ = refl
  isSortAt-lc d m (cst _)       _ = refl
  isSortAt-lc d m (bnd _ _ _ _) _ = refl

  isSortAt-[] : ∀ d m t → isSortAt d m (t [ σ ]tm) ≡ isSortAt d m t
  isSortAt-[] d m (var i)       = isSortAt-lc d m (lookupₛ σ i) (lc-lookup σ i l)
  isSortAt-[] d m (bvar _ _)    = refl
  isSortAt-[] d m (coh _ _ _)   = refl
  isSortAt-[] d m (cst _)       = refl
  isSortAt-[] d m (bnd _ _ _ _) = refl

  -- Every source check survives σ, for any source oracle `src`: the
  -- checks only read the parts of S, which σ maps part by part; at a
  -- parameter (var i), where σ may put a source, the check passes
  -- because a parameter mentions no variable of Δ, and σ's term does
  -- not either. The proofs only use that a check implies its image.
  orL : ∀ a {b} → T a → T (a ∨ b)
  orL true _ = tt

  orR : ∀ a {b} → T b → T (a ∨ b)
  orR true  _ = tt
  orR false q = q

  ∨-map : ∀ a b {a′ b′} → (T a → T a′) → (T b → T b′) → T (a ∨ b) → T (a′ ∨ b′)
  ∨-map true  b {a′} f g p = orL a′ (f tt)
  ∨-map false b {a′} f g p = orR a′ (g p)

  ise : ∀ d m t → T (isSortAt d m t) → T (isSortAt d m (t [ σ ]tm))
  ise d m t = T-≡ (sym (isSortAt-[] d m t))

  nme : ∀ d t → T (not (mTm d t)) → T (not (mTm d (t [ σ ]tm)))
  nme d t = not-≡ (sym (IL.mTm-[] σ l d t))

  nmy : ∀ d A → T (not (mTy d A)) → T (not (mTy d (A [ σ ]ty)))
  nmy d A = not-≡ (sym (IL.mTy-[] σ l d A))

  not∨-l : ∀ a b → T (not (a ∨ b)) → T (not a)
  not∨-l false b p = tt

  -- An operation into Y after a free source (muEnts' last clause).
  muEnts-free : ∀ d m Δ′ ms w u → T (muEnts d m Δ′) → T (not (mTy (suc d) (arr ⋆ w u))) →
                T (muEnts d m (Δ′ ▸[ ms ] arr ⋆ w u))
  muEnts-free d m ε ms w u () q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (bvar zero zero) p q =
    i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p
       (orL (isSortAt (suc d) m w ∨ not (mTm (suc d) w)) (orR (isSortAt (suc d) m w) (not∨-l (mTm (suc d) w) false q)))
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (var _) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (bvar zero (suc _)) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (bvar (suc _) _) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (coh _ _ _) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (cst _) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q
  muEnts-free d m (Δ ▸[ ms′ ] B) ms w (bnd _ _ _ _) p q = i∧ (muEnts d m (Δ ▸[ ms′ ] B)) p q

  mutual
    srcK-st : ∀ d m S → T (srcK d m S) → T (srcK d m (S [ σ ]tm))
    srcK-st d m S =
      ∨-map (isSortAt d m S ∨ not (mTm d S)) _
        (∨-map (isSortAt d m S) _ (ise d m S) (nme d S))
        (∨-map (limSrc d m S) _ (limSrc-st d m S)
          (∨-map (muSrc d m S) _ (muSrc-st d m S)
            (∨-map (lstSrc d m S) _ (lstSrc-st d m S) (resSrc-st d m S))))

    limSrc-st : ∀ d m S → T (limSrc d m S) → T (limSrc d m (S [ σ ]tm))
    limSrc-st d m (bnd b zero Tel ⟨⟩) p with lim? b
    ... | just Θ′ rewrite len-tel[] Tel σ =
      ∧-map ((b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)) (limTel d m Tel) (λ x → x) (limTel-st d m Tel) p
    ... | nothing = p
    limSrc-st d m (bnd b zero Tel (_ ,ₛ _)) ()
    limSrc-st d m (bnd b (suc _) Tel _) ()
    limSrc-st d m (var _) ()
    limSrc-st d m (bvar _ _) ()
    limSrc-st d m (coh _ _ _) ()
    limSrc-st d m (cst _) ()

    limTel-st : ∀ d m Tel → T (limTel d m Tel) → T (limTel d m (Tel [ σ ]tel))
    limTel-st d m ε _ = tt
    limTel-st d m (Tel ▸[ _ ] arr ⋆ t _) = ∧-map (limTel d m Tel) _ (limTel-st d m Tel) (srcK-st (suc d) m t)
    limTel-st d m (Tel ▸[ _ ] arr (arr A a b) t _) = ∧-map (limTel d m Tel) _ (limTel-st d m Tel) (natK-st (suc d) m t)
    limTel-st d m (Tel ▸[ _ ] ⋆) ()

    natK-st : ∀ d m t → T (natK d m t) → T (natK d m (t [ σ ]tm))
    natK-st d m t = ∨-map (not (mTm d t)) _ (nme d t) (cohK-st d m t)

    cohK-st : ∀ d m t → T (cohK d m t) → T (cohK d m (t [ σ ]tm))
    cohK-st d m (coh _ _ γ) = cohSub-st d m γ
    cohK-st d m (var _) ()
    cohK-st d m (bvar _ _) ()
    cohK-st d m (cst _) ()
    cohK-st d m (bnd _ _ _ _) ()

    cohSub-st : ∀ d m γ → T (cohSub d m γ) → T (cohSub d m (γ ∘ σ))
    cohSub-st d m ⟨⟩ _ = tt
    cohSub-st d m (γ ,ₛ t) =
      ∧-map (cohSub d m γ) _ (cohSub-st d m γ) (∨-map (isSortAt d m t) _ (ise d m t) (natK-st d m t))

    muSrc-st : ∀ d m S → T (muSrc d m S) → T (muSrc d m (S [ σ ]tm))
    muSrc-st d m (bnd b zero Tel ⟨⟩) p with lim? b
    ... | just Θ′ = ∧-map ((b ==B inj (brep kAll Θ′)) ∧ isPt Θ′) (muTel d m Tel) (λ x → x) (muTel-st d m Tel) p
    ... | nothing = p
    muSrc-st d m (bnd b zero Tel (_ ,ₛ _)) ()
    muSrc-st d m (bnd b (suc _) Tel _) ()
    muSrc-st d m (var _) ()
    muSrc-st d m (bvar _ _) ()
    muSrc-st d m (coh _ _ _) ()
    muSrc-st d m (cst _) ()

    muTel-st : ∀ d m Tel → T (muTel d m Tel) → T (muTel d m (Tel [ σ ]tel))
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero zero)) = muEnts-st d m Δ′
    muTel-st d m ε ()
    muTel-st d m (Δ′ ▸[ _ ∷ _ ] _) ()
    muTel-st d m (Δ′ ▸[ [] ] ⋆) ()
    muTel-st d m (Δ′ ▸[ [] ] arr (arr _ _ _) _ _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (var _) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero (suc _)) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar (suc _) _) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (coh _ _ _) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (cst _) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bnd _ _ _ _) _) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (var _)) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero (suc _))) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar (suc _) _)) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (coh _ _ _)) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (cst _)) ()
    muTel-st d m (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bnd _ _ _ _)) ()

    muEnts-st : ∀ d m Δ′ → T (muEnts d m Δ′) → T (muEnts d m (Δ′ [ σ ]tel))
    muEnts-st d m ε ()
    muEnts-st d m (ε ▸[ _ ] ⋆) _ = tt
    muEnts-st d m ((_ ▸[ _ ] _) ▸[ _ ] ⋆) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ w (bvar zero zero)) ()
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ _ ] arr ⋆ w (bvar zero zero)) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (srcK-st (suc d) m w)
    muEnts-st d m (ε ▸[ _ ] arr (arr _ _ _) _ _) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (var _)) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (bvar zero (suc _))) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (bvar (suc _) _)) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (coh _ _ _)) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (cst _)) ()
    muEnts-st d m (ε ▸[ _ ] arr ⋆ _ (bnd _ _ _ _)) ()
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr (arr C a b) t u) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr (arr C a b) t u))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (var i)) p =
      muEnts-free d m ((Δ ▸[ ms′ ] B) [ σ ]tel) ms (w [ σ ]tm) (lookupₛ σ i)
        (muEnts-st d m (Δ ▸[ ms′ ] B) (l∧ (muEnts d m (Δ ▸[ ms′ ] B)) p))
        (nmy (suc d) (arr ⋆ w (var i)) (r∧ (muEnts d m (Δ ▸[ ms′ ] B)) p))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (bvar zero (suc j))) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr ⋆ w (bvar zero (suc j))))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (bvar (suc e) j)) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr ⋆ w (bvar (suc e) j)))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (coh Γ A τ)) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr ⋆ w (coh Γ A τ)))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (cst k)) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr ⋆ w (cst k)))
    muEnts-st d m ((Δ ▸[ ms′ ] B) ▸[ ms ] arr ⋆ w (bnd b y Ξ τ)) =
      ∧-map (muEnts d m (Δ ▸[ ms′ ] B)) _ (muEnts-st d m (Δ ▸[ ms′ ] B)) (nmy (suc d) (arr ⋆ w (bnd b y Ξ τ)))

    lstSrc-st : ∀ d m S → T (lstSrc d m S) → T (lstSrc d m (S [ σ ]tm))
    lstSrc-st d m (bnd b zero Tel ts) p with lst? b
    ... | just k = ∧-map (b ==B lstB k) (lstBody d m Tel ts) (λ x → x) (lstBody-st d m Tel ts) p
    ... | nothing = p
    lstSrc-st d m (bnd b (suc _) Tel _) ()
    lstSrc-st d m (var _) ()
    lstSrc-st d m (bvar _ _) ()
    lstSrc-st d m (coh _ _ _) ()
    lstSrc-st d m (cst _) ()

    lstBody-st : ∀ d m Tel ts → T (lstBody d m Tel ts) → T (lstBody d m (Tel [ σ ]tel) (ts ∘ σ))
    lstBody-st d m ε ts = srcSub-st d m ts
    lstBody-st d m (_ ▸[ _ ] _) ts ()

    srcSub-st : ∀ d m ts → T (srcSub d m ts) → T (srcSub d m (ts ∘ σ))
    srcSub-st d m ⟨⟩ _ = tt
    srcSub-st d m (ts ,ₛ t) = ∧-map (srcSub d m ts) _ (srcSub-st d m ts) (srcK-st d m t)

    resSrc-st : ∀ d m S → T (resSrc d m S) → T (resSrc d m (S [ σ ]tm))
    resSrc-st d m (bnd b zero Tel ts) p with res? b
    ... | just l′ = ∧-map (b ==B resAllB l′) (resBody d m Tel ts) (λ x → x) (resBody-st d m Tel ts) p
    ... | nothing = p
    resSrc-st d m (bnd b (suc _) Tel _) ()
    resSrc-st d m (var _) ()
    resSrc-st d m (bvar _ _) ()
    resSrc-st d m (coh _ _ _) ()
    resSrc-st d m (cst _) ()

    resBody-st : ∀ d m Tel ts → T (resBody d m Tel ts) → T (resBody d m (Tel [ σ ]tel) (ts ∘ σ))
    resBody-st d m ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) ⟨⟩ =
      ∧-map (not (mTm (suc d) p)) _ (nme (suc d) p) (srcK-st (suc d) m c)
    resBody-st d m ε _ ()
    resBody-st d m (ε ▸[ _ ] _) _ ()
    resBody-st d m (((_ ▸[ _ ] _) ▸[ _ ] _) ▸[ _ ] _) _ ()
    resBody-st d m ((ε ▸[ _ ] ⋆) ▸[ _ ] _) _ ()
    resBody-st d m ((ε ▸[ _ ] arr (arr _ _ _) _ _) ▸[ _ ] _) _ ()
    resBody-st d m ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] ⋆) _ ()
    resBody-st d m ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr (arr _ _ _) _ _) _ ()
    resBody-st d m ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr ⋆ _ _) (_ ,ₛ _) ()

  -- The inv-source condition (kernel-soundness.md §34.5) is stable.
  sortFreeK-st : ∀ d m Δ t → T (sortFreeK d m Δ t) → T (sortFreeK d m (Δ [ σ ]tel) (t [ σ ]tm))
  sortFreeK-st d m Δ (bvar e j) p rewrite IL.basedIn-[] σ l m Δ j = p
  sortFreeK-st d m Δ (var _) ()
  sortFreeK-st d m Δ (coh _ _ _) ()
  sortFreeK-st d m Δ (cst _) ()
  sortFreeK-st d m Δ (bnd _ _ _ _) ()

  mutual
    invSrcK-st : ∀ d m Δ S → T (invSrcK d m Δ S) → T (invSrcK d m (Δ [ σ ]tel) (S [ σ ]tm))
    invSrcK-st d m Δ S =
      ∨-map (isTop? S ∨ sortFreeK d m Δ S) _
        (∨-map (isTop? S) _ (IL.isTop-[] σ l S) (sortFreeK-st d m Δ S))
        (limInvK-st d m Δ S)

    limInvK-st : ∀ d m Δ S → T (limInvK d m Δ S) → T (limInvK d m (Δ [ σ ]tel) (S [ σ ]tm))
    limInvK-st d m Δ (bnd b zero Tel ⟨⟩) p with lim? b
    ... | just Θ′ rewrite len-tel[] Tel σ =
      ∧-map ((b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)) (limInvTel d m Δ Tel) (λ x → x) (limInvTel-st d m Δ Tel) p
    ... | nothing = p
    limInvK-st d m Δ (bnd b zero Tel (_ ,ₛ _)) ()
    limInvK-st d m Δ (bnd b (suc _) Tel _) ()
    limInvK-st d m Δ (var _) ()
    limInvK-st d m Δ (bvar _ _) ()
    limInvK-st d m Δ (coh _ _ _) ()
    limInvK-st d m Δ (cst _) ()

    limInvTel-st : ∀ d m Δ Tel → T (limInvTel d m Δ Tel) → T (limInvTel d m (Δ [ σ ]tel) (Tel [ σ ]tel))
    limInvTel-st d m Δ ε _ = tt
    limInvTel-st d m Δ (Tel ▸[ _ ] arr ⋆ t _) = ∧-map (limInvTel d m Δ Tel) _ (limInvTel-st d m Δ Tel) (invSrcK-st (suc d) m Δ t)
    limInvTel-st d m Δ (Tel ▸[ _ ] arr (arr A a b) t _) = ∧-map (limInvTel d m Δ Tel) _ (limInvTel-st d m Δ Tel) (natK-st (suc d) m t)
    limInvTel-st d m Δ (Tel ▸[ _ ] ⋆) ()

  invOKK-st : ∀ m Δ ms A → T (invOKK m Δ ms A) → T (invOKK m (Δ [ σ ]tel) ms (A [ σ ]ty))
  invOKK-st m Δ ms A = IL.∨-mono (not (hasInv ms)) (go A)
    where
    go : ∀ A → T (invTyK m Δ A) → T (invTyK m (Δ [ σ ]tel) (A [ σ ]ty))
    go ⋆ p = p
    go (arr ⋆ S T₀) = ∧-map (invSrcK 0 m Δ S) _ (invSrcK-st 0 m Δ S) (invSrcK-st 0 m Δ T₀)
    go (arr (arr A a b) t u) = IL.invSrc-stable σ l m Δ (arr (arr A a b) t u)

  okBaseK-st : ∀ m mb → T (okBaseK m mb) → T (okBaseK m (IL.mapP σ l mb))
  okBaseK-st m nothing ()
  okBaseK-st m (just (S , T₀)) p = ∧-map (srcK 0 m S) (tgtOK m T₀) (srcK-st 0 m S) (IL.tgt-stable σ l m T₀) p

  posFromK-st : ∀ m Δ → T (posFromK m Δ) → T (posFromK m (Δ [ σ ]tel))
  posFromK-st m ε _ = tt
  posFromK-st m (Δ ▸[ ms ] A) p rewrite len-tel[] Δ σ =
    ∧-map (posFromK m Δ) (marksOKAt m (len Δ) ms ∧ ((invOKK m Δ ms A ∧ hdrOK m Δ A) ∧ ((len Δ <ℕ m) ∨ okBaseK m (base A))))
      (posFromK-st m Δ)
      (∧-map (marksOKAt m (len Δ) ms) ((invOKK m Δ ms A ∧ hdrOK m Δ A) ∧ ((len Δ <ℕ m) ∨ okBaseK m (base A))) (λ x → x)
        (∧-map (invOKK m Δ ms A ∧ hdrOK m Δ A) ((len Δ <ℕ m) ∨ okBaseK m (base A))
          (∧-map (invOKK m Δ ms A) (hdrOK m Δ A) (invOKK-st m Δ ms A) (IL.hdrOK-stable σ l m Δ A))
          (IL.∨-mono (len Δ <ℕ m)
            (λ q → T-≡ (cong (okBaseK m) (sym (IL.base-[] σ l A))) (okBaseK-st m (base A) q))))) p

  positiveK-st : ∀ Δ → T (positiveK Δ) → T (positiveK (Δ [ σ ]tel))
  positiveK-st Δ p =
    subst (λ n → T (((0 <ℕ n) ∧ posFromK n (Δ [ σ ]tel)) ∧ basedOK (Δ [ σ ]tel))) (sym (IL.sorts-[] σ l Δ))
      (∧-map ((0 <ℕ sorts Δ) ∧ posFromK (sorts Δ) Δ) (basedOK Δ)
        (∧-map (0 <ℕ sorts Δ) (posFromK (sorts Δ) Δ) (λ x → x) (posFromK-st (sorts Δ) Δ))
        (IL.basedOK-stable σ l Δ) p)

  boundOK-stable : ∀ Δ → T (boundOK Δ) → T (boundOK (Δ [ σ ]tel))
  boundOK-stable ε            p = tt
  boundOK-stable (Δ ▸[ ms ] A) p = positiveK-st (Δ ▸[ ms ] A) p


  -- The cone's check of source actions (actEntry) survives σ, for any
  -- source oracle, by the same argument as srcK-st.
  limOcc-st : ∀ b Tel → T (is-just (limOcc (bnd b zero Tel ⟨⟩))) → T (is-just (limOcc (bnd b zero (Tel [ σ ]tel) ⟨⟩)))
  limOcc-st b Tel p with lim? b
  ... | nothing = p
  ... | just Θ′ rewrite len-tel[] Tel σ with (b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)
  ...   | true  = tt
  ...   | false = p

  muOcc-st : ∀ b Tel → T (is-just (muOcc (bnd b zero Tel ⟨⟩))) → T (is-just (muOcc (bnd b zero (Tel [ σ ]tel) ⟨⟩)))
  muOcc-st b Tel p with lim? b
  ... | nothing = p
  ... | just Θ′ with (b ==B inj (brep kAll Θ′)) ∧ isPt Θ′
  ...   | false = p
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero zero)) p | just Θ′ | true rewrite len-tel[] Δ′ σ with 1 <ℕ suc (len Δ′)
  ... | true  = tt
  ... | false = p
  muOcc-st b ε () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ _ ∷ _ ] _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] ⋆) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr (arr _ _ _) _ _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (var _) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero (suc _)) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar (suc _) _) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (coh _ _ _) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (cst _) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bnd _ _ _ _) _) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (var _)) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero (suc _))) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar (suc _) _)) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (coh _ _ _)) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (cst _)) () | just Θ′ | true
  muOcc-st b (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bnd _ _ _ _)) () | just Θ′ | true

  lstOcc-st : ∀ b ts → T (is-just (lstOcc (bnd b zero ε ts))) → T (is-just (lstOcc (bnd b zero ε (ts ∘ σ))))
  lstOcc-st b ts p with lst? b
  ... | nothing = p
  ... | just k with b ==B lstB k
  ...   | true  = tt
  ...   | false = p

  resOcc-st : ∀ b ms ms′ p′ u c u′ → T (is-just (resOcc (bnd b zero ((ε ▸[ ms ] arr ⋆ p′ u) ▸[ ms′ ] arr ⋆ c u′) ⟨⟩))) →
              T (is-just (resOcc (bnd b zero ((ε ▸[ ms ] arr ⋆ (p′ [ σ ]tm) (u [ σ ]tm)) ▸[ ms′ ] arr ⋆ (c [ σ ]tm) (u′ [ σ ]tm)) ⟨⟩)))
  resOcc-st b ms ms′ p′ u c u′ q with res? b
  ... | nothing = q
  ... | just l′ with b ==B resAllB l′
  ...   | true  = tt
  ...   | false = q

  srcIdOfSort-st : ∀ d m t → T (srcIdOfSort d m t) → T (srcIdOfSort d m (t [ σ ]tm))
  srcIdOfSort-st d m (coh Γ A (⟨⟩ ,ₛ x)) p with coh Γ A ⟨⟩ ==Tm coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) ⟨⟩
  ... | true  = ise d m x p
  ... | false = p
  srcIdOfSort-st d m (coh Γ A ⟨⟩) ()
  srcIdOfSort-st d m (coh Γ A ((_ ,ₛ _) ,ₛ _)) ()
  srcIdOfSort-st d m (var _) ()
  srcIdOfSort-st d m (bvar _ _) ()
  srcIdOfSort-st d m (cst _) ()
  srcIdOfSort-st d m (bnd _ _ _ _) ()

  mutual
    actOK-st : ∀ d m S → T (actOK d m S) → T (actOK d m (S [ σ ]tm))
    actOK-st d m (bnd b zero Tel ⟨⟩) =
      ∨-map ((is-just (limOcc (bnd b zero Tel ⟨⟩)) ∧ actTel d m Tel) ∨ (is-just (muOcc (bnd b zero Tel ⟨⟩)) ∧ muActOK d m Tel)) _
        (∨-map (is-just (limOcc (bnd b zero Tel ⟨⟩)) ∧ actTel d m Tel) _
          (∧-map (is-just (limOcc (bnd b zero Tel ⟨⟩))) _ (limOcc-st b Tel) (actTel-st d m Tel))
          (∧-map (is-just (muOcc (bnd b zero Tel ⟨⟩))) _ (muOcc-st b Tel) (muActOK-st d m Tel)))
        (resActOK-st d m (bnd b zero Tel ⟨⟩))
    actOK-st d m (bnd b zero Tel (_ ,ₛ _)) ()
    actOK-st d m (bnd b (suc _) Tel _) ()
    actOK-st d m (var _) ()
    actOK-st d m (bvar _ _) ()
    actOK-st d m (coh _ _ _) ()
    actOK-st d m (cst _) ()

    actTel-st : ∀ d m Tel → T (actTel d m Tel) → T (actTel d m (Tel [ σ ]tel))
    actTel-st d m ε _ = tt
    actTel-st d m (Tel ▸[ _ ] arr ⋆ t _) = ∧-map (actTel d m Tel) _ (actTel-st d m Tel) (itemOK-st (suc d) m t)
    actTel-st d m (Tel ▸[ _ ] arr (arr _ _ _) t _) =
      ∧-map (actTel d m Tel) _ (actTel-st d m Tel) (∨-map (not (mTm (suc d) t)) _ (nme (suc d) t) (srcIdOfSort-st (suc d) m t))
    actTel-st d m (Tel ▸[ _ ] ⋆) ()

    itemOK-st : ∀ d m t → T (itemOK d m t) → T (itemOK d m (t [ σ ]tm))
    itemOK-st d m t =
      ∨-map (isSortAt d m t ∨ not (mTm d t)) _ (∨-map (isSortAt d m t) _ (ise d m t) (nme d t)) (actOK-st d m t)

    muActOK-st : ∀ d m Tel → T (muActOK d m Tel) → T (muActOK d m (Tel [ σ ]tel))
    muActOK-st d m (Δ′ ▸[ _ ] _) = muEntsOK-st d m Δ′
    muActOK-st d m ε ()

    muEntsOK-st : ∀ d m Δ′ → T (muEntsOK d m Δ′) → T (muEntsOK d m (Δ′ [ σ ]tel))
    muEntsOK-st d m ε ()
    muEntsOK-st d m (ε ▸[ _ ] ⋆) _ = tt
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] ⋆) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ w (bvar zero zero)) ()
    muEntsOK-st d m ((Δ ▸[ ms′ ] B) ▸[ _ ] arr ⋆ w (bvar zero zero)) =
      ∧-map (muEntsOK d m (Δ ▸[ ms′ ] B)) _ (muEntsOK-st d m (Δ ▸[ ms′ ] B))
        (∧-map (itemOK (suc d) m w ∨ lstOK (suc d) m w) _
          (∨-map (itemOK (suc d) m w) _ (itemOK-st (suc d) m w) (lstOK-st (suc d) m w))
          (∨-map (not (mTm 0 w)) _ (nme 0 w) (itemOK-st 0 1 w)))
    muEntsOK-st d m (ε ▸[ _ ] arr (arr _ _ _) _ _) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr (arr _ _ _) _ _) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (var _)) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (var _)) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (bvar zero (suc _))) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (bvar zero (suc _))) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (bvar (suc _) _)) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (bvar (suc _) _)) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (coh _ _ _)) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (coh _ _ _)) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (cst _)) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (cst _)) ()
    muEntsOK-st d m (ε ▸[ _ ] arr ⋆ _ (bnd _ _ _ _)) ()
    muEntsOK-st d m ((_ ▸[ _ ] _) ▸[ _ ] arr ⋆ _ (bnd _ _ _ _)) ()

    lstOK-st : ∀ d m t → T (lstOK d m t) → T (lstOK d m (t [ σ ]tm))
    lstOK-st d m (bnd b zero ε ts) = ∧-map (is-just (lstOcc (bnd b zero ε ts))) _ (lstOcc-st b ts) (itemsOK-st d m ts)
    lstOK-st d m (bnd b zero (_ ▸[ _ ] _) ts) ()
    lstOK-st d m (bnd b (suc _) Tel _) ()
    lstOK-st d m (var _) ()
    lstOK-st d m (bvar _ _) ()
    lstOK-st d m (coh _ _ _) ()
    lstOK-st d m (cst _) ()

    itemsOK-st : ∀ d m ts → T (itemsOK d m ts) → T (itemsOK d m (ts ∘ σ))
    itemsOK-st d m ⟨⟩ _ = tt
    itemsOK-st d m (ts ,ₛ t) = ∧-map (itemsOK d m ts) _ (itemsOK-st d m ts) (itemOK-st d m t)

    resActOK-st : ∀ d m S → T (resActOK d m S) → T (resActOK d m (S [ σ ]tm))
    resActOK-st d m (bnd b zero ((ε ▸[ ms ] arr ⋆ p′ u) ▸[ ms′ ] arr ⋆ c u′) ⟨⟩) =
      ∧-map (is-just (resOcc (bnd b zero ((ε ▸[ ms ] arr ⋆ p′ u) ▸[ ms′ ] arr ⋆ c u′) ⟨⟩))) _
        (resOcc-st b ms ms′ p′ u c u′)
        (∧-map (not (mTm (suc d) p′)) _ (nme (suc d) p′)
          (∨-map (isSortAt (suc d) m c) _ (ise (suc d) m c) (actOK-st (suc d) m c)))
    resActOK-st d m (var _) ()
    resActOK-st d m (bvar _ _) ()
    resActOK-st d m (coh _ _ _) ()
    resActOK-st d m (cst _) ()
    resActOK-st d m (bnd b (suc _) _ _) ()
    resActOK-st d m (bnd b zero ε _) ()
    resActOK-st d m (bnd b zero (ε ▸[ _ ] _) _) ()
    resActOK-st d m (bnd b zero (((_ ▸[ _ ] _) ▸[ _ ] _) ▸[ _ ] _) _) ()
    resActOK-st d m (bnd b zero ((ε ▸[ _ ] ⋆) ▸[ _ ] _) _) ()
    resActOK-st d m (bnd b zero ((ε ▸[ _ ] arr (arr _ _ _) _ _) ▸[ _ ] _) _) ()
    resActOK-st d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] ⋆) _) ()
    resActOK-st d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr (arr _ _ _) _ _) _) ()
    resActOK-st d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr ⋆ _ _) (_ ,ₛ _)) ()

  actEntry-st : ∀ ns A → T (actEntry ns A) → T (actEntry ns (A [ σ ]ty))
  actEntry-st ns (arr ⋆ S T₀) =
    ∧-map (isSortAt 0 ns T₀ ∧ mTm 0 S) _
      (∧-map (isSortAt 0 ns T₀) _ (ise 0 ns T₀) (T-≡ (sym (IL.mTm-[] σ l 0 S))))
      (∨-map (actOK 0 ns S) _ (actOK-st 0 ns S) (lstOK-st 0 ns S))
  actEntry-st ns ⋆ ()
  actEntry-st ns (arr (arr _ _ _) _ _) ()

  okBelowK-st : ∀ ns m Δ → T (okBelowK ns m Δ) → T (okBelowK ns m (Δ [ σ ]tel))
  okBelowK-st ns m ε _ = tt
  okBelowK-st ns m (Δ ▸[ ms ] A) p rewrite len-tel[] Δ σ | goodTy-[] σ l allSel A =
    ∧-map (okBelowK ns m Δ) _ (okBelowK-st ns m Δ)
      (IL.∨-mono (not (len Δ <ℕ m)) (IL.∨-mono (goodTy allSel A) (actEntry-st ns A))) p

  ≈-[] : ∀ {A B} → T (A ==Ty B) → T ((A [ σ ]ty) ==Ty (B [ σ ]ty))
  ≈-[] {A} {B} = ==Ty-[] A B σ

  ≈-[]′ : ∀ {A B C} → T (A ==Ty B) → B [ σ ]ty ≡ C → T ((A [ σ ]ty) ==Ty C)
  ≈-[]′ {A} {B} p refl = ≈-[] {A} {B} p

  θOKgo-stable : ∀ Θ → Θ P.⊢ctx → ∀ ns θs i As → T (θOKgo Θ ns θs i As) →
                 T (θOKgo Θ ns (mapT θs) i (mapL (_[ σ ]ty) As))
  θOKgo-stable Θ w ns θs i []       p = tt
  θOKgo-stable Θ w ns θs i (A ∷ As) p with P.lookup Θ i in e1 | nth i θs in e2
  ... | just B₀ | just t rewrite nth-map (_[ σ ]tm) i θs | e2 =
    i∧ ((A [ σ ]ty) ==Ty (peTy B₀ [ ⟪ take i (mapT θs) ⟫ ]ty)) (≈-[]′ {A} {peTy B₀ [ ⟪ take i θs ⟫ ]ty} (l∧ (A ==Ty _) p)
          (trans (pe-[] B₀ (take i θs)
                    (subst (λ n → T (scTy? n (peTy B₀))) (sym (length-take i θs e2))
                           (sc-peTy i B₀ (lookup-sc w e1))))
                 (cong (λ z → peTy B₀ [ ⟪ z ⟫ ]ty) (map-take (_[ σ ]tm) i θs))))
        (i∧ (θobjOK ns B₀ (t [ σ ]tm)) (obj B₀ (l∧ (θobjOK ns B₀ t) (r∧ (A ==Ty _) p)))
             (θOKgo-stable Θ w ns θs (suc i) As (r∧ (θobjOK ns B₀ t) (r∧ (A ==Ty _) p))))
    where
    obj : ∀ B → T (θobjOK ns B t) → T (θobjOK ns B (t [ σ ]tm))
    obj P.⋆           q = IL.tgt-stable σ l ns t q
    obj (P.arr _ _ _) q = tt

  wOK-stable : ∀ m w → T (wOK m w) → T (wOK m (sP w))
  wOK-stable m (A , W) p = i∧ ((A [ σ ]ty) ==Ty ⋆) (≈-[] {A} {⋆} (l∧ (A ==Ty ⋆) p)) (not-≡ (sym (IL.mTm-[] σ l 0 W)) (r∧ (A ==Ty ⋆) p))

  base1-[] : ∀ A → base1 (A [ σ ]ty) ≡ base1 A [ σ ]ty
  base1-[] ⋆                     = refl
  base1-[] (arr ⋆ s t)           = refl
  base1-[] (arr (arr A a b) _ _) = base1-[] (arr A a b)

  notStar-[] : ∀ A → T (not (A ==Ty ⋆)) → T (not ((A [ σ ]ty) ==Ty ⋆))
  notStar-[] (arr _ _ _) p = tt

  brHeadOr-[] : ∀ xs → T (0 <ℕ lengthL xs) → brHeadOr (mapT xs) ≡ brHeadOr xs [ σ ]tm
  brHeadOr-[] (x ∷ xs) _ = refl

  -- Cell g of the cone shape, at terms of the right length.
  cellTy-[] : ∀ Θ g ts → T (shapeOK Θ) → lengthL ts ≡ suc (P.len Θ + g) →
              cellTy Θ g (mapT ts) ≡ cellTy Θ g ts [ σ ]ty
  cellTy-[] Θ g ts ok e with shape Θ in es
  ... | nothing = refl
  ... | just Kc with P.lookup Kc (suc (P.len Θ + g)) in el
  ...   | nothing = refl
  ...   | just A  = sym (pe-[] A ts (subst (λ n → T (scTy? n (peTy A))) (sym e)
                                       (sc-peTy _ A (lookup-sc (checkCtx-ok Kc (∧-l (∧-r {is-just (P.checkCtx Θ)} ok))) el))))

  shapeOK-Θ : ∀ Θ → T (shapeOK Θ) → Θ P.⊢ctx
  shapeOK-Θ Θ ok with shape Θ
  ... | just Kc = checkCtx-ok Θ (∧-l ok)

  bodyOKgo-stable : ∀ Θ → T (shapeOK Θ) → ∀ θs W g cs bs → lengthL θs ≡ P.len Θ → lengthL cs ≡ g →
                    T (bodyOKgo Θ θs W g cs bs) → T (bodyOKgo Θ (mapT θs) (W [ σ ]tm) g (mapT cs) (mapP bs))
  bodyOKgo-stable Θ ok θs W g cs []             eθ ec p = tt
  bodyOKgo-stable Θ ok θs W g cs ((A , c) ∷ bs) eθ ec p =
    i∧ ((A [ σ ]ty) ==Ty cellTy Θ g (mapT θs ++ ((W [ σ ]tm) ∷ mapT cs))) (≈-[]′ {A} {cellTy Θ g (θs ++ (W ∷ cs))} (l∧ (A ==Ty _) p)
          (sym (trans (cong (cellTy Θ g) (sym (trans (map-++ (_[ σ ]tm) θs (W ∷ cs)) refl)))
                      (cellTy-[] Θ g (θs ++ (W ∷ cs)) ok lenE))))
        (subst (λ z → T (bodyOKgo Θ (mapT θs) (W [ σ ]tm) (suc g) z (mapP bs))) (map-++ (_[ σ ]tm) cs (c ∷ []))
          (bodyOKgo-stable Θ ok θs W (suc g) (cs ++ (c ∷ [])) bs eθ
             (trans (lengthL-++ cs (c ∷ [])) (trans (+-suc (lengthL cs) 0) (cong suc (trans (+-zero _) ec))))
             (r∧ (A ==Ty _) p)))
    where
    lenE : lengthL (θs ++ (W ∷ cs)) ≡ suc (P.len Θ + g)
    lenE = trans (lengthL-++ θs (W ∷ cs)) (trans (+-suc (lengthL θs) (lengthL cs))
            (cong suc (cong₂ _+_ eθ ec)))

  -- When the tags beyond θ are not empty, θ has one term per entry of Θ.
  take-len : ∀ {A : Set} n (ts : List A) {x xs} → drop n ts ≡ x ∷ xs → lengthL (take n ts) ≡ n
  take-len zero    ts       e = refl
  take-len (suc n) []       ()
  take-len (suc n) (t ∷ ts) e = cong suc (take-len n ts e)

  isPt-len : ∀ Θ → T (isPt Θ) → P.len Θ ≡ 1
  isPt-len Θ p rewrite P.==Ctx-sound Θ pt p = refl

  kMapOrCell-stable : ∀ W all′ A → T (kMapOrCell W all′ A) → T (kMapOrCell (W [ σ ]tm) (all′ [ σ ]tm) (A [ σ ]ty))
  kMapOrCell-stable W all′ ⋆ p = ≈-[] {⋆} {arr ⋆ W all′} p
  kMapOrCell-stable W all′ (arr ⋆ s t) p = ≈-[] {arr ⋆ s t} {arr ⋆ W all′} p
  kMapOrCell-stable W all′ (arr (arr ⋆ a b) s t) p = ≈-[] {arr ⋆ a b} {arr ⋆ W all′} p
  kMapOrCell-stable W all′ (arr (arr (arr C c d) a b) s t) p = ≈-[] {arr (arr (arr C c d) a b) s t} {arr ⋆ W all′} p

  ----------------------------------------------------------------------
  -- The kind clauses.

  kBetaOK-stable : ∀ y m rest θs → T (kBetaOK y m rest θs) → T (kBetaOK y m (mapP rest) (mapT θs))
  kBetaOK-stable y m []                       θs p = p
  kBetaOK-stable y m (w ∷ [])                 θs p = p
  kBetaOK-stable y m (w ∷ (A , c) ∷ (_ ∷ _))  θs p = p
  kBetaOK-stable y m (w ∷ (A , c) ∷ [])       []            p = p
  kBetaOK-stable y m (w ∷ (A , c) ∷ [])       (T′ ∷ _ ∷ _)  p = p
  kBetaOK-stable y m (w ∷ (A , c) ∷ [])       (T′ ∷ [])     p =
    i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) p) (i∧ (wOK m (sP w)) (wOK-stable m w (l∧ (wOK m w) p₁))
      (i∧ (base1 (A [ σ ]ty) ==Ty arr ⋆ (snd w [ σ ]tm) (T′ [ σ ]tm))
          (T-≡ (cong (λ z → z ==Ty _) (sym (base1-[] A))) (≈-[] {base1 A} {arr ⋆ (snd w) T′} (l∧ (base1 A ==Ty _) p₂)))
          (notStar-[] A (r∧ (base1 A ==Ty _) p₂))))
    where
    p₁ = r∧ (y ==ℕ 0) p
    p₂ = r∧ (wOK m w) p₁

  kEtaOK-stable : ∀ Θ y p rest → T (kEtaOK Θ y p rest) → T (kEtaOK Θ y (mapParts p) (mapP rest))
  kEtaOK-stable Θ y p []                      q = q
  kEtaOK-stable Θ y p (w ∷ [])                q = q
  kEtaOK-stable Θ y p (w ∷ (A , f) ∷ (_ ∷ _)) q = q
  kEtaOK-stable Θ y p (w ∷ (A , f) ∷ [])      q =
    i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) q) (i∧ (wOK (Parts.m p) (sP w)) (wOK-stable (Parts.m p) w (l∧ (wOK (Parts.m p) w) q₁))
      (i∧ (kMapOrCell (snd w [ σ ]tm) (allTm Θ (Parts.Tθ p [ σ ]tel)) (A [ σ ]ty))
          (kMapOrCell-stable (snd w) (allTm Θ (Parts.Tθ p)) A (l∧ (kMapOrCell (snd w) (allTm Θ (Parts.Tθ p)) A) q₂))
          (not-≡ (sym (IL.mTm-[] σ l 0 f)) (r∧ (kMapOrCell (snd w) (allTm Θ (Parts.Tθ p)) A) q₂))))
    where
    q₁ = r∧ (y ==ℕ 0) q
    q₂ = r∧ (wOK (Parts.m p) w) q₁

  kEtaLimOK-stable : ∀ Θ y p rest → T (kEtaLimOK Θ y p rest) → T (kEtaLimOK Θ y (mapParts p) (mapP rest))
  kEtaLimOK-stable Θ y p []                      q = q
  kEtaLimOK-stable Θ y p (w ∷ [])                q = q
  kEtaLimOK-stable Θ y p (w ∷ (A , f) ∷ (_ ∷ _)) q = q
  kEtaLimOK-stable Θ y p (w ∷ (A , f) ∷ [])      q =
    i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) q) (i∧ (Parts.m p ==ℕ 0) (l∧ (Parts.m p ==ℕ 0) q₁) (i∧ (low1 Θ) (l∧ (low1 Θ) q₂)
      (i∧ (wOK (Parts.m p) (sP w)) (wOK-stable (Parts.m p) w (l∧ (wOK (Parts.m p) w) q₃))
        (i∧ ((A [ σ ]ty) ==Ty arr ⋆ (snd w [ σ ]tm) (allTm Θ (Parts.Tθ p [ σ ]tel)))
            (≈-[] {A} {arr ⋆ (snd w) (allTm Θ (Parts.Tθ p))} (l∧ (A ==Ty _) q₄))
            (not-≡ (sym (IL.mTm-[] σ l 0 f)) (r∧ (A ==Ty _) q₄))))))
    where
    q₁ = r∧ (y ==ℕ 0) q
    q₂ = r∧ (Parts.m p ==ℕ 0) q₁
    q₃ = r∧ (low1 Θ) q₂
    q₄ = r∧ (wOK (Parts.m p) w) q₃

  ∨-l : ∀ {c d} → T c → T (c ∨ d)
  ∨-l {true} _ = tt
  ∨-r : ∀ {c d} → T d → T (c ∨ d)
  ∨-r {true}  _ = tt
  ∨-r {false} q = q
  or-map : ∀ a b {c d} → (T a → T c) → (T b → T d) → T (a ∨ b) → T (c ∨ d)
  or-map true  b f g q = ∨-l (f tt)
  or-map false b f g q = ∨-r (g q)

  kLamOK-stable : ∀ Θ y p → T (shapeOK Θ) → lengthL (Parts.θs p) ≡ P.len Θ →
                  T (kLamOK Θ y p (Parts.rest p)) → T (kLamOK Θ y (mapParts p) (mapP (Parts.rest p)))
  kLamOK-stable Θ y p ok eθ q = go (Parts.rest p) q
    where
    m = Parts.m p
    θs = Parts.θs p
    lam1 : ∀ W A c → T (if isPt Θ then (base1 A ==Ty arr ⋆ W (brHeadOr θs)) ∧ not (A ==Ty ⋆)
                         else bodyOK Θ θs W ((A , c) ∷ [])) →
           T (if isPt Θ then (base1 (A [ σ ]ty) ==Ty arr ⋆ (W [ σ ]tm) (brHeadOr (mapT θs))) ∧ not ((A [ σ ]ty) ==Ty ⋆)
              else bodyOK Θ (mapT θs) (W [ σ ]tm) ((A [ σ ]ty , c [ σ ]tm) ∷ []))
    lam1 W A c r with isPt Θ in ept
    ... | true  rewrite base1-[] A
                      | brHeadOr-[] θs (subst (λ n → T (0 <ℕ n)) (sym (trans eθ (isPt-len Θ (subst T (sym ept) tt)))) tt) =
      i∧ ((base1 A [ σ ]ty) ==Ty arr ⋆ (W [ σ ]tm) (brHeadOr θs [ σ ]tm))
          (≈-[] {base1 A} {arr ⋆ W (brHeadOr θs)} (l∧ (base1 A ==Ty _) r)) (notStar-[] A (r∧ (base1 A ==Ty _) r))
    ... | false = bodyOKgo-stable Θ ok θs W 0 [] ((A , c) ∷ []) eθ refl r
    -- the clause for any other list of bodies
    gen′ : ∀ w bs → T ((y ==ℕ 0) ∧ not (isPt Θ) ∧ wOK m w ∧ bodyOK Θ θs (snd w) bs) →
           T ((y ==ℕ 0) ∧ not (isPt Θ) ∧ wOK m (sP w) ∧ bodyOK Θ (mapT θs) (snd w [ σ ]tm) (mapP bs))
    gen′ w bs r =
      i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) r) (i∧ (not (isPt Θ)) (l∧ (not (isPt Θ)) r₁) (i∧ (wOK m (sP w)) (wOK-stable m w (l∧ (wOK m w) r₂))
        (bodyOKgo-stable Θ ok θs (snd w) 0 [] bs eθ refl (r∧ (wOK m w) r₂))))
      where
      r₁ = r∧ (y ==ℕ 0) r
      r₂ = r∧ (not (isPt Θ)) r₁
    gen : ∀ w bs → T (kLamOK Θ y p (w ∷ bs)) → T (kLamOK Θ y (mapParts p) (mapP (w ∷ bs)))
    gen w [] r = gen′ w [] r
    gen w (b ∷ b′ ∷ bs) r = gen′ w (b ∷ b′ ∷ bs) r
    gen w ((A , c) ∷ []) r =
      i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) r) (i∧ (wOK m (sP w)) (wOK-stable m w (l∧ (wOK m w) (r∧ (y ==ℕ 0) r)))
        (lam1 (snd w) A c (r∧ (wOK m w) (r∧ (y ==ℕ 0) r))))
    go : ∀ rs → T (kLamOK Θ y p rs) → T (kLamOK Θ y (mapParts p) (mapP rs))
    go [] r = r
    go (w ∷ (A , c) ∷ []) r =
      i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) r) (i∧ (wOK m (sP w)) (wOK-stable m w (l∧ (wOK m w) (r∧ (y ==ℕ 0) r)))
        (lam1 (snd w) A c (r∧ (wOK m w) (r∧ (y ==ℕ 0) r))))
    go (w ∷ []) r = gen w [] r
    go (w ∷ b ∷ b′ ∷ bs) r = gen w (b ∷ b′ ∷ bs) r

  coneOK : ∀ Θ y p → T (isPt Θ ∧ (y ==ℕ 0) ∧ okBelowK (sorts (Parts.Δ p)) (Parts.m p) (Parts.Δ p)) →
           T (isPt Θ ∧ (y ==ℕ 0) ∧ okBelowK (sorts (Parts.Δ p [ σ ]tel)) (Parts.m p) (Parts.Δ p [ σ ]tel))
  coneOK Θ y p =
    ∧-map (isPt Θ) _ (λ x → x) (∧-map (y ==ℕ 0) _ (λ x → x)
      (λ r → subst (λ n → T (okBelowK n (Parts.m p) (Parts.Δ p [ σ ]tel))) (sym (IL.sorts-[] σ l (Parts.Δ p)))
                   (okBelowK-st (sorts (Parts.Δ p)) (Parts.m p) (Parts.Δ p) r)))

  etaOK-stable : ∀ Θ y p → T (kindOK kEta Θ y p) → T (kindOK kEta Θ y (mapParts p))
  etaOK-stable Θ y p =
    or-map (isPt Θ ∧ kEtaOK Θ y p (Parts.rest p)) (not (isPt Θ) ∧ kEtaLimOK Θ y p (Parts.rest p))
      (λ q → i∧ (isPt Θ) (l∧ (isPt Θ) q) (kEtaOK-stable Θ y p (Parts.rest p) (r∧ (isPt Θ) q)))
      (λ q → i∧ (not (isPt Θ)) (l∧ (not (isPt Θ)) q) (kEtaLimOK-stable Θ y p (Parts.rest p) (r∧ (not (isPt Θ)) q)))

  nthOr-[] : ∀ i ts → nthOr i (mapT ts) ≡ nthOr i ts [ σ ]tm
  nthOr-[] i       []       = refl
  nthOr-[] zero    (t ∷ ts) = refl
  nthOr-[] (suc i) (t ∷ ts) = nthOr-[] i ts

  tagsAll-[] : ∀ T′ bs → tagsAll (T′ [ σ ]tel) (mapP bs) ≡ tagsAll T′ bs [ σ ]tel
  tagsAll-[] T′ []             = refl
  tagsAll-[] T′ ((A , c) ∷ bs) = tagsAll-[] (T′ ▸ tag A c) bs

  -- Λ on cells over a limit (S77(e)): the blocks and the component types
  take-mapL : ∀ {A C : Set} (f : A → C) n xs → take n (mapL f xs) ≡ mapL f (take n xs)
  take-mapL f zero    xs       = refl
  take-mapL f (suc n) []       = refl
  take-mapL f (suc n) (x ∷ xs) = cong (f x ∷_) (take-mapL f n xs)

  drop-mapL : ∀ {A C : Set} (f : A → C) n xs → drop n (mapL f xs) ≡ mapL f (drop n xs)
  drop-mapL f zero    xs       = refl
  drop-mapL f (suc n) []       = refl
  drop-mapL f (suc n) (x ∷ xs) = drop-mapL f n xs

  snd-mapP : ∀ xs → mapL snd (mapP xs) ≡ mapT (mapL snd xs)
  snd-mapP []       = refl
  snd-mapP (x ∷ xs) = cong (snd x [ σ ]tm ∷_) (snd-mapP xs)

  blk1-map : ∀ n bs → blk1 n (mapP bs) ≡ mapP (blk1 n bs)
  blk1-map n bs = take-mapL sP n bs
  blk2-map : ∀ n bs → blk2 n (mapP bs) ≡ mapP (blk2 n bs)
  blk2-map n bs rewrite drop-mapL sP n bs = take-mapL sP n (drop n bs)
  blk3-map : ∀ n bs → blk3 n (mapP bs) ≡ mapP (blk3 n bs)
  blk3-map n bs rewrite drop-mapL sP n bs = drop-mapL sP n (drop n bs)

  module CLσ (Θ : P.Ctx) (θs : List Tm) (W : Tm) (c1 c2 ms : List Tm) where
    module Co = CellLam Θ θs W c1 c2 ms
    module Cn = CellLam Θ (mapT θs) (W [ σ ]tm) (mapT c1) (mapT c2) (mapT ms)

    modArr-[] : ∀ j a b → Cn.modArr j a b ≡ Co.modArr j a b [ σ ]ty
    modArr-[] j (just x) (just z)
      rewrite nthOr-[] x θs | nthOr-[] z θs | nthOr-[] j θs
            | nthOr-[] x c1 | nthOr-[] z c1 | nthOr-[] j c1
            | nthOr-[] x c2 | nthOr-[] z c2 | nthOr-[] j c2
            | nthOr-[] x ms | nthOr-[] z ms = refl
    modArr-[] j (just x) nothing = refl
    modArr-[] j nothing  _       = refl

    modTy-[] : ∀ j e → Cn.modTy j e ≡ Co.modTy j e [ σ ]ty
    modTy-[] j (just P.⋆) rewrite nthOr-[] j θs | nthOr-[] j c1 | nthOr-[] j c2 = refl
    modTy-[] j (just (P.arr P.⋆ s t))           = modArr-[] j (vix s) (vix t)
    modTy-[] j (just (P.arr (P.arr _ _ _) _ _)) = refl
    modTy-[] j nothing                         = refl

    modOKgo-stable : ∀ j rs → T (Co.modOKgo j rs) → T (Cn.modOKgo j (mapP rs))
    modOKgo-stable j []             q = tt
    modOKgo-stable j ((A , _) ∷ rs) q =
      i∧ ((A [ σ ]ty) ==Ty Cn.modTy j (P.lookup Θ j))
         (≈-[]′ {A} {Co.modTy j (P.lookup Θ j)} (l∧ (A ==Ty _) q) (sym (modTy-[] j (P.lookup Θ j))))
         (modOKgo-stable (suc j) rs (r∧ (A ==Ty _) q))

  kLamCOK-stable : ∀ Θ y p → T (shapeOK Θ) → (∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ) →
                   T (kLamCOK Θ y p (Parts.rest p)) → T (kLamCOK Θ y (mapParts p) (mapP (Parts.rest p)))
  kLamCOK-stable Θ y p ok eθ q = go (Parts.rest p) refl q
    where
    m  = Parts.m p
    θs = Parts.θs p
    n  = ncells Θ
    go : ∀ rs → Parts.rest p ≡ rs → T (kLamCOK Θ y p rs) → T (kLamCOK Θ y (mapParts p) (mapP rs))
    go []       er r = r
    go (w ∷ bs) er r
      rewrite blk1-map n bs | blk2-map n bs | blk3-map n bs
            | snd-mapP (blk1 n bs) | snd-mapP (blk2 n bs) | snd-mapP (blk3 n bs) =
      ∧-map (y ==ℕ 0) _ (λ x → x) (∧-map (not (isPt Θ)) _ (λ x → x) (∧-map (m ==ℕ 0) _ (λ x → x)
        (∧-map (low1 Θ) _ (λ x → x) (∧-map (wOK m w) _ (wOK-stable m w)
          (∧-map (bodyOK Θ θs (snd w) (blk1 n bs)) _ (bodyOKgo-stable Θ ok θs (snd w) 0 [] (blk1 n bs) (eθ w bs er) refl)
            (∧-map (bodyOK Θ θs (snd w) (blk2 n bs)) _ (bodyOKgo-stable Θ ok θs (snd w) 0 [] (blk2 n bs) (eθ w bs er) refl)
              (CLσ.modOKgo-stable Θ θs (snd w) (mapL snd (blk1 n bs)) (mapL snd (blk2 n bs)) (mapL snd (blk3 n bs)) 0 (blk3 n bs)))))))) r

  lamSt : ∀ Θ y p → T (shapeOK Θ) → (∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ) →
          T (kLamOK Θ y p (Parts.rest p)) → T (kLamOK Θ y (mapParts p) (mapP (Parts.rest p)))
  lamSt Θ y p ok eθ q = lamCase (Parts.rest p) refl q
    where
    lamCase : ∀ rs → Parts.rest p ≡ rs → T (kLamOK Θ y p rs) → T (kLamOK Θ y (mapParts p) (mapP rs))
    lamCase []       er r = r
    lamCase (x ∷ xs) er r =
      subst (λ z → T (kLamOK Θ y (mapParts p) (mapP z))) er
        (kLamOK-stable Θ y p ok (eθ x xs er) (subst (λ z → T (kLamOK Θ y p z)) (sym er) r))

  -- β at pt, or at a limit (S77(e))
  betaOK-stable : ∀ Θ y p → T (shapeOK Θ) → (∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ) →
                  T (kindOK kBeta Θ y p) → T (kindOK kBeta Θ y (mapParts p))
  betaOK-stable Θ y p ok eθ q with isPt Θ
  ... | true  = kBetaOK-stable y (Parts.m p) (Parts.rest p) (Parts.θs p) q
  ... | false =
    i∧ (Parts.m p ==ℕ 0) (l∧ (Parts.m p ==ℕ 0) q) (i∧ (low1 Θ) (l∧ (low1 Θ) q₁)
      (i∧ (y <ℕ ncells Θ) (l∧ (y <ℕ ncells Θ) q₂) (lamSt Θ 0 p ok eθ (r∧ (y <ℕ ncells Θ) q₂))))
    where
    q₁ = r∧ (Parts.m p ==ℕ 0) q
    q₂ = r∧ (low1 Θ) q₁

  betaCOK-stable : ∀ Θ y p → T (shapeOK Θ) → (∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ) →
                   T (kBetaCOK Θ y p) → T (kBetaCOK Θ y (mapParts p))
  betaCOK-stable Θ y p ok eθ =
    ∧-map (y <ℕ ncells Θ) _ (λ x → x) (∧-map (isObjAt (P.lookup Θ y)) _ (λ x → x) (kLamCOK-stable Θ 0 p ok eθ))

  kLamUOK-stable : ∀ Θ y m Tθ rest θs → T (kLamUOK Θ y m Tθ rest θs) →
                   T (kLamUOK Θ y m (Tθ [ σ ]tel) (mapP rest) (mapT θs))
  kLamUOK-stable Θ y m Tθ [] θs q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ []) θs q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ _ ∷ []) θs q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ _ ∷ _ ∷ []) θs q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) θs q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ _ ∷ _ ∷ _ ∷ []) [] q = q
  kLamUOK-stable Θ y m Tθ (_ ∷ _ ∷ _ ∷ _ ∷ []) (_ ∷ _ ∷ _) q = q
  kLamUOK-stable Θ y m Tθ (w ∷ (Au , u) ∷ (Au′ , u′) ∷ (Aα , α) ∷ []) (T′ ∷ []) q =
    i∧ (y ==ℕ 0) (l∧ (y ==ℕ 0) q)
      (i∧ (wOK m (sP w)) (wOK-stable m w (l∧ (wOK m w) q₁))
        (i∧ ((Au [ σ ]ty) ==Ty _) (≈-[] {Au} {arr ⋆ (snd w) all′} (l∧ (Au ==Ty _) q₂))
          (i∧ ((Au′ [ σ ]ty) ==Ty _) (≈-[] {Au′} {arr ⋆ (snd w) all′} (l∧ (Au′ ==Ty _) q₃))
            (i∧ (not (mTm 0 (u [ σ ]tm))) (not-≡ (sym (IL.mTm-[] σ l 0 u)) (l∧ (not (mTm 0 u)) q₄))
              (i∧ (not (mTm 0 (u′ [ σ ]tm))) (not-≡ (sym (IL.mTm-[] σ l 0 u′)) (l∧ (not (mTm 0 u′)) q₅))
                (≈-[]′ {Aα} {lamUBody (snd w) all′ T′ πσ u u′} q₆
                  (cong (λ z → lamUBody (snd w [ σ ]tm) (allTm Θ (Tθ [ σ ]tel)) (T′ [ σ ]tm) z (u [ σ ]tm) (u′ [ σ ]tm))
                        (cong (bnd (inj (brep kLeg Θ)) 0 (Tθ [ σ ]tel)) (IL.bvPre-∘ σ l m)))))))))
    where
    all′ = allTm Θ Tθ
    πσ = legTm Θ Tθ 0 (bvPre m)
    q₁ = r∧ (y ==ℕ 0) q
    q₂ = r∧ (wOK m w) q₁
    q₃ = r∧ (Au ==Ty _) q₂
    q₄ = r∧ (Au′ ==Ty _) q₃
    q₅ = r∧ (not (mTm 0 u)) q₄
    q₆ = r∧ (not (mTm 0 u′)) q₅

  lamUOK-stable : ∀ Θ y p → T (kindOK kLamU Θ y p) → T (kindOK kLamU Θ y (mapParts p))
  lamUOK-stable Θ y p q =
    i∧ (isPt Θ) (l∧ (isPt Θ) q) (kLamUOK-stable Θ y (Parts.m p) (Parts.Tθ p) (Parts.rest p) (Parts.θs p) (r∧ (isPt Θ) q))

  kindOK-stable : ∀ k Θ y p → T (shapeOK Θ) → (∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ) →
                  T (kindOK k Θ y p) → T (kindOK k Θ y (mapParts p))
  kindOK-stable kAll   Θ y p ok eθ q = q
  kindOK-stable kLeg   Θ y p ok eθ q = q
  kindOK-stable kLam   Θ y p ok eθ q = lamSt Θ y p ok eθ q
  kindOK-stable kBeta  Θ y p ok eθ q = betaOK-stable Θ y p ok eθ q
  kindOK-stable kBetaI Θ y p ok eθ q = betaOK-stable Θ y p ok eθ q
  kindOK-stable kEta   Θ y p ok eθ q = etaOK-stable Θ y p q
  kindOK-stable kEtaI  Θ y p ok eθ q = etaOK-stable Θ y p q
  kindOK-stable kCone  Θ y p ok eθ q = coneOK Θ y p q
  kindOK-stable kConeI Θ y p ok eθ q = coneOK Θ y p q
  kindOK-stable kLamC  Θ y p ok eθ q = kLamCOK-stable Θ y p ok eθ q
  kindOK-stable kBetaC  Θ y p ok eθ q = betaCOK-stable Θ y p ok eθ q
  kindOK-stable kBetaCI Θ y p ok eθ q = betaCOK-stable Θ y p ok eθ q
  kindOK-stable kLamU   Θ y p ok eθ q = lamUOK-stable Θ y p q
  kindOK-stable kBetaU  Θ y p ok eθ q = lamUOK-stable Θ y p q

  ----------------------------------------------------------------------
  -- θ has one term per entry of Θ when there are further tags.

  parts-θlen : ∀ k Θ Tel {p} → parts k Θ Tel ≡ just p →
               ∀ x xs → Parts.rest p ≡ x ∷ xs → lengthL (Parts.θs p) ≡ P.len Θ
  parts-θlen k Θ Tel e x xs er with ntags k Θ <ℕ suc (len Tel)
  ... | true with untagAll (lastN (ntags k Θ) Tel)
  parts-θlen k Θ Tel refl x xs er | true | just ts =
    trans (lengthL-map snd (take (P.len Θ) ts)) (take-len (P.len Θ) ts er)

  side-stable : ∀ b y Tel → T (side b y Tel) → T (side b y (Tel [ σ ]tel))
  side-stable (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e | IL.sorts-[] σ l (Parts.Δ p) =
    let ok = l∧ (shapeOK Θ) q
        r₁ = r∧ (shapeOK Θ) q
        r₂ = r∧ (boundOK (Parts.Δ p)) r₁
        r₃ = r∧ (allL (bbTag (Parts.m p)) (Parts.tags p)) r₂
        th = θOK Θ (sorts (Parts.Δ p)) (Parts.θs p) (Parts.θA p)
    in i∧ (shapeOK Θ) ok (i∧ (boundOK (Parts.Δ p [ σ ]tel)) (boundOK-stable (Parts.Δ p) (l∧ (boundOK (Parts.Δ p)) r₁))
         (i∧ (allL (bbTag (Parts.m p)) (mapP (Parts.tags p)))
             (T-≡ (sym (bbTags-[] (Parts.m p) (Parts.tags p))) (l∧ (allL (bbTag (Parts.m p)) (Parts.tags p)) r₂))
           (i∧ (θOK Θ (sorts (Parts.Δ p)) (mapT (Parts.θs p)) (mapL (_[ σ ]ty) (Parts.θA p)))
               (θOKgo-stable Θ (shapeOK-Θ Θ ok) (sorts (Parts.Δ p)) (Parts.θs p) 0 (Parts.θA p) (l∧ th r₃))
               (kindOK-stable k Θ y p ok (parts-θlen k Θ Tel e) (r∧ th r₃)))))

  ----------------------------------------------------------------------
  -- The number of θ-terms, for every kind.

  lengthL-lastN : ∀ n Δ → T (n <ℕ suc (len Δ)) → lengthL (lastN n Δ) ≡ n
  lengthL-lastN zero    Δ             _ = refl
  lengthL-lastN (suc n) ε             ()
  lengthL-lastN (suc n) (Δ ▸[ ms ] A) p =
    trans (lengthL-++ (lastN n Δ) ((ms , A) ∷ []))
          (trans (cong (_+ 1) (lengthL-lastN n Δ p)) (trans (+-suc n 0) (cong suc (+-zero n))))

  untagAll-len : ∀ es {ts} → untagAll es ≡ just ts → lengthL ts ≡ lengthL es
  untagAll-len [] refl = refl
  untagAll-len (([] , A) ∷ es) e with untag A
  ... | just (B , t) with untagAll es in r
  untagAll-len (([] , A) ∷ es) refl | just (B , t) | just ts = cong suc (untagAll-len es r)
  untagAll-len ((_ ∷ _ , _) ∷ es) ()

  take-len≤ : ∀ {A : Set} k (xs : List A) → T (k <ℕ suc (lengthL xs)) → lengthL (take k xs) ≡ k
  take-len≤ zero    xs       _ = refl
  take-len≤ (suc k) []       ()
  take-len≤ (suc k) (x ∷ xs) p = cong suc (take-len≤ k xs p)

  le-+ : ∀ n k → T (n <ℕ suc (n + k))
  le-+ zero    k = tt
  le-+ (suc n) k = le-+ n k

  le-refl : ∀ n → T (n <ℕ suc n)
  le-refl zero    = tt
  le-refl (suc n) = le-refl n

  ntags-≥ : ∀ k Θ → T (P.len Θ <ℕ suc (ntags k Θ))
  ntags-≥ kAll   Θ = le-refl (P.len Θ)
  ntags-≥ kLeg   Θ = le-refl (P.len Θ)
  ntags-≥ kCone  Θ = le-refl (P.len Θ)
  ntags-≥ kConeI Θ = le-refl (P.len Θ)
  ntags-≥ kLam   Θ = le-+ (P.len Θ) _
  ntags-≥ kBeta  Θ = le-+ (P.len Θ) _
  ntags-≥ kBetaI Θ = le-+ (P.len Θ) _
  ntags-≥ kEta   Θ = le-+ (P.len Θ) _
  ntags-≥ kEtaI  Θ = le-+ (P.len Θ) _
  ntags-≥ kLamC  Θ = le-+ (P.len Θ) _
  ntags-≥ kBetaC  Θ = le-+ (P.len Θ) _
  ntags-≥ kBetaCI Θ = le-+ (P.len Θ) _
  ntags-≥ kLamU   Θ = le-+ (P.len Θ) _
  ntags-≥ kBetaU  Θ = le-+ (P.len Θ) _

  parts-θlen′ : ∀ k Θ Tel {p} → parts k Θ Tel ≡ just p → lengthL (Parts.θs p) ≡ P.len Θ
  parts-θlen′ k Θ Tel e with ntags k Θ <ℕ suc (len Tel) in q
  ... | true with untagAll (lastN (ntags k Θ) Tel) in r
  parts-θlen′ k Θ Tel refl | true | just ts =
    trans (lengthL-map snd (take (P.len Θ) ts))
          (take-len≤ (P.len Θ) ts
            (subst (λ n → T (P.len Θ <ℕ suc n))
                   (sym (trans (untagAll-len (lastN (ntags k Θ) Tel) r)
                               (lengthL-lastN (ntags k Θ) Tel (subst T (sym q) tt))))
                   (ntags-≥ k Θ)))

  ----------------------------------------------------------------------
  -- Terms built from the parts.

  private
    module Wh = CL.Whisk σ

  arr-≡ : ∀ {A A′ s s′ u u′} → A ≡ A′ → s ≡ s′ → u ≡ u′ → arr A s u ≡ arr A′ s′ u′
  arr-≡ refl refl refl = refl

  if-≡ : ∀ {b b′} {X X′ Y Y′ : Ty} → b ≡ b′ → X ≡ X′ → Y ≡ Y′ →
         (if b then X else Y) ≡ (if b′ then X′ else Y′)
  if-≡ refl refl refl = refl

  if-[] : ∀ b X Y → (if b then X else Y) [ σ ]ty ≡ (if b then (X [ σ ]ty) else (Y [ σ ]ty))
  if-[] true  X Y = refl
  if-[] false X Y = refl

  dimσ : ∀ A → dim (A [ σ ]ty) ≡ dim A
  dimσ A = CL.dim-[]′ A σ

  lengthL-legsBelow : ∀ Θ Tθ g τ → lengthL (legsBelow Θ Tθ g τ) ≡ g
  lengthL-legsBelow Θ Tθ zero    τ = refl
  lengthL-legsBelow Θ Tθ (suc g) τ =
    trans (lengthL-++ (legsBelow Θ Tθ g τ) (legTm Θ Tθ g τ ∷ []))
          (trans (cong (_+ 1) (lengthL-legsBelow Θ Tθ g τ)) (trans (+-suc g 0) (cong suc (+-zero g))))

  legsBelow-[] : ∀ Θ Tθ g τ → τ ∘ σ ≡ τ → legsBelow Θ (Tθ [ σ ]tel) g τ ≡ mapT (legsBelow Θ Tθ g τ)
  legsBelow-[] Θ Tθ zero    τ e = refl
  legsBelow-[] Θ Tθ (suc g) τ e =
    trans (cong₂ _++_ (legsBelow-[] Θ Tθ g τ e) (cong (λ z → legTm Θ (Tθ [ σ ]tel) g z ∷ []) (sym e)))
          (sym (map-++ (_[ σ ]tm) (legsBelow Θ Tθ g τ) (legTm Θ Tθ g τ ∷ [])))

  liftTy-[] : ∀ Tθ W a A → liftTy (Tθ [ σ ]tel) (W [ σ ]tm) (a [ σ ]tm) (A [ σ ]ty) ≡ liftTy Tθ W a A [ σ ]ty
  liftTy-[] Tθ W a ⋆                     = refl
  liftTy-[] Tθ W a (arr ⋆ s t)           = refl
  liftTy-[] Tθ W a (arr (arr A b c) s t) rewrite liftTy-[] Tθ W a (arr A b c) = refl

  -- The β cylinder commutes with σ (π_σ ↦ π_σ′, the arguments τ fixed).
  module BCσ (Tθ : Ctx) (Wt a πσ πσ′ : Tm) (τ : Sub) (eπ : πσ [ σ ]tm ≡ πσ′) (eτ : τ ∘ σ ≡ τ) where
    module Bo = BetaCyl Tθ Wt a πσ τ
    module Bn = BetaCyl (Tθ [ σ ]tel) (Wt [ σ ]tm) (a [ σ ]tm) πσ′ τ

    cylOf-[] : ∀ t A → Bn.cylOf (t [ σ ]tm) (A [ σ ]ty) ≡ Bo.cylOf t A [ σ ]tm
    cylOf-[] t ⋆           = sym eπ
    cylOf-[] t (arr A b c) rewrite eτ = refl

    mmT-[] : ∀ t A → Bn.mmT (t [ σ ]tm) (A [ σ ]ty) ≡ Bo.mmT t A [ σ ]tm
    mmT-[] t ⋆           = refl
    mmT-[] t (arr A b c) = refl

    mutual
      Pβ-[] : ∀ k t A → Bn.Pβ k (t [ σ ]tm) (A [ σ ]ty) ≡ Bo.Pβ k t A [ σ ]tm
      Pβ-[] zero    t A = mmT-[] t A
      Pβ-[] (suc k) t A
        rewrite dimσ A | sym (Wh.tgtAt-[] k A) | sym (Wh.baseAt-[] k A)
              | Pβ-[] k t A | TPβ-[] k A | Lβ-[] k (Cy.tgtAt k A) (Cy.baseAt k A)
              | cylOf-[] (Cy.tgtAt k A) (Cy.baseAt k A)
        = sym (Wh.rwI-[] k (dim A) (Bo.Pβ k t A) (Bo.TPβ k A) (Bo.Lβ k (Cy.tgtAt k A) (Cy.baseAt k A))
                 (Bo.cylOf (Cy.tgtAt k A) (Cy.baseAt k A)) _ true (λ _ → refl))

      TPβ-[] : ∀ k A → Bn.TPβ k (A [ σ ]ty) ≡ Bo.TPβ k A [ σ ]ty
      TPβ-[] zero    A           = liftTy-[] Tθ Wt a A
      TPβ-[] (suc k) ⋆           = refl
      TPβ-[] (suc k) (arr A s u) =
        trans (if-≡ (cong (k ==ℕ_) (dimσ A)) (arr-≡ (TPβ-[] k A) (Pβ-[] k s A) (Lβ-[] k u A))
                    (arr-≡ (TPβ-[] (suc k) A) (Pβ-[] (suc k) s A) (Pβ-[] (suc k) u A)))
              (sym (if-[] (k ==ℕ dim A) _ _))

      Lβ-[] : ∀ k t A → Bn.Lβ k (t [ σ ]tm) (A [ σ ]ty) ≡ Bo.Lβ k t A [ σ ]tm
      Lβ-[] zero    t A = refl
      Lβ-[] (suc k) t A
        rewrite dimσ A | sym (Wh.srcAt-[] k A) | sym (Wh.baseAt-[] k A)
              | cylOf-[] (Cy.srcAt k A) (Cy.baseAt k A) | Pβ-[] k (Cy.srcAt k A) (Cy.baseAt k A)
              | Lβ-[] k t A | TLβ-[] k A
        = sym (Wh.lwI-[] k (dim A) (Bo.cylOf (Cy.srcAt k A) (Cy.baseAt k A)) _
                 (Bo.Pβ k (Cy.srcAt k A) (Cy.baseAt k A)) (Bo.Lβ k t A) (Bo.TLβ k A) (not (k ==ℕ 0)) (λ _ → refl))

      TLβ-[] : ∀ k A → Bn.TLβ k (A [ σ ]ty) ≡ Bo.TLβ k A [ σ ]ty
      TLβ-[] zero    A           = refl
      TLβ-[] (suc k) ⋆           = refl
      TLβ-[] (suc k) (arr A s u) =
        trans (if-≡ (cong (k ==ℕ_) (dimσ A)) (arr-≡ (TPβ-[] k A) (Pβ-[] k s A) (Lβ-[] k u A))
                    (arr-≡ (TLβ-[] (suc k) A) (Lβ-[] (suc k) s A) (Lβ-[] (suc k) u A)))
              (sym (if-[] (k ==ℕ dim A) _ _))

    betaTy-[] : ∀ c A → Bn.betaTy (c [ σ ]tm) (A [ σ ]ty) ≡ Bo.betaTy c A [ σ ]ty
    betaTy-[] c A = arr-≡ (trans (cong (λ n → Bn.TPβ n (A [ σ ]ty)) (dimσ A)) (TPβ-[] (dim A) A))
                          (trans (cong (λ n → Bn.Pβ n (c [ σ ]tm) (A [ σ ]ty)) (dimσ A)) (Pβ-[] (dim A) c A))
                          (trans (cong (λ n → Bn.Lβ n (c [ σ ]tm) (A [ σ ]ty)) (dimσ A)) (Lβ-[] (dim A) c A))

    betaITy-[] : ∀ c A → Bn.betaITy (c [ σ ]tm) (A [ σ ]ty) ≡ Bo.betaITy c A [ σ ]ty
    betaITy-[] c A = arr-≡ (trans (cong (λ n → Bn.TPβ n (A [ σ ]ty)) (dimσ A)) (TPβ-[] (dim A) A))
                           (trans (cong (λ n → Bn.Lβ n (c [ σ ]tm) (A [ σ ]ty)) (dimσ A)) (Lβ-[] (dim A) c A))
                           (trans (cong (λ n → Bn.Pβ n (c [ σ ]tm) (A [ σ ]ty)) (dimσ A)) (Pβ-[] (dim A) c A))

  ----------------------------------------------------------------------
  -- The cone rule's type, η on cells.

  πσ-[] : ∀ Θ Tθ m → legTm Θ Tθ 0 (bvPre m) [ σ ]tm ≡ legTm Θ (Tθ [ σ ]tel) 0 (bvPre m)
  πσ-[] Θ Tθ m = cong (bnd (inj (brep kLeg Θ)) 0 (Tθ [ σ ]tel)) (IL.bvPre-∘ σ l m)

  resCone-[] : ∀ Θ p T′ → resCone Θ (mapParts p) (T′ [ σ ]tm) ≡ resCone Θ p T′ [ σ ]ty
  resCone-[] Θ p T′ rewrite IL.sorts-[] σ l (Parts.Δ p) | IL.srt-[] σ l (sorts (Parts.Δ p)) T′
    with srt (sorts (Parts.Δ p)) T′
  ... | nothing rewrite IL.bvPre-∘ σ l (Parts.m p) | IL.bvFrom-∘ σ l (Parts.m p) (Parts.m p) = refl
  ... | just j rewrite op-[]tm 0 (bvFrom (Parts.m p) (Parts.m p)) T′ σ l
                     | IL.bvPre-∘ σ l (Parts.m p) | IL.bvFrom-∘ σ l (Parts.m p) (Parts.m p) = refl

  resEtaCell-[] : ∀ Θ Tθ πσ πσ′ W A γ T′ d → πσ [ σ ]tm ≡ πσ′ →
                  resEtaCell Θ (Tθ [ σ ]tel) πσ′ (W [ σ ]tm) (A [ σ ]ty) (γ [ σ ]tm) (T′ [ σ ]tm) d
                  ≡ resEtaCell Θ Tθ πσ W A γ T′ d [ σ ]ty
  resEtaCell-[] Θ Tθ πσ _ W ⋆                               γ T′ d refl = refl
  resEtaCell-[] Θ Tθ πσ _ W (arr ⋆ _ _)                     γ T′ d refl = refl
  resEtaCell-[] Θ Tθ πσ _ W (arr (arr ⋆ _ _) f₀ f₁)         γ T′ true  refl = refl
  resEtaCell-[] Θ Tθ πσ _ W (arr (arr ⋆ _ _) f₀ f₁)         γ T′ false refl = refl
  resEtaCell-[] Θ Tθ πσ _ W (arr (arr (arr _ _ _) _ _) _ _) γ T′ d refl = refl

  ----------------------------------------------------------------------
  -- η at a limit: Λ of f's cone commutes with σ.

  module ELσ (Θ : P.Ctx) (Tθ : Ctx) (θs : List Tm) (W f : Tm) (ok : T (shapeOK Θ)) (eθ : lengthL θs ≡ P.len Θ) where
    module Eo = EtaLim Θ Tθ θs W f
    module En = EtaLim Θ (Tθ [ σ ]tel) (mapT θs) (W [ σ ]tm) (f [ σ ]tm)

    compVar-[] : ∀ g a b → En.compVar g a b ≡ Eo.compVar g a b [ σ ]tm
    compVar-[] g (just x) (just y)
      rewrite nthOr-[] x θs | nthOr-[] y θs | nthOr-[] g θs = refl
    compVar-[] g (just x) nothing = refl
    compVar-[] g nothing  _       = refl

    compAt-[] : ∀ g e → En.compAt g e ≡ Eo.compAt g e [ σ ]tm
    compAt-[] g (just P.⋆) rewrite nthOr-[] g θs = refl
    compAt-[] g (just (P.arr P.⋆ s t))         = compVar-[] g (vix s) (vix t)
    compAt-[] g (just (P.arr (P.arr _ _ _) s t)) = refl
    compAt-[] g nothing                         = refl

    lengthL-bodies : ∀ g → lengthL (mapL snd (Eo.bodies g)) ≡ g
    lengthL-bodies zero    = refl
    lengthL-bodies (suc g) =
      trans (lengthL-map snd (Eo.bodies (suc g)))
        (trans (lengthL-++ (Eo.bodies g) (_ ∷ []))
          (trans (cong (_+ 1) (trans (sym (lengthL-map snd (Eo.bodies g))) (lengthL-bodies g)))
                 (trans (+-suc g 0) (cong suc (+-zero g)))))

    bodies-[] : ∀ g → En.bodies g ≡ mapP (Eo.bodies g)
    bodies-[] zero    = refl
    bodies-[] (suc g) rewrite bodies-[] g =
      trans (cong₂ (λ A c → mapP bs ++ ((A , c) ∷ []))
                   (trans (cong (λ z → cellTy Θ g (mapT θs ++ ((W [ σ ]tm) ∷ z)))
                                (map-map sP snd (λ x → snd x [ σ ]tm) (λ _ → refl) bs ∙ sym (map-map snd (_[ σ ]tm) (λ x → snd x [ σ ]tm) (λ _ → refl) bs)))
                          (trans (cong (cellTy Θ g) (sym (map-++ (_[ σ ]tm) θs (W ∷ mapL snd bs))))
                                 (cellTy-[] Θ g (θs ++ (W ∷ mapL snd bs)) ok
                                   (trans (lengthL-++ θs (W ∷ mapL snd bs))
                                          (trans (cong₂ _+_ eθ (cong suc (lengthL-bodies g))) (+-suc (P.len Θ) g))))))
                   (compAt-[] g (P.lookup Θ g)))
            (sym (map-++ sP bs (_ ∷ [])))
      where
      bs = Eo.bodies g
      _∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
      _∙_ = trans

    tagAll-[] : ∀ T′ bs → En.tagAll (T′ [ σ ]tel) (mapP bs) ≡ Eo.tagAll T′ bs [ σ ]tel
    tagAll-[] T′ []             = refl
    tagAll-[] T′ ((A , c) ∷ bs) = tagAll-[] (T′ ▸ tag A c) bs

    lam-[] : En.lam ≡ Eo.lam [ σ ]tm
    lam-[] rewrite bodies-[] (P.len Θ) | tagAll-[] (Tθ ▸ tag ⋆ W) (Eo.bodies (P.len Θ)) = refl

  nthSnd-[] : ∀ i bs → nthOr i (mapL snd (mapP bs)) ≡ nthOr i (mapL snd bs) [ σ ]tm
  nthSnd-[] i       []       = refl
  nthSnd-[] zero    (b ∷ bs) = refl
  nthSnd-[] (suc i) (b ∷ bs) = nthSnd-[] i bs

  -- β on cells at a limit (S77(e))
  module BCLσ (Θ : P.Ctx) (g : Nat) (Tel Tθ : Ctx) (θs : List Tm) (W : Tm) (bs : List (Ty × Tm)) where
    module Bo = BetaCellLim Θ g Tel Tθ θs W bs
    module Bn = BetaCellLim Θ g (Tel [ σ ]tel) (Tθ [ σ ]tel) (mapT θs) (W [ σ ]tm) (mapP bs)
    n = ncells Θ

    ty-[] : ∀ inv → Bn.ty inv ≡ Bo.ty inv [ σ ]ty
    ty-[] false
      rewrite blk1-map n bs | blk2-map n bs | blk3-map n bs
            | snd-mapP (blk1 n bs) | snd-mapP (blk2 n bs) | snd-mapP (blk3 n bs)
            | nthOr-[] g θs | nthOr-[] g (mapL snd (blk1 n bs)) | nthOr-[] g (mapL snd (blk2 n bs)) | nthOr-[] g (mapL snd (blk3 n bs))
            | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk1 n bs) | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk2 n bs) = refl
    ty-[] true
      rewrite blk1-map n bs | blk2-map n bs | blk3-map n bs
            | snd-mapP (blk1 n bs) | snd-mapP (blk2 n bs) | snd-mapP (blk3 n bs)
            | nthOr-[] g θs | nthOr-[] g (mapL snd (blk1 n bs)) | nthOr-[] g (mapL snd (blk2 n bs)) | nthOr-[] g (mapL snd (blk3 n bs))
            | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk1 n bs) | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk2 n bs) = refl

  -- β at a limit (S77(e))
  module BLσ (Θ : P.Ctx) (g : Nat) (Tel Tθ : Ctx) (θs : List Tm) (W : Tm) (bs : List (Ty × Tm)) where
    module Bo = BetaLim Θ g Tel Tθ θs W bs
    module Bn = BetaLim Θ g (Tel [ σ ]tel) (Tθ [ σ ]tel) (mapT θs) (W [ σ ]tm) (mapP bs)

    tyArr-[] : ∀ inv a b → Bn.tyArr inv a b ≡ Bo.tyArr inv a b [ σ ]ty
    tyArr-[] false (just x) (just z)
      rewrite nthOr-[] x θs | nthOr-[] z θs | nthOr-[] g θs | nthSnd-[] x bs | nthSnd-[] z bs | nthSnd-[] g bs = refl
    tyArr-[] true  (just x) (just z)
      rewrite nthOr-[] x θs | nthOr-[] z θs | nthOr-[] g θs | nthSnd-[] x bs | nthSnd-[] z bs | nthSnd-[] g bs = refl
    tyArr-[] inv (just x) nothing = refl
    tyArr-[] inv nothing  _       = refl

    tyAt-[] : ∀ inv e → Bn.tyAt inv e ≡ Bo.tyAt inv e [ σ ]ty
    tyAt-[] false (just P.⋆) rewrite nthOr-[] g θs | nthSnd-[] g bs = refl
    tyAt-[] true  (just P.⋆) rewrite nthOr-[] g θs | nthSnd-[] g bs = refl
    tyAt-[] inv (just (P.arr P.⋆ s t))           = tyArr-[] inv (vix s) (vix t)
    tyAt-[] inv (just (P.arr (P.arr _ _ _) _ _)) = refl
    tyAt-[] inv nothing                         = refl

    ty-[] : ∀ inv → Bn.ty inv ≡ Bo.ty inv [ σ ]ty
    ty-[] inv = tyAt-[] inv (P.lookup Θ g)

  ----------------------------------------------------------------------
  -- Model morphisms.

  shiftTel-[] : ∀ m Δ → shiftTel m (Δ [ σ ]tel) ≡ shiftTel m Δ [ σ ]tel
  shiftTel-[] m Δ = sym (trans (op-[]tel 0 (bvFrom m m) Δ σ l)
                               (cong (λ z → opTel 0 z (Δ [ σ ]tel)) (IL.bvFrom-∘ σ l m m)))

  morD2-R : ∀ m → CL.Subst.Rel σ l (morD2 m) (morD2 m)
  morD2-R m = record { mmR = IL.bvPre-∘ σ l m ; mpR = IL.bvFrom-∘ σ l m m
                     ; selR = λ _ → refl ; thR = λ _ → refl }

  -- The cone's cylinder at an entry commutes with σ (`CommAt`). At an
  -- entry with INIT's cylinder (goodTy) it does for every source oracle
  -- (CaTTExp.Binder.CylLaws). At an operation whose source has an
  -- action (actEntry, the S(h) cylinder) this module takes it as the
  -- hypothesis `ActComm` (the action S(h) commutes with σ), which is
  -- open for lim, colimit, list and cotensor sources, ledger S52 (b1′).
  -- With a source oracle that proposes nothing there is no such entry
  -- (module NoSrc below).
  CommAt : Ctx → Nat → Set
  CommAt Δ j = cylTyK (sorts Δ) (morD2 (len Δ)) (bvar 0 j) (entryTy Δ j [ σ ]ty)
             ≡ cylTyK (sorts Δ) (morD2 (len Δ)) (bvar 0 j) (entryTy Δ j) [ σ ]ty

  AllComm : Ctx → Nat → Set
  AllComm Δ k = ∀ j → T (j <ℕ k) → CommAt Δ j

  ActComm : Set
  ActComm = ∀ ns m k A → T (actEntry ns A) →
            cylTyK ns (morD2 m) (bvar 0 k) (A [ σ ]ty) ≡ cylTyK ns (morD2 m) (bvar 0 k) A [ σ ]ty

  private
    lt-suc : ∀ j k → T (j <ℕ k) → T (j <ℕ suc k)
    lt-suc zero    k       _ = tt
    lt-suc (suc j) (suc k) p = lt-suc j k p

    lt-self : ∀ k → T (k <ℕ suc k)
    lt-self zero    = tt
    lt-self (suc k) = lt-self k

    lt-eq : ∀ j k m → (j ==ℕ k) ≡ true → T (j <ℕ m) → (k <ℕ m) ≡ true
    lt-eq j k m e p rewrite ==ℕ-sound j k (subst T (sym e) tt) = T-≡′ p
      where T-≡′ : ∀ {b} → T b → b ≡ true
            T-≡′ {true} _ = refl

  -- mTm is "occTm is not empty".
  mutual
    mTm-occ : ∀ d t → mTm d t ≡ anyL allSel (Cy.occTm d t)
    mTm-occ d (var _) = refl
    mTm-occ d (bvar e j) with e ==ℕ d
    ... | true  = refl
    ... | false = refl
    mTm-occ d (coh _ _ τ) = mSub-occ d τ
    mTm-occ d (cst _) = refl
    mTm-occ d (bnd _ _ Δ τ) rewrite CL.anyL-++ allSel (Cy.occTel (suc d) Δ) (Cy.occSub d τ) =
      cong₂ _∨_ (mTel-occ (suc d) Δ) (mSub-occ d τ)

    mTy-occ : ∀ d A → mTy d A ≡ anyL allSel (Cy.occTy d A)
    mTy-occ d ⋆ = refl
    mTy-occ d (arr A t u)
      rewrite CL.anyL-++ allSel (Cy.occTy d A) (Cy.occTm d t ++ Cy.occTm d u)
            | CL.anyL-++ allSel (Cy.occTm d t) (Cy.occTm d u) =
      cong₂ _∨_ (mTy-occ d A) (cong₂ _∨_ (mTm-occ d t) (mTm-occ d u))

    mTel-occ : ∀ d Δ → mTel d Δ ≡ anyL allSel (Cy.occTel d Δ)
    mTel-occ d ε = refl
    mTel-occ d (Δ ▸[ _ ] A) rewrite CL.anyL-++ allSel (Cy.occTel d Δ) (Cy.occTy d A) =
      cong₂ _∨_ (mTel-occ d Δ) (mTy-occ d A)

    mSub-occ : ∀ d τ → mSub d τ ≡ anyL allSel (Cy.occSub d τ)
    mSub-occ d ⟨⟩ = refl
    mSub-occ d (τ ,ₛ t) rewrite CL.anyL-++ allSel (Cy.occSub d τ) (Cy.occTm d t) =
      cong₂ _∨_ (mSub-occ d τ) (mTm-occ d t)

  -- An entry with INIT's cylinder has no source action: the action
  -- needs a binder source mentioning Δ, which goodTy refuses.
  good-noAct : ∀ ns A → goodTy allSel A ≡ true → actEntry ns A ≡ false
  good-noAct ns ⋆ _ = refl
  good-noAct ns (arr (arr _ _ _) _ _) _ = refl
  good-noAct ns (arr ⋆ S T₀) g with mTm 0 S in em
  ... | false = ∧-f (isSortAt 0 ns T₀)
    where ∧-f : ∀ a → ((a ∧ false) ∧ (actOK 0 ns S ∨ lstOK 0 ns S)) ≡ false
          ∧-f true  = refl
          ∧-f false = refl
  ... | true = noBnd S em g
    where
    ∧-f′ : ∀ a b → (a ∧ b) ∧ false ≡ false
    ∧-f′ true  true  = refl
    ∧-f′ true  false = refl
    ∧-f′ false _     = refl
    noBnd : ∀ S → mTm 0 S ≡ true → (goodTm allSel S ∧ goodTm allSel T₀) ≡ true →
            ((isSortAt 0 ns T₀ ∧ true) ∧ (actOK 0 ns S ∨ lstOK 0 ns S)) ≡ false
    noBnd (bnd b y Δ τ) e g′ rewrite sym (mTm-occ 0 (bnd b y Δ τ)) | e with g′
    ... | ()
    noBnd (var _) e g′ = ∧-f′ (isSortAt 0 ns T₀) true
    noBnd (bvar _ _) e g′ = ∧-f′ (isSortAt 0 ns T₀) true
    noBnd (coh _ _ _) e g′ = ∧-f′ (isSortAt 0 ns T₀) true
    noBnd (cst _) e g′ = ∧-f′ (isSortAt 0 ns T₀) true

  -- The cone's check, entry by entry.
  okBelowK-at : ∀ ns m Δ j → T (okBelowK ns m Δ) → T (j <ℕ m) →
                T (goodTy allSel (entryTy Δ j) ∨ actEntry ns (entryTy Δ j))
  okBelowK-at ns m ε j _ _ = tt
  okBelowK-at ns m (Δ ▸[ ms ] A) j p h with j ==ℕ len Δ in e
  ... | true rewrite lt-eq j (len Δ) m e h = r∧ (okBelowK ns m Δ) p
  ... | false = okBelowK-at ns m Δ j (l∧ (okBelowK ns m Δ) p) h

  commAt : ActComm → ∀ ns m k A → T (goodTy allSel A ∨ actEntry ns A) →
           cylTyK ns (morD2 m) (bvar 0 k) (A [ σ ]ty) ≡ cylTyK ns (morD2 m) (bvar 0 k) A [ σ ]ty
  commAt H ns m k A p with goodTy allSel A in eg
  ... | true rewrite good-noAct ns A eg | good-noAct ns (A [ σ ]ty) (trans (goodTy-[] σ l allSel A) eg) =
    sym (CL.Subst.cylTy-[] σ l K₁-scB (morD2-R m) (bvar 0 k) A)
  ... | false = H ns m k A p

  allComm : ActComm → ∀ Δ m → T (okBelowK (sorts Δ) m Δ) → AllComm Δ m
  allComm H Δ m ok j h = commAt H (sorts Δ) (len Δ) j (entryTy Δ j) (okBelowK-at (sorts Δ) m Δ j ok h)

  morPre2-[] : ∀ Δ k → AllComm Δ k → morPre2 (Δ [ σ ]tel) k ≡ morPre2 Δ k [ σ ]tel
  morPre2-[] Δ zero    h = refl
  morPre2-[] Δ (suc k) h rewrite len-tel[] Δ σ | IL.sorts-[] σ l Δ | IL.entryTy-[] σ l Δ k =
    cong₂ _▸_ (morPre2-[] Δ k (λ j p → h j (lt-suc j k p))) (h k (lt-self k))

  -- the strong cone rule's telescope (K-I22): the marks are read off
  -- the entry's dimension, which σ preserves
  morMk-[] : ∀ A → morMk (A [ σ ]ty) ≡ morMk A
  morMk-[] ⋆           = refl
  morMk-[] (arr _ _ _) = refl

  morPre2S-[] : ∀ Δ k → AllComm Δ k → morPre2S (Δ [ σ ]tel) k ≡ morPre2S Δ k [ σ ]tel
  morPre2S-[] Δ zero    h = refl
  morPre2S-[] Δ (suc k) h rewrite len-tel[] Δ σ | IL.sorts-[] σ l Δ | IL.entryTy-[] σ l Δ k | morMk-[] (entryTy Δ k) =
    cong₂ (λ X Y → X ▸[ morMk (entryTy Δ k) ] Y) (morPre2S-[] Δ k (λ j p → h j (lt-suc j k p))) (h k (lt-self k))

  ----------------------------------------------------------------------
  -- Arguments.

  -- What the cone kinds need of their entries.
  ConeHyp : Kind → Parts → Set
  ConeHyp kCone  p = AllComm (Parts.Δ p) (Parts.m p)
  ConeHyp kConeI p = AllComm (Parts.Δ p) (Parts.m p)
  ConeHyp _      p = ⊤

  coneHyp : ActComm → ∀ k Θ y p → T (kindOK k Θ y p) → ConeHyp k p
  coneHyp H kCone  Θ y p q = allComm H (Parts.Δ p) (Parts.m p) (r∧ (y ==ℕ 0) (r∧ (isPt Θ) q))
  coneHyp H kConeI Θ y p q = allComm H (Parts.Δ p) (Parts.m p) (r∧ (y ==ℕ 0) (r∧ (isPt Θ) q))
  coneHyp H kAll   Θ y p q = tt
  coneHyp H kLeg   Θ y p q = tt
  coneHyp H kLam   Θ y p q = tt
  coneHyp H kBeta  Θ y p q = tt
  coneHyp H kBetaI Θ y p q = tt
  coneHyp H kEta   Θ y p q = tt
  coneHyp H kEtaI  Θ y p q = tt
  coneHyp H kLamC  Θ y p q = tt
  coneHyp H kBetaC Θ y p q = tt
  coneHyp H kBetaCI Θ y p q = tt
  coneHyp H kLamU  Θ y p q = tt
  coneHyp H kBetaU Θ y p q = tt

  argsGo-[] : ∀ p k → ConeHyp k p → argsGo (mapParts p) k ≡ argsGo p k [ σ ]tel
  argsGo-[] p kAll _ = refl
  argsGo-[] p kLeg _ = refl
  argsGo-[] p kLam _ = refl
  argsGo-[] p kBeta _ = refl
  argsGo-[] p kBetaI _ = refl
  argsGo-[] p kEta _ = refl
  argsGo-[] p kEtaI _ = refl
  argsGo-[] p kCone h = cone p h
    where
    cone : ∀ p → AllComm (Parts.Δ p) (Parts.m p) →
           Parts.Δ p [ σ ]tel ⧺ shiftTel (Parts.m p) (Parts.Δ p [ σ ]tel) ⧺ morPre2 (Parts.Δ p [ σ ]tel) (Parts.m p)
           ≡ (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)) [ σ ]tel
    cone p h rewrite IL.⧺-[] (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p)) (morPre2 (Parts.Δ p) (Parts.m p)) σ
                 | IL.⧺-[] (Parts.Δ p) (shiftTel (Parts.m p) (Parts.Δ p)) σ
                 | shiftTel-[] (Parts.m p) (Parts.Δ p) | morPre2-[] (Parts.Δ p) (Parts.m p) h = refl
  argsGo-[] p kConeI h = argsGo-[] p kCone h
  argsGo-[] p kLamC _ = refl
  argsGo-[] p kBetaC _ = refl
  argsGo-[] p kBetaCI _ = refl
  argsGo-[] p kLamU _ = refl
  argsGo-[] p kBetaU _ = refl

  argsGoS-[] : ∀ p k → ConeHyp k p → argsGoS (mapParts p) k ≡ argsGoS p k [ σ ]tel
  argsGoS-[] p kAll _ = refl
  argsGoS-[] p kLeg _ = refl
  argsGoS-[] p kLam _ = refl
  argsGoS-[] p kBeta _ = refl
  argsGoS-[] p kBetaI _ = refl
  argsGoS-[] p kEta _ = refl
  argsGoS-[] p kEtaI _ = refl
  argsGoS-[] p kCone h = cone p h
    where
    cone : ∀ p → AllComm (Parts.Δ p) (Parts.m p) →
           Parts.Δ p [ σ ]tel ⧺ shiftTel (Parts.m p) (Parts.Δ p [ σ ]tel) ⧺ morPre2S (Parts.Δ p [ σ ]tel) (Parts.m p)
           ≡ (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2S (Parts.Δ p) (Parts.m p)) [ σ ]tel
    cone p h rewrite IL.⧺-[] (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p)) (morPre2S (Parts.Δ p) (Parts.m p)) σ
                 | IL.⧺-[] (Parts.Δ p) (shiftTel (Parts.m p) (Parts.Δ p)) σ
                 | shiftTel-[] (Parts.m p) (Parts.Δ p) | morPre2S-[] (Parts.Δ p) (Parts.m p) h = refl
  argsGoS-[] p kConeI h = argsGoS-[] p kCone h
  argsGoS-[] p kLamC _ = refl
  argsGoS-[] p kBetaC _ = refl
  argsGoS-[] p kBetaCI _ = refl
  argsGoS-[] p kLamU _ = refl
  argsGoS-[] p kBetaU _ = refl

  kindOf : ∀ k Θ y p → T (shapeOK Θ ∧ boundOK (Parts.Δ p) ∧ allL (bbTag (Parts.m p)) (Parts.tags p) ∧
                          θOK Θ (sorts (Parts.Δ p)) (Parts.θs p) (Parts.θA p) ∧ kindOK k Θ y p) → T (kindOK k Θ y p)
  kindOf k Θ y p q =
    r∧ (θOK Θ (sorts (Parts.Δ p)) (Parts.θs p) (Parts.θA p))
      (r∧ (allL (bbTag (Parts.m p)) (Parts.tags p)) (r∧ (boundOK (Parts.Δ p)) (r∧ (shapeOK Θ) q)))

  -- Argument stability, for any source oracle, given ActComm.
  argsS-stableH : ActComm → ∀ b y Tel → T (side b y Tel) → argsS b y (Tel [ σ ]tel) ≡ argsS b y Tel [ σ ]tel
  argsS-stableH H (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e = argsGoS-[] p k (coneHyp H k Θ y p (kindOf k Θ y p q))

  args-stableH : ActComm → ∀ b y Tel → T (side b y Tel) → args b y (Tel [ σ ]tel) ≡ args b y Tel [ σ ]tel
  args-stableH H (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e = argsGo-[] p k (coneHyp H k Θ y p (kindOf k Θ y p q))

  ----------------------------------------------------------------------
  -- A source oracle that proposes no lim, colimit, list or cotensor
  -- (as CaTTExp.Binder.BrepCoh's `noSrcO`): no entry has a source
  -- action, so ActComm holds and the cone's cylinders are INIT's.

  module NoSrc (nlim : ∀ b → SrcO.lim? src b ≡ nothing) (nlst : ∀ b → SrcO.lst? src b ≡ nothing)
               (nres : ∀ b → SrcO.res? src b ≡ nothing) where
    resActOK-no : ∀ d m S → resActOK d m S ≡ false
    resActOK-no d m (var _) = refl
    resActOK-no d m (bvar _ _) = refl
    resActOK-no d m (coh _ _ _) = refl
    resActOK-no d m (cst _) = refl
    resActOK-no d m (bnd b (suc _) _ _) = refl
    resActOK-no d m (bnd b zero ε _) = refl
    resActOK-no d m (bnd b zero (ε ▸[ _ ] _) _) = refl
    resActOK-no d m (bnd b zero (((_ ▸[ _ ] _) ▸[ _ ] _) ▸[ _ ] _) _) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] ⋆) ▸[ _ ] _) _) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] arr (arr _ _ _) _ _) ▸[ _ ] _) _) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] ⋆) _) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr (arr _ _ _) _ _) _) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr ⋆ _ _) (_ ,ₛ _)) = refl
    resActOK-no d m (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr ⋆ _ _) ⟨⟩) rewrite nres b = refl

    actOK-no : ∀ d m S → actOK d m S ≡ false
    actOK-no d m (bnd b zero Tel ⟨⟩) rewrite nlim b | resActOK-no d m (bnd b zero Tel ⟨⟩) = refl
    actOK-no d m (bnd b zero Tel (_ ,ₛ _)) = refl
    actOK-no d m (bnd b (suc _) Tel _) = refl
    actOK-no d m (var _) = refl
    actOK-no d m (bvar _ _) = refl
    actOK-no d m (coh _ _ _) = refl
    actOK-no d m (cst _) = refl

    lstOK-no : ∀ d m S → lstOK d m S ≡ false
    lstOK-no d m (bnd b zero ε ts) rewrite nlst b = refl
    lstOK-no d m (bnd b zero (_ ▸[ _ ] _) ts) = refl
    lstOK-no d m (bnd b (suc _) Tel _) = refl
    lstOK-no d m (var _) = refl
    lstOK-no d m (bvar _ _) = refl
    lstOK-no d m (coh _ _ _) = refl
    lstOK-no d m (cst _) = refl

    actEntry-no : ∀ ns A → actEntry ns A ≡ false
    actEntry-no ns ⋆ = refl
    actEntry-no ns (arr ⋆ S T₀) rewrite actOK-no 0 ns S | lstOK-no 0 ns S = ∧-false (isSortAt 0 ns T₀ ∧ mTm 0 S)
      where ∧-false : ∀ a → (a ∧ false) ≡ false
            ∧-false true  = refl
            ∧-false false = refl
    actEntry-no ns (arr (arr _ _ _) _ _) = refl

    actComm : ActComm
    actComm ns m k A p = ⊥-elim (T-≡ (actEntry-no ns A) p)

    cylTyK-no : ∀ ns D t A → cylTyK ns D t A ≡ cylTy D t A
    cylTyK-no ns D t A rewrite actEntry-no ns A = refl

    allComm-no : ∀ Δ k → AllComm Δ k
    allComm-no Δ k j _ rewrite cylTyK-no (sorts Δ) (morD2 (len Δ)) (bvar 0 j) (entryTy Δ j [ σ ]ty)
                             | cylTyK-no (sorts Δ) (morD2 (len Δ)) (bvar 0 j) (entryTy Δ j) =
      sym (CL.Subst.cylTy-[] σ l K₁-scB (morD2-R (len Δ)) (bvar 0 j) (entryTy Δ j))

    argsS-stable : ∀ b y Tel → T (side b y Tel) → argsS b y (Tel [ σ ]tel) ≡ argsS b y Tel [ σ ]tel
    argsS-stable = argsS-stableH actComm

    args-stable : ∀ b y Tel → T (side b y Tel) → args b y (Tel [ σ ]tel) ≡ args b y Tel [ σ ]tel
    args-stable = args-stableH actComm

  ----------------------------------------------------------------------
  -- Results.

  module _ (Θ : P.Ctx) (y : Nat) (Tel : Ctx) (p : Parts) where
    private
      Tθ  = Parts.Tθ p
      Tθ′ = Tθ [ σ ]tel
      m   = Parts.m p
      πσ  = legTm Θ Tθ 0 (bvPre m)
      eπ  = πσ-[] Θ Tθ m

    legCase : ∀ ts → T (shapeOK Θ) → lengthL ts ≡ P.len Θ →
              resGo Θ y (Tel [ σ ]tel) (mapParts p) kLeg [] (mapT ts) ≡ resGo Θ y Tel p kLeg [] ts [ σ ]ty
    legCase ts ok eθ =
      trans (cong (cellTy Θ y)
                  (trans (cong (λ z → mapT ts ++ (allTm Θ Tθ′ ∷ z)) (legsBelow-[] Θ Tθ y (bvPre m) (IL.bvPre-∘ σ l m)))
                         (sym (map-++ (_[ σ ]tm) ts (allTm Θ Tθ ∷ legsBelow Θ Tθ y (bvPre m))))))
            (cellTy-[] Θ y (ts ++ (allTm Θ Tθ ∷ legsBelow Θ Tθ y (bvPre m))) ok
              (trans (lengthL-++ ts (allTm Θ Tθ ∷ legsBelow Θ Tθ y (bvPre m)))
                     (trans (cong₂ _+_ eθ (cong suc (lengthL-legsBelow Θ Tθ y (bvPre m))))
                            (+-suc (P.len Θ) y))))

    etaRes : ∀ W f ts → T (shapeOK Θ) → lengthL ts ≡ P.len Θ →
      arr (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) (EtaLim.lam Θ Tθ′ (mapT ts) (W [ σ ]tm) (f [ σ ]tm)) (f [ σ ]tm)
        ≡ arr (arr ⋆ W (allTm Θ Tθ)) (EtaLim.lam Θ Tθ ts W f) f [ σ ]ty
    etaResI : ∀ W f ts → T (shapeOK Θ) → lengthL ts ≡ P.len Θ →
      arr (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) (f [ σ ]tm) (EtaLim.lam Θ Tθ′ (mapT ts) (W [ σ ]tm) (f [ σ ]tm))
        ≡ arr (arr ⋆ W (allTm Θ Tθ)) f (EtaLim.lam Θ Tθ ts W f) [ σ ]ty
    etaRes  W f ts ok eθ = cong (λ z → arr (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) z (f [ σ ]tm)) (ELσ.lam-[] Θ Tθ ts W f ok eθ)
    etaResI W f ts ok eθ = cong (arr (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) (f [ σ ]tm)) (ELσ.lam-[] Θ Tθ ts W f ok eθ)

    resGo-[] : ∀ k rs ts → T (shapeOK Θ) → lengthL ts ≡ P.len Θ →
               resGo Θ y (Tel [ σ ]tel) (mapParts p) k (mapP rs) (mapT ts) ≡ resGo Θ y Tel p k rs ts [ σ ]ty
    resGo-[] kAll rs ts ok eθ = refl
    resGo-[] kLeg rs ts ok eθ = legCase ts ok eθ
    -- Λ
    resGo-[] kLam [] ts ok eθ = refl
    resGo-[] kLam ((_ , W) ∷ []) ts ok eθ = refl
    resGo-[] kLam ((_ , W) ∷ (A , c) ∷ []) [] ok eθ = refl
    resGo-[] kLam ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) ok eθ with isPt Θ
    ... | true  = liftTy-[] Tθ W (allTm Θ Tθ) A
    ... | false = refl
    resGo-[] kLam ((_ , W) ∷ (A , c) ∷ []) (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kLam ((_ , W) ∷ _ ∷ _ ∷ _) ts ok eθ = refl
    -- β
    resGo-[] kBeta ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) ok eθ =
      trans (if-≡ (cong (1 <ℕ_) (dimσ A))
                  (BCσ.betaTy-[] Tθ W (allTm Θ Tθ) πσ _ (bvPre m) eπ (IL.bvPre-∘ σ l m) c A)
                  (cong (λ z → arr (arr ⋆ (W [ σ ]tm) (T′ [ σ ]tm))
                                   (Cy.rwT 0 0 (bnd (inj (brep kLam Θ)) 0 (Tel [ σ ]tel) ⟨⟩)
                                           (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) (T′ [ σ ]tm) z) (c [ σ ]tm))
                        (sym eπ)))
            (sym (if-[] (1 <ℕ dim A) _ _))
    resGo-[] kBeta [] ts ok eθ = refl
    resGo-[] kBeta (_ ∷ []) ts ok eθ = refl
    resGo-[] kBeta (_ ∷ _ ∷ []) [] ok eθ = refl
    resGo-[] kBeta (_ ∷ _ ∷ []) (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kBeta ((_ , W) ∷ bs@(_ ∷ _ ∷ _)) ts ok eθ = BLσ.ty-[] Θ y Tel Tθ ts W bs false
    resGo-[] kBetaI ((_ , W) ∷ (A , c) ∷ []) (T′ ∷ []) ok eθ =
      trans (if-≡ (cong (1 <ℕ_) (dimσ A))
                  (BCσ.betaITy-[] Tθ W (allTm Θ Tθ) πσ _ (bvPre m) eπ (IL.bvPre-∘ σ l m) c A)
                  (cong (λ z → arr (arr ⋆ (W [ σ ]tm) (T′ [ σ ]tm)) (c [ σ ]tm)
                                   (Cy.rwT 0 0 (bnd (inj (brep kLam Θ)) 0 (Tel [ σ ]tel) ⟨⟩)
                                           (arr ⋆ (W [ σ ]tm) (allTm Θ Tθ′)) (T′ [ σ ]tm) z))
                        (sym eπ)))
            (sym (if-[] (1 <ℕ dim A) _ _))
    resGo-[] kBetaI [] ts ok eθ = refl
    resGo-[] kBetaI (_ ∷ []) ts ok eθ = refl
    resGo-[] kBetaI (_ ∷ _ ∷ []) [] ok eθ = refl
    resGo-[] kBetaI (_ ∷ _ ∷ []) (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kBetaI ((_ , W) ∷ bs@(_ ∷ _ ∷ _)) ts ok eθ = BLσ.ty-[] Θ y Tel Tθ ts W bs true
    -- η
    resGo-[] kEta ((_ , W) ∷ (A@(arr (arr ⋆ _ _) _ _) , γ) ∷ []) (T′ ∷ []) ok eθ =
      resEtaCell-[] Θ Tθ πσ _ W A γ T′ true eπ
    resGo-[] kEta ((_ , W) ∷ (⋆ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEta ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEta ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEta [] ts ok eθ = refl
    resGo-[] kEta (_ ∷ []) ts ok eθ = refl
    resGo-[] kEta ((_ , W) ∷ (⋆ , f) ∷ []) [] ok eθ = etaRes W f [] ok eθ
    resGo-[] kEta ((_ , W) ∷ (⋆ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaRes W f ts′ ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) [] ok eθ = etaRes W f [] ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaRes W f ts′ ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr (arr ⋆ _ _) _ _ , f) ∷ []) [] ok eθ = etaRes W f [] ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr (arr ⋆ _ _) _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaRes W f ts′ ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) [] ok eθ = etaRes W f [] ok eθ
    resGo-[] kEta ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaRes W f ts′ ok eθ
    resGo-[] kEta (_ ∷ (⋆ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEta (_ ∷ (arr ⋆ _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEta (_ ∷ (arr (arr ⋆ _ _) _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEta (_ ∷ (arr (arr (arr _ _ _) _ _) _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEtaI ((_ , W) ∷ (A@(arr (arr ⋆ _ _) _ _) , γ) ∷ []) (T′ ∷ []) ok eθ =
      resEtaCell-[] Θ Tθ πσ _ W A γ T′ false eπ
    resGo-[] kEtaI ((_ , W) ∷ (⋆ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEtaI ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEtaI ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kEtaI [] ts ok eθ = refl
    resGo-[] kEtaI (_ ∷ []) ts ok eθ = refl
    resGo-[] kEtaI ((_ , W) ∷ (⋆ , f) ∷ []) [] ok eθ = etaResI W f [] ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (⋆ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaResI W f ts′ ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) [] ok eθ = etaResI W f [] ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr ⋆ _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaResI W f ts′ ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr (arr ⋆ _ _) _ _ , f) ∷ []) [] ok eθ = etaResI W f [] ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr (arr ⋆ _ _) _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaResI W f ts′ ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) [] ok eθ = etaResI W f [] ok eθ
    resGo-[] kEtaI ((_ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , f) ∷ []) ts′@(_ ∷ _ ∷ _) ok eθ = etaResI W f ts′ ok eθ
    resGo-[] kEtaI (_ ∷ (⋆ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEtaI (_ ∷ (arr ⋆ _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEtaI (_ ∷ (arr (arr ⋆ _ _) _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kEtaI (_ ∷ (arr (arr (arr _ _ _) _ _) _ _ , _) ∷ _ ∷ _) ts ok eθ = refl
    -- the cone
    resGo-[] kCone rs (T′ ∷ []) ok eθ = resCone-[] Θ p T′
    resGo-[] kCone rs [] ok eθ = refl
    resGo-[] kCone rs (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kConeI rs (T′ ∷ []) ok eθ rewrite resCone-[] Θ p T′ with resCone Θ p T′
    ... | arr A s t = refl
    ... | ⋆         = refl
    resGo-[] kConeI rs [] ok eθ = refl
    resGo-[] kConeI rs (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kLamC [] ts ok eθ = refl
    resGo-[] kBetaC [] ts ok eθ = refl
    resGo-[] kBetaC ((_ , W) ∷ bs) ts ok eθ = BCLσ.ty-[] Θ y Tel Tθ ts W bs false
    resGo-[] kBetaCI [] ts ok eθ = refl
    resGo-[] kBetaCI ((_ , W) ∷ bs) ts ok eθ = BCLσ.ty-[] Θ y Tel Tθ ts W bs true
    resGo-[] kLamU ((_ , W) ∷ (_ , u) ∷ (_ , u′) ∷ _ ∷ []) (T′ ∷ []) ok eθ = refl
    resGo-[] kLamU (_ ∷ _ ∷ _ ∷ _ ∷ []) [] ok eθ = refl
    resGo-[] kLamU (_ ∷ _ ∷ _ ∷ _ ∷ []) (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kLamU [] ts ok eθ = refl
    resGo-[] kLamU (_ ∷ []) ts ok eθ = refl
    resGo-[] kLamU (_ ∷ _ ∷ []) ts ok eθ = refl
    resGo-[] kLamU (_ ∷ _ ∷ _ ∷ []) ts ok eθ = refl
    resGo-[] kLamU (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kBetaU ((_ , W) ∷ (_ , u) ∷ (_ , u′) ∷ (_ , α) ∷ []) (T′ ∷ []) ok eθ rewrite IL.bvPre-∘ σ l m = refl
    resGo-[] kBetaU (_ ∷ _ ∷ _ ∷ _ ∷ []) [] ok eθ = refl
    resGo-[] kBetaU (_ ∷ _ ∷ _ ∷ _ ∷ []) (_ ∷ _ ∷ _) ok eθ = refl
    resGo-[] kBetaU [] ts ok eθ = refl
    resGo-[] kBetaU (_ ∷ []) ts ok eθ = refl
    resGo-[] kBetaU (_ ∷ _ ∷ []) ts ok eθ = refl
    resGo-[] kBetaU (_ ∷ _ ∷ _ ∷ []) ts ok eθ = refl
    resGo-[] kBetaU (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ts ok eθ = refl
    resGo-[] kLamC ((_ , W) ∷ bs) ts ok eθ
      rewrite blk1-map (ncells Θ) bs | blk2-map (ncells Θ) bs
            | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk1 (ncells Θ) bs) | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk2 (ncells Θ) bs) = refl

  res-stable : ∀ b y Tel → T (side b y Tel) → res b y (Tel [ σ ]tel) ≡ res b y Tel [ σ ]ty
  res-stable (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e =
    resGo-[] Θ y Tel p k (Parts.rest p) (Parts.θs p) (l∧ (shapeOK Θ) q) (parts-θlen′ k Θ Tel e)
