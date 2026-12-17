------------------------------------------------------------------------
-- The stability laws of BREP's binder interface (CaTTExp.Binder.Brep),
-- former by former, over any set B of formers into which BREP's inject
-- (`inj`); they are the fields of CaTTExp.Binder.Laws.BinderLaws for
-- BREP's formers (ledger S52 (b1′)).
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
--  * the operation sources and the cone's check of their actions are
--    INIT's: the module assumes that the source oracle `src` proposes
--    no lim, colimit, list or cotensor (`nlim`, `nlst`, `nres`), as in
--    CaTTExp.Binder.BrepCoh (`noSrcO`); then every source check is
--    INIT's and the cone's cylinders are INIT's. Stability with source
--    extensions (S77(k), S77(m)) is open, ledger S52 (b1′);
--  * the argument telescopes and the result types commute with σ:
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
import CaTTExp.Binder.InitLawsGen as ILG
import CaTTExp.Binder.ComprehensionLaws as CLs
import CaTTExp.Subst P.∅ P.cattSide as Sb

module CaTTExp.Binder.BrepLawsGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) (src : SrcO B)
  (nlim : ∀ b → SrcO.lim? src b ≡ nothing) (nlst : ∀ b → SrcO.lst? src b ≡ nothing)
  (nres : ∀ b → SrcO.res? src b ≡ nothing) where

open Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B
open PureEmb K B
open SrcO src
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape src
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (𝕊c; positive; sorts; base; marksOKAt; basedOK; goodTy; srt; mTm; tgtOK; okBelow; entryTy; bvPre; bvFrom; ⟪go⟫; ⟪_⟫; allSel; Datum; datum; cylTy)
module IL = ILG K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
open CLs.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj (brep kAll badΘ))
  using (==Ty-[]; ==Tm-[]; ==Ty-refl; ==Tm-refl)
open Equality _==K_ ==K-sound _==B_ ==B-sound
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylLaws 𝕊c K₁ as CL
open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)
open import CaTTExp.Binder.CylOK 𝕊c using (goodTy-[])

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

  -- Without operation sources beyond the sorts (src proposes nothing)
  -- every source check is INIT's.
  limSrc-no : ∀ d m S → limSrc d m S ≡ false
  limSrc-no d m (bnd b zero Tel ⟨⟩) rewrite nlim b = refl
  limSrc-no d m (bnd b zero Tel (_ ,ₛ _)) = refl
  limSrc-no d m (bnd b (suc _) Tel _) = refl
  limSrc-no d m (var _) = refl
  limSrc-no d m (bvar _ _) = refl
  limSrc-no d m (coh _ _ _) = refl
  limSrc-no d m (cst _) = refl

  muSrc-no : ∀ d m S → muSrc d m S ≡ false
  muSrc-no d m (bnd b zero Tel ⟨⟩) rewrite nlim b = refl
  muSrc-no d m (bnd b zero Tel (_ ,ₛ _)) = refl
  muSrc-no d m (bnd b (suc _) Tel _) = refl
  muSrc-no d m (var _) = refl
  muSrc-no d m (bvar _ _) = refl
  muSrc-no d m (coh _ _ _) = refl
  muSrc-no d m (cst _) = refl

  lstSrc-no : ∀ d m S → lstSrc d m S ≡ false
  lstSrc-no d m (bnd b zero Tel ts) rewrite nlst b = refl
  lstSrc-no d m (bnd b (suc _) Tel _) = refl
  lstSrc-no d m (var _) = refl
  lstSrc-no d m (bvar _ _) = refl
  lstSrc-no d m (coh _ _ _) = refl
  lstSrc-no d m (cst _) = refl

  resSrc-no : ∀ d m S → resSrc d m S ≡ false
  resSrc-no d m (bnd b zero Tel ts) rewrite nres b = refl
  resSrc-no d m (bnd b (suc _) Tel _) = refl
  resSrc-no d m (var _) = refl
  resSrc-no d m (bvar _ _) = refl
  resSrc-no d m (coh _ _ _) = refl
  resSrc-no d m (cst _) = refl

  srcK-no : ∀ d m S → srcK d m S ≡ ((isSortAt d m S ∨ not (mTm d S)) ∨ false)
  srcK-no d m S rewrite limSrc-no d m S | muSrc-no d m S | lstSrc-no d m S | resSrc-no d m S = refl

  srcK-st : ∀ d m S → T (srcK d m S) → T (srcK d m (S [ σ ]tm))
  srcK-st d m S p =
    T-≡ (sym (srcK-no d m (S [ σ ]tm)))
      (T-≡ (cong (λ x → x ∨ false) (cong₂ _∨_ (sym (isSortAt-[] d m S)) (cong not (sym (IL.mTm-[] σ l d S)))))
        (T-≡ (srcK-no d m S) p))

  okBaseK-st : ∀ m mb → T (okBaseK m mb) → T (okBaseK m (IL.mapP σ l mb))
  okBaseK-st m nothing ()
  okBaseK-st m (just (S , T₀)) p = ∧-map (srcK 0 m S) (tgtOK m T₀) (srcK-st 0 m S) (IL.tgt-stable σ l m T₀) p

  posFromK-st : ∀ m Δ → T (posFromK m Δ) → T (posFromK m (Δ [ σ ]tel))
  posFromK-st m ε _ = tt
  posFromK-st m (Δ ▸[ ms ] A) p rewrite len-tel[] Δ σ =
    ∧-map (posFromK m Δ) (marksOKAt m (len Δ) ms ∧ ((len Δ <ℕ m) ∨ okBaseK m (base A)))
      (posFromK-st m Δ)
      (∧-map (marksOKAt m (len Δ) ms) ((len Δ <ℕ m) ∨ okBaseK m (base A)) (λ x → x)
        (IL.∨-mono (len Δ <ℕ m)
          (λ q → T-≡ (cong (okBaseK m) (sym (IL.base-[] σ l A))) (okBaseK-st m (base A) q)))) p

  positiveK-st : ∀ Δ → T (positiveK Δ) → T (positiveK (Δ [ σ ]tel))
  positiveK-st Δ p =
    subst (λ n → T (((0 <ℕ n) ∧ posFromK n (Δ [ σ ]tel)) ∧ basedOK (Δ [ σ ]tel))) (sym (IL.sorts-[] σ l Δ))
      (∧-map ((0 <ℕ sorts Δ) ∧ posFromK (sorts Δ) Δ) (basedOK Δ)
        (∧-map (0 <ℕ sorts Δ) (posFromK (sorts Δ) Δ) (λ x → x) (posFromK-st (sorts Δ) Δ))
        (IL.basedOK-stable σ l Δ) p)

  boundOK-stable : ∀ Δ → T (boundOK Δ) → T (boundOK (Δ [ σ ]tel))
  boundOK-stable ε            p = tt
  boundOK-stable (Δ ▸[ ms ] A) p = positiveK-st (Δ ▸[ ms ] A) p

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

  actEntry-st : ∀ ns A → T (actEntry ns A) → T (actEntry ns (A [ σ ]ty))
  actEntry-st ns A p = ⊥-elim (T-≡ (actEntry-no ns A) p)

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

  -- Without sources the cone's cylinders are INIT's.
  module _ where
    cylTyK-no : ∀ ns D t A → cylTyK ns D t A ≡ cylTy D t A
    cylTyK-no ns D t A rewrite actEntry-no ns A = refl

    morPre2-[] : ∀ Δ k → morPre2 (Δ [ σ ]tel) k ≡ morPre2 Δ k [ σ ]tel
    morPre2-[] Δ zero    = refl
    morPre2-[] Δ (suc k)
      rewrite cylTyK-no (sorts (Δ [ σ ]tel)) (morD2 (len (Δ [ σ ]tel))) (bvar 0 k) (entryTy (Δ [ σ ]tel) k)
            | cylTyK-no (sorts Δ) (morD2 (len Δ)) (bvar 0 k) (entryTy Δ k)
            | len-tel[] Δ σ | IL.entryTy-[] σ l Δ k =
      cong₂ _▸_ (morPre2-[] Δ k) (sym (CL.Subst.cylTy-[] σ l K₁-scB (morD2-R (len Δ)) (bvar 0 k) (entryTy Δ k)))

    -- the strong cone rule's telescope (K-I22): the marks are read off
    -- the entry's dimension, which σ preserves
    morMk-[] : ∀ A → morMk (A [ σ ]ty) ≡ morMk A
    morMk-[] ⋆           = refl
    morMk-[] (arr _ _ _) = refl

    morPre2S-[] : ∀ Δ k → morPre2S (Δ [ σ ]tel) k ≡ morPre2S Δ k [ σ ]tel
    morPre2S-[] Δ zero    = refl
    morPre2S-[] Δ (suc k)
      rewrite cylTyK-no (sorts (Δ [ σ ]tel)) (morD2 (len (Δ [ σ ]tel))) (bvar 0 k) (entryTy (Δ [ σ ]tel) k)
            | cylTyK-no (sorts Δ) (morD2 (len Δ)) (bvar 0 k) (entryTy Δ k)
            | len-tel[] Δ σ | IL.entryTy-[] σ l Δ k | morMk-[] (entryTy Δ k) =
      cong₂ (λ X Y → X ▸[ morMk (entryTy Δ k) ] Y) (morPre2S-[] Δ k)
            (sym (CL.Subst.cylTy-[] σ l K₁-scB (morD2-R (len Δ)) (bvar 0 k) (entryTy Δ k)))

  ----------------------------------------------------------------------
  -- Arguments.

  argsGo-[] : ∀ p k → argsGo (mapParts p) k ≡ argsGo p k [ σ ]tel
  argsGo-[] p kAll = refl
  argsGo-[] p kLeg = refl
  argsGo-[] p kLam = refl
  argsGo-[] p kBeta = refl
  argsGo-[] p kBetaI = refl
  argsGo-[] p kEta = refl
  argsGo-[] p kEtaI = refl
  argsGo-[] p kCone = cone p
    where
    cone : ∀ p → Parts.Δ p [ σ ]tel ⧺ shiftTel (Parts.m p) (Parts.Δ p [ σ ]tel) ⧺ morPre2 (Parts.Δ p [ σ ]tel) (Parts.m p)
                 ≡ (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2 (Parts.Δ p) (Parts.m p)) [ σ ]tel
    cone p rewrite IL.⧺-[] (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p)) (morPre2 (Parts.Δ p) (Parts.m p)) σ
                 | IL.⧺-[] (Parts.Δ p) (shiftTel (Parts.m p) (Parts.Δ p)) σ
                 | shiftTel-[] (Parts.m p) (Parts.Δ p) | morPre2-[] (Parts.Δ p) (Parts.m p) = refl
  argsGo-[] p kConeI = argsGo-[] p kCone
  argsGo-[] p kLamC = refl
  argsGo-[] p kBetaC = refl
  argsGo-[] p kBetaCI = refl

  argsGoS-[] : ∀ p k → argsGoS (mapParts p) k ≡ argsGoS p k [ σ ]tel
  argsGoS-[] p kAll = refl
  argsGoS-[] p kLeg = refl
  argsGoS-[] p kLam = refl
  argsGoS-[] p kBeta = refl
  argsGoS-[] p kBetaI = refl
  argsGoS-[] p kEta = refl
  argsGoS-[] p kEtaI = refl
  argsGoS-[] p kCone = cone p
    where
    cone : ∀ p → Parts.Δ p [ σ ]tel ⧺ shiftTel (Parts.m p) (Parts.Δ p [ σ ]tel) ⧺ morPre2S (Parts.Δ p [ σ ]tel) (Parts.m p)
                 ≡ (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p) ⧺ morPre2S (Parts.Δ p) (Parts.m p)) [ σ ]tel
    cone p rewrite IL.⧺-[] (Parts.Δ p ⧺ shiftTel (Parts.m p) (Parts.Δ p)) (morPre2S (Parts.Δ p) (Parts.m p)) σ
                 | IL.⧺-[] (Parts.Δ p) (shiftTel (Parts.m p) (Parts.Δ p)) σ
                 | shiftTel-[] (Parts.m p) (Parts.Δ p) | morPre2S-[] (Parts.Δ p) (Parts.m p) = refl
  argsGoS-[] p kConeI = argsGoS-[] p kCone
  argsGoS-[] p kLamC = refl
  argsGoS-[] p kBetaC = refl
  argsGoS-[] p kBetaCI = refl

  argsS-stable : ∀ b y Tel → T (side b y Tel) → argsS b y (Tel [ σ ]tel) ≡ argsS b y Tel [ σ ]tel
  argsS-stable (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e = argsGoS-[] p k

  args-stable : ∀ b y Tel → T (side b y Tel) → args b y (Tel [ σ ]tel) ≡ args b y Tel [ σ ]tel
  args-stable (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e = argsGo-[] p k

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
    resGo-[] kLamC ((_ , W) ∷ bs) ts ok eθ
      rewrite blk1-map (ncells Θ) bs | blk2-map (ncells Θ) bs
            | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk1 (ncells Θ) bs) | tagsAll-[] (Tθ ▸ tag ⋆ W) (blk2 (ncells Θ) bs) = refl

  res-stable : ∀ b y Tel → T (side b y Tel) → res b y (Tel [ σ ]tel) ≡ res b y Tel [ σ ]ty
  res-stable (brep k Θ) y Tel q with parts k Θ Tel in e
  ... | just p rewrite parts-[] k Θ Tel e =
    resGo-[] Θ y Tel p k (Parts.rest p) (Parts.θs p) (l∧ (shapeOK Θ) q) (parts-θlen′ k Θ Tel e)
