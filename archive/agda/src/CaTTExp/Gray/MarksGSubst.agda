------------------------------------------------------------------------
-- Substitution preserves the kernel's mark judgments
-- (CaTTExp.Gray.MarksG; spec §3.2: "a substitution must preserve
-- marks", and every derived judgment is stable under substitution).
--
--   Γ ⊢ t ∶ A,  Δ ⊢ σ ∶ Γ,  σ respects the marks
--     ⇒  Γ ⊢ t m ⇒ Δ ⊢ t[σ] m        for m = inv, ps
--
-- "σ respects the marks" (`Resp`): a variable marked inv (ps) goes to
-- a term judged inv (ps), and an object variable whose atoms entail
-- grpd_k (for some k ≤ h) goes to an object variable whose atoms entail
-- grpd_k′ for some k′ ≤ h. (Object terms of the pure fragment are
-- variables or unmarked constants and object-valued cohs, so a marked
-- object variable can only be sent to a variable.)
--
-- This is CaTTExp.Gray.MarksSubst's theorem for MarksG instead of
-- Gray.Marks: no fuel (MarksG has no ps* component), the coherence and
-- operation cases are SupportG's (they read only the head, which
-- substitution does not change), (OBJ-seg) is monotone because the
-- images of the objects of the head are substituted along with the
-- rest of γ, and (OP-ps) carries the premise hd ≥ 1.
--
-- Parameters: the signature, the coherence-case predicate cc of
-- SupportG (the kernel uses ccV), and the side condition `side` of the
-- typing judgment, which the proof never reads (the kernel uses
-- SupportG ∅ ccV's sideG). Constants must be closed (`Closed`), as for
-- CaTTExp.Subst.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksGSubst
  (𝕊 : Signature)
  (cc : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → List (List Nat) → List (List Nat) → Bool)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.Gray.SupportG 𝕊 cc
open import CaTTExp.Gray.MarksG 𝕊 cc
open import CaTTExp.TypingWith 𝕊 side
open import CaTTExp.Subst 𝕊 side

------------------------------------------------------------------------
-- Boolean implication.

_⇒B_ : Bool → Bool → Set
a ⇒B b = T a → T b

private
  ∨-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-mono {true}  {c = true}  f g p = tt
  ∨-mono {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-mono {false} {c = true}  f g p = tt
  ∨-mono {false} {c = false} f g p = g p

  ∧-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-mono {true} {c = true}  f g p = g p
  ∧-mono {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-mono {false} f g ()

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

IP≤ : IP → IP → Set
IP≤ x y = (jinv x ⇒B jinv y) × (jps x ⇒B jps y)

data Pw {A : Set} (R : A → A → Set) : List A → List A → Set where
  []  : Pw R [] []
  _∷_ : ∀ {x y xs ys} → R x y → Pw R xs ys → Pw R (x ∷ xs) (y ∷ ys)

------------------------------------------------------------------------
-- Syntactic type of a term.

typeOf : Ctx → Tm → Maybe Ty
typeOf Γ (var i)     = lookup Γ i
typeOf Γ (coh Θ A γ) = just (A [ γ ]ty)
typeOf Γ (cst k)     = just (ty k)

typeOf-sound : ∀ {Γ t A} → Γ ⊢tm t ∶ A → typeOf Γ t ≡ just A
typeOf-sound (var-wf _ eq)      = eq
typeOf-sound (coh-wf _ _ _ _ _) = refl
typeOf-sound (cst-wf _ _)       = refl

------------------------------------------------------------------------
-- Marked substitutions.

record Resp (ms : Marks) (ms' : Marks) (Δ : Ctx) (σ : Sub) : Set where
  field
    r-inv  : ∀ x → T (hasMark isInvM ms x) → T (jinv (judge ms' Δ (lookupₛ σ x)))
    r-ps   : ∀ x → T (hasMark isPsM ms x)  → T (jps  (judge ms' Δ (lookupₛ σ x)))
    r-grpd : ∀ C h → T (hasMark (grpdLe h) ms C) →
             Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms' D))
open Resp

------------------------------------------------------------------------
-- Types under substitution.

dim-[] : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-[] ⋆           σ = refl
dim-[] (arr A _ _) σ = cong suc (dim-[] A σ)

endsTy-[] : ∀ A σ {s t} → endsTy A ≡ just (s , t) → endsTy (A [ σ ]ty) ≡ just (s [ σ ]tm , t [ σ ]tm)
endsTy-[] ⋆                     σ ()
endsTy-[] (arr ⋆ a b)           σ refl = refl
endsTy-[] (arr (arr A s' t') _ _) σ eq = endsTy-[] (arr A s' t') σ eq

private
  closed-ends : ∀ A {s C} → ScTy 0 A → endsTy A ≡ just (s , var C) → ⊥
  closed-ends ⋆ _ ()
  closed-ends (arr ⋆ a (var C)) (_ , _ , ()) refl
  closed-ends (arr (arr A s' t') _ _) (a , _ , _) eq = closed-ends (arr A s' t') a eq

  objRule-closed : ∀ ms A → ScTy 0 A → objRule ms (just A) ≡ false
  objRule-closed ms A sc with endsTy A in eq
  ... | nothing              = refl
  ... | just (s , var C)     = ⊥-elim (closed-ends A sc eq)
  ... | just (s , coh _ _ _) = refl
  ... | just (s , cst _)     = refl

module _ {ms ms' Δ σ} (r : Resp ms ms' Δ σ) where

  objGrpd-[] : ∀ h t → objGrpd ms h t ⇒B objGrpd ms' h (t [ σ ]tm)
  objGrpd-[] h (var C) p with r-grpd r C h p
  ... | D , e , m rewrite e = m
  objGrpd-[] h (coh _ _ _) ()
  objGrpd-[] h (cst _) ()

  objRule-[] : ∀ A → objRule ms (just A) ⇒B objRule ms' (just (A [ σ ]ty))
  objRule-[] A p with endsTy A in eq
  ... | just (s , b) rewrite endsTy-[] A σ eq | dim-[] A σ =
        ∧-intro (objGrpd-[] (dim A ∸ 1) b (∧-fst p)) (∧-snd {objGrpd ms (dim A ∸ 1) b} p)

-- (OBJ-k) and (INV⇒PS) are built into `judge` for every term.
inv-obj : ∀ ms Γ t → objRule ms (typeOf Γ t) ⇒B jinv (judge ms Γ t)
inv-obj ms Γ (var x)               p = ∨-r p
inv-obj ms Γ (cst k)               p = p
inv-obj ms Γ (coh Θ ⋆ γ)           ()
inv-obj ms Γ (coh Θ (arr A t u) γ) p = ∨-r p

ps-inv : ∀ ms Γ t → (jinv (judge ms Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judge ms Γ t)
ps-inv ms Γ (var x)               p = ∨-r p
ps-inv ms Γ (cst k)               p = p
ps-inv ms Γ (coh Θ ⋆ γ)           ()
ps-inv ms Γ (coh Θ (arr A t u) γ) p =
  ∧-intro (∧-snd {invC ms Θ A t u (judgeSub ms Γ γ) (subTms γ) ∨ objRule ms (just (arr A t u [ γ ]ty))} p)
          (∨-r {psC ms Θ A t u (judgeSub ms Γ γ) (subTms γ)} (∧-fst p))

private
  hd-[] : ∀ A σ → hdAtLeast 1 (just A) ⇒B hdAtLeast 1 (just (A [ σ ]ty))
  hd-[] A σ p rewrite dim-[] A σ = p

------------------------------------------------------------------------
-- The terms of γ ∘ σ.

mapS : (Tm → Tm) → List Tm → List Tm
mapS f []       = []
mapS f (x ∷ xs) = f x ∷ mapS f xs

private
  mapS-++ : ∀ f xs ys → mapS f (xs ++ ys) ≡ mapS f xs ++ mapS f ys
  mapS-++ f []       ys = refl
  mapS-++ f (x ∷ xs) ys = cong (f x ∷_) (mapS-++ f xs ys)

subTms-∘ : ∀ γ σ → subTms (γ ∘ σ) ≡ mapS (_[ σ ]tm) (subTms γ)
subTms-∘ ⟨⟩       σ = refl
subTms-∘ (γ ,ₛ t) σ =
  trans (cong (_++ (t [ σ ]tm ∷ [])) (subTms-∘ γ σ)) (sym (mapS-++ (_[ σ ]tm) (subTms γ) (t ∷ [])))

------------------------------------------------------------------------
-- Monotonicity of the rule premises.

FR : Fac → Fac → Set
FR a b = (fd a ≡ fd b) × IP≤ (fj a) (fj b) × (∀ h → fo a h ⇒B fo b h)

private
  pw-++ : ∀ {A R} {xs ys xs' ys' : List A} → Pw R xs ys → Pw R xs' ys' → Pw R (xs ++ xs') (ys ++ ys')
  pw-++ []       q = q
  pw-++ (r ∷ p) q = r ∷ pw-++ p q

  nth-mono : ∀ w {xs ys} → Pw IP≤ xs ys → IP≤ (nthIP w xs) (nthIP w ys)
  nth-mono w       []       = (λ p → p) , (λ p → p)
  nth-mono zero    (r ∷ _)  = r
  nth-mono (suc w) (_ ∷ p)  = nth-mono w p

  any-mono : ∀ {A : Set} {R : A → A → Set} {p q : A → Bool} {xs ys} →
             (∀ {a b} → R a b → p a ⇒B q b) → Pw R xs ys → any p xs ⇒B any q ys
  any-mono f []       ()
  any-mono f (r ∷ rs) = ∨-mono (f r) (any-mono f rs)

  all-mono : ∀ {A : Set} {R : A → A → Set} {p q : A → Bool} {xs ys} →
             (∀ {a b} → R a b → p a ⇒B q b) → Pw R xs ys → all p xs ⇒B all q ys
  all-mono f []       _ = tt
  all-mono f (r ∷ rs)   = ∧-mono (f r) (all-mono f rs)

  all-same : ∀ {A : Set} {p q : A → Bool} (xs : List A) →
             (∀ x → p x ⇒B q x) → all p xs ⇒B all q xs
  all-same []       f _ = tt
  all-same (x ∷ xs) f   = ∧-mono (f x) (all-same xs f)

module _ {ms ms' Δ σ} (r : Resp ms ms' Δ σ) where

  private
    objAtM-[] : ∀ o ts h → objAtM ms (nthTm o ts) h ⇒B objAtM ms' (nthTm o (mapS (_[ σ ]tm) ts)) h
    objAtM-[] o       []       h ()
    objAtM-[] zero    (t ∷ ts) h p = objGrpd-[] r h t p
    objAtM-[] (suc o) (t ∷ ts) h p = objAtM-[] o ts h p

  facOf-pw : ∀ cs ts os g {xs ys} → Pw IP≤ xs ys →
             Pw FR (facOf ms cs xs ts os g) (facOf ms' cs ys (mapS (_[ σ ]tm) ts) os g)
  facOf-pw cs ts []       g        p = []
  facOf-pw cs ts (o ∷ os) []       p = []
  facOf-pw cs ts (o ∷ os) (w ∷ g)  p =
    (refl , nth-mono w p , objAtM-[] o ts) ∷ facOf-pw cs ts os g p

psFac-mono : ∀ seen {xs ys} → Pw FR xs ys → psFac seen xs ⇒B psFac seen ys
psFac-mono seen [] ()
psFac-mono seen {x ∷ xs} {y ∷ ys} ((e , r , _) ∷ p) rewrite e =
  ∨-mono {seen ∧ pos (fd y) ∧ jps (fj x)} {_} {seen ∧ pos (fd y) ∧ jps (fj y)}
    (∧-mono {seen} {pos (fd y) ∧ jps (fj x)} {seen} {pos (fd y) ∧ jps (fj y)} (λ q → q)
      (∧-mono {pos (fd y)} {jps (fj x)} {pos (fd y)} {jps (fj y)} (λ q → q) (snd r)))
    (psFac-mono (seen ∨ pos (fd y)) p)

objSeg-mono : ∀ s {xs ys} → Pw FR xs ys → objSeg s xs ⇒B objSeg s ys
objSeg-mono s [] ()
objSeg-mono s {x ∷ xs} {y ∷ ys} ((e , _ , o) ∷ p) rewrite e =
  ∨-mono (o (s + fd y)) (objSeg-mono (s + fd y) p)

grayInv-mono : ∀ {xs ys} → Pw FR xs ys → grayInv xs ⇒B grayInv ys
grayInv-mono p =
  ∨-mono (any-mono (λ { {a} {b} (e , r , _) → subst (λ n → (pos (fd a) ∧ jinv (fj a)) ⇒B (pos n ∧ jinv (fj b))) e (∧-mono (λ q → q) (fst r)) }) p)
  (∨-mono (all-mono (λ { {a} {b} (e , r , _) → subst (λ n → (not (pos (fd a)) ∧ jinv (fj a)) ⇒B (not (pos n) ∧ jinv (fj b))) e (∧-mono (λ q → q) (fst r)) }) p)
  (∨-mono (psFac-mono false p) (objSeg-mono 0 p)))

grayPs-mono : ∀ {xs ys} → Pw FR xs ys → grayPs xs ⇒B grayPs ys
grayPs-mono p =
  ∨-mono (grayInv-mono p)
    (any-mono (λ { {a} {b} (e , r , _) → subst (λ n → (pos (fd a) ∧ jps (fj a)) ⇒B (pos n ∧ jps (fj b))) e (∧-mono (λ q → q) (snd r)) }) p)

module _ {ms ms' Δ σ} (r : Resp ms ms' Δ σ) where

  invC-mono : ∀ Θ A t u ts {cs cs'} → Pw IP≤ cs cs' →
              invC ms Θ A t u cs ts ⇒B invC ms' Θ A t u cs' (mapS (_[ σ ]tm) ts)
  invC-mono Θ A t u ts p =
    ∨-mono {cohG Θ A t u} {_} {cohG Θ A t u} (λ q → q)
      (∧-mono {opCaseC Θ A t u} {_} {opCaseC Θ A t u} (λ q → q)
        (all-same (topT (homs Θ)) (λ g → grayInv-mono (facOf-pw r (cells Θ) ts (tailN (objs Θ)) g p))))

  psC-mono : ∀ Θ A t u ts {cs cs'} → Pw IP≤ cs cs' →
             psC ms Θ A t u cs ts ⇒B psC ms' Θ A t u cs' (mapS (_[ σ ]tm) ts)
  psC-mono Θ A t u ts p =
    ∧-mono {opCaseC Θ A t u} {_} {opCaseC Θ A t u} (λ q → q)
      (all-same (topT (homs Θ)) (λ g → grayPs-mono (facOf-pw r (cells Θ) ts (tailN (objs Θ)) g p)))

------------------------------------------------------------------------
-- The theorem.

module _ (closed : Closed) where

  mutual
    judge-[] : ∀ {ms ms' Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Resp ms ms' Δ σ →
               IP≤ (judge ms Γ t) (judge ms' Δ (t [ σ ]tm))
    judge-[] {ms} {ms'} {Γ} {Δ} {var x} {A} {σ} (var-wf w eq) sd r =
      inv-part , ps-part
      where
      s-wf : Δ ⊢tm lookupₛ σ x ∶ A [ σ ]ty
      s-wf = lookup-sub closed w eq sd
      ty-s : typeOf Δ (lookupₛ σ x) ≡ just (A [ σ ]ty)
      ty-s = typeOf-sound s-wf
      obj : objRule ms (lookup Γ x) ⇒B jinv (judge ms' Δ (lookupₛ σ x))
      obj p = inv-obj ms' Δ (lookupₛ σ x)
                (subst (λ m → T (objRule ms' m)) (sym ty-s)
                  (objRule-[] r A (subst (λ m → T (objRule ms m)) eq p)))
      inv-part : jinv (judge ms Γ (var x)) ⇒B jinv (judge ms' Δ (lookupₛ σ x))
      inv-part p = ∨-case {hasMark isInvM ms x} p (r-inv r x) obj
      ps-part : jps (judge ms Γ (var x)) ⇒B jps (judge ms' Δ (lookupₛ σ x))
      ps-part p = ∨-case {hasMark isPsM ms x} p (r-ps r x) λ q →
        ps-inv ms' Δ (lookupₛ σ x)
          (∧-intro (inv-part (∧-fst q))
            (subst (λ m → T (hdAtLeast 1 m)) (sym ty-s)
              (hd-[] A σ (subst (λ m → T (hdAtLeast 1 m)) eq
                (∧-snd {hasMark isInvM ms x ∨ objRule ms (lookup Γ x)} q)))))
    judge-[] {ms} {ms'} {Γ} {Δ} {coh Θ (arr A t u) γ} {_} {σ} (coh-wf p w a ok γd) sd r =
      inv-part , ps-part
      where
      B : Ty
      B = arr A t u
      pw : Pw IP≤ (judgeSub ms Γ γ) (judgeSub ms' Δ (γ ∘ σ))
      pw = judgeSub-[] γd sd r
      e : B [ γ ]ty [ σ ]ty ≡ B [ γ ∘ σ ]ty
      e = assoc-ty B γ σ (subst (λ n → ScTy n B) (sym (snd (sub-sc closed γd))) (ty-sc closed a))
      ets : mapS (_[ σ ]tm) (subTms γ) ≡ subTms (γ ∘ σ)
      ets = sym (subTms-∘ γ σ)
      obj : objRule ms (just (B [ γ ]ty)) ⇒B objRule ms' (just (B [ γ ∘ σ ]ty))
      obj q = subst (λ X → T (objRule ms' (just X))) e (objRule-[] r (B [ γ ]ty) q)
      invS : invC ms Θ A t u (judgeSub ms Γ γ) (subTms γ) ⇒B invC ms' Θ A t u (judgeSub ms' Δ (γ ∘ σ)) (subTms (γ ∘ σ))
      invS q = subst (λ ts → T (invC ms' Θ A t u (judgeSub ms' Δ (γ ∘ σ)) ts)) ets
                 (invC-mono r Θ A t u (subTms γ) pw q)
      psS : psC ms Θ A t u (judgeSub ms Γ γ) (subTms γ) ⇒B psC ms' Θ A t u (judgeSub ms' Δ (γ ∘ σ)) (subTms (γ ∘ σ))
      psS q = subst (λ ts → T (psC ms' Θ A t u (judgeSub ms' Δ (γ ∘ σ)) ts)) ets
                (psC-mono r Θ A t u (subTms γ) pw q)
      inv-part : jinv (judge ms Γ (coh Θ B γ)) ⇒B jinv (judge ms' Δ (coh Θ B (γ ∘ σ)))
      inv-part = ∨-mono invS obj
      hdS : hdAtLeast 1 (just (B [ γ ]ty)) ⇒B hdAtLeast 1 (just (B [ γ ∘ σ ]ty))
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] (B [ γ ]ty) σ q)
      ps-part : jps (judge ms Γ (coh Θ B γ)) ⇒B jps (judge ms' Δ (coh Θ B (γ ∘ σ)))
      ps-part = ∧-mono hdS (∨-mono psS inv-part)
    judge-[] {ms} {ms'} {t = cst c} (cst-wf _ _) sd r
      rewrite objRule-closed ms (ty c) (closed c) = (λ ()) , (λ ())

    judgeSub-[] : ∀ {ms ms' Γ Δ Θ γ σ} → Γ ⊢sub γ ∶ Θ → Δ ⊢sub σ ∶ Γ → Resp ms ms' Δ σ →
                  Pw IP≤ (judgeSub ms Γ γ) (judgeSub ms' Δ (γ ∘ σ))
    judgeSub-[] (⟨⟩-wf _)    sd r = []
    judgeSub-[] (,-wf γd td) sd r = pw-++ (judgeSub-[] γd sd r) (judge-[] td sd r ∷ [])

  inv-[] : ∀ {ms ms' Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Resp ms ms' Δ σ →
           T ((ms , Γ) ⊢ t inv) → T ((ms' , Δ) ⊢ t [ σ ]tm inv)
  inv-[] d sd r = fst (judge-[] d sd r)

  ps-[] : ∀ {ms ms' Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Resp ms ms' Δ σ →
          T ((ms , Γ) ⊢ t ps) → T ((ms' , Δ) ⊢ t [ σ ]tm ps)
  ps-[] d sd r = snd (judge-[] d sd r)
