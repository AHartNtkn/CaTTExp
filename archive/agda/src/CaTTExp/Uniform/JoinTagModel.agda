------------------------------------------------------------------------
-- A finite model of FreeP that reads a tag off each 4-cell
-- (open-issues S36(a), the (PW) question; researcher finding
-- notes/archive/conjectures/answered/free-model-invertibility-r3-2026-12-14.md §C.1).
--
-- A term is read as a value (n , g):
--
--   n : NT   five bits: lb, hb say whether the 0-source and 0-target
--            are "marked" objects (a chosen set of 0-generators, here
--            the source x′ of the exterior arrow); p2 says the 2-face
--            (of a cell of dimension ≥ 2) is not an identity; ps, pt
--            say the 3-source and 3-target (of a cell of dimension
--            ≥ 3; for a 3-cell, the cell itself) are not identities;
--   g : Mon  a tag in the four-element monoid {1, X, Y, Z} in which
--            every product of two non-units is Z.
--
-- The tag of a 4-cell multiplies along composition and is unchanged
-- by whiskering. The letters r, t, ι get Z when both relevant inputs
-- are proper, else 1. The join h(A, B) gets 1 unless A's 3-source is
-- proper and B's 2-face is proper; then Z if B's 3-source is not proper
-- (so that h(u, 1_w) = r(u, w)), and otherwise X or Y according to
-- whether A's 0-source is unmarked or marked. So p ▷ h(A, B) reads X while h(p ▷ A, B) reads Y.
--
-- The join factorization h(A, B) · ē = r̄₁ holds because ē reads Z
-- whenever h reads X or Y, and X·Z = Y·Z = Z: the monoid is not
-- cancellative, as it must not be (a e = b e holds in FreeP).
--
-- Every operation applies a well-formedness check of its result's
-- dimension (`wf`), so a value is only produced for cells whose bits
-- are consistent; that is what makes `ev` partial.
--
-- That this reading is a model of FreeP's judgments (`FreeP.Models`)
-- is checked by finite enumeration, once per equation schema and per
-- operation (`okSchema`, `okOp`): every assignment of well-formed
-- values to the schema's variables that satisfies its guards gives the
-- two sides equal values. Evaluation commutes with substitution
-- (`ev-sub`) and depends only on the variables that occur (`ev-agree`),
-- so the finite check covers every instance. To keep the enumeration
-- small, the tag is checked separately from the rest (`erase-ev`,
-- `pure-tag`) when a schema has 4-dimensional variables.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂; Dec; yes; no)
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Uniform.ListKit
open import Agda.Builtin.String using (String)
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.FreeP
open import CaTTExp.Uniform.FreeP0 using (_≟Str_)

module CaTTExp.Uniform.JoinTagModel where

------------------------------------------------------------------------
-- The tag monoid.

data Mon : Set where
  one mX mY mZ : Mon

infixl 7 _·_
_·_ : Mon → Mon → Mon
one · m   = m
mX  · one = mX
mY  · one = mY
mZ  · one = mZ
mX  · _   = mZ
mY  · _   = mZ
mZ  · _   = mZ

eqMon : Mon → Mon → Bool
eqMon one one = true
eqMon mX  mX  = true
eqMon mY  mY  = true
eqMon mZ  mZ  = true
eqMon _   _   = false

eqMon-sound : ∀ a b → T (eqMon a b) → a ≡ b
eqMon-sound one one _ = refl
eqMon-sound mX  mX  _ = refl
eqMon-sound mY  mY  _ = refl
eqMon-sound mZ  mZ  _ = refl

eqMon-refl : ∀ a → T (eqMon a a)
eqMon-refl one = tt
eqMon-refl mX  = tt
eqMon-refl mY  = tt
eqMon-refl mZ  = tt

------------------------------------------------------------------------
-- Values.

record NT : Set where
  constructor nt
  field lb hb p2 ps pt : Bool
open NT

Val : Set
Val = NT × Mon

_≡B_ : Bool → Bool → Bool
true  ≡B b = b
false ≡B b = not b

≡B-sound : ∀ a b → T (a ≡B b) → a ≡ b
≡B-sound true  true  _ = refl
≡B-sound false false _ = refl

≡B-refl : ∀ a → T (a ≡B a)
≡B-refl true  = tt
≡B-refl false = tt

eqNT : NT → NT → Bool
eqNT x y = (lb x ≡B lb y) ∧ (hb x ≡B hb y) ∧ (p2 x ≡B p2 y) ∧ (ps x ≡B ps y) ∧ (pt x ≡B pt y)

eqNT-sound : ∀ x y → T (eqNT x y) → x ≡ y
eqNT-sound (nt a b c d e) (nt a′ b′ c′ d′ e′) t
  with ≡B-sound a a′ (∧-fst t)
     | ≡B-sound b b′ (∧-fst (∧-snd {a ≡B a′} t))
     | ≡B-sound c c′ (∧-fst (∧-snd {b ≡B b′} (∧-snd {a ≡B a′} t)))
     | ≡B-sound d d′ (∧-fst (∧-snd {c ≡B c′} (∧-snd {b ≡B b′} (∧-snd {a ≡B a′} t))))
     | ≡B-sound e e′ (∧-snd {d ≡B d′} (∧-snd {c ≡B c′} (∧-snd {b ≡B b′} (∧-snd {a ≡B a′} t))))
... | refl | refl | refl | refl | refl = refl

private
  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

eqNT-refl : ∀ x → T (eqNT x x)
eqNT-refl (nt a b c d e) =
  ∧-intro (≡B-refl a) (∧-intro (≡B-refl b) (∧-intro (≡B-refl c) (∧-intro (≡B-refl d) (≡B-refl e))))

eqV : Val → Val → Bool
eqV (x , g) (y , h) = eqNT x y ∧ eqMon g h

eqMV : Maybe Val → Maybe Val → Bool
eqMV nothing  nothing  = true
eqMV (just a) (just b) = eqV a b
eqMV _        _        = false

eqMV-sound : ∀ m m′ → T (eqMV m m′) → m ≡ m′
eqMV-sound nothing        nothing        _ = refl
eqMV-sound (just (x , g)) (just (y , h)) t
  rewrite eqNT-sound x y (∧-fst t) | eqMon-sound g h (∧-snd {eqNT x y} t) = refl

eqMV-refl : ∀ m → T (eqMV m m)
eqMV-refl nothing        = tt
eqMV-refl (just (x , g)) = ∧-intro (eqNT-refl x) (eqMon-refl g)

------------------------------------------------------------------------
-- Well-formedness by dimension. The bits that make no sense in a
-- dimension are false; a 3-cell has ps = pt; a proper 3-face has a
-- proper 2-face; only 4-cells carry a tag other than 1. Nothing above
-- dimension 4 has a value.

wfN : Nat → NT → Bool
wfN 0 x = (lb x ≡B hb x) ∧ not (p2 x) ∧ not (ps x) ∧ not (pt x)
wfN 1 x = not (p2 x) ∧ not (ps x) ∧ not (pt x)
wfN 2 x = not (ps x) ∧ not (pt x)
wfN 3 x = (ps x ≡B pt x) ∧ (not (ps x) ∨ p2 x)
wfN 4 x = (not (ps x) ∨ p2 x) ∧ (not (pt x) ∨ p2 x)
wfN _ x = false

tagOK : Nat → Mon → Bool
tagOK 4 _   = true
tagOK _ one = true
tagOK _ _   = false

wf : Nat → Val → Bool
wf d a = wfN d (fst a) ∧ tagOK d (snd a)

fixTg : Nat → Mon → Mon
fixTg 4 g = g
fixTg _ _ = one

mapM : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapM f nothing  = nothing
mapM f (just a) = just (f a)

chkNT : Nat → NT → Maybe NT
chkNT d x = if wfN d x then just x else nothing

-- Check a result of dimension d.
chk : Nat → Val → Maybe Val
chk d a = mapM (λ x → x , fixTg d (snd a)) (chkNT d (fst a))

------------------------------------------------------------------------
-- The operations on values.

sfaceN tfaceN unitN : Nat → NT → NT
sfaceN 4 x = nt (lb x) (hb x) (p2 x) (ps x) (ps x)
sfaceN 3 x = nt (lb x) (hb x) (p2 x) false false
sfaceN 2 x = nt (lb x) (hb x) false false false
sfaceN _ x = nt (lb x) (lb x) false false false

tfaceN 4 x = nt (lb x) (hb x) (p2 x) (pt x) (pt x)
tfaceN 3 x = nt (lb x) (hb x) (p2 x) false false
tfaceN 2 x = nt (lb x) (hb x) false false false
tfaceN _ x = nt (hb x) (hb x) false false false

unitN 3 x = nt (lb x) (hb x) (p2 x) (ps x) (pt x)
unitN 2 x = nt (lb x) (hb x) (p2 x) false false
unitN _ x = nt (lb x) (hb x) false false false

compN : Nat → NT → NT → NT
compN 4 a b = nt (lb a) (hb b) (p2 a) (ps a) (pt b)
compN 3 a b = nt (lb a) (hb b) (p2 a) (ps a ∨ ps b) (ps a ∨ ps b)
compN 2 a b = nt (lb a) (hb b) (p2 a ∨ p2 b) false false
compN 0 a b = nt (lb a) (lb a) false false false
compN _ a b = nt (lb a) (hb b) false false false

-- A k-cell u acting on the left of an n-cell f, and an n-cell f acted
-- on by a k-cell u on the right.
lftN : Nat → Nat → NT → NT → NT
lftN 1 4 u f = nt (lb u) (hb f) (p2 f) (ps f) (pt f)
lftN 2 4 u f = nt (lb u) (hb f) (p2 u ∨ p2 f) (ps f) (pt f)
lftN 3 4 u f = nt (lb u) (hb f) (p2 u) (ps u ∨ ps f) (ps u ∨ pt f)
lftN 1 3 u f = nt (lb u) (hb f) (p2 f) (ps f) (pt f)
lftN 2 3 u f = nt (lb u) (hb f) (p2 u ∨ p2 f) (ps f) (pt f)
lftN 1 2 u f = nt (lb u) (hb f) (p2 f) false false
lftN _ 0 u f = nt (lb u) (lb u) false false false
lftN _ _ u f = nt (lb u) (hb f) false false false

rgtN : Nat → Nat → NT → NT → NT
rgtN 1 4 f u = nt (lb f) (hb u) (p2 f) (ps f) (pt f)
rgtN 2 4 f u = nt (lb f) (hb u) (p2 f ∨ p2 u) (ps f) (pt f)
rgtN 3 4 f u = nt (lb f) (hb u) (p2 f) (ps f ∨ ps u) (pt f ∨ ps u)
rgtN 1 3 f u = nt (lb f) (hb u) (p2 f) (ps f) (pt f)
rgtN 2 3 f u = nt (lb f) (hb u) (p2 f ∨ p2 u) (ps f) (pt f)
rgtN 1 2 f u = nt (lb f) (hb u) (p2 f) false false
rgtN _ 0 f u = nt (lb f) (lb f) false false false
rgtN _ _ f u = nt (lb f) (hb u) false false false

cmpN : CmpOp → NT → NT → NT
cmpN chiO  x y = nt (lb x) (hb y) (p2 x ∨ p2 y) (p2 x ∧ p2 y) (p2 x ∧ p2 y)
cmpN rO    x y = nt (lb x) (hb y) (p2 x ∨ p2 y) (ps x ∨ (p2 x ∧ p2 y)) (ps x ∨ (p2 x ∧ p2 y))
cmpN tO    x y = nt (lb x) (hb y) (p2 x ∨ p2 y) (ps y ∨ (p2 x ∧ p2 y)) (ps y ∨ (p2 x ∧ p2 y))
cmpN iotaO x y = nt (lb x) (hb x) (p2 x ∨ p2 y) (ps x ∨ ps y) (ps x ∨ ps y)
cmpN hO    x y = nt (lb x) (hb y) (p2 x ∨ p2 y) (ps x ∨ ps y ∨ (p2 x ∧ p2 y)) (ps x ∨ ps y ∨ (p2 x ∧ p2 y))

cmpTg : CmpOp → NT → NT → Mon
cmpTg chiO  x y = one
cmpTg rO    x y = if ps x ∧ p2 y then mZ else one
cmpTg tO    x y = if p2 x ∧ ps y then mZ else one
cmpTg iotaO x y = if ps x ∧ ps y then mZ else one
cmpTg hO    x y = if ps x ∧ p2 y then (if ps y then (if lb x then mY else mX) else mZ) else one

------------------------------------------------------------------------
-- Evaluation, in an environment for the variables.

Env : Set
Env = Nat → String → Maybe Val

bind2 : Maybe Val → Maybe Val → (Val → Val → Maybe Val) → Maybe Val
bind2 m m′ f = m >>= λ a → m′ >>= λ b → f a b

kS kT kI : Nat → Val → Maybe Val
kS n a = chk (n ∸ 1) (sfaceN n (fst a) , one)
kT n a = chk (n ∸ 1) (tfaceN n (fst a) , one)
kI n a = chk (suc n) (unitN n (fst a) , one)

kC : Nat → Val → Val → Maybe Val
kC n a b = chk n (compN n (fst a) (fst b) , snd a · snd b)

kL kR : Nat → Nat → Val → Val → Maybe Val
kL k n a b = chk n (lftN k n (fst a) (fst b) , snd b)
kR k n a b = chk n (rgtN k n (fst a) (fst b) , snd a)

kO : CmpOp → Val → Val → Maybe Val
kO o a b = chk (cmpDim o) (cmpN o (fst a) (fst b) , cmpTg o (fst a) (fst b))

module Eval (env : Env) where
  ev : Tm → Maybe Val
  ev (v d x)       = env d x
  ev (sF n x)      = ev x >>= kS n
  ev (tF n x)      = ev x >>= kT n
  ev (idT n x)     = ev x >>= kI n
  ev (comp n x y)  = bind2 (ev x) (ev y) (kC n)
  ev (lft k n u f) = bind2 (ev u) (ev f) (kL k n)
  ev (rgt k n f u) = bind2 (ev f) (ev u) (kR k n)
  ev (cmp o x y)   = bind2 (ev x) (ev y) (kO o)
  -- placeholder: opT (S50(b)) is outside FreeP (degree ≤ 4); undefined here, no reading claimed
  ev (opT _ _ _)   = nothing
open Eval using (ev)

------------------------------------------------------------------------
-- Every value produced by an operation is well formed at the
-- operation's dimension.

private
  tagOK-fix : ∀ d g → T (tagOK d (fixTg d g))
  tagOK-fix 0 g = tt
  tagOK-fix 1 g = tt
  tagOK-fix 2 g = tt
  tagOK-fix 3 g = tt
  tagOK-fix 4 g = tt
  tagOK-fix (suc (suc (suc (suc (suc d))))) g = tt

  if-just : ∀ {A : Set} b {x : A} {y} → (if b then just x else nothing) ≡ just y → T b × (x ≡ y)
  if-just true refl = tt , refl
  if-just false ()

chk-wf : ∀ d a {r} → chk d a ≡ just r → T (wf d r)
chk-wf d a {r} e with wfN d (fst a) in w
chk-wf d a {.(fst a , fixTg d (snd a))} refl | true =
  ∧-intro (subst T (sym w) tt) (tagOK-fix d (snd a))
chk-wf d a () | false

------------------------------------------------------------------------
-- Substitution and the variables that occur.

ev-sub : ∀ env σ t → ev env (sub σ t) ≡ ev (λ _ x → ev env (σ x)) t
ev-sub env σ (v d x)       = refl
ev-sub env σ (sF n x)      rewrite ev-sub env σ x = refl
ev-sub env σ (tF n x)      rewrite ev-sub env σ x = refl
ev-sub env σ (idT n x)     rewrite ev-sub env σ x = refl
ev-sub env σ (comp n x y)  rewrite ev-sub env σ x | ev-sub env σ y = refl
ev-sub env σ (lft k n u f) rewrite ev-sub env σ u | ev-sub env σ f = refl
ev-sub env σ (rgt k n f u) rewrite ev-sub env σ f | ev-sub env σ u = refl
ev-sub env σ (cmp o x y)   rewrite ev-sub env σ x | ev-sub env σ y = refl
ev-sub env σ (opT t x y)   = refl

varsOf : Tm → List String
varsOf (v _ x)       = x ∷ []
varsOf (sF _ x)      = varsOf x
varsOf (tF _ x)      = varsOf x
varsOf (idT _ x)     = varsOf x
varsOf (comp _ x y)  = varsOf x ++ varsOf y
varsOf (lft _ _ x y) = varsOf x ++ varsOf y
varsOf (rgt _ _ x y) = varsOf x ++ varsOf y
varsOf (cmp _ x y)   = varsOf x ++ varsOf y
varsOf (opT _ x y)   = varsOf x ++ varsOf y

Agree : (String → Set) → Env → Env → Set
Agree P env env′ = ∀ {x} → P x → ∀ d → env d x ≡ env′ d x

ev-agree : ∀ env env′ t → Agree (λ x → x ∈L varsOf t) env env′ → ev env t ≡ ev env′ t
ev-agree env env′ (v d x) h = h here d
ev-agree env env′ (sF n x) h rewrite ev-agree env env′ x h = refl
ev-agree env env′ (tF n x) h rewrite ev-agree env env′ x h = refl
ev-agree env env′ (idT n x) h rewrite ev-agree env env′ x h = refl
ev-agree env env′ (comp n x y) h
  rewrite ev-agree env env′ x (λ m → h (∈-++ˡ (varsOf y) m))
        | ev-agree env env′ y (λ m → h (∈-++ʳ (varsOf x) m)) = refl
ev-agree env env′ (lft k n x y) h
  rewrite ev-agree env env′ x (λ m → h (∈-++ˡ (varsOf y) m))
        | ev-agree env env′ y (λ m → h (∈-++ʳ (varsOf x) m)) = refl
ev-agree env env′ (rgt k n x y) h
  rewrite ev-agree env env′ x (λ m → h (∈-++ˡ (varsOf y) m))
        | ev-agree env env′ y (λ m → h (∈-++ʳ (varsOf x) m)) = refl
ev-agree env env′ (cmp o x y) h
  rewrite ev-agree env env′ x (λ m → h (∈-++ˡ (varsOf y) m))
        | ev-agree env env′ y (λ m → h (∈-++ʳ (varsOf x) m)) = refl
ev-agree env env′ (opT t x y) h = refl

------------------------------------------------------------------------
-- Erasing the tag. Nothing but the tag reads a tag.

erase : Val → Val
erase a = fst a , one

eraseM : Maybe Val → Maybe Val
eraseM = mapM erase

private
  fixE : Nat → NT → Maybe Val
  fixE d x = mapM (λ y → y , one) (chkNT d x)

  erase-map : ∀ (g : Mon) (m : Maybe NT) → eraseM (mapM (λ y → y , g) m) ≡ mapM (λ y → y , one) m
  erase-map g nothing  = refl
  erase-map g (just _) = refl

  chk-erase : ∀ d x g → eraseM (chk d (x , g)) ≡ fixE d x
  chk-erase d x g = erase-map (fixTg d g) (chkNT d x)

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  fst-erase : ∀ {a b : Val} → just (erase a) ≡ just (erase b) → fst a ≡ fst b
  fst-erase e = cong fst (just-inj e)

  bind-erase : ∀ (m m′ : Maybe Val) (k k′ : Val → Maybe Val) →
               (∀ a a′ → fst a ≡ fst a′ → eraseM (k a) ≡ eraseM (k′ a′)) →
               eraseM m ≡ eraseM m′ → eraseM (m >>= k) ≡ eraseM (m′ >>= k′)
  bind-erase nothing  nothing   k k′ h e = refl
  bind-erase (just a) (just a′) k k′ h e = h a a′ (fst-erase {a} {a′} e)
  bind-erase nothing  (just b)  k k′ h ()
  bind-erase (just b) nothing   k k′ h ()

  bind2-erase : ∀ (m m′ n n′ : Maybe Val) (f : Val → Val → Maybe Val) →
                (∀ a a′ b b′ → fst a ≡ fst a′ → fst b ≡ fst b′ → eraseM (f a b) ≡ eraseM (f a′ b′)) →
                eraseM m ≡ eraseM m′ → eraseM n ≡ eraseM n′ →
                eraseM (bind2 m n f) ≡ eraseM (bind2 m′ n′ f)
  bind2-erase m m′ n n′ f h e₁ e₂ =
    bind-erase m m′ (λ a → n >>= λ b → f a b) (λ a′ → n′ >>= λ b → f a′ b)
      (λ a a′ ea → bind-erase n n′ (f a) (f a′) (λ b b′ eb → h a a′ b b′ ea eb) e₂)
      e₁

  unary : ∀ d (F : NT → NT) → ∀ (a a′ : Val) → fst a ≡ fst a′ →
          eraseM (chk d (F (fst a) , one)) ≡ eraseM (chk d (F (fst a′) , one))
  unary d F a a′ e rewrite e = refl

  binary : ∀ d (F : NT → NT → NT) (G : Val → Val → Mon) → ∀ (a a′ b b′ : Val) → fst a ≡ fst a′ → fst b ≡ fst b′ →
           eraseM (chk d (F (fst a) (fst b) , G a b)) ≡ eraseM (chk d (F (fst a′) (fst b′) , G a′ b′))
  binary d F G a a′ b b′ e₁ e₂ =
    trans (chk-erase d _ (G a b))
      (trans (cong₂ (λ x y → fixE d (F x y)) e₁ e₂) (sym (chk-erase d _ (G a′ b′))))

erase-ev : ∀ env env′ → (∀ d x → eraseM (env d x) ≡ eraseM (env′ d x)) →
           ∀ t → eraseM (ev env t) ≡ eraseM (ev env′ t)
erase-ev env env′ h (v d x) = h d x
erase-ev env env′ h (sF n x) =
  bind-erase (ev env x) (ev env′ x) (kS n) (kS n) (unary (n ∸ 1) (sfaceN n)) (erase-ev env env′ h x)
erase-ev env env′ h (tF n x) =
  bind-erase (ev env x) (ev env′ x) (kT n) (kT n) (unary (n ∸ 1) (tfaceN n)) (erase-ev env env′ h x)
erase-ev env env′ h (idT n x) =
  bind-erase (ev env x) (ev env′ x) (kI n) (kI n) (unary (suc n) (unitN n)) (erase-ev env env′ h x)
erase-ev env env′ h (comp n x y) =
  bind2-erase (ev env x) (ev env′ x) (ev env y) (ev env′ y) (kC n)
    (binary n (compN n) (λ a b → snd a · snd b)) (erase-ev env env′ h x) (erase-ev env env′ h y)
erase-ev env env′ h (lft k n x y) =
  bind2-erase (ev env x) (ev env′ x) (ev env y) (ev env′ y) (kL k n)
    (binary n (lftN k n) (λ a b → snd b)) (erase-ev env env′ h x) (erase-ev env env′ h y)
erase-ev env env′ h (rgt k n x y) =
  bind2-erase (ev env x) (ev env′ x) (ev env y) (ev env′ y) (kR k n)
    (binary n (rgtN k n) (λ a b → snd a)) (erase-ev env env′ h x) (erase-ev env env′ h y)
erase-ev env env′ h (cmp o x y) =
  bind2-erase (ev env x) (ev env′ x) (ev env y) (ev env′ y) (kO o)
    (binary (cmpDim o) (cmpN o) (λ a b → cmpTg o (fst a) (fst b))) (erase-ev env env′ h x) (erase-ev env env′ h y)
erase-ev env env′ h (opT t x y) = refl

------------------------------------------------------------------------
-- Terms whose tag is read from the tags of their variables alone.

pure : Tm → Bool
pure (v _ _)       = true
pure (sF _ _)      = true
pure (tF _ _)      = true
pure (idT _ _)     = true
pure (comp _ x y)  = pure x ∧ pure y
pure (lft _ _ _ f) = pure f
pure (rgt _ _ f _) = pure f
pure (cmp chiO _ _) = true
pure (cmp _ _ _)   = false
pure (opT _ _ _)   = false

tagOnly : (String → Mon) → Tm → Mon
tagOnly θ (v _ x)       = θ x
tagOnly θ (sF _ _)      = one
tagOnly θ (tF _ _)      = one
tagOnly θ (idT _ _)     = one
tagOnly θ (comp n x y)  = fixTg n (tagOnly θ x · tagOnly θ y)
tagOnly θ (lft _ n _ f) = fixTg n (tagOnly θ f)
tagOnly θ (rgt _ n f _) = fixTg n (tagOnly θ f)
tagOnly θ (cmp _ _ _)   = one
tagOnly θ (opT _ _ _)   = one

tgM : Maybe Val → Mon
tgM nothing  = one
tgM (just a) = snd a

private
  chk-tag : ∀ d a {r} → chk d a ≡ just r → snd r ≡ fixTg d (snd a)
  chk-tag d a e with wfN d (fst a)
  chk-tag d a refl | true = refl
  chk-tag d a () | false

  bind-just : ∀ (m : Maybe Val) (k : Val → Maybe Val) {r} → (m >>= k) ≡ just r →
              Σ Val λ a → (m ≡ just a) × (k a ≡ just r)
  bind-just (just a) k e = a , refl , e

  bind2-just : ∀ (m n : Maybe Val) (f : Val → Val → Maybe Val) {r} → bind2 m n f ≡ just r →
               Σ Val λ a → Σ Val λ b → (m ≡ just a) × (n ≡ just b) × (f a b ≡ just r)
  bind2-just m n f e with bind-just m _ e
  ... | a , ea , e′ with bind-just n _ e′
  ...   | b , eb , e″ = a , b , ea , eb , e″

  fixTg-one : ∀ d → fixTg d one ≡ one
  fixTg-one 0 = refl
  fixTg-one 1 = refl
  fixTg-one 2 = refl
  fixTg-one 3 = refl
  fixTg-one 4 = refl
  fixTg-one (suc (suc (suc (suc (suc d))))) = refl

pure-tag : ∀ env θ → (∀ d x {r} → env d x ≡ just r → snd r ≡ θ x) →
           ∀ t {r} → T (pure t) → ev env t ≡ just r → snd r ≡ tagOnly θ t
pure-tag env θ hθ (v d x) p e = hθ d x e
pure-tag env θ hθ (sF n x) p e with bind-just (ev env x) (kS n) e
... | a , _ , e′ = trans (chk-tag (n ∸ 1) _ e′) (fixTg-one (n ∸ 1))
pure-tag env θ hθ (tF n x) p e with bind-just (ev env x) (kT n) e
... | a , _ , e′ = trans (chk-tag (n ∸ 1) _ e′) (fixTg-one (n ∸ 1))
pure-tag env θ hθ (idT n x) p e with bind-just (ev env x) (kI n) e
... | a , _ , e′ = trans (chk-tag (suc n) _ e′) (fixTg-one (suc n))
pure-tag env θ hθ (comp n x y) p e with bind2-just (ev env x) (ev env y) (kC n) e
... | a , b , ea , eb , e′ =
  trans (chk-tag n _ e′)
    (cong₂ (λ g h → fixTg n (g · h)) (pure-tag env θ hθ x (∧-fst p) ea) (pure-tag env θ hθ y (∧-snd {pure x} p) eb))
pure-tag env θ hθ (lft k n u f) p e with bind2-just (ev env u) (ev env f) (kL k n) e
... | a , b , ea , eb , e′ = trans (chk-tag n _ e′) (cong (fixTg n) (pure-tag env θ hθ f p eb))
pure-tag env θ hθ (rgt k n f u) p e with bind2-just (ev env f) (ev env u) (kR k n) e
... | a , b , ea , eb , e′ = trans (chk-tag n _ e′) (cong (fixTg n) (pure-tag env θ hθ f p ea))
pure-tag env θ hθ (cmp chiO x y) p e with bind2-just (ev env x) (ev env y) (kO chiO) e
... | a , b , ea , eb , e′ = chk-tag 3 (cmpN chiO (fst a) (fst b) , one) e′
pure-tag env θ hθ (cmp rO x y) () e
pure-tag env θ hθ (cmp tO x y) () e
pure-tag env θ hθ (cmp iotaO x y) () e
pure-tag env θ hθ (cmp hO x y) () e
pure-tag env θ hθ (opT t x y) () e

private
  tag-agree : ∀ θ θ′ t → (∀ {x} → x ∈L varsOf t → θ x ≡ θ′ x) → tagOnly θ t ≡ tagOnly θ′ t
  tag-agree θ θ′ (v _ x) h = h here
  tag-agree θ θ′ (sF _ _) h = refl
  tag-agree θ θ′ (tF _ _) h = refl
  tag-agree θ θ′ (idT _ _) h = refl
  tag-agree θ θ′ (comp n x y) h =
    cong₂ (λ g k → fixTg n (g · k)) (tag-agree θ θ′ x (λ m → h (∈-++ˡ (varsOf y) m)))
                                    (tag-agree θ θ′ y (λ m → h (∈-++ʳ (varsOf x) m)))
  tag-agree θ θ′ (lft _ n u f) h = cong (fixTg n) (tag-agree θ θ′ f (λ m → h (∈-++ʳ (varsOf u) m)))
  tag-agree θ θ′ (rgt _ n f u) h = cong (fixTg n) (tag-agree θ θ′ f (λ m → h (∈-++ˡ (varsOf u) m)))
  tag-agree θ θ′ (cmp _ _ _) h = refl
  tag-agree θ θ′ (opT _ _ _) h = refl

------------------------------------------------------------------------
-- Well-formedness of every value.

ev-wf : ∀ env → (∀ d x r → env d x ≡ just r → T (wf d r)) →
        ∀ t r → ev env t ≡ just r → T (wf (dim t) r)
ev-wf env h (v d x) r e = h d x r e
ev-wf env h (sF n x) r e with bind-just (ev env x) (kS n) e
... | a , _ , e′ = chk-wf (n ∸ 1) _ e′
ev-wf env h (tF n x) r e with bind-just (ev env x) (kT n) e
... | a , _ , e′ = chk-wf (n ∸ 1) _ e′
ev-wf env h (idT n x) r e with bind-just (ev env x) (kI n) e
... | a , _ , e′ = chk-wf (suc n) _ e′
ev-wf env h (comp n x y) r e with bind2-just (ev env x) (ev env y) (kC n) e
... | a , b , _ , _ , e′ = chk-wf n _ e′
ev-wf env h (lft k n x y) r e with bind2-just (ev env x) (ev env y) (kL k n) e
... | a , b , _ , _ , e′ = chk-wf n _ e′
ev-wf env h (rgt k n x y) r e with bind2-just (ev env x) (ev env y) (kR k n) e
... | a , b , _ , _ , e′ = chk-wf n _ e′
ev-wf env h (cmp o x y) r e with bind2-just (ev env x) (ev env y) (kO o) e
... | a , b , _ , _ , e′ = chk-wf (cmpDim o) _ e′
ev-wf env h (opT t x y) r ()

------------------------------------------------------------------------
-- Finite lists of values.

bools : List Bool
bools = true ∷ false ∷ []

allMon : List Mon
allMon = one ∷ mX ∷ mY ∷ mZ ∷ []

bindL : ∀ {A B : Set} → List A → (A → List B) → List B
bindL xs f = concatK (mapK f xs)

private
  ∈-bindL : ∀ {A B : Set} (f : A → List B) {x y xs} → x ∈L xs → y ∈L f x → y ∈L bindL xs f
  ∈-bindL f {xs = xs} xm ym = ∈-concat⁺ (mapK f xs) ym (∈-map⁺ f xm)

  bool∈ : ∀ b → b ∈L bools
  bool∈ true  = here
  bool∈ false = there here

  mon∈ : ∀ g → g ∈L allMon
  mon∈ one = here
  mon∈ mX  = there here
  mon∈ mY  = there (there here)
  mon∈ mZ  = there (there (there here))

  ∈-filter : ∀ {A : Set} (p : A → Bool) {x} xs → T (p x) → x ∈L xs → x ∈L filter p xs
  ∈-filter p (y ∷ ys) t m with p y in e
  ∈-filter p (y ∷ ys) t here      | true  = here
  ∈-filter p (y ∷ ys) t (there m) | true  = there (∈-filter p ys t m)
  ∈-filter p (y ∷ ys) t here      | false = ⊥-elim (subst T e t)
  ∈-filter p (y ∷ ys) t (there m) | false = ∈-filter p ys t m

lay5 : Bool → Bool → Bool → Bool → List NT
lay5 a b c d = mapK (nt a b c d) bools
lay4 : Bool → Bool → Bool → List NT
lay4 a b c = bindL bools (lay5 a b c)
lay3 : Bool → Bool → List NT
lay3 a b = bindL bools (lay4 a b)
lay2 : Bool → List NT
lay2 a = bindL bools (lay3 a)

allNT : List NT
allNT = bindL bools lay2

private
  nt∈ : ∀ x → x ∈L allNT
  nt∈ (nt a b c d e) =
    ∈-bindL lay2 (bool∈ a) (∈-bindL (lay3 a) (bool∈ b) (∈-bindL (lay4 a b) (bool∈ c)
      (∈-bindL (lay5 a b c) (bool∈ d) (∈-map⁺ (nt a b c d) (bool∈ e)))))

nt0 : NT
nt0 = nt false false false false false

-- The well-formed values of dimension d; the same with tags erased;
-- the possible tags alone.
withTags : NT → List Val
withTags x = mapK (λ g → x , g) allMon

wfList eList tList : Nat → List Val
wfList d = filter (wf d) (bindL allNT withTags)
eList d  = filter (wf d) (mapK (λ x → x , one) allNT)
tList d  = if d ==ℕ 4 then mapK (λ g → nt0 , g) allMon else ((nt0 , one) ∷ [])

private
  tagOK-one : ∀ d → T (tagOK d one)
  tagOK-one 0 = tt
  tagOK-one 1 = tt
  tagOK-one 2 = tt
  tagOK-one 3 = tt
  tagOK-one 4 = tt
  tagOK-one (suc (suc (suc (suc (suc d))))) = tt

  tagOK-not4 : ∀ d g → T (tagOK d g) → (d ==ℕ 4) ≡ false → g ≡ one
  tagOK-not4 0 one _ _ = refl
  tagOK-not4 1 one _ _ = refl
  tagOK-not4 2 one _ _ = refl
  tagOK-not4 3 one _ _ = refl
  tagOK-not4 4 g _ ()
  tagOK-not4 (suc (suc (suc (suc (suc d))))) one _ _ = refl

  wf∈ : ∀ d a → T (wf d a) → a ∈L wfList d
  wf∈ d (x , g) t = ∈-filter (wf d) (bindL allNT withTags) t (∈-bindL withTags (nt∈ x) (∈-map⁺ (λ g → x , g) (mon∈ g)))

  erase∈ : ∀ d a → T (wf d a) → erase a ∈L eList d
  erase∈ d (x , g) t =
    ∈-filter (wf d) (mapK (λ x → x , one) allNT) (∧-intro (∧-fst t) (tagOK-one d)) (∈-map⁺ (λ x → x , one) (nt∈ x))

  tag∈ : ∀ d a → T (wf d a) → (nt0 , snd a) ∈L tList d
  tag∈ d (x , g) t with d ==ℕ 4 in e
  ... | true  = ∈-map⁺ (λ g → nt0 , g) (mon∈ g)
  ... | false rewrite tagOK-not4 d g (∧-snd {wfN d x} t) e = here

------------------------------------------------------------------------
-- Assignments of values to the variables of a schema.

Asg : Set
Asg = List (String × Val)

lookupA : Asg → String → Maybe Val
lookupA []             x = nothing
lookupA ((y , a) ∷ as) x with x ≟Str y
... | yes _ = just a
... | no _  = lookupA as x

envOf : Asg → Env
envOf as _ x = lookupA as x

evA : Asg → Tm → Maybe Val
evA as = ev (envOf as)

extendA : Tm → List Asg → Val → List Asg
extendA a rests w = mapK (λ rest → (varName a , w) ∷ rest) rests

asgs : (Nat → List Val) → List Tm → List Asg
asgs L []       = [] ∷ []
asgs L (a ∷ as) = bindL (L (dim a)) (extendA a (asgs L as))

asgOf : List Tm → (String → Val) → Asg
asgOf vs f = mapK (λ a → varName a , f (varName a)) vs

names : List Tm → List String
names = mapK varName

private
  asgOf∈ : ∀ L vs f → (∀ {a} → a ∈L vs → f (varName a) ∈L L (dim a)) → asgOf vs f ∈L asgs L vs
  asgOf∈ L []       f h = here
  asgOf∈ L (a ∷ vs) f h =
    ∈-bindL (extendA a (asgs L vs)) (h here) (∈-map⁺ (λ rest → (varName a , f (varName a)) ∷ rest) (asgOf∈ L vs f (λ m → h (there m))))

  lookup-asgOf : ∀ vs f {x} → x ∈L names vs → lookupA (asgOf vs f) x ≡ just (f x)
  lookup-asgOf (a ∷ vs) f {x} m with x ≟Str varName a
  ... | yes refl = refl
  ... | no ne with m
  ...   | here     = ⊥-elim (ne refl)
  ...   | there m′ = lookup-asgOf vs f m′

------------------------------------------------------------------------
-- The checks.

memStr : String → List String → Bool
memStr x []       = false
memStr x (y ∷ ys) = isYes (x ≟Str y) ∨ memStr x ys

subNames : List String → List String → Bool
subNames xs ys = all (λ x → memStr x ys) xs

guardVars : List Guard → List String
guardVars []             = []
guardVars ((l , r) ∷ gs) = varsOf l ++ varsOf r ++ guardVars gs

holds : (Maybe Val → Maybe Val) → Asg → List Guard → Bool
holds E as []             = true
holds E as ((l , r) ∷ gs) = eqMV (E (evA as l)) (E (evA as r)) ∧ holds E as gs

idM : Maybe Val → Maybe Val
idM m = m

varsOK : List Tm → List Guard → Tm → Tm → Bool
varsOK vs gs l r = subNames (varsOf l ++ varsOf r ++ guardVars gs) (names vs)

pF pE : List Guard → Tm → Tm → Asg → Bool
pF gs l r as = not (holds idM as gs) ∨ eqMV (evA as l) (evA as r)
pE gs l r as = not (holds eraseM as gs) ∨ eqMV (eraseM (evA as l)) (eraseM (evA as r))

pT : Tm → Tm → Asg → Bool
pT l r as = eqMon (tagOnly (λ x → tgM (lookupA as x)) l) (tagOnly (λ x → tgM (lookupA as x)) r)

pD : List Guard → Tm → Asg → Bool
pD gs t as = not (holds eraseM as gs) ∨ is-just (evA as t)

checkFull checkErased : List Tm → List Guard → Tm → Tm → Bool
checkFull vs gs l r   = all (pF gs l r) (asgs wfList vs)
checkErased vs gs l r = all (pE gs l r) (asgs eList vs)

checkTag : List Tm → Tm → Tm → Bool
checkTag vs l r = all (pT l r) (asgs tList vs)

checkDef : List Tm → List Guard → Tm → Bool
checkDef vs gs t = all (pD gs t) (asgs eList vs)

okEq : List Tm → List Guard → Tm → Tm → Bool
okEq vs gs l r =
  varsOK vs gs l r ∧ checkErased vs gs l r ∧
  (if pure l ∧ pure r then checkTag vs l r else checkFull vs gs l r)

okSchema : Schema → Bool
okSchema e = okEq (Schema.vars e) (Schema.guards e) (Schema.lhs e) (Schema.rhs e)

okOp : OpSpec → Bool
okOp o = okEq as gs (sF (dim ap) ap) (OpSpec.srcO o) ∧ okEq as gs (tF (dim ap) ap) (OpSpec.tgtO o) ∧
         subNames (varsOf ap) (names as) ∧ checkDef as gs ap
  where as = OpSpec.args o ; gs = OpSpec.guardsO o ; ap = OpSpec.applied o

-- Which schemas fail (for diagnosis). An empty list of failures is the
-- check (`failing-ok`); Agda decides `failing es ≡ []` by `refl` much
-- faster than `T (all okSchema es)` by `tt`.
failG : ∀ {A : Set} → (A → Bool) → (A → String) → List A → List String
failG p nm []       = []
failG p nm (x ∷ xs) = if p x then failG p nm xs else (nm x ∷ failG p nm xs)

failG-ok : ∀ {A : Set} (p : A → Bool) (nm : A → String) xs → failG p nm xs ≡ [] → T (all p xs)
failG-ok p nm []       _ = tt
failG-ok p nm (x ∷ xs) h with p x
... | true  = failG-ok p nm xs h
... | false with h
...   | ()

failing : List Schema → List String
failing = failG okSchema Schema.name

failingOps : List OpSpec → List String
failingOps = failG okOp OpSpec.opName

failing-ok : ∀ es → failing es ≡ [] → T (all okSchema es)
failing-ok = failG-ok okSchema Schema.name

failingOps-ok : ∀ os → failingOps os ≡ [] → T (all okOp os)
failingOps-ok = failG-ok okOp OpSpec.opName

------------------------------------------------------------------------
-- Soundness of the checks.

private
  all-∈ : ∀ {A : Set} (p : A → Bool) {x} xs → T (all p xs) → x ∈L xs → T (p x)
  all-∈ p (x ∷ xs) t here      = ∧-fst t
  all-∈ p (x ∷ xs) t (there m) = all-∈ p xs (∧-snd {p x} t) m

  imp : ∀ b c → T (not b ∨ c) → T b → T c
  imp true c t _ = t

  memStr-sound : ∀ x ys → T (memStr x ys) → x ∈L ys
  memStr-sound x (y ∷ ys) t with x ≟Str y
  ... | yes refl = here
  ... | no _     = there (memStr-sound x ys t)

  subNames-sound : ∀ xs ys → T (subNames xs ys) → ∀ {x} → x ∈L xs → x ∈L ys
  subNames-sound (x ∷ xs) ys t here      = memStr-sound x ys (∧-fst t)
  subNames-sound (x ∷ xs) ys t (there m) = subNames-sound xs ys (∧-snd {memStr x ys} t) m

  ∧-l : ∀ a b → T (a ∧ b) → T a
  ∧-l a b = ∧-fst
  ∧-r : ∀ a b → T (a ∧ b) → T b
  ∧-r a b = ∧-snd {a}

  -- The variables of the two sides and of the guards are declared.
  vars-l : ∀ vs gs l r → T (varsOK vs gs l r) → ∀ {x} → x ∈L varsOf l → x ∈L names vs
  vars-l vs gs l r t m = subNames-sound _ (names vs) t (∈-++ˡ _ m)
  vars-r : ∀ vs gs l r → T (varsOK vs gs l r) → ∀ {x} → x ∈L varsOf r → x ∈L names vs
  vars-r vs gs l r t m = subNames-sound _ (names vs) t (∈-++ʳ (varsOf l) (∈-++ˡ _ m))

  guard-vars : ∀ gs {g} → g ∈L gs → ∀ {x} → (x ∈L varsOf (fst g)) ⊎ (x ∈L varsOf (snd g)) →
               x ∈L guardVars gs
  guard-vars ((l , r) ∷ gs) here (inj₁ m) = ∈-++ˡ _ m
  guard-vars ((l , r) ∷ gs) here (inj₂ m) = ∈-++ʳ (varsOf l) (∈-++ˡ _ m)
  guard-vars ((l , r) ∷ gs) (there k) m = ∈-++ʳ (varsOf l) (∈-++ʳ (varsOf r) (guard-vars gs k m))

  vars-g : ∀ vs gs l r → T (varsOK vs gs l r) → ∀ {g} → g ∈L gs →
           ∀ {x} → (x ∈L varsOf (fst g)) ⊎ (x ∈L varsOf (snd g)) → x ∈L names vs
  vars-g vs gs l r t k m =
    subNames-sound _ (names vs) t (∈-++ʳ (varsOf l) (∈-++ʳ (varsOf r) (guard-vars gs k m)))

  holds-intro : ∀ E as gs → (∀ {g} → g ∈L gs → E (evA as (fst g)) ≡ E (evA as (snd g))) →
                T (holds E as gs)
  holds-intro E as [] h = tt
  holds-intro E as ((l , r) ∷ gs) h =
    ∧-intro (subst (λ m → T (eqMV (E (evA as l)) m)) (h here) (eqMV-refl (E (evA as l))))
            (holds-intro E as gs (λ k → h (there k)))

  fromM : Maybe Val → Val
  fromM nothing  = nt0 , one
  fromM (just a) = a

  just-from : ∀ m → T (is-just m) → m ≡ just (fromM m)
  just-from (just a) _ = refl

  erase-idem : ∀ m → eraseM m ≡ eraseM (eraseM m)
  erase-idem nothing  = refl
  erase-idem (just a) = refl

  is-just-erase : ∀ m → is-just (eraseM m) ≡ is-just m
  is-just-erase nothing  = refl
  is-just-erase (just a) = refl

  join-tag : ∀ (m m′ : Maybe Val) → eraseM m ≡ eraseM m′ →
             (∀ a b → m ≡ just a → m′ ≡ just b → snd a ≡ snd b) → m ≡ m′
  join-tag nothing  nothing  e h = refl
  join-tag (just a) (just b) e h = cong just (cong₂ _,_ (fst-erase {a} {b} e) (h a b refl refl))
  join-tag nothing  (just b) () h
  join-tag (just a) nothing  () h

-- The situation of an instance: an environment whose values are well
-- formed, a substitution, the declared variables and guards.
module Instance (env : Env) (env-wf : ∀ d x r → env d x ≡ just r → T (wf d r))
                (σ : Sub) (vs : List Tm) (gs : List Guard)
                (defd : ∀ {a} → a ∈L vs → T (is-just (ev env (σ (varName a)))))
                (dims : ∀ {a} → a ∈L vs → dim (σ (varName a)) ≡ dim a)
                (grd  : ∀ {g} → g ∈L gs → ev env (sub σ (fst g)) ≡ ev env (sub σ (snd g))) where

  envσ : Env
  envσ _ x = ev env (σ x)

  f : String → Val
  f x = fromM (ev env (σ x))

  decl : ∀ {x} → x ∈L names vs → ev env (σ x) ≡ just (f x)
  decl {x} m with ∈-map⁻ varName vs m
  ... | a , ma , refl = just-from _ (defd ma)

  wf-f : ∀ {a} → a ∈L vs → T (wf (dim a) (f (varName a)))
  wf-f {a} ma = subst (λ d → T (wf d (f (varName a)))) (dims ma)
                  (ev-wf env env-wf (σ (varName a)) _ (decl (∈-map⁺ varName ma)))

  -- Full assignment.
  A : Asg
  A = asgOf vs f

  A∈ : A ∈L asgs wfList vs
  A∈ = asgOf∈ wfList vs f (λ {a} ma → wf∈ (dim a) (f (varName a)) (wf-f ma))

  agreeA : Agree (λ x → x ∈L names vs) envσ (envOf A)
  agreeA m d = trans (decl m) (sym (lookup-asgOf vs f m))

  viaA : ∀ t → (∀ {x} → x ∈L varsOf t → x ∈L names vs) → ev env (sub σ t) ≡ evA A t
  viaA t h = trans (ev-sub env σ t) (ev-agree envσ (envOf A) t (λ m → agreeA (h m)))

  -- Erased assignment.
  AE : Asg
  AE = asgOf vs (λ x → erase (f x))

  AE∈ : AE ∈L asgs eList vs
  AE∈ = asgOf∈ eList vs (λ x → erase (f x)) (λ {a} ma → erase∈ (dim a) (f (varName a)) (wf-f ma))

  viaAE : ∀ t → (∀ {x} → x ∈L varsOf t → x ∈L names vs) → eraseM (ev env (sub σ t)) ≡ eraseM (evA AE t)
  viaAE t h =
    trans (cong eraseM (ev-sub env σ t))
      (trans (erase-ev envσ (λ d x → eraseM (envσ d x)) (λ d x → erase-idem (envσ d x)) t)
        (cong eraseM (ev-agree (λ d x → eraseM (envσ d x)) (envOf AE) t
          (λ m d → trans (cong eraseM (decl (h m))) (sym (lookup-asgOf vs (λ x → erase (f x)) (h m)))))))

  -- Tag assignment.
  AT : Asg
  AT = asgOf vs (λ x → nt0 , snd (f x))

  AT∈ : AT ∈L asgs tList vs
  AT∈ = asgOf∈ tList vs (λ x → nt0 , snd (f x)) (λ {a} ma → tag∈ (dim a) (f (varName a)) (wf-f ma))

  tagAT : ∀ t → T (pure t) → (∀ {x} → x ∈L varsOf t → x ∈L names vs) →
          ∀ r → ev env (sub σ t) ≡ just r → snd r ≡ tagOnly (λ x → tgM (lookupA AT x)) t
  tagAT t p h r e =
    trans (pure-tag envσ (λ x → tgM (ev env (σ x))) (λ d x e′ → cong tgM (sym e′)) t p
             (trans (sym (ev-sub env σ t)) e))
      (tag-agree _ _ t (λ m → trans (cong tgM (decl (h m)))
                                    (sym (cong tgM (lookup-asgOf vs (λ x → nt0 , snd (f x)) (h m))))))

  module Sound (l r : Tm) (ok : T (okEq vs gs l r)) where
    vok : T (varsOK vs gs l r)
    vok = ∧-fst ok

    rest : T (checkErased vs gs l r ∧ (if pure l ∧ pure r then checkTag vs l r else checkFull vs gs l r))
    rest = ∧-snd {varsOK vs gs l r} ok

    gl : ∀ {g} → g ∈L gs → ∀ {x} → x ∈L varsOf (fst g) → x ∈L names vs
    gr : ∀ {g} → g ∈L gs → ∀ {x} → x ∈L varsOf (snd g) → x ∈L names vs
    gl k m = vars-g vs gs l r vok k (inj₁ m)
    gr k m = vars-g vs gs l r vok k (inj₂ m)

    erased : eraseM (ev env (sub σ l)) ≡ eraseM (ev env (sub σ r))
    erased =
      trans (viaAE l (vars-l vs gs l r vok))
        (trans (eqMV-sound (eraseM (evA AE l)) (eraseM (evA AE r))
                 (imp (holds eraseM AE gs) (eqMV (eraseM (evA AE l)) (eraseM (evA AE r)))
                   (all-∈ (pE gs l r) (asgs eList vs) (∧-fst rest) AE∈)
                   (holds-intro eraseM AE gs (λ {g} k →
                      trans (sym (viaAE (fst g) (gl k)))
                        (trans (cong eraseM (grd k)) (viaAE (snd g) (gr k)))))))
               (sym (viaAE r (vars-r vs gs l r vok))))

    pl : ∀ b → (pure l ∧ pure r) ≡ b → T b → T (pure l)
    pl true pq _ = ∧-fst (subst T (sym pq) tt)
    pr : ∀ b → (pure l ∧ pure r) ≡ b → T b → T (pure r)
    pr true pq _ = ∧-snd {pure l} (subst T (sym pq) tt)

    go : ∀ b → (pure l ∧ pure r) ≡ b → T (if b then checkTag vs l r else checkFull vs gs l r) →
         ev env (sub σ l) ≡ ev env (sub σ r)
    go true pq t =
      join-tag (ev env (sub σ l)) (ev env (sub σ r)) erased λ a b ea eb →
        trans (tagAT l (pl true pq tt) (vars-l vs gs l r vok) a ea)
          (trans (eqMon-sound (tagOnly (λ x → tgM (lookupA AT x)) l) (tagOnly (λ x → tgM (lookupA AT x)) r)
                   (all-∈ (pT l r) (asgs tList vs) t AT∈))
                 (sym (tagAT r (pr true pq tt) (vars-r vs gs l r vok) b eb)))
    go false pq t =
      trans (viaA l (vars-l vs gs l r vok))
        (trans (eqMV-sound (evA A l) (evA A r)
                 (imp (holds idM A gs) (eqMV (evA A l) (evA A r))
                   (all-∈ (pF gs l r) (asgs wfList vs) t A∈)
                   (holds-intro idM A gs (λ {g} k →
                      trans (sym (viaA (fst g) (gl k)))
                        (trans (grd k) (viaA (snd g) (gr k)))))))
               (sym (viaA r (vars-r vs gs l r vok))))

    sound : ev env (sub σ l) ≡ ev env (sub σ r)
    sound = go (pure l ∧ pure r) refl (∧-snd {checkErased vs gs l r} rest)

  defined : ∀ t → T (checkDef vs gs t) → (∀ {x} → x ∈L varsOf t → x ∈L names vs) →
            (∀ {g} → g ∈L gs → ∀ {x} → (x ∈L varsOf (fst g)) ⊎ (x ∈L varsOf (snd g)) → x ∈L names vs) →
            T (is-just (ev env (sub σ t)))
  defined t ok ht hg =
    subst T (trans (sym (cong is-just (viaAE t ht))) (is-just-erase (ev env (sub σ t))))
      (subst T (sym (is-just-erase (evA AE t)))
        (imp (holds eraseM AE gs) (is-just (evA AE t)) (all-∈ (pD gs t) (asgs eList vs) ok AE∈)
          (holds-intro eraseM AE gs (λ {g} k →
             trans (sym (viaAE (fst g) (λ m → hg k (inj₁ m))))
               (trans (cong eraseM (grd k)) (viaAE (snd g) (λ m → hg k (inj₂ m))))))))

------------------------------------------------------------------------
-- Generators, and the model.

open Gen

genFaces : Env → Gen → Nat → Bool
genFaces env g zero    = true
genFaces env g (suc n) =
  eqMV (ev env (sF (suc n) (v (suc n) (gname g)))) (ev env (v n (gsrc g))) ∧
  eqMV (ev env (tF (suc n) (v (suc n) (gname g)))) (ev env (v n (gtgt g)))

genOK : Env → Gen → Bool
genOK env g = is-just (ev env (v (gdim g) (gname g))) ∧ genFaces env g (gdim g)

-- The environment of a pasting diagram: a value for each generator name,
-- accepted at a dimension only if well formed there.
envFrom : (String → Maybe Val) → Env
envFrom ρ d x = ρ x >>= λ a → if wf d a then just a else nothing

envFrom-wf : ∀ ρ d x r → envFrom ρ d x ≡ just r → T (wf d r)
envFrom-wf ρ d x r e with ρ x
envFrom-wf ρ d x r () | nothing
envFrom-wf ρ d x r e  | just a with wf d a in w
envFrom-wf ρ d x r refl | just a | true  = subst T (sym w) tt
envFrom-wf ρ d x r ()   | just a | false

private
  pFace : Nat → Val → Bool
  pFace n a = is-just (kS (suc n) a) ∧ is-just (kT (suc n) a)

  face-def : ∀ n a → T (wf (suc n) a) → T (pFace n a)
  face-def 0 a t = all-∈ (pFace 0) (wfList 1) tt (wf∈ 1 a t)
  face-def 1 a t = all-∈ (pFace 1) (wfList 2) tt (wf∈ 2 a t)
  face-def 2 a t = all-∈ (pFace 2) (wfList 3) tt (wf∈ 3 a t)
  face-def 3 a t = all-∈ (pFace 3) (wfList 4) tt (wf∈ 4 a t)
  face-def (suc (suc (suc (suc n)))) a ()

agree-names : ∀ (evf : Tm → Maybe Val) (as : List Tm) (σ τ : Sub) →
              (∀ {a} → a ∈L as → evf (σ (varName a)) ≡ evf (τ (varName a))) →
              ∀ {x} → x ∈L names as → evf (σ x) ≡ evf (τ x)
agree-names evf as σ τ pw mx with ∈-map⁻ varName as mx
... | a , ma , refl = pw ma

module ModelJ (ops : List OpSpec) (eqs : List Schema) (gens : List Gen)
              (ρ : String → Maybe Val)
              (ops-fail : failingOps ops ≡ [])
              (eqs-fail : failing eqs ≡ [])
              (gens-ok : T (all (genOK (envFrom ρ)) gens)) where
  open Models ops eqs gens

  -- The checks are taken as empty failure lists: Agda 2.6.3 checks
  -- `refl : failing eqs ≡ []` quickly, but is very slow whenever it has
  -- to compare a type `T (all okSchema eqs)` for a concrete list.
  ops-ok : T (all okOp ops)
  ops-ok = failingOps-ok ops ops-fail

  eqs-ok : T (all okSchema eqs)
  eqs-ok = failing-ok eqs eqs-fail

  envΓ : Env
  envΓ = envFrom ρ

  evΓ : Tm → Maybe Val
  evΓ = ev envΓ

  private
    lift→≡ : ∀ {m m′ : Maybe Val} → Lift _≡_ m m′ → m ≡ m′
    lift→≡ {nothing} {nothing} _ = refl
    lift→≡ {just a}  {just b}  e = cong just e
    lift→≡ {nothing} {just b}  ()
    lift→≡ {just a}  {nothing} ()

    ≡→lift : ∀ {m m′ : Maybe Val} → m ≡ m′ → Lift _≡_ m m′
    ≡→lift {nothing} refl = tt
    ≡→lift {just a}  refl = refl

    op-ok : ∀ {o} → o ∈L ops → T (okOp o)
    op-ok m = all-∈ okOp ops ops-ok m

    gen-ok : ∀ {g} → g ∈L gens → T (genOK envΓ g)
    gen-ok m = all-∈ (genOK envΓ) gens gens-ok m

    module Op (o : OpSpec) where
      as = OpSpec.args o
      gs = OpSpec.guardsO o
      ap = OpSpec.applied o
      okS = okEq as gs (sF (dim ap) ap) (OpSpec.srcO o)
      okT = okEq as gs (tF (dim ap) ap) (OpSpec.tgtO o)
      okV = subNames (varsOf ap) (names as)
      okD = checkDef as gs ap

    def-face : ∀ n (m : Maybe Val) → T (is-just m) → (∀ a → m ≡ just a → T (wf (suc n) a)) →
               T (is-just (m >>= kS (suc n))) × T (is-just (m >>= kT (suc n)))
    def-face n (just a) _ h =
      ∧-fst {is-just (kS (suc n) a)} {is-just (kT (suc n) a)} (face-def n a (h a refl)) ,
      ∧-snd {is-just (kS (suc n) a)} {is-just (kT (suc n) a)} (face-def n a (h a refl))

    def-s′ : ∀ {n x} → T (is-just (evΓ x)) → dim x ≡ suc n →
             T (is-just (evΓ (sF (suc n) x))) × T (is-just (evΓ (tF (suc n) x)))
    def-s′ {n} {x} d e =
      def-face n (evΓ x) d (λ a ex → subst (λ k → T (wf k a)) e (ev-wf envΓ (envFrom-wf ρ) x a ex))

    op-split : ∀ {o} → o ∈L ops →
               T (Op.okS o) × T (Op.okT o) × T (Op.okV o) × T (Op.okD o)
    op-split {o} m =
      let t = op-ok m
          t₁ = ∧-r (Op.okS o) (Op.okT o ∧ Op.okV o ∧ Op.okD o) t
          t₂ = ∧-r (Op.okT o) (Op.okV o ∧ Op.okD o) t₁
      in ∧-l (Op.okS o) (Op.okT o ∧ Op.okV o ∧ Op.okD o) t ,
         ∧-l (Op.okT o) (Op.okV o ∧ Op.okD o) t₁ ,
         ∧-l (Op.okV o) (Op.okD o) t₂ ,
         ∧-r (Op.okV o) (Op.okD o) t₂

    gen-def : ∀ {g} → g ∈L gens → T (is-just (evΓ (v (gdim g) (gname g))))
    gen-def {g} m = ∧-l (is-just (evΓ (v (gdim g) (gname g)))) (genFaces envΓ g (gdim g)) (gen-ok m)

    gen-faces : ∀ {g} → g ∈L gens → T (genFaces envΓ g (gdim g))
    gen-faces {g} m = ∧-r (is-just (evΓ (v (gdim g) (gname g)))) (genFaces envΓ g (gdim g)) (gen-ok m)

    okEq-vars : ∀ vs gs l r → T (okEq vs gs l r) → T (varsOK vs gs l r)
    okEq-vars vs gs l r t = ∧-l (varsOK vs gs l r) (checkErased vs gs l r ∧ (if pure l ∧ pure r then checkTag vs l r else checkFull vs gs l r)) t

    gface-s : ∀ g n → T (genFaces envΓ g (suc n)) →
              Lift _≡_ (evΓ (sF (suc n) (v (suc n) (gname g)))) (evΓ (v n (gsrc g)))
    gface-s g n t = ≡→lift {A} {B} (eqMV-sound A B (∧-l (eqMV A B) (eqMV C D) t))
      where A B C D : Maybe Val
            A = evΓ (sF (suc n) (v (suc n) (gname g))) ; B = evΓ (v n (gsrc g))
            C = evΓ (tF (suc n) (v (suc n) (gname g))) ; D = evΓ (v n (gtgt g))

    gface-t : ∀ g n → T (genFaces envΓ g (suc n)) →
              Lift _≡_ (evΓ (tF (suc n) (v (suc n) (gname g)))) (evΓ (v n (gtgt g)))
    gface-t g n t = ≡→lift {C} {D} (eqMV-sound C D (∧-r (eqMV A B) (eqMV C D) t))
      where A B C D : Maybe Val
            A = evΓ (sF (suc n) (v (suc n) (gname g))) ; B = evΓ (v n (gsrc g))
            C = evΓ (tF (suc n) (v (suc n) (gname g))) ; D = evΓ (v n (gtgt g))

  model : Model
  model = record
    { M  = Val
    ; _≈_ = _≡_
    ; ≈-refl = refl
    ; ≈-sym = sym
    ; ≈-trans = trans
    ; ev = evΓ
    ; def-gen  = gen-def
    ; def-s    = λ {n} {x} d e → fst (def-s′ {n} {x} d e)
    ; def-t    = λ {n} {x} d e → snd (def-s′ {n} {x} d e)
    ; def-op   = λ {o} {σ} m _ ha hg →
        let open Op o
            sp = op-split m
            open Instance envΓ (envFrom-wf ρ) σ as gs (λ k → fst (ha k)) (λ k → snd (ha k)) (λ k → lift→≡ (hg k))
        in defined ap (snd (snd (snd sp))) (subNames-sound (varsOf ap) (names as) (fst (snd (snd sp))))
                     (vars-g as gs (sF (dim ap) ap) (OpSpec.srcO o) (okEq-vars as gs (sF (dim ap) ap) (OpSpec.srcO o) (fst sp)))
    ; cong-s   = λ {n} {x} {y} e → ≡→lift {evΓ (sF n x)} {evΓ (sF n y)} (cong (λ m → m >>= kS n) (lift→≡ {evΓ x} {evΓ y} e))
    ; cong-t   = λ {n} {x} {y} e → ≡→lift {evΓ (tF n x)} {evΓ (tF n y)} (cong (λ m → m >>= kT n) (lift→≡ {evΓ x} {evΓ y} e))
    ; cong-op  = λ {o} {σ} {τ} m pw →
        let open Op o
            tV = fst (snd (snd (op-split m)))
        in ≡→lift (trans (ev-sub envΓ σ ap)
             (trans (ev-agree (λ _ x → evΓ (σ x)) (λ _ x → evΓ (τ x)) ap
                       (λ {x} mx d → agree-names evΓ as σ τ (λ {a} k → lift→≡ {evΓ (σ (varName a))} {evΓ (τ (varName a))} (pw k)) (subNames-sound (varsOf ap) (names as) tV mx)))
                    (sym (ev-sub envΓ τ ap))))
    ; sat-eq   = λ {e} {σ} m ha hg →
        let open Instance envΓ (envFrom-wf ρ) σ (Schema.vars e) (Schema.guards e)
                   (λ k → fst (ha k)) (λ k → snd (ha k)) (λ k → lift→≡ (hg k))
        in ≡→lift (Sound.sound (Schema.lhs e) (Schema.rhs e) (all-∈ okSchema eqs eqs-ok m))
    ; sat-src  = λ {o} {σ} m _ ha hg →
        let open Op o
            open Instance envΓ (envFrom-wf ρ) σ as gs (λ k → fst (ha k)) (λ k → snd (ha k)) (λ k → lift→≡ (hg k))
        in ≡→lift (Sound.sound (sF (dim ap) ap) (OpSpec.srcO o) (fst (op-split m)))
    ; sat-tgt  = λ {o} {σ} m _ ha hg →
        let open Op o
            open Instance envΓ (envFrom-wf ρ) σ as gs (λ k → fst (ha k)) (λ k → snd (ha k)) (λ k → lift→≡ (hg k))
        in ≡→lift (Sound.sound (tF (dim ap) ap) (OpSpec.tgtO o) (fst (snd (op-split m))))
    ; sat-gsrc = gsrc-ok
    ; sat-gtgt = gtgt-ok
    }
    where
    gsrc-ok : ∀ {g n} → g ∈L gens → gdim g ≡ suc n →
           Lift _≡_ (evΓ (sF (suc n) (v (gdim g) (gname g)))) (evΓ (v n (gsrc g)))
    gsrc-ok {g} {n} m e =
      subst (λ d → Lift _≡_ (evΓ (sF (suc n) (v d (gname g)))) (evΓ (v n (gsrc g)))) (sym e)
        (gface-s g n (subst (λ d → T (genFaces envΓ g d)) e (gen-faces m)))

    gtgt-ok : ∀ {g n} → g ∈L gens → gdim g ≡ suc n →
              Lift _≡_ (evΓ (tF (suc n) (v (gdim g) (gname g)))) (evΓ (v n (gtgt g)))
    gtgt-ok {g} {n} m e =
      subst (λ d → Lift _≡_ (evΓ (tF (suc n) (v d (gname g)))) (evΓ (v n (gtgt g)))) (sym e)
        (gface-t g n (subst (λ d → T (genFaces envΓ g d)) e (gen-faces m)))

  open Soundness model public
