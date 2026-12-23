------------------------------------------------------------------------
-- The missing strict 2-cell for K ⊗ K (ledger D3;
-- notes/conjectures/answered/loop-free-steiner-tensor-2026-12-14.md §4).
--
-- K is the 8-cell loop-free basis of `LoopFree`, and KK = K ⊗ K is the
-- Steiner tensor code.  Write u = (x⊗a);(a⊗y);(y⊗b);(b⊗z) and
-- v = (c⊗x);(y⊗c);(d⊗y);(z⊗d), two paths (x,x) → (z,z).
--
-- (F) In ν(KK) there is a 2-cell u ⇒ v.  The positive 2-chain
--     T = y⊗A + b⊗d + A⊗y + c⊗a has ∂T = [v] − [u] (`T-boundary`),
--     and [u], [v] have the same endpoints, so (12) of the answer is a
--     cell of ν (its table conditions are these chain equations).
--
-- (E) In the strict Gray tensor νK ⊗ νK there is no 2-cell u ⇒ v.  Its
--     2-skeleton is free on the 22 generators A⊗w, w⊗A and e⊗f, each
--     rewriting a two-edge path; a 2-cell of a free 2-category is a
--     sequence of whiskered generators, i.e. a chain of rewrites of
--     one length-2 subpath (the answer's §4.2; this reduction is the
--     paper step).  `gens` lists the 22 rewrites, and `gens-ok` checks
--     that each one's source and target chains are ∂⁻ and ∂⁺ of its
--     basis element in KK, so the list is the tensor's.  `reach` is the
--     set of paths reachable from u (12 paths), `reach-closed` checks
--     it is closed under rewriting, and `no-2cell` proves that v is
--     not reachable.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Steiner.LoopFreeObstruction where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner using (allb)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFree using (KFB; KK; anyb)

private
  x′ y′ z′ a′ b′ c′ d′ A′ : Fin 8
  x′ = fz
  y′ = fs fz
  z′ = fs (fs fz)
  a′ = fs (fs (fs fz))
  b′ = fs (fs (fs (fs fz)))
  c′ = fs (fs (fs (fs (fs fz))))
  d′ = fs (fs (fs (fs (fs (fs fz)))))
  A′ = fs (fs (fs (fs (fs (fs (fs fz))))))

C : Set
C = Cell KK

private
  E = enumC KK
  cs = els E

  _⊗_ : Fin 8 → Fin 8 → C
  i ⊗ j = i , (j , tt)

  eqC : C → C → Bool
  eqC = eqb E

  cnt : List C → C → Nat
  cnt []       w = 0
  cnt (p ∷ ps) w = (if eqC p w then 1 else 0) + cnt ps w

------------------------------------------------------------------------
-- (F) the chain T with ∂T = [v] − [u]

u v : List C
u = (x′ ⊗ a′) ∷ (a′ ⊗ y′) ∷ (y′ ⊗ b′) ∷ (b′ ⊗ z′) ∷ []
v = (c′ ⊗ x′) ∷ (y′ ⊗ c′) ∷ (d′ ⊗ y′) ∷ (z′ ⊗ d′) ∷ []

Tch : List C
Tch = (y′ ⊗ A′) ∷ (b′ ⊗ d′) ∷ (A′ ⊗ y′) ∷ (c′ ⊗ a′) ∷ []

private
  bdL : Bool → List C → C → Nat
  bdL α []       w = 0
  bdL α (p ∷ ps) w = fbd KK α p w + bdL α ps w

-- ∂⁺T + [u] = ∂⁻T + [v] at every basis element: ∂T = [v] − [u]
T-boundary : T (allb cs (λ w → (bdL true Tch w + cnt u w) ==ℕ (bdL false Tch w + cnt v w)))
T-boundary = tt

-- [u] and [v] are chains of 1-cells with the same boundary (x,x) → (z,z)
uv-ends : T (allb cs (λ w → ((bdL true u w + cnt ((x′ ⊗ x′) ∷ []) w) ==ℕ (bdL false u w + cnt ((z′ ⊗ z′) ∷ []) w))
                           ∧ ((bdL true v w + cnt ((x′ ⊗ x′) ∷ []) w) ==ℕ (bdL false v w + cnt ((z′ ⊗ z′) ∷ []) w))))
uv-ends = tt

------------------------------------------------------------------------
-- (E) the 22 rewrites of the strict Gray tensor

record Gen : Set where
  constructor gen
  field
    cell : C
    gsrc : List C
    gtgt : List C

private
  edgesK : List (Fin 8)
  edgesK = a′ ∷ b′ ∷ c′ ∷ d′ ∷ []

  vertsK : List (Fin 8)
  vertsK = x′ ∷ y′ ∷ z′ ∷ []

  s t : Fin 8 → Fin 8
  s e = if eqFin e a′ ∨ eqFin e c′ then x′ else y′
  t e = if eqFin e a′ ∨ eqFin e c′ then y′ else z′

  concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
  concatMap f []       = []
  concatMap f (x ∷ xs) = f x ++ concatMap f xs

-- A ⊗ w, w ⊗ A, and e ⊗ f : (s e ⊗ f);(e ⊗ t f) ⇒ (e ⊗ s f);(t e ⊗ f)
gens : List Gen
gens =
  map (λ w → gen (A′ ⊗ w) ((a′ ⊗ w) ∷ (b′ ⊗ w) ∷ []) ((c′ ⊗ w) ∷ (d′ ⊗ w) ∷ [])) vertsK ++
  map (λ w → gen (w ⊗ A′) ((w ⊗ a′) ∷ (w ⊗ b′) ∷ []) ((w ⊗ c′) ∷ (w ⊗ d′) ∷ [])) vertsK ++
  concatMap (λ e → map (λ f → gen (e ⊗ f) ((s e ⊗ f) ∷ (e ⊗ t f) ∷ []) ((e ⊗ s f) ∷ (t e ⊗ f) ∷ [])) edgesK) edgesK

private
  len : ∀ {A : Set} → List A → Nat
  len []       = 0
  len (_ ∷ xs) = suc (len xs)

-- there are 22, they are the 2-dimensional basis elements of KK, and
-- each source and target chain is ∂⁻ and ∂⁺ of its cell
gens-22 : len gens ≡ 22
gens-22 = refl

gens-ok : T (allb gens (λ g → (fdeg KK (Gen.cell g) ==ℕ 2) ∧
                         allb cs (λ w → (cnt (Gen.gsrc g) w ==ℕ fbd KK false (Gen.cell g) w) ∧
                                        (cnt (Gen.gtgt g) w ==ℕ fbd KK true (Gen.cell g) w))))
gens-ok = tt

-- and every 2-dimensional basis element of KK is among them
gens-all : T (allb cs (λ w → not (fdeg KK w ==ℕ 2) ∨ anyb gens (λ g → eqC (Gen.cell g) w)))
gens-all = tt

------------------------------------------------------------------------
-- One-step rewriting of a path, and reachability

private
  eqL : List C → List C → Bool
  eqL []       []       = true
  eqL (p ∷ ps) (q ∷ qs) = eqC p q ∧ eqL ps qs
  eqL _        _        = false

  eqL-sound : ∀ {p q} → T (eqL p q) → p ≡ q
  eqL-sound {[]}     {[]}     _ = refl
  eqL-sound {p ∷ ps} {q ∷ qs} h =
    cong₂ _∷_ (eqb-sound E (∧-fst h)) (eqL-sound {ps} {qs} (∧-snd {eqC p q} h))
  eqL-sound {[]}     {_ ∷ _}  ()
  eqL-sound {_ ∷ _}  {[]}     ()

  eqL-refl : ∀ p → T (eqL p p)
  eqL-refl []       = tt
  eqL-refl (p ∷ ps) = ∧-intro (eqb-refl E p) (eqL-refl ps)
    where ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
          ∧-intro {true} _ q = q

  mem : List C → List (List C) → Bool
  mem p S = anyb S (eqL p)

-- rewrite one occurrence of a two-edge source
rw1 : Gen → List C → List (List C)
rw1 g []           = []
rw1 g (p ∷ [])     = []
rw1 g (p ∷ q ∷ ps) =
  (if eqL (p ∷ q ∷ []) (Gen.gsrc g) then (Gen.gtgt g ++ ps) ∷ [] else []) ++
  map (p ∷_) (rw1 g (q ∷ ps))

step : List C → List (List C)
step p = concatMap (λ g → rw1 g p) gens

-- reachability by whiskered generators
data Reach : List C → List C → Set where
  done : ∀ {p} → Reach p p
  more : ∀ {p q r} → T (mem q (step p)) → Reach q r → Reach p r

------------------------------------------------------------------------
-- The reachable set from u

private
  addNew : List (List C) → List (List C) → List (List C)
  addNew []       S = S
  addNew (q ∷ qs) S = addNew qs (if mem q S then S else (S ++ (q ∷ [])))

  grow : List (List C) → List (List C)
  grow S = addNew (concatMap step S) S

  iter : Nat → List (List C) → List (List C)
  iter zero    S = S
  iter (suc n) S = iter n (grow S)

-- the paths reachable from u (computed; closure is checked below)
reach : List (List C)
reach = iter 6 (u ∷ [])

reach-12 : len reach ≡ 12
reach-12 = refl

u∈reach : T (mem u reach)
u∈reach = tt

reach-closed : T (allb reach (λ p → allb (step p) (λ q → mem q reach)))
reach-closed = tt

v∉reach : mem v reach ≡ false
v∉reach = refl

private
  all-mem : ∀ (P : List C → Bool) S p → T (allb S P) → T (mem p S) → T (P p)
  all-mem P []      p _ ()
  all-mem P (q ∷ S) p h m = go (eqL p q) refl m
    where
      go : ∀ b → eqL p q ≡ b → T (b ∨ anyb S (eqL p)) → T (P p)
      go true  e _  = subst (λ z → T (P z)) (sym (eqL-sound {p} {q} (subst T (sym e) tt))) (∧-fst h)
      go false e m′ = all-mem P S p (∧-snd {P q} h) m′

  closed : ∀ p → T (mem p reach) → ∀ q → T (mem q (step p)) → T (mem q reach)
  closed p pm q qm =
    all-mem (λ q → mem q reach) (step p) q
      (all-mem (λ p → allb (step p) (λ q → mem q reach)) reach p reach-closed pm) qm

  stays : ∀ {p r} → T (mem p reach) → Reach p r → T (mem r reach)
  stays     pm done                     = pm
  stays {p} pm (more {q = q} st rest) = stays {q} (closed p pm q st) rest

  notT : ∀ {b} → b ≡ false → T b → ⊥
  notT refl ()

-- no sequence of whiskered generators rewrites u into v
no-2cell : Reach u v → ⊥
no-2cell r = notT v∉reach (stays u∈reach r)
