------------------------------------------------------------------------
-- The chain-table model extended to presP4ω's comparison layer
-- (open-issues S50 (d′)).
--
-- CaTTExp.Uniform.FreeChain reads the comparison operations χ, r, t, ι,
-- h strictly: cmp o x y is the identity on x ∗_k y, k the cut of o (in
-- a strict ω-category every interchange comparison is an identity).
-- Here this reading is shown to satisfy every comparison operation's
-- boundaries and every equation of `S.comparisons` and `S.outerEqs`,
-- so together with FreeChain.ChainEqs it is a FreeAll model of
-- presP4ω (`ChainP4.chainModelP4`, `sound≗P4`).
--
-- These schemas live in degree ≤ 4, so they are checked symbolically,
-- once each, by computation:
--   * a schema term is evaluated to a table of bags of atoms (x, i, b),
--     an atom standing for the entry of the table of variable x at
--     level i, sign b (`sv`); a bag denotes the sum of its atoms
--     (`den`), and the denotation of `sv t` is the chain evaluation of
--     t whenever each variable's table is a cell of its dimension
--     (`den-sv`);
--   * the guards give equations between bags at every level; an
--     equation one side of which normalizes to one atom becomes a
--     rewrite of that atom (`addEq`), sound because the guard holds;
--   * the two sides must then agree as bags at every level ≤ 4, and
--     both vanish above 4 (`vanish`).
-- `schemaOK` decides this check and `sound-schema` proves it sound; all
-- schemas pass (`cmp-ok`, `outer-ok`, `ops-ok`, by computation).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂; Dec; yes; no)
open import Agda.Builtin.String using (String)
import CaTTExp.Uniform.SigP as S
open import CaTTExp.Uniform.FreeAll
open import CaTTExp.Uniform.FreeChain
open import CaTTExp.Uniform.InnerTrivial using (trivialize; idEq)
open import CaTTExp.Uniform.FreeP0 using (_≟Str_)
open import CaTTExp.Uniform.Arith using (_≟N_)

module CaTTExp.Uniform.FreeChainP4 where

------------------------------------------------------------------------
-- Small facts.

private
  +-zero′ : ∀ a → a + zero ≡ a
  +-zero′ zero    = refl
  +-zero′ (suc a) = cong suc (+-zero′ a)

  +-assoc′ : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc′ zero    b c = refl
  +-assoc′ (suc a) b c = cong suc (+-assoc′ a b c)

  +-swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  +-swap zero    b c = refl
  +-swap (suc a) b c = trans (cong suc (+-swap a b c)) (sym (+-suc′ b a c))
    where
    +-suc′ : ∀ b a c → b + suc (a + c) ≡ suc (b + (a + c))
    +-suc′ zero    a c = refl
    +-suc′ (suc b) a c = cong suc (+-suc′ b a c)

  T∨ : ∀ a {b} → T (a ∨ b) → T a ⊎ T b
  T∨ true  t = inj₁ t
  T∨ false t = inj₂ t

  T∧ : ∀ a {b} → T (a ∧ b) → T a × T b
  T∧ true t = tt , t

  _≟B_ : (a b : Bool) → Dec (a ≡ b)
  true  ≟B true  = yes refl
  false ≟B false = yes refl
  true  ≟B false = no λ ()
  false ≟B true  = no λ ()

  ==→≡′ : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==→≡′ zero    zero    _ = refl
  ==→≡′ (suc a) (suc b) e = cong suc (==→≡′ a b e)

------------------------------------------------------------------------
-- Atoms, bags and symbolic tables.

record Atom : Set where
  constructor at
  field
    nm : String
    lv : Nat
    sg : Bool

_≟A_ : (a b : Atom) → Dec (a ≡ b)
at x i b ≟A at y j c with x ≟Str y | i ≟N j | b ≟B c
... | yes refl | yes refl | yes refl = yes refl
... | no ne | _ | _ = no λ { refl → ne refl }
... | yes _ | no ne | _ = no λ { refl → ne refl }
... | yes _ | yes _ | no ne = no λ { refl → ne refl }

Bag : Set
Bag = List Atom

STab : Set
STab = Nat → Bool → Bag

den : (String → Tab) → Bag → Nat → Nat
den ρ []               c = 0
den ρ (at x i b ∷ L) c = ρ x i b c + den ρ L c

den-++ : ∀ ρ L M c → den ρ (L ++ M) c ≡ den ρ L c + den ρ M c
den-++ ρ []               M c = refl
den-++ ρ (at x i b ∷ L) M c = trans (cong (ρ x i b c +_) (den-++ ρ L M c)) (sym (+-assoc′ (ρ x i b c) _ _))

⌜_⌝ : STab → (String → Tab) → Tab
⌜ A ⌝ ρ i b c = den ρ (A i b) c

strunc : Nat → Bool → STab → STab
strunc m s A i b = if i <ℕ m then A i b else (if i ==ℕ m then A m s else [])

salong : Nat → STab → STab → STab
salong k X Y i b =
  if i <ℕ k then X i b else (if i ==ℕ k then (if b then Y i b else X i b) else (X i b ++ Y i b))

varTab : Nat → String → STab
varTab d x i b = if i <ℕ d then (at x i b ∷ []) else (if i ==ℕ d then (at x d false ∷ []) else [])

-- symbolic evaluation of schema terms (mirrors Eval.evS)
sv : S.Tm → STab
sv (S.v d x)       = varTab d x
sv (S.sF n x)      = strunc (n ∸ 1) false (sv x)
sv (S.tF n x)      = strunc (n ∸ 1) true (sv x)
sv (S.idT n x)     = strunc n false (sv x)
sv (S.comp n x y)  = strunc n false (salong (n ∸ 1) (sv x) (sv y))
sv (S.lft k n x y) = strunc n false (salong (k ∸ 1) (strunc k false (sv x)) (sv y))
sv (S.rgt k n x y) = strunc n false (salong (k ∸ 1) (sv x) (strunc k false (sv y)))
sv (S.cmp o x y)   = strunc (S.cmpDim o ∸ 1) false (salong (cmpCut o) (sv x) (sv y))
sv (S.opT t x y)   = strunc (S.tagBase t) false (salong (S.tagCut t) (sv x) (sv y))

------------------------------------------------------------------------
-- Denotation.

den-trunc : ∀ ρ m s A → ⌜ strunc m s A ⌝ ρ ≗ trunc m s (⌜ A ⌝ ρ)
den-trunc ρ m s A i b c with i <ℕ m
... | true  = refl
... | false with i ==ℕ m
...   | true  = refl
...   | false = refl

den-along : ∀ ρ k X Y → ⌜ salong k X Y ⌝ ρ ≗ along k (⌜ X ⌝ ρ) (⌜ Y ⌝ ρ)
den-along ρ k X Y i b c with i <ℕ k
... | true  = refl
... | false with i ==ℕ k
...   | true with b
...     | true  = refl
...     | false = refl
den-along ρ k X Y i b c | false | false = den-++ ρ (X i b) (Y i b) c

-- every variable occurrence's table is a cell of its annotated dimension
Occ : (String → Tab) → S.Tm → Set
Occ ρ (S.v d x)       = Cell d (ρ x)
Occ ρ (S.sF n x)      = Occ ρ x
Occ ρ (S.tF n x)      = Occ ρ x
Occ ρ (S.idT n x)     = Occ ρ x
Occ ρ (S.comp n x y)  = Occ ρ x × Occ ρ y
Occ ρ (S.lft k n x y) = Occ ρ x × Occ ρ y
Occ ρ (S.rgt k n x y) = Occ ρ x × Occ ρ y
Occ ρ (S.cmp o x y)   = Occ ρ x × Occ ρ y
Occ ρ (S.opT t x y)   = Occ ρ x × Occ ρ y

den-var : ∀ ρ d x → Cell d (ρ x) → ⌜ varTab d x ⌝ ρ ≗ ρ x
den-var ρ d x cx i b c with ord3 i d
... | LT p rewrite T→≡ p = +-zero′ _
... | EQ refl rewrite <-irr i | ==-refl i = trans (+-zero′ _) (Cell-flat-up i cx (n<sn i) b false c)
... | GT p rewrite gt-nlt i d p | gt-ne i d p = sym (Cell-above cx i b c p)

module Den (genTab : Nat → Nat → Tab) where
  open Eval genTab

  den-sv : ∀ ρ t → Occ ρ t → ⌜ sv t ⌝ ρ ≗ evS ρ t
  den-sv ρ (S.v d x) o = den-var ρ d x o
  den-sv ρ (S.sF n x) o =
    ≗-trans (den-trunc ρ (n ∸ 1) false (sv x)) (trunc-≗ (n ∸ 1) false (den-sv ρ x o))
  den-sv ρ (S.tF n x) o =
    ≗-trans (den-trunc ρ (n ∸ 1) true (sv x)) (trunc-≗ (n ∸ 1) true (den-sv ρ x o))
  den-sv ρ (S.idT n x) o =
    ≗-trans (den-trunc ρ n false (sv x)) (trunc-≗ n false (den-sv ρ x o))
  den-sv ρ (S.comp n x y) (ox , oy) =
    ≗-trans (den-trunc ρ n false _) (trunc-≗ n false
      (≗-trans (den-along ρ (n ∸ 1) (sv x) (sv y)) (along-≗ (n ∸ 1) (den-sv ρ x ox) (den-sv ρ y oy))))
  den-sv ρ (S.lft k n x y) (ox , oy) =
    ≗-trans (den-trunc ρ n false _) (trunc-≗ n false
      (≗-trans (den-along ρ (k ∸ 1) (strunc k false (sv x)) (sv y))
        (along-≗ (k ∸ 1) (≗-trans (den-trunc ρ k false (sv x)) (trunc-≗ k false (den-sv ρ x ox)))
                         (den-sv ρ y oy))))
  den-sv ρ (S.rgt k n x y) (ox , oy) =
    ≗-trans (den-trunc ρ n false _) (trunc-≗ n false
      (≗-trans (den-along ρ (k ∸ 1) (sv x) (strunc k false (sv y)))
        (along-≗ (k ∸ 1) (den-sv ρ x ox)
                         (≗-trans (den-trunc ρ k false (sv y)) (trunc-≗ k false (den-sv ρ y oy))))))
  den-sv ρ (S.cmp o x y) (ox , oy) =
    ≗-trans (den-trunc ρ (S.cmpDim o ∸ 1) false _) (trunc-≗ (S.cmpDim o ∸ 1) false
      (≗-trans (den-along ρ (cmpCut o) (sv x) (sv y)) (along-≗ (cmpCut o) (den-sv ρ x ox) (den-sv ρ y oy))))
  den-sv ρ (S.opT t x y) (ox , oy) =
    ≗-trans (den-trunc ρ (S.tagBase t) false _) (trunc-≗ (S.tagBase t) false
      (≗-trans (den-along ρ (S.tagCut t) (sv x) (sv y)) (along-≗ (S.tagCut t) (den-sv ρ x ox) (den-sv ρ y oy))))

------------------------------------------------------------------------
-- Vanishing above a bound on the variables' dimensions.

bnd : Nat → S.Tm → Bool
bnd M (S.v d x)       = d <ℕ suc M
bnd M (S.sF n x)      = bnd M x
bnd M (S.tF n x)      = bnd M x
bnd M (S.idT n x)     = bnd M x
bnd M (S.comp n x y)  = bnd M x ∧ bnd M y
bnd M (S.lft k n x y) = bnd M x ∧ bnd M y
bnd M (S.rgt k n x y) = bnd M x ∧ bnd M y
bnd M (S.cmp o x y)   = bnd M x ∧ bnd M y
bnd M (S.opT t x y)   = bnd M x ∧ bnd M y

Zero : Nat → STab → Set
Zero M A = ∀ j b → T (M <ℕ j) → A j b ≡ []

private
  z-trunc : ∀ M m s A → Zero M A → Zero M (strunc m s A)
  z-trunc M m s A z j b p with j <ℕ m
  ... | true = z j b p
  ... | false with j ==ℕ m in q
  ...   | true rewrite sym (==→≡′ j m q) = z j s p
  ...   | false = refl

  z-along : ∀ M k X Y → Zero M X → Zero M Y → Zero M (salong k X Y)
  z-along M k X Y zx zy j b p with j <ℕ k
  ... | true = zx j b p
  ... | false with j ==ℕ k
  ...   | true with b
  ...     | true  = zy j true p
  ...     | false = zx j false p
  z-along M k X Y zx zy j b p | false | false rewrite zx j b p | zy j b p = refl

  z-var : ∀ M d x → T (d <ℕ suc M) → Zero M (varTab d x)
  z-var M d x dM j b p rewrite gt-nlt j d (≤-<-trans d M j dM p) | gt-ne j d (≤-<-trans d M j dM p) = refl

vanish : ∀ M t → T (bnd M t) → Zero M (sv t)
vanish M (S.v d x) h = z-var M d x h
vanish M (S.sF n x) h = z-trunc M (n ∸ 1) false (sv x) (vanish M x h)
vanish M (S.tF n x) h = z-trunc M (n ∸ 1) true (sv x) (vanish M x h)
vanish M (S.idT n x) h = z-trunc M n false (sv x) (vanish M x h)
vanish M (S.comp n x y) h =
  z-trunc M n false _ (z-along M (n ∸ 1) (sv x) (sv y) (vanish M x (fst (T∧ (bnd M x) h))) (vanish M y (snd (T∧ (bnd M x) h))))
vanish M (S.lft k n x y) h =
  z-trunc M n false _ (z-along M (k ∸ 1) (strunc k false (sv x)) (sv y)
    (z-trunc M k false (sv x) (vanish M x (fst (T∧ (bnd M x) h)))) (vanish M y (snd (T∧ (bnd M x) h))))
vanish M (S.rgt k n x y) h =
  z-trunc M n false _ (z-along M (k ∸ 1) (sv x) (strunc k false (sv y))
    (vanish M x (fst (T∧ (bnd M x) h))) (z-trunc M k false (sv y) (vanish M y (snd (T∧ (bnd M x) h)))))
vanish M (S.cmp o x y) h =
  z-trunc M (S.cmpDim o ∸ 1) false _ (z-along M (cmpCut o) (sv x) (sv y)
    (vanish M x (fst (T∧ (bnd M x) h))) (vanish M y (snd (T∧ (bnd M x) h))))
vanish M (S.opT t x y) h =
  z-trunc M (S.tagBase t) false _ (z-along M (S.tagCut t) (sv x) (sv y)
    (vanish M x (fst (T∧ (bnd M x) h))) (vanish M y (snd (T∧ (bnd M x) h))))

------------------------------------------------------------------------
-- Occurrence check against the variable list.

isV : Nat → String → S.Tm → Bool
isV d x (S.v d′ x′) with d ≟N d′ | x ≟Str x′
... | yes _ | yes _ = true
... | _     | _     = false
isV d x _ = false

isV-sound : ∀ d x a → T (isV d x a) → a ≡ S.v d x
isV-sound d x (S.v d′ x′) t with d ≟N d′ | x ≟Str x′
... | yes refl | yes refl = refl
isV-sound d x (S.v d′ x′) () | yes _ | no _
isV-sound d x (S.v d′ x′) () | no _  | _
isV-sound d x (S.sF _ _) ()
isV-sound d x (S.tF _ _) ()
isV-sound d x (S.idT _ _) ()
isV-sound d x (S.comp _ _ _) ()
isV-sound d x (S.lft _ _ _ _) ()
isV-sound d x (S.rgt _ _ _ _) ()
isV-sound d x (S.cmp _ _ _) ()
isV-sound d x (S.opT _ _ _) ()

memV : Nat → String → List S.Tm → Bool
memV d x []       = false
memV d x (a ∷ as) = isV d x a ∨ memV d x as

memV-sound : ∀ d x as → T (memV d x as) → S.v d x ∈L as
memV-sound d x (a ∷ as) t with T∨ (isV d x a) t
... | inj₁ p rewrite isV-sound d x a p = here
... | inj₂ q = there (memV-sound d x as q)

occOK : List S.Tm → S.Tm → Bool
occOK vs (S.v d x)       = memV d x vs
occOK vs (S.sF n x)      = occOK vs x
occOK vs (S.tF n x)      = occOK vs x
occOK vs (S.idT n x)     = occOK vs x
occOK vs (S.comp n x y)  = occOK vs x ∧ occOK vs y
occOK vs (S.lft k n x y) = occOK vs x ∧ occOK vs y
occOK vs (S.rgt k n x y) = occOK vs x ∧ occOK vs y
occOK vs (S.cmp o x y)   = occOK vs x ∧ occOK vs y
occOK vs (S.opT t x y)   = occOK vs x ∧ occOK vs y

CellsV : (String → Tab) → List S.Tm → Set
CellsV ρ vs = ∀ {a} → a ∈L vs → Cell (S.dim a) (ρ (varName a))

occ-sound : ∀ ρ vs t → T (occOK vs t) → CellsV ρ vs → Occ ρ t
occ-sound ρ vs (S.v d x) h cs = cs (memV-sound d x vs h)
occ-sound ρ vs (S.sF n x) h cs = occ-sound ρ vs x h cs
occ-sound ρ vs (S.tF n x) h cs = occ-sound ρ vs x h cs
occ-sound ρ vs (S.idT n x) h cs = occ-sound ρ vs x h cs
occ-sound ρ vs (S.comp n x y) h cs =
  occ-sound ρ vs x (fst (T∧ (occOK vs x) h)) cs , occ-sound ρ vs y (snd (T∧ (occOK vs x) h)) cs
occ-sound ρ vs (S.lft k n x y) h cs =
  occ-sound ρ vs x (fst (T∧ (occOK vs x) h)) cs , occ-sound ρ vs y (snd (T∧ (occOK vs x) h)) cs
occ-sound ρ vs (S.rgt k n x y) h cs =
  occ-sound ρ vs x (fst (T∧ (occOK vs x) h)) cs , occ-sound ρ vs y (snd (T∧ (occOK vs x) h)) cs
occ-sound ρ vs (S.cmp o x y) h cs =
  occ-sound ρ vs x (fst (T∧ (occOK vs x) h)) cs , occ-sound ρ vs y (snd (T∧ (occOK vs x) h)) cs
occ-sound ρ vs (S.opT t x y) h cs =
  occ-sound ρ vs x (fst (T∧ (occOK vs x) h)) cs , occ-sound ρ vs y (snd (T∧ (occOK vs x) h)) cs

------------------------------------------------------------------------
-- Rewriting atoms.

Rule : Set
Rule = Atom × Bag

substA : Atom → Bag → Bag → Bag
substA a R []      = []
substA a R (x ∷ L) with a ≟A x
... | yes _ = R ++ substA a R L
... | no _  = x ∷ substA a R L

norm : List Rule → Bag → Bag
norm []             L = L
norm ((a , R) ∷ rs) L = norm rs (substA a R L)

AtomOK : (String → Tab) → Rule → Set
AtomOK ρ (at x i b , R) = ∀ c → ρ x i b c ≡ den ρ R c

ValidR : (String → Tab) → List Rule → Set
ValidR ρ []       = ⊤
ValidR ρ (r ∷ rs) = AtomOK ρ r × ValidR ρ rs

substA-den : ∀ ρ a R L → AtomOK ρ (a , R) → ∀ c → den ρ (substA a R L) c ≡ den ρ L c
substA-den ρ a R [] ok c = refl
substA-den ρ a R (x ∷ L) ok c with a ≟A x
substA-den ρ (at y i b) R (.(at y i b) ∷ L) ok c | yes refl =
  trans (den-++ ρ R _ c) (cong₂ _+_ (sym (ok c)) (substA-den ρ (at y i b) R L ok c))
substA-den ρ a R (at y i b ∷ L) ok c | no _ = cong (ρ y i b c +_) (substA-den ρ a R L ok c)

norm-den : ∀ ρ rs L → ValidR ρ rs → ∀ c → den ρ (norm rs L) c ≡ den ρ L c
norm-den ρ []             L _          c = refl
norm-den ρ ((a , R) ∷ rs) L (ok , vs) c = trans (norm-den ρ rs (substA a R L) vs c) (substA-den ρ a R L ok c)

ValidR-++ : ∀ ρ rs ss → ValidR ρ rs → ValidR ρ ss → ValidR ρ (rs ++ ss)
ValidR-++ ρ []       ss _         v = v
ValidR-++ ρ (r ∷ rs) ss (ok , vr) v = ok , ValidR-++ ρ rs ss vr v

-- an equation L = R of bags, holding pointwise
EqOK : (String → Tab) → Bag × Bag → Set
EqOK ρ (L , R) = ∀ c → den ρ L c ≡ den ρ R c

memA : Atom → Bag → Bool
memA a []      = false
memA a (x ∷ L) with a ≟A x
... | yes _ = true
... | no _  = memA a L

-- add the rewrite an equation provides, if one side is a single atom
pick : List Rule → Bag → Bag → List Rule
pick rs (a ∷ []) R′ = if memA a R′ then rs else (rs ++ ((a , R′) ∷ []))
pick rs L′ (a ∷ []) = if memA a L′ then rs else (rs ++ ((a , L′) ∷ []))
pick rs _ _ = rs

addEq : List Rule → Bag × Bag → List Rule
addEq rs (L , R) = pick rs (norm rs L) (norm rs R)

addEq-valid : ∀ ρ rs e → ValidR ρ rs → EqOK ρ e → ValidR ρ (addEq rs e)
addEq-valid ρ rs (L , R) vr ok = go (norm rs L) (norm rs R) (λ c → trans (norm-den ρ rs L vr c) (trans (ok c) (sym (norm-den ρ rs R vr c))))
  where
  ifR : ∀ b {xs ys : List Rule} → ValidR ρ xs → ValidR ρ ys → ValidR ρ (if b then xs else ys)
  ifR true  vx _ = vx
  ifR false _ vy = vy
  go : ∀ L′ R′ → (∀ c → den ρ L′ c ≡ den ρ R′ c) → ValidR ρ (pick rs L′ R′)
  go (at x i b ∷ []) R′ e = ifR (memA (at x i b) R′) vr (ValidR-++ ρ rs _ vr ((λ c → trans (sym (+-zero′ _)) (e c)) , tt))
  go [] (at x i b ∷ []) e = ifR (memA (at x i b) []) vr (ValidR-++ ρ rs _ vr ((λ c → trans (sym (+-zero′ _)) (sym (e c))) , tt))
  go (l ∷ l′ ∷ L′) (at x i b ∷ []) e =
    ifR (memA (at x i b) (l ∷ l′ ∷ L′)) vr (ValidR-++ ρ rs _ vr ((λ c → trans (sym (+-zero′ _)) (sym (e c))) , tt))
  go [] [] e = vr
  go [] (_ ∷ _ ∷ _) e = vr
  go (_ ∷ _ ∷ _) [] e = vr
  go (_ ∷ _ ∷ _) (_ ∷ _ ∷ _) e = vr

addEqs : List Rule → List (Bag × Bag) → List Rule
addEqs rs []       = rs
addEqs rs (e ∷ es) = addEqs (addEq rs e) es

AllEq : (String → Tab) → List (Bag × Bag) → Set
AllEq ρ []       = ⊤
AllEq ρ (e ∷ es) = EqOK ρ e × AllEq ρ es

addEqs-valid : ∀ ρ rs es → ValidR ρ rs → AllEq ρ es → ValidR ρ (addEqs rs es)
addEqs-valid ρ rs []       vr _          = vr
addEqs-valid ρ rs (e ∷ es) vr (ok , oks) = addEqs-valid ρ (addEq rs e) es (addEq-valid ρ rs e vr ok) oks

AllEq-++ : ∀ ρ es fs → AllEq ρ es → AllEq ρ fs → AllEq ρ (es ++ fs)
AllEq-++ ρ []       fs _         h = h
AllEq-++ ρ (e ∷ es) fs (ok , he) h = ok , AllEq-++ ρ es fs he h

------------------------------------------------------------------------
-- Levels, guards and the check.

lvls : Nat → List Nat
lvls zero    = zero ∷ []
lvls (suc n) = suc n ∷ lvls n

in-lvls : ∀ n i → T (i <ℕ suc n) → i ∈L lvls n
in-lvls zero    zero    _ = here
in-lvls zero    (suc i) ()
in-lvls (suc n) i p with i ==ℕ suc n in q
... | true rewrite ==→≡′ i (suc n) q = here
... | false = there (in-lvls n i (shrink i (suc n) p q))
  where
  shrink : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  shrink zero    zero    _ ()
  shrink zero    (suc b) _ _ = tt
  shrink (suc a) zero    p _ = ⊥-elim (z a p)
    where z : ∀ a → T (suc a <ℕ 1) → ⊥
          z zero    ()
          z (suc a) ()
  shrink (suc a) (suc b) p q = shrink a b p q

lvEqs : S.Tm → S.Tm → List Nat → List (Bag × Bag)
lvEqs s t []       = []
lvEqs s t (i ∷ is) = (sv s i false , sv t i false) ∷ (sv s i true , sv t i true) ∷ lvEqs s t is

gEqs : Nat → List S.Guard → List (Bag × Bag)
gEqs M []             = []
gEqs M ((s , t) ∷ gs) = lvEqs s t (lvls M) ++ gEqs M gs

lvEqs-ok : ∀ ρ s t is → ⌜ sv s ⌝ ρ ≗ ⌜ sv t ⌝ ρ → AllEq ρ (lvEqs s t is)
lvEqs-ok ρ s t []       e = tt
lvEqs-ok ρ s t (i ∷ is) e = e i false , e i true , lvEqs-ok ρ s t is e

gEqs-ok : ∀ ρ M gs → (∀ {g} → g ∈L gs → ⌜ sv (fst g) ⌝ ρ ≗ ⌜ sv (snd g) ⌝ ρ) → AllEq ρ (gEqs M gs)
gEqs-ok ρ M []             h = tt
gEqs-ok ρ M ((s , t) ∷ gs) h = AllEq-++ ρ (lvEqs s t (lvls M)) _ (lvEqs-ok ρ s t (lvls M) (h here)) (gEqs-ok ρ M gs (λ m → h (there m)))

removeA : Atom → Bag → Maybe Bag
removeA a []      = nothing
removeA a (x ∷ L) with a ≟A x
... | yes _ = just L
... | no _  = removeA a L >>= λ L′ → just (x ∷ L′)

removeA-den : ∀ ρ a L L′ → removeA a L ≡ just L′ → ∀ c → den ρ L c ≡ den ρ (a ∷ []) c + den ρ L′ c
removeA-den ρ a (x ∷ L) L′ e c with a ≟A x
removeA-den ρ (at y i b) (.(at y i b) ∷ L) .L refl c | yes refl =
  cong (_+ den ρ L c) (sym (+-zero′ (ρ y i b c)))
removeA-den ρ a (at y j c′ ∷ L) L′ e c | no _ with removeA a L in q
removeA-den ρ a (at y j c′ ∷ L) .(at y j c′ ∷ L″) refl c | no _ | just L″ =
  trans (cong (ρ y j c′ c +_) (removeA-den ρ a L L″ q c)) (+-swap (ρ y j c′ c) (den ρ (a ∷ []) c) (den ρ L″ c))
removeA-den ρ a (at y j c′ ∷ L) L′ () c | no _ | nothing

bagEq : Bag → Bag → Bool
bagEq []      []      = true
bagEq []      (_ ∷ _) = false
bagEq (a ∷ L) M with removeA a M
... | just M′ = bagEq L M′
... | nothing = false

bagEq-den : ∀ ρ L M → T (bagEq L M) → ∀ c → den ρ L c ≡ den ρ M c
bagEq-den ρ [] [] _ c = refl
bagEq-den ρ (at x i b ∷ L) M t c with removeA (at x i b) M in q
... | just M′ =
  trans (cong (ρ x i b c +_) (bagEq-den ρ L M′ t c))
        (sym (trans (removeA-den ρ (at x i b) M M′ q c) (cong (_+ den ρ M′ c) (+-zero′ (ρ x i b c)))))

M4 : Nat
M4 = 4

-- the dimension bound M of the symbolic check is a parameter (schOKM);
-- the degree-≤5 checks use M4
rulesOfM : Nat → List S.Guard → List Rule
rulesOfM M gs = addEqs [] (gEqs M gs)

rulesOf : List S.Guard → List Rule
rulesOf = rulesOfM M4

lvOK : List Rule → S.Tm → S.Tm → Nat → Bool
lvOK rs l r i = bagEq (norm rs (sv l i false)) (norm rs (sv r i false)) ∧
                bagEq (norm rs (sv l i true)) (norm rs (sv r i true))

record Sch : Set where
  constructor sch
  field
    vs  : List S.Tm
    gs  : List S.Guard
    lhs : S.Tm
    rhs : S.Tm

schOKM : Nat → Sch → Bool
schOKM M (sch vs gs l r) =
  occOK vs l ∧ occOK vs r ∧ all (λ g → occOK vs (fst g) ∧ occOK vs (snd g)) gs ∧
  bnd M l ∧ bnd M r ∧ all (lvOK (rulesOfM M gs) l r) (lvls M)

schOK : Sch → Bool
schOK = schOKM M4

private
  all-∈ : ∀ {A : Set} (p : A → Bool) xs {x} → T (all p xs) → x ∈L xs → T (p x)
  all-∈ p (x ∷ xs) t here      = fst (T∧ (p x) t)
  all-∈ p (x ∷ xs) t (there m) = all-∈ p xs (snd (T∧ (p x) t)) m

module Check (genTab : Nat → Nat → Tab) where
  open Eval genTab
  open Den genTab

  sound-schM : ∀ M e ρ → T (schOKM M e) → CellsV ρ (Sch.vs e) →
              (∀ {g} → g ∈L Sch.gs e → evS ρ (fst g) ≗ evS ρ (snd g)) →
              evS ρ (Sch.lhs e) ≗ evS ρ (Sch.rhs e)
  sound-schM M (sch vs gs l r) ρ t cs hg i b c with T∧ (occOK vs l) t
  ... | ol , t1 with T∧ (occOK vs r) t1
  ... | or , t2 with T∧ (all (λ g → occOK vs (fst g) ∧ occOK vs (snd g)) gs) t2
  ... | og , t3 with T∧ (bnd M l) t3
  ... | bl , t4 with T∧ (bnd M r) t4
  ... | br , ck =
    trans (sym (den-sv ρ l (occ-sound ρ vs l ol cs) i b c))
   (trans (lvl i b) (den-sv ρ r (occ-sound ρ vs r or cs) i b c))
    where
    occG : ∀ {g} → g ∈L gs → Occ ρ (fst g) × Occ ρ (snd g)
    occG {g} m with T∧ (occOK vs (fst g)) (all-∈ (λ g → occOK vs (fst g) ∧ occOK vs (snd g)) gs og m)
    ... | p , q = occ-sound ρ vs (fst g) p cs , occ-sound ρ vs (snd g) q cs
    symG : ∀ {g} → g ∈L gs → ⌜ sv (fst g) ⌝ ρ ≗ ⌜ sv (snd g) ⌝ ρ
    symG {g} m = ≗-trans (den-sv ρ (fst g) (fst (occG m))) (≗-trans (hg m) (≗-sym (den-sv ρ (snd g) (snd (occG m)))))
    vr : ValidR ρ (rulesOfM M gs)
    vr = addEqs-valid ρ [] (gEqs M gs) tt (gEqs-ok ρ M gs symG)
    atLv : ∀ i b → T (lvOK (rulesOfM M gs) l r i) → den ρ (sv l i b) c ≡ den ρ (sv r i b) c
    atLv i b t′ with T∧ (bagEq (norm (rulesOfM M gs) (sv l i false)) (norm (rulesOfM M gs) (sv r i false))) t′
    ... | f , tr with b
    ...   | false = trans (sym (norm-den ρ (rulesOfM M gs) (sv l i false) vr c))
                     (trans (bagEq-den ρ (norm (rulesOfM M gs) (sv l i false)) (norm (rulesOfM M gs) (sv r i false)) f c)
                            (norm-den ρ (rulesOfM M gs) (sv r i false) vr c))
    ...   | true  = trans (sym (norm-den ρ (rulesOfM M gs) (sv l i true) vr c))
                     (trans (bagEq-den ρ (norm (rulesOfM M gs) (sv l i true)) (norm (rulesOfM M gs) (sv r i true)) tr c)
                            (norm-den ρ (rulesOfM M gs) (sv r i true) vr c))
    lvl : ∀ i b → den ρ (sv l i b) c ≡ den ρ (sv r i b) c
    lvl i b with ord3 i (suc M)
    ... | LT p = atLv i b (all-∈ (lvOK (rulesOfM M gs) l r) (lvls M) ck (in-lvls M i p))
    ... | EQ refl rewrite vanish M l bl i b (n<sn M) | vanish M r br i b (n<sn M) = refl
    ... | GT p rewrite vanish M l bl i b (<-trans′ M (suc M) i (n<sn M) p)
                     | vanish M r br i b (<-trans′ M (suc M) i (n<sn M) p) = refl

  sound-sch : ∀ e ρ → T (schOK e) → CellsV ρ (Sch.vs e) →
              (∀ {g} → g ∈L Sch.gs e → evS ρ (fst g) ≗ evS ρ (snd g)) →
              evS ρ (Sch.lhs e) ≗ evS ρ (Sch.rhs e)
  sound-sch = sound-schM M4

------------------------------------------------------------------------
-- The schemas of presP4ω's comparison layer.

ofSchema : S.Schema → Sch
ofSchema e = sch (S.Schema.vars e) (S.Schema.guards e) (S.Schema.lhs e) (S.Schema.rhs e)

srcSch tgtSch : S.OpSpec → Sch
srcSch o = sch (S.OpSpec.args o) (S.OpSpec.guardsO o)
               (S.sF (S.dim (S.OpSpec.applied o)) (S.OpSpec.applied o)) (S.OpSpec.srcO o)
tgtSch o = sch (S.OpSpec.args o) (S.OpSpec.guardsO o)
               (S.tF (S.dim (S.OpSpec.applied o)) (S.OpSpec.applied o)) (S.OpSpec.tgtO o)

cmp-ok : T (all (λ e → schOK (ofSchema e)) S.comparisons)
cmp-ok = tt

outer-ok : T (all (λ e → schOK (ofSchema e)) S.outerEqs)
outer-ok = tt

ops-ok : T (all (λ o → schOK (srcSch o) ∧ schOK (tgtSch o)) S.compOps)
ops-ok = tt

-- the degree-5 operations (S50 (b)): boundaries of the ten `ruleOps`
-- (W, N_L, N_R, U_r, U_t, h₁, H_L, H_R, K, J), read strictly
ops5-ok : T (all (λ o → schOK (srcSch o) ∧ schOK (tgtSch o)) S.ruleOps)
ops5-ok = tt

private
  ≡→≗ : ∀ {A B : Tab} → A ≡ B → A ≗ B
  ≡→≗ refl = ≗-refl

------------------------------------------------------------------------
-- The chain model of presP4ω.

module ChainP4 (GS : GenSet) (genTab : Nat → Nat → Tab)
  (gsrc-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (sF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gs GS i))
  (gtgt-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (tF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gt GS i))
  where
  open Eval genTab
  open Chain GS genTab gsrc-ok gtgt-ok
  open ChainEqs GS genTab gsrc-ok gtgt-ok using (sat-eq′)
  open Check genTab
  open Models presP4ω GS
  open Free presP4ω GS

  private
    fromS : ∀ σ s t → ev (sub σ s) ≗ ev (sub σ t) → evS ρ[ σ ] s ≗ evS ρ[ σ ] t
    fromS σ s t e = ≗-trans (≡→≗ (sym (ev-sub σ s))) (≗-trans e (≡→≗ (ev-sub σ t)))

    runSch : ∀ e σ → T (schOK e) → ArgsC σ (Sch.vs e) → GuardsC σ (Sch.gs e) →
             ev (sub σ (Sch.lhs e)) ≗ ev (sub σ (Sch.rhs e))
    runSch e σ ok ha hg =
      toS σ (Sch.lhs e) (Sch.rhs e)
        (sound-sch e ρ[ σ ] ok (λ {a} m → cellV σ (varName a) (snd (ha m)))
                               (λ {g} m → fromS σ (fst g) (snd g) (hg m)))

    cong-cmp : ∀ {o σ τ} → o ∈L S.compOps →
               (∀ {a} → a ∈L S.OpSpec.args o → ev (σ (varName a)) ≗ ev (τ (varName a))) →
               ev (sub σ (S.OpSpec.applied o)) ≗ ev (sub τ (S.OpSpec.applied o))
    cong-cmp here h = trunc-≗ 2 false (along-≗ 0 (h here) (h (there here)))
    cong-cmp (there here) h = trunc-≗ 3 false (along-≗ 0 (h here) (h (there here)))
    cong-cmp (there (there here)) h = trunc-≗ 3 false (along-≗ 0 (h here) (h (there here)))
    cong-cmp (there (there (there here))) h = trunc-≗ 3 false (along-≗ 1 (h here) (h (there here)))
    cong-cmp (there (there (there (there here)))) h = trunc-≗ 3 false (along-≗ 0 (h here) (h (there here)))
    cong-cmp (there (there (there (there (there ()))))) h

    opOK : ∀ {o} → o ∈L S.compOps → T (schOK (srcSch o)) × T (schOK (tgtSch o))
    opOK {o} m = T∧ (schOK (srcSch o)) (all-∈ (λ o → schOK (srcSch o) ∧ schOK (tgtSch o)) S.compOps ops-ok m)

  chainModelP4 : Model
  chainModelP4 = record
    { M = Tab ; _≈_ = _≗_ ; ≈-refl = ≗-refl ; ≈-sym = ≗-sym ; ≈-trans = ≗-trans ; ev = evM
    ; def-gen = λ _ → tt ; def-s = λ _ _ → tt ; def-t = λ _ _ → tt ; def-op = λ _ _ _ _ → tt
    ; cong-s = λ {n} e → trunc-≗ (n ∸ 1) false e
    ; cong-t = λ {n} e → trunc-≗ (n ∸ 1) true e
    ; cong-op = λ { (inj₁ m) h → cong-op′ m h ; (inj₂ m) h → cong-cmp m h }
    ; sat-eq = λ { {e} {σ} (inj₁ m) ha hg → sat-eq′ m ha hg
                 ; {e} {σ} (inj₂ (inj₁ m)) ha hg →
                     runSch (ofSchema e) σ (all-∈ (λ e → schOK (ofSchema e)) S.comparisons cmp-ok m) ha hg
                 ; {e} {σ} (inj₂ (inj₂ m)) ha hg →
                     runSch (ofSchema e) σ (all-∈ (λ e → schOK (ofSchema e)) S.outerEqs outer-ok m) ha hg }
    ; sat-src = λ { (inj₁ m) ns ha hg → sat-src′ m ns ha hg
                  ; {o} {σ} (inj₂ m) _ ha hg → runSch (srcSch o) σ (fst (opOK m)) ha hg }
    ; sat-tgt = λ { (inj₁ m) ns ha hg → sat-tgt′ m ns ha hg
                  ; {o} {σ} (inj₂ m) _ ha hg → runSch (tgtSch o) σ (snd (opOK m)) ha hg }
    ; sat-gsrc = gsrc-ok ; sat-gtgt = gtgt-ok
    }

  open Soundness chainModelP4 using (sound)

  -- ≐ in F_presP4ω(Γ) implies equal chain tables.
  sound≗P4 : ∀ {x y} → x ≐ y → ev x ≗ ev y
  sound≗P4 = sound

------------------------------------------------------------------------
-- The chain model of presP5ω (presP4ω plus the degree-5 operations).

private
  len : ∀ {A : Set} → List A → Nat
  len []       = 0
  len (_ ∷ xs) = suc (len xs)

ruleOps-ten : len S.ruleOps ≡ 10
ruleOps-ten = refl

module ChainP5 (GS : GenSet) (genTab : Nat → Nat → Tab)
  (gsrc-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (sF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gs GS i))
  (gtgt-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (tF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gt GS i))
  where
  open Eval genTab
  open Chain GS genTab gsrc-ok gtgt-ok using (cellV; toS; ρ[_]; ArgsC; GuardsC; evM)
  open ChainP4 GS genTab gsrc-ok gtgt-ok using (chainModelP4)
  open Check genTab
  module M4 = Models presP4ω GS
  open Models presP5ω GS
  open Free presP5ω GS

  private
    fromS : ∀ σ s t → ev (sub σ s) ≗ ev (sub σ t) → evS ρ[ σ ] s ≗ evS ρ[ σ ] t
    fromS σ s t e = ≗-trans (≡→≗ (sym (ev-sub σ s))) (≗-trans e (≡→≗ (ev-sub σ t)))

    runSch : ∀ e σ → T (schOK e) → ArgsC σ (Sch.vs e) → GuardsC σ (Sch.gs e) →
             ev (sub σ (Sch.lhs e)) ≗ ev (sub σ (Sch.rhs e))
    runSch e σ ok ha hg =
      toS σ (Sch.lhs e) (Sch.rhs e)
        (sound-sch e ρ[ σ ] ok (λ {a} m → cellV σ (varName a) (snd (ha m)))
                               (λ {g} m → fromS σ (fst g) (snd g) (hg m)))

    cong-op5 : ∀ {o σ τ} → o ∈L S.ruleOps →
               (∀ {a} → a ∈L S.OpSpec.args o → ev (σ (varName a)) ≗ ev (τ (varName a))) →
               ev (sub σ (S.OpSpec.applied o)) ≗ ev (sub τ (S.OpSpec.applied o))
    cong-op5 here h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there here) h = trunc-≗ 4 false (along-≗ 1 (h here) (h (there here)))
    cong-op5 (there (there here)) h = trunc-≗ 4 false (along-≗ 1 (h here) (h (there here)))
    cong-op5 (there (there (there here))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there here)))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there here))))) h = trunc-≗ 4 false (along-≗ 1 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there (there here)))))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there (there (there here))))))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there (there (there (there here)))))))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there (there (there (there (there here))))))))) h = trunc-≗ 4 false (along-≗ 0 (h here) (h (there here)))
    cong-op5 (there (there (there (there (there (there (there (there (there (there ())))))))))) h

    sk∸k : ∀ k → suc k ∸ k ≡ 1
    sk∸k zero = refl
    sk∸k (suc k) = sk∸k k

    src-v : ∀ k x → S.src (S.v (suc (suc k)) x) ≡ S.sF (suc (suc k)) (S.v (suc (suc k)) x)
    src-v k x rewrite sk∸k k = refl
    tgt-v : ∀ k x → S.tgt (S.v (suc (suc k)) x) ≡ S.tF (suc (suc k)) (S.v (suc (suc k)) x)
    tgt-v k x rewrite sk∸k k = refl

    Fv Gv : Nat → S.Tm
    Fv k = S.v (suc (suc k)) "F"
    Gv k = S.v (suc (suc k)) "G"

    evS-sqSrc : ∀ k ρ → evS ρ (S.sqSrcT (suc (suc k)) (Fv k) (Gv k)) ≡ sqSTab k (ρ "F") (ρ "G")
    evS-sqSrc k ρ rewrite src-v k "F" | tgt-v k "G" = refl
    evS-sqTgt : ∀ k ρ → evS ρ (S.sqTgtT (suc (suc k)) (Fv k) (Gv k)) ≡ sqTTab k (ρ "F") (ρ "G")
    evS-sqTgt k ρ rewrite src-v k "G" | tgt-v k "F" = refl

    -- squares: both boundaries are the composite along the cut k
    sq-src-ok : ∀ k σ → trunc (suc (suc k)) false (cut (suc (suc k)) (along k (ev (σ "F")) (ev (σ "G"))))
                        ≗ ev (sub σ (S.sqSrcT (suc (suc k)) (Fv k) (Gv k)))
    sq-src-ok k σ =
      ≗-trans (trunc-cut-same (suc (suc k)) false _)
      (≗-trans (≗-sym (sq-src k (ev (σ "F")) (ev (σ "G"))))
               (≡→≗ (sym (trans (ev-sub σ (S.sqSrcT (suc (suc k)) (Fv k) (Gv k)))
                                 (evS-sqSrc k (λ x → ev (σ x)))))))
    sq-tgt-ok : ∀ k σ → trunc (suc (suc k)) true (cut (suc (suc k)) (along k (ev (σ "F")) (ev (σ "G"))))
                        ≗ ev (sub σ (S.sqTgtT (suc (suc k)) (Fv k) (Gv k)))
    sq-tgt-ok k σ =
      ≗-trans (trunc-cut-same (suc (suc k)) true _)
      (≗-trans (≗-sym (sq-tgt k (ev (σ "F")) (ev (σ "G"))))
               (≡→≗ (sym (trans (ev-sub σ (S.sqTgtT (suc (suc k)) (Fv k) (Gv k)))
                                 (evS-sqTgt k (λ x → ev (σ x)))))))

    -- a square equals the identity on its source (idEq), read strictly
    sq-id-ok : ∀ k σ → ev (sub σ (S.opT (S.sqT (suc (suc k))) (Fv k) (Gv k)))
                       ≗ ev (sub σ (S.idT (suc (suc k)) (S.sqSrcT (suc (suc k)) (Fv k) (Gv k))))
    sq-id-ok k σ =
      ≗-trans (≗-sym (trunc-cut-same (suc (suc k)) false X))
      (≗-trans (≗-sym (trunc-cut-same (suc (suc k)) false (cut (suc (suc k)) X)))
               (trunc-≗ (suc (suc k)) false (sq-src-ok k σ)))
      where X = along k (ev (σ "F")) (ev (σ "G"))

    op5OK : ∀ {o} → o ∈L S.ruleOps → T (schOK (srcSch o)) × T (schOK (tgtSch o))
    op5OK {o} m = T∧ (schOK (srcSch o)) (all-∈ (λ o → schOK (srcSch o) ∧ schOK (tgtSch o)) S.ruleOps ops5-ok m)

  chainModelP5 : Model
  chainModelP5 = record
    { M = Tab ; _≈_ = _≗_ ; ≈-refl = ≗-refl ; ≈-sym = ≗-sym ; ≈-trans = ≗-trans ; ev = evM
    ; def-gen = λ _ → tt ; def-s = λ _ _ → tt ; def-t = λ _ _ → tt ; def-op = λ _ _ _ _ → tt
    ; cong-s = λ {n} e → trunc-≗ (n ∸ 1) false e
    ; cong-t = λ {n} e → trunc-≗ (n ∸ 1) true e
    ; cong-op = λ { (inj₁ m) h → M4.Model.cong-op chainModelP4 m h
                  ; (inj₂ (inj₁ m)) h → cong-op5 m h
                  ; (inj₂ (inj₂ (k , refl))) h →
                      trunc-≗ (suc (suc k)) false (along-≗ k (h here) (h (there here))) }
    ; sat-eq = λ m ha hg → M4.Model.sat-eq chainModelP4 m ha hg
    ; sat-src = λ { (inj₁ m) ns ha hg → M4.Model.sat-src chainModelP4 m ns ha hg
                  ; {o} {σ} (inj₂ (inj₁ m)) _ ha hg → runSch (srcSch o) σ (fst (op5OK m)) ha hg
                  ; {_} {σ} (inj₂ (inj₂ (k , refl))) _ _ _ → sq-src-ok k σ }
    ; sat-tgt = λ { (inj₁ m) ns ha hg → M4.Model.sat-tgt chainModelP4 m ns ha hg
                  ; {o} {σ} (inj₂ (inj₁ m)) _ ha hg → runSch (tgtSch o) σ (snd (op5OK m)) ha hg
                  ; {_} {σ} (inj₂ (inj₂ (k , refl))) _ _ _ → sq-tgt-ok k σ }
    ; sat-gsrc = gsrc-ok ; sat-gtgt = gtgt-ok
    }

  open Soundness chainModelP5 using (sound)

  -- ≐ in F_presP5ω(Γ) implies equal chain tables.
  sound≗P5 : ∀ {x y} → x ≐ y → ev x ≗ ev y
  sound≗P5 = sound

  -- The same tables model the squares set to identities
  -- (InnerTrivial.trivialize presP5ω IsSquare: square = id on its
  -- source, in every degree), so that quotient is not degenerate.
  module MS = Models (trivialize presP5ω IsSquare) GS

  chainModelSq : MS.Model
  chainModelSq = record
    { M = Tab ; _≈_ = _≗_ ; ≈-refl = ≗-refl ; ≈-sym = ≗-sym ; ≈-trans = ≗-trans ; ev = evM
    ; def-gen = λ _ → tt ; def-s = λ _ _ → tt ; def-t = λ _ _ → tt ; def-op = λ _ _ _ _ → tt
    ; cong-s = λ {n} e → trunc-≗ (n ∸ 1) false e
    ; cong-t = λ {n} e → trunc-≗ (n ∸ 1) true e
    ; cong-op = Model.cong-op chainModelP5
    ; sat-eq = λ { (inj₁ m) ha hg → Model.sat-eq chainModelP5 m ha hg
                 ; {_} {σ} (inj₂ (_ , (k , refl) , refl)) _ _ → sq-id-ok k σ }
    ; sat-src = Model.sat-src chainModelP5
    ; sat-tgt = Model.sat-tgt chainModelP5
    ; sat-gsrc = gsrc-ok ; sat-gtgt = gtgt-ok
    }

  -- ≐ in F_{trivialize presP5ω IsSquare}(Γ) implies equal chain tables.
  sound≗Sq : ∀ {x y} → Free._≐_ (trivialize presP5ω IsSquare) GS x y → ev x ≗ ev y
  sound≗Sq = MS.Soundness.sound chainModelSq
