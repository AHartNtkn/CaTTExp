------------------------------------------------------------------------
-- What the node claims of CaTTExp.Dag.ExTable mean.
--
-- A node table X (with its claims) is read against a term table R
-- (CaTTExp.Dag.Table). Rep N n e says that node n stands for the
-- expression e of CaTTExp.Cones, every variable below N; RepTy is the
-- same for symbolic types. okNode is the local check of one node's
-- claims. When every node passes it (AllOK), the claims are true:
--
--   tyRep : the claimed type of n is the symbolic type tyF f K e,
--   evRep : the claimed term id of n unfolds to the evaluation evF f K e,
--
-- for every fuel f above the claimed bound, in every context K whose
-- variables below N have the types the variable nodes claim (Inv).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Cones
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.ExTable
open import CaTTExp.Dag.Lemmas using (just-inj)
import CaTTExp.Dag.Unfold

module CaTTExp.Dag.ExSem (R : Nat → Maybe Item) (X : Nat → Maybe XNode)
                         (vnode : Nat → Maybe Nat) (v0n : Nat) where

open CaTTExp.Dag.Unfold R

------------------------------------------------------------------------
-- Claims

itOf : Nat → Maybe XIt
itOf n with X n
... | just nd = just (XNode.it nd)
... | nothing = nothing

tyOf : Nat → DTy
tyOf n with X n
... | just nd = XNode.ty nd
... | nothing = dob

evOf htOf hvOf : Nat → Nat
evOf n with X n
... | just nd = XNode.ev nd
... | nothing = 0
htOf n with X n
... | just nd = XNode.ht nd
... | nothing = 0
hvOf n with X n
... | just nd = XNode.hv nd
... | nothing = 0

-- The evaluated type of a symbolic type.
evR : DTy → RTy
evR dob          = ⋆ᵣ
evR (dhom A s t) = arrᵣ (evR A) (evOf s) (evOf t)

------------------------------------------------------------------------
-- Cells over the term table, mirroring Cell, diskList and restDisk.

RCell : Set
RCell = Nat × RTy

rdim : RTy → Nat
rdim ⋆ᵣ           = 0
rdim (arrᵣ A _ _) = suc (rdim A)

srcR tgtR : RCell → RCell
srcR (_ , arrᵣ A s _) = s , A
srcR (i , ⋆ᵣ)         = i , ⋆ᵣ
tgtR (_ , arrᵣ A _ t) = t , A
tgtR (i , ⋆ᵣ)         = i , ⋆ᵣ

diskGoR : Nat → RCell → List Nat
diskGoR zero    c = fst c ∷ []
diskGoR (suc n) c = diskGoR n (srcR c) ++ (fst (tgtR c) ∷ fst c ∷ [])

restGoR : Nat → Nat → RCell → List Nat
restGoR k zero    c = []
restGoR k (suc n) c = if rdim (snd c) ==ℕ k then []
                      else (restGoR k n (srcR c) ++ (fst (tgtR c) ∷ fst c ∷ []))

revApp : List Nat → List Nat → List Nat
revApp []       acc = acc
revApp (x ∷ xs) acc = revApp xs (x ∷ acc)

-- The arguments (last first) of the composite of two cells along k.
binArgs : Nat → RCell → RCell → List Nat
binArgs k u w = revApp (diskGoR (rdim (snd u)) u ++ restGoR k (rdim (snd w)) w) []

-- The type of the coherence of u ∗_k w, for cells of dimensions p, q
-- (a copy of the type in CaTTExp.Cones.binF; it depends on the
-- dimensions only).
binA : Nat → Nat → Nat → Nat → Ty
binA fl k p q = if r ==ℕ suc k then arr (snd (srcC gu)) (fst (srcC gu)) (fst (tgtC gw))
                else arr (snd s') (fst s') (fst t')
  where
  r = max p q
  P = Glue k p q
  gu = gen P (p + p)
  gw = gen P (len P ∸ 1)
  lo hi : Cell → Cell
  lo c = if dimC c <ℕ r then c else srcC c
  hi c = if dimC c <ℕ r then c else tgtC c
  s' = binF fl k (lo gu) (lo gw)
  t' = binF fl k (hi gu) (hi gw)

binF-fst : ∀ fl k u w → fst (binF (suc fl) k u w) ≡
           coh (Glue k (dimC u) (dimC w)) (binA fl k (dimC u) (dimC w)) ⟪ diskList u ++ restDisk k w ⟫
binF-fst fl k u w = refl

------------------------------------------------------------------------
-- The local check of a node

_≤?_ : Nat → Nat → Bool
a ≤? b = a <ℕ suc b

listEq : List Nat → List Nat → Bool
listEq []       []       = true
listEq (x ∷ xs) (y ∷ ys) = (x ==ℕ y) ∧ listEq xs ys
listEq _        _        = false

isV : Maybe Item → Nat → Bool
isV (just (V j)) i = j ==ℕ i
isV _            i = false

isN : Maybe Nat → Nat → Bool
isN (just m) n = m ==ℕ n
isN nothing  n = false

-- Every component of a type can be evaluated with the fuel that evTyF
-- g gives it.
evTyOK : Nat → DTy → Bool
evTyOK g       dob          = true
evTyOK zero    (dhom A s t) = false
evTyOK (suc g) (dhom A s t) = (hvOf s <ℕ g) ∧ ((hvOf t <ℕ g) ∧ evTyOK g A)

-- The head and arguments of a composite's term.
binOKH : Nat → RCell → RCell → List Nat → Maybe Item → Bool
binOKH k u w as (just (H c A)) =
  (⟦ c ⟧c ==Ctx Glue k (rdim (snd u)) (rdim (snd w))) ∧
  ((⟦ A ⟧ty ==Ty binA (max (rdim (snd u)) (rdim (snd w))) k (rdim (snd u)) (rdim (snd w))) ∧
   listEq as (binArgs k u w))
binOKH k u w as _ = false

binOKI : Nat → RCell → RCell → Maybe Item → Bool
binOKI k u w (just (C h as)) = binOKH k u w as (R h)
binOKI k u w _               = false

binOK : Nat → RCell → RCell → Nat → Bool
binOK k u w e = binOKI k u w (R e)

-- lo and hi of CaTTExp.Cones.tyF on a composite of dimension r.
loD hiD : Nat → DTy → Nat → Nat
loD r D e = if ddim D <ℕ r then e else dsrc v0n D
hiD r D e = if ddim D <ℕ r then e else dtgt v0n D

module _ (n : Nat) (nd : XNode) where
  private
    nty = XNode.ty nd
    nht = XNode.ht nd
    nhv = XNode.hv nd
    nev = XNode.ev nd
    nsn = XNode.sn nd
    ntn = XNode.tn nd

  -- The type claim of bn k a b, by the case r = k + 1 (r the larger
  -- dimension of the factors) of CaTTExp.Cones.tyF.
  tyokC : Bool → Nat → Nat → Nat → Nat → Bool
  tyokC true  k a b r = nty ==D dhom (dbase (tyOf a)) (dsrc v0n (tyOf a)) (dtgt v0n (tyOf b))
  tyokC false k a b r =
    isX (itOf nsn) (xbn k (loD r (tyOf a) a) (loD r (tyOf b) b)) ∧
    (isX (itOf ntn) (xbn k (hiD r (tyOf a) a) (hiD r (tyOf b) b)) ∧
     ((nty ==D dhom (tyOf nsn) nsn ntn) ∧ (htOf nsn <ℕ nht)))

  tyokB : Nat → Nat → Nat → Bool
  tyokB k a b = tyokC (r ==ℕ suc k) k a b r
    where r = max (ddim (tyOf a)) (ddim (tyOf b))

  htokB hvokB : Nat → Nat → Bool
  htokB a b = (htOf a <ℕ nht) ∧ (htOf b <ℕ nht)
  hvokB a b = (suc (hvOf a) <ℕ nhv) ∧ ((suc (hvOf b) <ℕ nhv) ∧
              (evTyOK (nhv ∸ 1) (tyOf a) ∧ evTyOK (nhv ∸ 1) (tyOf b)))

  okBn : Nat → Nat → Nat → Bool
  okBn k a b = tyokB k a b ∧ (htokB a b ∧ (hvokB a b ∧
               binOK k (evOf a , evR (tyOf a)) (evOf b , evR (tyOf b)) nev))

  okIt : XIt → Bool
  okIt (xv i)       = isN (vnode i) n ∧ isV (R nev) i
  okIt (xbn k a b)  = okBn k a b
  okIt (xraw w a b) = (nty ==D dhom (tyOf a) a b) ∧ ((htOf a <ℕ nht) ∧ (nev ==ℕ w))

  -- 64 is the fuel constant of CaTTExp.Cones, below every fuelOf K.
  okNode : Bool
  okNode = okIt (XNode.it nd) ∧ ((nht <ℕ 64) ∧ ((nhv <ℕ 64) ∧ evTyOK 64 nty))

AllOK : Set
AllOK = ∀ n nd → X n ≡ just nd → T (okNode n nd)

------------------------------------------------------------------------
-- Representation

data Rep (N : Nat) : Nat → Ex → Set where
  rv   : ∀ {n i} → itOf n ≡ just (xv i) → T (i <ℕ N) → Rep N n (v i)
  rbn  : ∀ {n k a b ea eb} → itOf n ≡ just (xbn k a b) →
         Rep N a ea → Rep N b eb → Rep N n (bn k ea eb)
  rraw : ∀ {n w a b ea eb} → itOf n ≡ just (xraw w a b) →
         Rep N a ea → Rep N b eb → Rep N n (raw ⟦ w ⟧ ea eb)

data RepTy (N : Nat) : DTy → ExTy → Set where
  tob  : RepTy N dob ob
  thom : ∀ {A A' s s' t t'} → RepTy N A A' → Rep N s s' → Rep N t t' →
         RepTy N (dhom A s t) (hom A' s' t')

-- Raising the bound.
rep-mono : ∀ {N M n e} → T (N <ℕ suc M) → Rep N n e → Rep M n e
rep-mono {N} {M} le (rv {i = i} x p) = rv x (<-pred i N M p le)
rep-mono le (rbn x ra rb) = rbn x (rep-mono le ra) (rep-mono le rb)
rep-mono le (rraw x ra rb) = rraw x (rep-mono le ra) (rep-mono le rb)

repTy-mono : ∀ {N M D A} → T (N <ℕ suc M) → RepTy N D A → RepTy M D A
repTy-mono le tob = tob
repTy-mono le (thom r s t) = thom (repTy-mono le r) (rep-mono le s) (rep-mono le t)

------------------------------------------------------------------------
-- Reading the claims of a node

node-of : ∀ {n x} → itOf n ≡ just x → Σ XNode (λ nd → (X n ≡ just nd) × (XNode.it nd ≡ x))
node-of {n} e with X n
node-of refl | just nd = nd , (refl , refl)

tyOf-of : ∀ {n nd} → X n ≡ just nd → tyOf n ≡ XNode.ty nd
tyOf-of {n} e with X n
tyOf-of refl | just nd = refl

evOf-of : ∀ {n nd} → X n ≡ just nd → evOf n ≡ XNode.ev nd
evOf-of {n} e with X n
evOf-of refl | just nd = refl

htOf-of : ∀ {n nd} → X n ≡ just nd → htOf n ≡ XNode.ht nd
htOf-of {n} e with X n
htOf-of refl | just nd = refl

hvOf-of : ∀ {n nd} → X n ≡ just nd → hvOf n ≡ XNode.hv nd
hvOf-of {n} e with X n
hvOf-of refl | just nd = refl

-- The check of the node's own item.
okIt-of : AllOK → ∀ {n nd x} → X n ≡ just nd → XNode.it nd ≡ x → T (okIt n nd x)
okIt-of ok {n} {nd} e refl = ∧-fst (ok n nd e)

okG-of : AllOK → ∀ {n nd} → X n ≡ just nd →
         T ((XNode.ht nd <ℕ 64) ∧ ((XNode.hv nd <ℕ 64) ∧ evTyOK 64 (XNode.ty nd)))
okG-of ok {n} {nd} e = ∧-snd {okIt n nd (XNode.it nd)} (ok n nd e)

rep-node : ∀ {N n e} → Rep N n e → Σ XNode (λ nd → X n ≡ just nd)
rep-node (rv x _)     = fst (node-of x) , fst (snd (node-of x))
rep-node (rbn x _ _)  = fst (node-of x) , fst (snd (node-of x))
rep-node (rraw x _ _) = fst (node-of x) , fst (snd (node-of x))

------------------------------------------------------------------------
-- Symbolic types

dim-rep : ∀ {N D A} → RepTy N D A → dimE A ≡ ddim D
dim-rep tob          = refl
dim-rep (thom r _ _) = cong suc (dim-rep r)

base-rep : ∀ {N D A} → RepTy N D A → RepTy N (dbase D) (baseE A)
base-rep tob          = tob
base-rep (thom r _ _) = r

module _ {N : Nat} (v0r : Rep N v0n (v 0)) where
  src-rep : ∀ {D A} → RepTy N D A → Rep N (dsrc v0n D) (srcE A)
  src-rep tob          = v0r
  src-rep (thom _ s _) = s

  tgt-rep : ∀ {D A} → RepTy N D A → Rep N (dtgt v0n D) (tgtE A)
  tgt-rep tob          = v0r
  tgt-rep (thom _ _ t) = t

if-rep : ∀ {N} c {x y e e'} → Rep N x e → Rep N y e' →
         Rep N (if c then x else y) (if c then e else e')
if-rep true  r _ = r
if-rep false _ r = r

isN-sound : ∀ m n → T (isN m n) → m ≡ just n
isN-sound (just m) n p = cong just (==ℕ-sound m n p)

-- The context K agrees with the variable nodes' type claims below N.
Inv : Nat → ExCtx → Set
Inv N K = ∀ i n → T (i <ℕ N) → vnode i ≡ just n → RepTy N (tyOf n) (nth ob K i)

module TyRep (ok : AllOK) {N : Nat} (v0r : Rep N v0n (v 0)) {K : ExCtx} (inv : Inv N K) where

  private
    tyBn : ∀ {f n nd k a b ea eb A B} → X n ≡ just nd →
           T (tyokC n nd (max (ddim (tyOf a)) (ddim (tyOf b)) ==ℕ suc k) k a b
                         (max (ddim (tyOf a)) (ddim (tyOf b)))) →
           T (XNode.ht nd <ℕ suc f) →
           Rep N a ea → Rep N b eb → RepTy N (tyOf a) A → RepTy N (tyOf b) B →
           (∀ m e → Rep N m e → T (htOf m <ℕ f) → RepTy N (tyOf m) (tyF f K e)) →
           RepTy N (XNode.ty nd)
             (if max (dimE A) (dimE B) ==ℕ suc k then hom (baseE A) (srcE A) (tgtE B)
              else hom (tyF f K (bn k (if dimE A <ℕ max (dimE A) (dimE B) then ea else srcE A)
                                      (if dimE B <ℕ max (dimE A) (dimE B) then eb else srcE B)))
                       (bn k (if dimE A <ℕ max (dimE A) (dimE B) then ea else srcE A)
                             (if dimE B <ℕ max (dimE A) (dimE B) then eb else srcE B))
                       (bn k (if dimE A <ℕ max (dimE A) (dimE B) then ea else tgtE A)
                             (if dimE B <ℕ max (dimE A) (dimE B) then eb else tgtE B)))
    tyBn {f} {n} {nd} {k} {a} {b} {ea} {eb} {A} {B} e c hf ra rb RA RB ih
      rewrite dim-rep RA | dim-rep RB
      with max (ddim (tyOf a)) (ddim (tyOf b)) ==ℕ suc k
    ... | true =
      subst (λ D → RepTy N D _)
        (sym (==D-sound (XNode.ty nd) (dhom (dbase (tyOf a)) (dsrc v0n (tyOf a)) (dtgt v0n (tyOf b))) c))
        (thom (base-rep RA) (src-rep v0r RA) (tgt-rep v0r RB))
    ... | false =
      let r = max (ddim (tyOf a)) (ddim (tyOf b))
          c₁ = ∧-snd {isX (itOf (XNode.sn nd)) (xbn k (loD r (tyOf a) a) (loD r (tyOf b) b))} c
          c₂ = ∧-snd {isX (itOf (XNode.tn nd)) (xbn k (hiD r (tyOf a) a) (hiD r (tyOf b) b))} c₁
          rs = rbn (isX-sound _ _ (∧-fst c))
                   (if-rep (ddim (tyOf a) <ℕ r) ra (src-rep v0r RA))
                   (if-rep (ddim (tyOf b) <ℕ r) rb (src-rep v0r RB))
          rt = rbn (isX-sound _ _ (∧-fst c₁))
                   (if-rep (ddim (tyOf a) <ℕ r) ra (tgt-rep v0r RA))
                   (if-rep (ddim (tyOf b) <ℕ r) rb (tgt-rep v0r RB))
          hs = <-pred (htOf (XNode.sn nd)) (XNode.ht nd) f
                 (∧-snd {XNode.ty nd ==D dhom (tyOf (XNode.sn nd)) (XNode.sn nd) (XNode.tn nd)} c₂) hf
      in subst (λ D → RepTy N D _) (sym (==D-sound _ _ (∧-fst c₂)))
           (thom (ih (XNode.sn nd) _ rs hs) rs rt)

  tyRep : ∀ f n e → Rep N n e → T (htOf n <ℕ f) → RepTy N (tyOf n) (tyF f K e)
  tyRep (suc f) n (v i) (rv x p) h with node-of x
  ... | nd , (e , refl) =
    inv i n p (isN-sound _ _ (∧-fst (okIt-of ok e refl)))
  tyRep (suc f) n (raw _ ea eb) (rraw {w = w} {a} {b} x ra rb) h with node-of x
  ... | nd , (e , refl) =
    let c = okIt-of ok e refl
        ha = <-pred (htOf a) (XNode.ht nd) f (∧-fst (∧-snd {XNode.ty nd ==D dhom (tyOf a) a b} c))
                    (subst (λ z → T (z <ℕ suc f)) (htOf-of e) h)
    in subst (λ D → RepTy N D _) (sym (trans (tyOf-of e) (==D-sound _ _ (∧-fst c))))
         (thom (tyRep f a ea ra ha) ra rb)
  tyRep (suc f) n (bn k ea eb) (rbn {a = a} {b} x ra rb) h with node-of x
  ... | nd , (e , refl) =
    let c = okIt-of ok e refl
        hn = subst (λ z → T (z <ℕ suc f)) (htOf-of e) h
        ht = ∧-fst (∧-snd {tyokB n nd k a b} c)
        ha = <-pred (htOf a) (XNode.ht nd) f (∧-fst ht) hn
        hb = <-pred (htOf b) (XNode.ht nd) f (∧-snd {htOf a <ℕ XNode.ht nd} ht) hn
    in subst (λ D → RepTy N D _) (sym (tyOf-of e))
         (tyBn e (∧-fst c) hn ra rb (tyRep f a ea ra ha) (tyRep f b eb rb hb)
               (λ m e' r' h' → tyRep f m e' r' h'))

------------------------------------------------------------------------
-- Cells over the table unfold to cells

cellR : RCell → Cell
cellR (i , A) = ⟦ i ⟧ , ⟦ A ⟧ty

dim-⟦⟧ : ∀ A → dim ⟦ A ⟧ty ≡ rdim A
dim-⟦⟧ ⋆ᵣ           = refl
dim-⟦⟧ (arrᵣ A _ _) = cong suc (dim-⟦⟧ A)

srcC-R : ∀ c → srcC (cellR c) ≡ cellR (srcR c)
srcC-R (i , ⋆ᵣ)         = refl
srcC-R (i , arrᵣ A s t) = refl

tgtC-R : ∀ c → tgtC (cellR c) ≡ cellR (tgtR c)
tgtC-R (i , ⋆ᵣ)         = refl
tgtC-R (i , arrᵣ A s t) = refl

map-++ : ∀ {A B : Set} (f : A → B) xs ys → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

diskGo-R : ∀ n c → diskGo n (cellR c) ≡ map ⟦_⟧ (diskGoR n c)
diskGo-R zero    c = refl
diskGo-R (suc n) c
  rewrite srcC-R c | tgtC-R c | diskGo-R n (srcR c)
        | map-++ ⟦_⟧ (diskGoR n (srcR c)) (fst (tgtR c) ∷ fst c ∷ []) = refl

restGo-R : ∀ k n c → restGo k n (cellR c) ≡ map ⟦_⟧ (restGoR k n c)
restGo-R k zero    c = refl
restGo-R k (suc n) c rewrite dim-⟦⟧ (snd c) with rdim (snd c) ==ℕ k
... | true  = refl
... | false
  rewrite srcC-R c | tgtC-R c | restGo-R k n (srcR c)
        | map-++ ⟦_⟧ (restGoR k n (srcR c)) (fst (tgtR c) ∷ fst c ∷ []) = refl

subGo-R : ∀ L acc → subGo ⟦ acc ⟧s (map ⟦_⟧ L) ≡ ⟦ revApp L acc ⟧s
subGo-R []       acc = refl
subGo-R (x ∷ xs) acc = subGo-R xs (x ∷ acc)

listEq-sound : ∀ xs ys → T (listEq xs ys) → xs ≡ ys
listEq-sound []       []       _ = refl
listEq-sound (x ∷ xs) (y ∷ ys) p =
  cong₂ _∷_ (==ℕ-sound x y (∧-fst p)) (listEq-sound xs ys (∧-snd {x ==ℕ y} p))

-- The arguments of a composite.
binArgs-R : ∀ k u w → ⟪ diskList (cellR u) ++ restDisk k (cellR w) ⟫ ≡ ⟦ binArgs k u w ⟧s
binArgs-R k u w
  rewrite dim-⟦⟧ (snd u) | dim-⟦⟧ (snd w)
        | diskGo-R (rdim (snd u)) u | restGo-R k (rdim (snd w)) w
        | sym (map-++ ⟦_⟧ (diskGoR (rdim (snd u)) u) (restGoR k (rdim (snd w)) w))
  = subGo-R (diskGoR (rdim (snd u)) u ++ restGoR k (rdim (snd w)) w) []

evTyOK-mono : ∀ g g' D → T (g <ℕ suc g') → T (evTyOK g D) → T (evTyOK g' D)
evTyOK-mono g g' dob le p = tt
evTyOK-mono (suc g) (suc g') (dhom A s t) le p =
  let q = ∧-snd {hvOf s <ℕ g} p in
  ∧-intro (<-trans' (hvOf s) g g' (∧-fst p) le)
    (∧-intro (<-trans' (hvOf t) g g' (∧-fst q) le)
             (evTyOK-mono g g' A le (∧-snd {hvOf t <ℕ g} q)))
  where
  <-trans' : ∀ a b c → T (a <ℕ b) → T (b <ℕ suc c) → T (a <ℕ c)
  <-trans' = <-pred

------------------------------------------------------------------------
-- Evaluation

module EvRep (dec : Decreasing) (ok : AllOK) {N : Nat} (v0r : Rep N v0n (v 0))
             {K : ExCtx} (inv : Inv N K) where
  open Irr dec
  open TyRep ok v0r {K} inv

  private
    64<fuelOf : ∀ a → T (a <ℕ 64) → T (a <ℕ fuelOf K)
    64<fuelOf a p = go a 64 _ p
      where
      go : ∀ a b c → T (a <ℕ b) → T (a <ℕ b + c)
      go zero    (suc b) c _ = tt
      go (suc a) (suc b) c p = go a b c p

    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a' b b' c c'} →
            a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
    cong₃ f refl refl refl = refl

    -- hv n < 2 + g and 1 + hv a < hv n give hv a < g
    step2 : ∀ a n g → T (suc a <ℕ n) → T (n <ℕ suc (suc g)) → T (a <ℕ g)
    step2 a (suc n) (suc g) p q = <-pred a n (suc g) p q
    step2 a (suc (suc n)) zero p q = ⊥-elim q

    pred≤ : ∀ n g → T (n <ℕ suc (suc g)) → T ((n ∸ 1) <ℕ suc g)
    pred≤ zero    g p = tt
    pred≤ (suc n) g p = p

  -- The type of a node, as a type of the table.
  tyE-rep : ∀ n e → Rep N n e → RepTy N (tyOf n) (tyE K e)
  tyE-rep n e r with rep-node r
  ... | nd , xe = tyRep (fuelOf K) n e r
                   (64<fuelOf (htOf n) (subst (λ z → T (z <ℕ 64)) (sym (htOf-of xe))
                     (∧-fst (okG-of ok xe))))

  mutual
    evTyRep : ∀ g {D A} → RepTy N D A → T (evTyOK g D) → evTyF g K A ≡ ⟦ evR D ⟧ty
    evTyRep zero    tob _ = refl
    evTyRep (suc g) tob _ = refl
    evTyRep (suc g) (thom {s = s} {t = t} RA rs rt) c =
      let c' = ∧-snd {hvOf s <ℕ g} c in
      cong₃ arr (evTyRep g RA (∧-snd {hvOf t <ℕ g} c'))
                (evRep g s _ rs (∧-fst c)) (evRep g t _ rt (∧-fst c'))

    evRep : ∀ F n e → Rep N n e → T (hvOf n <ℕ F) → evF F K e ≡ ⟦ evOf n ⟧
    evRep (suc f) n (v i) (rv x p) h with node-of x
    ... | nd , (e , refl) rewrite evOf-of e =
      sym (⟦⟧-V (isV-sound (R (XNode.ev nd)) i (∧-snd {isN (vnode i) n} (okIt-of ok e refl))))
      where
      isV-sound : ∀ m i → T (isV m i) → m ≡ just (V i)
      isV-sound (just (V j)) i q = cong (λ z → just (V z)) (==ℕ-sound j i q)
    evRep (suc f) n (raw _ ea eb) (rraw {w = w} {a} {b} x ra rb) h with node-of x
    ... | nd , (e , refl) rewrite evOf-of e =
      cong ⟦_⟧ (sym (==ℕ-sound (XNode.ev nd) w
        (∧-snd {htOf a <ℕ XNode.ht nd} (∧-snd {XNode.ty nd ==D dhom (tyOf a) a b} (okIt-of ok e refl)))))
    evRep (suc zero) n (bn k ea eb) (rbn {a = a} {b} x ra rb) h with node-of x
    ... | nd , (e , refl) =
      ⊥-elim (lt0 (hvOf a) (XNode.hv nd)
        (∧-fst (∧-fst (∧-snd {htokB n nd a b} (∧-snd {tyokB n nd k a b} (okIt-of ok e refl)))))
        (subst (λ z → T (z <ℕ 1)) (hvOf-of e) h))
      where
      lt0 : ∀ a m → T (suc a <ℕ m) → T (m <ℕ 1) → ⊥
      lt0 a zero    p q = p
      lt0 a (suc m) p q = q
    evRep (suc (suc g)) n (bn k ea eb) (rbn {a = a} {b} x ra rb) h with node-of x
    ... | nd , (e , refl) =
      let c   = okIt-of ok e refl
          c₁  = ∧-snd {tyokB n nd k a b} c
          hvc = ∧-fst (∧-snd {htokB n nd a b} c₁)
          bc  = ∧-snd {hvokB n nd a b} (∧-snd {htokB n nd a b} c₁)
          hn  = subst (λ z → T (z <ℕ suc (suc g))) (hvOf-of e) h
          ha  = step2 (hvOf a) (XNode.hv nd) g (∧-fst hvc) hn
          hb  = step2 (hvOf b) (XNode.hv nd) g
                  (∧-fst (∧-snd {suc (hvOf a) <ℕ XNode.hv nd} hvc)) hn
          tyc = ∧-snd {suc (hvOf b) <ℕ XNode.hv nd} (∧-snd {suc (hvOf a) <ℕ XNode.hv nd} hvc)
          ta  = evTyOK-mono _ _ (tyOf a) (pred≤ (XNode.hv nd) g hn) (∧-fst tyc)
          tb  = evTyOK-mono _ _ (tyOf b) (pred≤ (XNode.hv nd) g hn)
                  (∧-snd {evTyOK (XNode.hv nd ∸ 1) (tyOf a)} tyc)
          cu : cellF (suc g) K ea ≡ cellR (evOf a , evR (tyOf a))
          cu = cong₂ _,_ (evRep g a ea ra ha) (evTyRep g (tyE-rep a ea ra) ta)
          cw : cellF (suc g) K eb ≡ cellR (evOf b , evR (tyOf b))
          cw = cong₂ _,_ (evRep g b eb rb hb) (evTyRep g (tyE-rep b eb rb) tb)
      in trans (cong₂ (λ u w → fst (binC k u w)) cu cw)
           (trans (bin-term k (evOf a , evR (tyOf a)) (evOf b , evR (tyOf b)) (XNode.ev nd) bc)
                  (cong ⟦_⟧ (sym (evOf-of e))))

    -- The term of a composite, from the check binOK.
    bin-term : ∀ k u w en → T (binOK k u w en) → fst (binC k (cellR u) (cellR w)) ≡ ⟦ en ⟧
    bin-term k u w en p = binT k u w en (R en) refl p

    binT : ∀ k u w en mi → R en ≡ mi → T (binOKI k u w mi) →
           fst (binC k (cellR u) (cellR w)) ≡ ⟦ en ⟧
    binT k u w en (just (C h as)) ee p = binTH k u w en h as ee (R h) refl p

    binTH : ∀ k u w en h as → R en ≡ just (C h as) → ∀ mh → R h ≡ mh → T (binOKH k u w as mh) →
            fst (binC k (cellR u) (cellR w)) ≡ ⟦ en ⟧
    binTH k u w en h as ee (just (H c A)) eh p =
      let p₁ = ∧-snd {⟦ c ⟧c ==Ctx Glue k (rdim (snd u)) (rdim (snd w))} p in
      trans (binF-fst (max (dimC (cellR u)) (dimC (cellR w))) k (cellR u) (cellR w))
        (trans (cong₃ coh (cong₂ (Glue k) (dim-⟦⟧ (snd u)) (dim-⟦⟧ (snd w)))
                          (cong₂ (λ x y → binA (max x y) k x y) (dim-⟦⟧ (snd u)) (dim-⟦⟧ (snd w)))
                          (binArgs-R k u w))
          (sym (trans (⟦⟧-C ee eh)
            (cong₃ coh (==Ctx-sound _ _ (∧-fst p))
                       (==Ty-sound _ _ (∧-fst p₁))
                       (cong ⟦_⟧s (listEq-sound _ _ (∧-snd {⟦ A ⟧ty ==Ty binA (max (rdim (snd u)) (rdim (snd w))) k (rdim (snd u)) (rdim (snd w))} p₁)))))))
