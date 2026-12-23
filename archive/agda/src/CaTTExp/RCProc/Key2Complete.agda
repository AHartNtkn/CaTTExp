------------------------------------------------------------------------
-- Completeness of the computed key (ledger C1d, Theorem A).
--
-- `key2?-complete`: if some key k passes `Key2Dec.key2?` on a well
-- formed context Γ, so does the computed key `keyOf Γ`. So to show
-- that rcST's Theorem A branch applies to a context, it is enough to
-- exhibit any key (for instance a closed formula) and check it.
--
-- keyOf is longest-path relaxation (Bellman–Ford with + 1 weights) on
-- the constraint graph `edgesC Γ`, run len Γ + 1 rounds from zero. A
-- valid key makes the graph acyclic, so a vertex whose value still
-- grows at round r + 1 ends a chain of r + 1 distinct vertices, all
-- below len Γ (`grows-chain`, `pigeon`); hence after len Γ + 1 rounds
-- nothing grows, and the values satisfy every constraint (`bf-ok`).
------------------------------------------------------------------------
module CaTTExp.RCProc.Key2Complete where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-suc; ≤-trans; <→≤; <-irrefl; ≤-<-⊥; Tri; tri; tri<; tri≡; tri>)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.PureMetatheory using (closed)
open import CaTTExp.GraphFillerTotal using (path)
import CaTTExp.GraphFillerTotal.Chains as Ch
open import CaTTExp.RCProc.PsChain using (path-fv)
open import CaTTExp.RCProc.Key2Dec

------------------------------------------------------------------------
-- Arithmetic.

private
  <→T : ∀ {m n} → m < n → T (m <ℕ n)
  <→T {zero}  (s≤s _) = tt
  <→T {suc m} (s≤s p) = <→T p

  T→< : ∀ m n → T (m <ℕ n) → m < n
  T→< zero    (suc n) _ = s≤s z≤n
  T→< (suc m) (suc n) p = s≤s (T→< m n p)

  <-trans : ∀ {l m n} → l < m → m < n → l < n
  <-trans p q = ≤-trans p (<→≤ q)

  max-l : ∀ m n → m ≤ max m n
  max-l zero    n       = z≤n
  max-l (suc m) zero    = ≤-refl (suc m)
  max-l (suc m) (suc n) = s≤s (max-l m n)

  max-r : ∀ m n → n ≤ max m n
  max-r zero    n       = ≤-refl n
  max-r (suc m) zero    = z≤n
  max-r (suc m) (suc n) = s≤s (max-r m n)

  data Either (A B : Set) : Set where
    left  : A → Either A B
    right : B → Either A B

  max-cases : ∀ m n → Either (max m n ≡ m) (max m n ≡ n)
  max-cases zero    n       = right refl
  max-cases (suc m) zero    = left refl
  max-cases (suc m) (suc n) with max-cases m n
  ... | left e  = left (cong suc e)
  ... | right e = right (cong suc e)

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  ≤-≡ : ∀ {m n} → m ≡ n → m ≤ n
  ≤-≡ {m} refl = ≤-refl m

  not-lt : ∀ m n → (m < n → ⊥) → n ≤ m
  not-lt m n f with tri m n
  ... | tri< p = ⊥-elim (f p)
  ... | tri≡ refl = ≤-refl m
  ... | tri> p = <→≤ p

------------------------------------------------------------------------
-- Edges.

infix 4 _∈E_
data _∈E_ (e : Nat × Nat) : List (Nat × Nat) → Set where
  hereE  : ∀ {es} → e ∈E (e ∷ es)
  thereE : ∀ {d es} → e ∈E es → e ∈E (d ∷ es)

private
  ∈E-++l : ∀ {e} xs ys → e ∈E xs → e ∈E (xs ++ ys)
  ∈E-++l (x ∷ xs) ys hereE      = hereE
  ∈E-++l (x ∷ xs) ys (thereE m) = thereE (∈E-++l xs ys m)

  ∈E-++r : ∀ {e} xs ys → e ∈E ys → e ∈E (xs ++ ys)
  ∈E-++r []       ys m = m
  ∈E-++r (x ∷ xs) ys m = thereE (∈E-++r xs ys m)

  ∈E-++ : ∀ {e} xs ys → e ∈E (xs ++ ys) → Either (e ∈E xs) (e ∈E ys)
  ∈E-++ []       ys m          = right m
  ∈E-++ (x ∷ xs) ys hereE      = left hereE
  ∈E-++ (x ∷ xs) ys (thereE m) with ∈E-++ xs ys m
  ... | left p  = left (thereE p)
  ... | right p = right p

------------------------------------------------------------------------
-- Relaxation.

module BF (N : Nat) (es : List (Nat × Nat)) where

  step : List Nat → List Nat
  step L = tab N (relax1 L es)

  tabFrom-at : ∀ f i m v → v < m → at (tabFrom f i m) v ≡ f (i + v)
  tabFrom-at f i (suc m) zero    _       = cong f (sym (+-zero i))
    where
    +-zero : ∀ n → n + 0 ≡ n
    +-zero zero    = refl
    +-zero (suc n) = cong suc (+-zero n)
  tabFrom-at f i (suc m) (suc v) (s≤s p) = trans (tabFrom-at f (suc i) m v p) (cong f (sym (+-suc i v)))

  tabFrom-out : ∀ f i m v → m ≤ v → at (tabFrom f i m) v ≡ 0
  tabFrom-out f i zero    v       _       = refl
  tabFrom-out f i (suc m) (suc v) (s≤s p) = tabFrom-out f (suc i) m v p

  zeros-at : ∀ n v → at (zeros n) v ≡ 0
  zeros-at zero    v       = refl
  zeros-at (suc n) zero    = refl
  zeros-at (suc n) (suc v) = zeros-at n v

  relax-ge : ∀ L ds v → at L v ≤ relax1 L ds v
  relax-ge L []             v = ≤-refl _
  relax-ge L ((u , w) ∷ ds) v with w ==ℕ v
  ... | true  = ≤-trans (relax-ge L ds v) (max-r (suc (at L u)) (relax1 L ds v))
  ... | false = relax-ge L ds v

  relax-edge : ∀ L ds u v → (u , v) ∈E ds → suc (at L u) ≤ relax1 L ds v
  relax-edge L ((u , v) ∷ ds) u v hereE with v ==ℕ v in e
  ... | true  = max-l (suc (at L u)) (relax1 L ds v)
  ... | false = ⊥-elim (subst T e (==ℕ-refl v))
  relax-edge L ((u′ , w) ∷ ds) u v (thereE m) with w ==ℕ v
  ... | true  = ≤-trans (relax-edge L ds u v m) (max-r (suc (at L u′)) (relax1 L ds v))
  ... | false = relax-edge L ds u v m

  relax-cases : ∀ L ds v → Either (relax1 L ds v ≡ at L v)
                                  (Σ Nat λ u → ((u , v) ∈E ds) × (relax1 L ds v ≡ suc (at L u)))
  relax-cases L []             v = left refl
  relax-cases L ((u , w) ∷ ds) v with w ==ℕ v in e
  ... | false = lift (relax-cases L ds v)
    where
    lift : _ → _
    lift (left p)              = left p
    lift (right (u′ , m , p))  = right (u′ , thereE m , p)
  ... | true with ==ℕ-sound w v (subst T (sym e) tt)
  ...   | refl with max-cases (suc (at L u)) (relax1 L ds w)
  ...     | left p  = right (u , hereE , p)
  ...     | right p with relax-cases L ds w
  ...       | left q               = left (trans p q)
  ...       | right (u′ , m , q)   = right (u′ , thereE m , trans p q)

  -- The values after r rounds.
  Lr : Nat → List Nat
  Lr r = rounds N r es (zeros N)

  rounds-step : ∀ r L → rounds N (suc r) es L ≡ step (rounds N r es L)
  rounds-step zero    L = refl
  rounds-step (suc r) L = rounds-step r (step L)

  val : Nat → Nat → Nat
  val r v = at (Lr r) v

  val-suc : ∀ r v → v < N → val (suc r) v ≡ relax1 (Lr r) es v
  val-suc r v p = trans (cong (λ L → at L v) (rounds-step r (zeros N))) (tabFrom-at (relax1 (Lr r) es) 0 N v p)

  val-out : ∀ r v → N ≤ v → val r v ≡ 0
  val-out zero    v p = zeros-at N v
  val-out (suc r) v p = trans (cong (λ L → at L v) (rounds-step r (zeros N))) (tabFrom-out (relax1 (Lr r) es) 0 N v p)

  -- v still grows at round r + 1.
  Grows : Nat → Nat → Set
  Grows r v = val r v < val (suc r) v

  grows-in : ∀ r v → Grows r v → v < N
  grows-in r v g with tri v N
  ... | tri< p = p
  ... | tri≡ refl = ⊥-elim (<-irrefl (subst₂′ (val-out r v (≤-refl N)) (val-out (suc r) v (≤-refl N)) g))
    where
    subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a < b → c < d
    subst₂′ refl refl p = p
  ... | tri> q = ⊥-elim (<-irrefl (subst₂′ (val-out r v (<→≤ q)) (val-out (suc r) v (<→≤ q)) g))
    where
    subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a < b → c < d
    subst₂′ refl refl p = p

  grows-step : ∀ r v → Grows (suc r) v → Σ Nat λ u → ((u , v) ∈E es) × Grows r u
  grows-step r v g with grows-in (suc r) v g
  ... | vN with relax-cases (Lr (suc r)) es v
  ...   | left p = ⊥-elim (<-irrefl (subst (λ x → val (suc r) v < x) (trans (val-suc (suc r) v vN) p) g))
  ...   | right (u , m , p) = u , m , gu
    where
    -- suc (val r u) ≤ val (suc r) v < val (suc (suc r)) v = suc (val (suc r) u)
    a : suc (val r u) ≤ val (suc r) v
    a = subst (suc (val r u) ≤_) (sym (val-suc r v vN)) (relax-edge (Lr r) es u v m)
    b : val (suc r) v < suc (val (suc r) u)
    b = subst (val (suc r) v <_) (trans (val-suc (suc r) v vN) p) g
    gu : Grows r u
    gu = ≤-trans a (unsuc b)
      where
      unsuc : ∀ {m n} → m < suc n → m ≤ n
      unsuc (s≤s q) = q

------------------------------------------------------------------------
-- Chains of growing vertices, and the pigeonhole bound.

  module Valid (k : Nat → Nat) (vk : ∀ u w → (u , w) ∈E es → k u < k w) where

    Below : Nat → List Nat → Set
    Below n []       = ⊤
    Below n (x ∷ xs) = (x < n) × Below n xs

    AllK : (Nat → Set) → List Nat → Set
    AllK P []       = ⊤
    AllK P (x ∷ xs) = P x × AllK P xs

    Desc : List Nat → Set
    Desc []       = ⊤
    Desc (x ∷ xs) = AllK (λ y → k y < k x) xs × Desc xs

    allk-weak : ∀ {a b} xs → k a < k b → AllK (λ y → k y < k a) xs → AllK (λ y → k y < k b) xs
    allk-weak []       _ _       = tt
    allk-weak (x ∷ xs) p (q , h) = <-trans q p , allk-weak xs p h

    lenL : List Nat → Nat
    lenL []       = 0
    lenL (_ ∷ xs) = suc (lenL xs)

    chain : ∀ r v → Grows r v → Σ (List Nat) λ xs → (lenL xs ≡ r) × Below N (v ∷ xs) × Desc (v ∷ xs)
    chain zero    v g = [] , refl , (grows-in zero v g , tt) , (tt , tt)
    chain (suc r) v g with grows-step r v g
    ... | u , m , gu with chain r u gu
    ...   | xs , l , (uN , bs) , (du , ds) =
      u ∷ xs , cong suc l , (grows-in (suc r) v g , uN , bs) , ((vk u v m , allk-weak xs (vk u v m) du) , du , ds)

    -- Remove n from a list.
    rm : Nat → List Nat → List Nat
    rm n []       = []
    rm n (x ∷ xs) = if x ==ℕ n then rm n xs else (x ∷ rm n xs)

    rm-below : ∀ n xs → Below (suc n) xs → Below n (rm n xs)
    rm-below n []       _       = tt
    rm-below n (x ∷ xs) (p , b) with x ==ℕ n in e
    ... | true  = rm-below n xs b
    ... | false = lt p e , rm-below n xs b
      where
      lt : ∀ {x n} → x < suc n → (x ==ℕ n) ≡ false → x < n
      lt {x} {n} q e′ with tri x n
      ... | tri< r = r
      ... | tri≡ refl = ⊥-elim (subst T e′ (==ℕ-refl x))
      ... | tri> r = ⊥-elim (≤-<-⊥ (unsuc q) r)
        where
        unsuc : ∀ {m n} → m < suc n → m ≤ n
        unsuc (s≤s q′) = q′

    rm-allk : ∀ {P} n xs → AllK P xs → AllK P (rm n xs)
    rm-allk n []       _       = tt
    rm-allk n (x ∷ xs) (p , h) with x ==ℕ n
    ... | true  = rm-allk n xs h
    ... | false = p , rm-allk n xs h

    rm-desc : ∀ n xs → Desc xs → Desc (rm n xs)
    rm-desc n []       _       = tt
    rm-desc n (x ∷ xs) (a , d) with x ==ℕ n
    ... | true  = rm-desc n xs d
    ... | false = rm-allk n xs a , rm-desc n xs d

    -- If n is not in xs (all keys below k n), rm keeps the length.
    rm-absent : ∀ n xs → AllK (λ y → k y < k n) xs → lenL (rm n xs) ≡ lenL xs
    rm-absent n []       _       = refl
    rm-absent n (x ∷ xs) (p , h) with x ==ℕ n in e
    ... | true with ==ℕ-sound x n (subst T (sym e) tt)
    ...   | refl = ⊥-elim (<-irrefl p)
    rm-absent n (x ∷ xs) (p , h) | false = cong suc (rm-absent n xs h)

    rm-len : ∀ n xs → Desc xs → lenL xs ≤ suc (lenL (rm n xs))
    rm-len n []       _       = z≤n
    rm-len n (x ∷ xs) (a , d) with x ==ℕ n in e
    ... | true with ==ℕ-sound x n (subst T (sym e) tt)
    ...   | refl = s≤s (≤-≡ (sym (rm-absent x xs a)))
    rm-len n (x ∷ xs) (a , d) | false = s≤s (rm-len n xs d)

    pigeon : ∀ n xs → Below n xs → Desc xs → lenL xs ≤ n
    pigeon zero    []       _       _ = z≤n
    pigeon zero    (x ∷ xs) (() , _) _
    pigeon (suc n) xs b d = ≤-trans (rm-len n xs d) (s≤s (pigeon n (rm n xs) (rm-below n xs b) (rm-desc n xs d)))

    -- Nothing grows at round r ≥ N.
    no-grow : ∀ r v → N ≤ r → Grows r v → ⊥
    no-grow r v p g with chain r v g
    ... | xs , l , b , d = ≤-<-⊥ (pigeon N (v ∷ xs) b d) (subst (λ m → N < suc m) (sym l) (s≤s p))

    -- The computed values satisfy every constraint with target below N.
    bf-ok : ∀ u w → (u , w) ∈E es → w < N → val (suc N) u < val (suc N) w
    bf-ok u w m wN =
      ≤-trans (subst (suc (val (suc N) u) ≤_) (sym (val-suc (suc N) w wN)) (relax-edge (Lr (suc N)) es u w m))
              (not-lt (val (suc N) w) (val (suc (suc N)) w) (no-grow (suc N) w (≤-suc (≤-refl N))))

------------------------------------------------------------------------
-- key2? and the edges.

private
  allL-∈ : ∀ f xs {e} → T (allL f xs) → Ch._∈_ e xs → T (f e)
  allL-∈ f (x ∷ xs) {e} h m with Ch.∨-elim (e ==ℕ x) m
  ... | Ch.inj₁ q rewrite ==ℕ-sound e x q = ∧-fst {f x} h
  ... | Ch.inj₂ q = allL-∈ f xs (∧-snd {f x} h) q

  allL-all : ∀ f xs → (∀ e → Ch._∈_ e xs → T (f e)) → T (allL f xs)
  allL-all f []       h = tt
  allL-all f (x ∷ xs) h = ∧-in (h x (Ch.∈-here x xs)) (allL-all f xs (λ e m → h e (Ch.∈-there x xs m)))
    where
    ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-in {true} _ p = p

  ∈mapE : ∀ (f : Nat → Nat × Nat) xs {d} → d ∈E mapE f xs → Σ Nat λ e → Ch._∈_ e xs × (d ≡ f e)
  ∈mapE f (x ∷ xs) hereE      = x , Ch.∈-here x xs , refl
  ∈mapE f (x ∷ xs) (thereE m) with ∈mapE f xs m
  ... | e , p , q = e , Ch.∈-there x xs p , q

  mapE-∈ : ∀ (f : Nat → Nat × Nat) xs {e} → Ch._∈_ e xs → f e ∈E mapE f xs
  mapE-∈ f (x ∷ xs) {e} m with Ch.∨-elim (e ==ℕ x) m
  ... | Ch.inj₁ q rewrite ==ℕ-sound e x q = hereE
  ... | Ch.inj₂ q = thereE (mapE-∈ f xs q)

  -- chkV k i M holds exactly when k respects the edges of i.
  chkV→ : ∀ k i M → T (chkV k i M) → ∀ u w → (u , w) ∈E edgesV i M → k u < k w
  chkV→ k i (just (arr ⋆ (var x) (var y))) h u w hereE              = T→< _ _ (∧-fst {k x <ℕ k i} h)
  chkV→ k i (just (arr ⋆ (var x) (var y))) h u w (thereE hereE)     = T→< _ _ (∧-snd {k x <ℕ k i} h)
  chkV→ k i (just (arr (arr ⋆ (var a) (var b)) s t)) h u w hereE =
    T→< _ _ (∧-snd {allL (λ e → k i <ℕ k e) (path t)} (∧-snd {allL (λ e → k e <ℕ k i) (path s)} h))
  chkV→ k i (just (arr (arr ⋆ (var a) (var b)) s t)) h u w (thereE m)
    with ∈E-++ (mapE (λ e → e , i) (path s)) (mapE (λ e → i , e) (path t)) m
  ... | left p with ∈mapE (λ e → e , i) (path s) p
  ...   | e , q , refl = T→< _ _ (allL-∈ (λ e → k e <ℕ k i) (path s) (∧-fst {allL (λ e → k e <ℕ k i) (path s)} h) q)
  chkV→ k i (just (arr (arr ⋆ (var a) (var b)) s t)) h u w (thereE m) | right p with ∈mapE (λ e → i , e) (path t) p
  ...   | e , q , refl =
    T→< _ _ (allL-∈ (λ e → k i <ℕ k e) (path t)
              (∧-fst {allL (λ e → k i <ℕ k e) (path t)} (∧-snd {allL (λ e → k e <ℕ k i) (path s)} h)) q)

  →chkV : ∀ k i M → (∀ u w → (u , w) ∈E edgesV i M → k u < k w) → T (chkV k i M)
  →chkV k i nothing h = tt
  →chkV k i (just ⋆) h = tt
  →chkV k i (just (arr ⋆ (var x) (var y))) h = ∧-in (<→T (h x i hereE)) (<→T (h i y (thereE hereE)))
    where
    ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-in {true} _ p = p
  →chkV k i (just (arr ⋆ (var x) (coh _ _ _))) h = tt
  →chkV k i (just (arr ⋆ (coh _ _ _) _)) h = tt
  →chkV k i (just (arr (arr ⋆ (var a) (var b)) s t)) h =
    ∧-in (allL-all _ (path s) (λ e m → <→T (h e i (thereE (∈E-++l _ _ (mapE-∈ (λ e → e , i) (path s) m))))))
         (∧-in (allL-all _ (path t) (λ e m → <→T (h i e (thereE (∈E-++r (mapE (λ e → e , i) (path s)) _ (mapE-∈ (λ e → i , e) (path t) m))))))
               (<→T (h a b hereE)))
    where
    ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-in {true} _ p = p
  →chkV k i (just (arr ⋆ (cst ()) _))
  →chkV k i (just (arr (arr ⋆ (var a) (coh _ _ _)) s t)) h = tt
  →chkV k i (just (arr (arr ⋆ (coh _ _ _) _) s t)) h = tt
  →chkV k i (just (arr (arr (arr _ _ _) _ _) s t)) h = tt
  →chkV k i (just (arr (arr ⋆ (var a) (cst ())) s t))
  →chkV k i (just (arr (arr ⋆ (cst ()) _) s t))

  edges : Ctx → List (Nat × Nat)
  edges Γ = edgesC Γ (downFrom (len Γ))

  key2→ : ∀ Γ k → T (key2? Γ k) → ∀ u w → (u , w) ∈E edges Γ → k u < k w
  key2→ Γ k h u w m = go (downFrom (len Γ)) h m
    where
    go : ∀ is → T (allL (λ i → chkV k i (lookup Γ i)) is) → (u , w) ∈E edgesC Γ is → k u < k w
    go (i ∷ is) h m with ∈E-++ (edgesV i (lookup Γ i)) (edgesC Γ is) m
    ... | left p  = chkV→ k i (lookup Γ i) (∧-fst {chkV k i (lookup Γ i)} h) u w p
    ... | right p = go is (∧-snd {chkV k i (lookup Γ i)} h) p

  →key2 : ∀ Γ k → (∀ u w → (u , w) ∈E edges Γ → k u < k w) → T (key2? Γ k)
  →key2 Γ k h = go (downFrom (len Γ)) (λ u w m → h u w m)
    where
    ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-in {true} _ p = p
    go : ∀ is → (∀ u w → (u , w) ∈E edgesC Γ is → k u < k w) → T (allL (λ i → chkV k i (lookup Γ i)) is)
    go []       _ = tt
    go (i ∷ is) h =
      ∧-in (→chkV k i (lookup Γ i) (λ u w p → h u w (∈E-++l _ _ p)))
           (go is (λ u w p → h u w (∈E-++r (edgesV i (lookup Γ i)) _ p)))

------------------------------------------------------------------------
-- Targets of edges are variables of Γ.

private
  in-++ : ∀ {m} xs ys → Ch._∈_ m (xs ++ ys) → Ch._⊎_ (Ch._∈_ m xs) (Ch._∈_ m ys)
  in-++ []       ys p = Ch.inj₂ p
  in-++ {m} (x ∷ xs) ys p with Ch.∨-elim (m ==ℕ x) p
  ... | Ch.inj₁ q = Ch.inj₁ (Ch.∨-inl (elem m xs) q)
  ... | Ch.inj₂ q with in-++ xs ys q
  ...   | Ch.inj₁ r = Ch.inj₁ (Ch.∈-there x xs r)
  ...   | Ch.inj₂ r = Ch.inj₂ r

  sc-fv : ∀ n t {m} → Sb.ScTm n t → Ch._∈_ m (fvTm t) → m < n
  sc-sub-fv : ∀ n σ {m} → Sb.ScSub n σ → Ch._∈_ m (fvSub σ) → m < n
  sc-fv n (var i) {m} p q with Ch.∨-elim (m ==ℕ i) q
  ... | Ch.inj₁ r rewrite ==ℕ-sound m i r = T→< i n p
  ... | Ch.inj₂ ()
  sc-fv n (coh _ _ σ) p q = sc-sub-fv n σ p q
  sc-fv n (cst ()) p q
  sc-sub-fv n (σ ,ₛ t) {m} (p , q) r with in-++ (fvSub σ) (fvTm t) r
  ... | Ch.inj₁ a = sc-sub-fv n σ p a
  ... | Ch.inj₂ b = sc-fv n t q b

  i<len : ∀ Γ i → Ch._∈_ i (downFrom (len Γ)) → i < len Γ
  i<len Γ i m = go (len Γ) m
    where
    go : ∀ n → Ch._∈_ i (downFrom n) → i < n
    go (suc n) m with Ch.∨-elim (i ==ℕ n) m
    ... | Ch.inj₁ q rewrite ==ℕ-sound i n q = ≤-refl (suc n)
    ... | Ch.inj₂ q = ≤-suc (go n q)

  tgt-in : ∀ Γ → Γ ⊢ctx → ∀ u w → (u , w) ∈E edges Γ → w < len Γ
  tgt-in Γ wΓ u w m = go (downFrom (len Γ)) (λ i p → i<len Γ i p) m
    where
    vI : ∀ i M → lookup Γ i ≡ M → i < len Γ → (u , w) ∈E edgesV i M → w < len Γ
    vI i (just (arr ⋆ (var x) (var y))) e iΓ hereE = iΓ
    vI i (just (arr ⋆ (var x) (var y))) e iΓ (thereE hereE) =
      sc-fv (len Γ) (var y) (snd (snd (snd (Sb.ctx-lookup closed wΓ e)))) (Ch.∈-here y [])
    vI i (just (arr (arr ⋆ (var a) (var b)) s t)) e iΓ hereE =
      sc-fv (len Γ) (var b) (snd (snd (fst (snd (Sb.ctx-lookup closed wΓ e))))) (Ch.∈-here b [])
    vI i (just (arr (arr ⋆ (var a) (var b)) s t)) e iΓ (thereE m)
      with ∈E-++ (mapE (λ e → e , i) (path s)) (mapE (λ e → i , e) (path t)) m
    ... | left p with ∈mapE (λ e → e , i) (path s) p
    ...   | _ , _ , refl = iΓ
    vI i (just (arr (arr ⋆ (var a) (var b)) s t)) e iΓ (thereE m) | right p with ∈mapE (λ e → i , e) (path t) p
    ...   | d , q , refl = sc-fv (len Γ) t (snd (snd (snd (Sb.ctx-lookup closed wΓ e)))) (path-fv t q)

    go : ∀ is → (∀ i → Ch._∈_ i is → i < len Γ) → (u , w) ∈E edgesC Γ is → w < len Γ
    go (i ∷ is) h m with ∈E-++ (edgesV i (lookup Γ i)) (edgesC Γ is) m
    ... | left p  = vI i (lookup Γ i) refl (h i (Ch.∈-here i is)) p
    ... | right p = go is (λ j q → h j (Ch.∈-there i is q)) p

------------------------------------------------------------------------
-- The theorem.

key2?-complete : ∀ Γ k → Γ ⊢ctx → T (key2? Γ k) → T (key2? Γ (keyOf Γ))
key2?-complete Γ k wΓ h =
  →key2 Γ (keyOf Γ) (λ u w m → BF.Valid.bf-ok (len Γ) (edges Γ) k (key2→ Γ k h) u w m (tgt-in Γ wΓ u w m))
