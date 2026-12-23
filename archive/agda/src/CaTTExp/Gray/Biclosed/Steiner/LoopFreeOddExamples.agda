------------------------------------------------------------------------
-- The order M ⊗ Dⁿ of spec §5.3.2 for M = the 8-cell K of `LoopFree`
-- (ledger D3).
--
-- `oddGlobe n` is an odd-dual height on Dⁿ, for every n:
--   h top = n,
--   h (src q) = n + (n ∸ q) if q even, q if q odd,
--   h (tgt q) = q if q even, n + (n ∸ q) if q odd.
-- Below deg x the face ⟨x⟩^β_q is the single side cell of level q
-- (`faceG`), every cell x of degree d has d ≤ h x ≤ n + (n ∸ d)
-- (`range`), and the cell in the odd-dual α-face at level q has height
-- n + (n ∸ q) for α = + and q for α = − (`hO-side`).
-- `LoopFreeTensorOdd.unitOdd` moves it to Dⁿ ⊗ 1, and `oddLF` gives
-- K ⊗ Dⁿ loop-free for every n (`KD-loopFree`), the order mirror of
-- `LoopFreeExamples.DK-loopFree`.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Steiner.LoopFreeOddExamples where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Arith
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner
open import CaTTExp.Gray.Biclosed.Steiner.GlobeSteiner
  using (globes-all; iterB; globe-down; globe-iter; ind-nz; gdeg-side)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFree
  using (module LF; KFB; K-steiner; K-loopFree)
open import CaTTExp.Gray.Biclosed.Steiner.TensorSteiner (λ _ → KFB) using (codeFB)
open import CaTTExp.Gray.Biclosed.Steiner.TensorUnital (λ _ → KFB)
  using (AtomOK; AllOK; []ᵒ; _∷ᵒ_)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensor (λ _ → KFB) using (NZ)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensorOdd (λ _ → KFB)
  using (OddHeight; oddLF; unitOdd)

------------------------------------------------------------------------
-- Arithmetic

private
  ≤-refl : ∀ a → T (a <ℕ suc a)
  ≤-refl zero    = tt
  ≤-refl (suc a) = ≤-refl a

  le-lt : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  le-lt zero    b       (suc c) _ _ = tt
  le-lt (suc a) zero    c       () _
  le-lt (suc a) (suc b) (suc c) p q = le-lt a b c p q

  lt-le : ∀ a b c → T (a <ℕ b) → T (b <ℕ suc c) → T (a <ℕ c)
  lt-le zero    (suc b) (suc c) _ _ = tt
  lt-le zero    (suc b) zero    _ ()
  lt-le (suc a) (suc b) (suc c) p q = lt-le a b c p q
  lt-le (suc a) (suc b) zero    _ ()

  lt-or-ge : ∀ q d → T (q <ℕ d) ⊎ T (d <ℕ suc q)
  lt-or-ge q       zero    = inj₂ tt
  lt-or-ge zero    (suc d) = inj₁ tt
  lt-or-ge (suc q) (suc d) = lt-or-ge q d

  ∸-zero : ∀ a q → T (a <ℕ suc q) → a ∸ q ≡ 0
  ∸-zero zero    zero    _ = refl
  ∸-zero zero    (suc q) _ = refl
  ∸-zero (suc a) zero    ()
  ∸-zero (suc a) (suc q) p = ∸-zero a q p

  -- q < d gives d ∸ q = suc k and d = suc k + q
  ∸-pos : ∀ d q → T (q <ℕ d) → Σ Nat (λ k → (d ∸ q ≡ suc k) × (d ≡ suc k + q))
  ∸-pos (suc d) zero    _ = d , refl , cong suc (sym (+-zero d))
  ∸-pos (suc d) (suc q) p with ∸-pos d q p
  ... | k , e , f = k , e , trans (cong suc f) (cong suc (sym (+-suc k q)))

  -- a < b ≤ m gives m ∸ b < m ∸ a
  ∸-anti : ∀ m a b → T (a <ℕ b) → T (b <ℕ suc m) → T ((m ∸ b) <ℕ (m ∸ a))
  ∸-anti (suc m) zero    (suc b) _ q = ∸-lt′ m b
    where ∸-lt′ : ∀ P r → T ((P ∸ r) <ℕ suc P)
          ∸-lt′ zero    zero    = tt
          ∸-lt′ zero    (suc r) = tt
          ∸-lt′ (suc P) zero    = ≤-refl P
          ∸-lt′ (suc P) (suc r) = st (P ∸ r) (suc P) (∸-lt′ P r)
            where st : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
                  st zero    b       _ = tt
                  st (suc a) zero    ()
                  st (suc a) (suc b) p = st a b p
  ∸-anti (suc m) (suc a) (suc b) p q = ∸-anti m a b p q
  ∸-anti zero    zero    (suc b) _ ()
  ∸-anti zero    (suc a) (suc b) _ ()

  le-+ : ∀ a b → T (a <ℕ suc (a + b))
  le-+ zero    b = tt
  le-+ (suc a) b = le-+ a b

  le-trans : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
  le-trans zero    b       c       _ _ = tt
  le-trans (suc a) zero    c       () _
  le-trans (suc a) (suc b) zero    _ ()
  le-trans (suc a) (suc b) (suc c) p q = le-trans a b c p q

  lt-le′ : ∀ a b → T (a <ℕ b) → T (a <ℕ suc b)
  lt-le′ zero    b       _ = tt
  lt-le′ (suc a) zero    ()
  lt-le′ (suc a) (suc b) p = lt-le′ a b p

  <-+l : ∀ a b c → T (b <ℕ c) → T (a + b <ℕ a + c)
  <-+l zero    b c p = p
  <-+l (suc a) b c p = <-+l a b c p

  δ-nz : ∀ {A : Set} (E : Enum A) x y → NZ (δ E x y) → x ≡ y
  δ-nz E x y p = go (eqb E x y) refl p
    where
      go : ∀ b → eqb E x y ≡ b → NZ (if b then 1 else 0) → x ≡ y
      go true  e _ = eqb-sound E (subst T (sym e) tt)
      go false e ()

------------------------------------------------------------------------
-- The odd-dual height on a globe, for every n

toℕ-< : ∀ {n} (i : Fin n) → T (toℕ i <ℕ n)
toℕ-< {suc n} fz     = tt
toℕ-< {suc n} (fs i) = toℕ-< i

-- h top = n; the "high" cell of level q (src q for even q, tgt q for
-- odd q) gets n + (n ∸ q), the "low" one gets q
hO : ∀ n → GCell n → Nat
hO n top     = n
hO n (src i) = if even (toℕ i) then (n + (n ∸ toℕ i)) else toℕ i
hO n (tgt i) = if even (toℕ i) then toℕ i else (n + (n ∸ toℕ i))

private
  gdeg-≤ : ∀ {n} (x : GCell n) → T (gdeg x <ℕ suc n)
  gdeg-≤ {n} top = ≤-refl n
  gdeg-≤ {n} (src i) = lt-le′ (toℕ i) n (toℕ-< i)
  gdeg-≤ {n} (tgt i) = lt-le′ (toℕ i) n (toℕ-< i)

  -- deg x ≤ h x ≤ n + (n ∸ deg x)
  range : ∀ {n} (x : GCell n) → T (gdeg x <ℕ suc (hO n x)) × T (hO n x <ℕ suc (n + (n ∸ gdeg x)))
  range {n} top = ≤-refl n , le-+ n (n ∸ n)
  range {n} (src i) = go (even (toℕ i))
    where
      lo : T (toℕ i <ℕ suc (n + (n ∸ toℕ i)))
      lo = le-trans (toℕ i) n (n + (n ∸ toℕ i)) (lt-le′ (toℕ i) n (toℕ-< i)) (le-+ n (n ∸ toℕ i))
      go : ∀ b → T (toℕ i <ℕ suc (if b then (n + (n ∸ toℕ i)) else toℕ i)) ×
                 T ((if b then (n + (n ∸ toℕ i)) else toℕ i) <ℕ suc (n + (n ∸ toℕ i)))
      go true  = lo , ≤-refl (n + (n ∸ toℕ i))
      go false = ≤-refl (toℕ i) , lo
  range {n} (tgt i) = go (even (toℕ i))
    where
      lo : T (toℕ i <ℕ suc (n + (n ∸ toℕ i)))
      lo = le-trans (toℕ i) n (n + (n ∸ toℕ i)) (lt-le′ (toℕ i) n (toℕ-< i)) (le-+ n (n ∸ toℕ i))
      go : ∀ b → T (toℕ i <ℕ suc (if b then toℕ i else (n + (n ∸ toℕ i)))) ×
                 T ((if b then toℕ i else (n + (n ∸ toℕ i))) <ℕ suc (n + (n ∸ toℕ i)))
      go true  = ≤-refl (toℕ i) , lo
      go false = lo , ≤-refl (n + (n ∸ toℕ i))

  even-suc : ∀ d → even (suc d) ≡ not (even d)
  even-suc zero          = refl
  even-suc (suc zero)    = refl
  even-suc (suc (suc d)) = even-suc d

  -- the cell of level q in the odd-dual α-face is high for α = +, low for α = −
  hO-side : ∀ {n} α (j : Fin n) →
            hO n (side (flip (suc (toℕ j)) α) j) ≡ (if α then (n + (n ∸ toℕ j)) else toℕ j)
  hO-side {n} α j = go α (even (toℕ j)) (even-suc (toℕ j)) refl
    where
      go : ∀ α b → even (suc (toℕ j)) ≡ not b → even (toℕ j) ≡ b →
           hO n (side (flip (suc (toℕ j)) α) j) ≡ (if α then (n + (n ∸ toℕ j)) else toℕ j)
      go true  true  es ev rewrite es | ev = refl
      go true  false es ev rewrite es | ev = refl
      go false true  es ev rewrite es | ev = refl
      go false false es ev rewrite es | ev = refl

  gb-side : ∀ {n} β (x w : GCell n) → gb β x ≡ just w → Σ (Fin n) (λ j → w ≡ side β j)
  gb-side {zero}  β top          w ()
  gb-side {suc m} β top          _ refl = fromℕ m , refl
  gb-side         β (src fz)     w ()
  gb-side         β (src (fs i)) _ refl = inject₁ i , refl
  gb-side         β (tgt fz)     w ()
  gb-side         β (tgt (fs i)) _ refl = inject₁ i , refl

  iter-side : ∀ n β k (m : Maybe (GCell n)) w → iterB n β (suc k) m ≡ just w → Σ (Fin n) (λ j → w ≡ side β j)
  iter-side n β k m w e with iterB n β k m
  ... | nothing = ⊥-elim (nj e)
    where nj : nothing ≡ just w → ⊥
          nj ()
  ... | just v  = gb-side β v w e

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  -- below the degree of x, a face of a globe cell is one side cell of level q
  faceG : ∀ n β q (x y : GCell n) → T (q <ℕ gdeg x) → NZ (LF.face (globeFB n) β q x y) →
          Σ (Fin n) (λ j → (y ≡ side β j) × (toℕ j ≡ q))
  faceG n β q x y lq nz with ∸-pos (gdeg x) q lq
  ... | k , e , f with globe-iter n β (suc k) q x f
  ...   | w , iw , dw with iter-side n β k (just x) y (ey k e)
    where
      ey : ∀ k → gdeg x ∸ q ≡ suc k → iterB n β (suc k) (just x) ≡ just y
      ey k e = ind-nz n (iterB n β (suc k) (just x)) y
                 (subst NZ (globe-down n β (suc k) (just x) y)
                   (subst (λ k′ → NZ (SS.down (globeFB n) β k′ (ind (enumG n) (just x)) y)) e nz))
  ...     | j , yj = j , yj , trans (sym (gdeg-side β j)) (trans (cong gdeg (sym yj)) (trans (cong gdeg yw) dw))
    where
      yw : y ≡ w
      yw = just-inj (trans (sym (ind-nz n (iterB n β (suc k) (just x)) y
                 (subst NZ (globe-down n β (suc k) (just x) y)
                   (subst (λ k′ → NZ (SS.down (globeFB n) β k′ (ind (enumG n) (just x)) y)) e nz)))) iw)

  cmpO : ∀ n → Bool → GCell n → GCell n → Bool
  cmpO n true  x y = hO n x <ℕ hO n y
  cmpO n false x y = hO n y <ℕ hO n x

  supO : ∀ n α q (x y : GCell n) → NZ (LF.face (globeFB n) (flip (suc q) α) q x y) → (y ≡ x) ⊎ T (cmpO n α x y)
  supO n α q x y nz with lt-or-ge q (gdeg x)
  ... | inj₂ ge =
    inj₁ (sym (δ-nz (enumG n) x y
      (subst (λ k → NZ (SS.down (globeFB n) (flip (suc q) α) k (δ (enumG n) x) y))
             (∸-zero (gdeg x) q ge) nz)))
  ... | inj₁ lq with faceG n (flip (suc q) α) q x y lq nz
  ...   | j , refl , refl = inj₂ (go α (hO-side α j) (range x))
    where
      d = gdeg x
      q′ = toℕ j
      go : ∀ α → hO n (side (flip (suc q′) α) j) ≡ (if α then (n + (n ∸ q′)) else q′) →
           T (d <ℕ suc (hO n x)) × T (hO n x <ℕ suc (n + (n ∸ d))) →
           T (cmpO n α x (side (flip (suc q′) α) j))
      go true  e (_ , hi) =
        subst (λ v → T (hO n x <ℕ v)) (sym e)
          (le-lt (hO n x) (n + (n ∸ d)) (n + (n ∸ q′)) hi
            (<-+l n (n ∸ d) (n ∸ q′) (∸-anti n q′ d lq (gdeg-≤ x))))
      go false e (lo , _) =
        subst (λ v → T (v <ℕ hO n x)) (sym e) (lt-le q′ d (hO n x) lq lo)

oddGlobe : ∀ n → OddHeight (globeFB n)
oddGlobe n = record { h = hO n ; sup⁺ = supO n true ; sup⁻ = supO n false }

------------------------------------------------------------------------
-- K ⊗ Dⁿ is loop-free for every n

private
  module SK = SS KFB
  cs8 = els (enumFin 8)

  all2E : (p : Fin 8 → Fin 8 → Bool) → T (SK.all2 p) → ∀ x y → T (p x y)
  all2E p h x y = allE (enumFin 8) (p x) (allE (enumFin 8) (λ x → allb cs8 (p x)) h x) y

  okK : AtomOK (named 0)
  okK = record
    { degs   = all2E SK.degAt (∧-fst K-steiner)
    ; chain  = all2E SK.chainAt (∧-fst (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
    ; unital = un
    }
    where
      rest : T (allb cs8 (SK.unitAt true) ∧ allb cs8 (SK.unitAt false))
      rest = ∧-snd {allb cs8 SK.augAt}
               (∧-snd {SK.all2 SK.chainAt} (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
      un : ∀ α x → T (SK.unitAt α x)
      un true  = allE (enumFin 8) (SK.unitAt true) (∧-fst rest)
      un false = allE (enumFin 8) (SK.unitAt false) (∧-snd {allb cs8 (SK.unitAt true)} rest)

  okG : ∀ n → AtomOK (globe n)
  okG n = record { degs = SS.StrongSteiner.degs (globes-all n)
                 ; chain = SS.StrongSteiner.chain (globes-all n)
                 ; unital = SS.StrongSteiner.unital (globes-all n) }

  KD : ∀ n → OddHeight (codeFB (globe n ∷ [])) → LF.LoopFree (codeFB (named 0 ∷ globe n ∷ []))
  KD n OK = oddLF (named 0) (globe n ∷ []) okK (okG n ∷ᵒ []ᵒ) K-loopFree OK

-- K ⊗ Dⁿ is loop-free for every n
KD-loopFree : ∀ n → LF.LoopFree (codeFB (named 0 ∷ globe n ∷ []))
KD-loopFree n = KD n (unitOdd (globe n) (okG n) (oddGlobe n))

