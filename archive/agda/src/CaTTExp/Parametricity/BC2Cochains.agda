------------------------------------------------------------------------
-- Ledger S46 (notes/parametricity.md §8; researcher response
-- conjectures/answered/diagram-parametricity-r2-2026-12-14.md, Part II).
--
-- The finite cochain calculation behind the BC₂ obstruction: P_K fails
-- for K = BC₂ under the finite copy-and-transition interface, because
-- two coherent C₂-actions on K(𝔽₂, n) agree on all data through any
-- fixed dimension and differ by the nonzero class in H^{n+1}(BC₂; 𝔽₂).
--
-- What is machine-checked here (by computation and induction, no
-- postulates):
--   (1) in the nerve N(BC₂), with C₂ = {e, g}, a simplex is a word in
--       {e, g}, and it is degenerate iff it contains e.  The faces of
--       the nondegenerate r-simplex s_r = g…g (r ≥ 1) are: the two
--       exterior faces, both s_{r-1}, and the r − 1 interior faces,
--       which compose g·g = e and so are degenerate  (`faces-sᵣ`);
--   (2) hence the mod-2 coboundary of every normalized cochain vanishes
--       on s_r for every r ≥ 1  (`δ-vanishes`): every normalized
--       𝔽₂-cochain is a cocycle and the only coboundary is 0;
--   (3) so the cochain φ_m (1 on s_m, 0 elsewhere) is a cocycle and is
--       not a coboundary, for every m ≥ 1  (`φ-cocycle`,
--       `φ-not-coboundary`; m = 0 is trivial: no degree −1 cochains);
--   (4) s_r is the only nondegenerate r-simplex  (`nondeg-unique`),
--       which with (2) gives "every normalized cochain is a cocycle".
--
-- What is NOT encoded: that normalized cochains compute H*(BC₂; 𝔽₂);
-- the Eilenberg–MacLane construction (K(𝔽₂, m)_q is a point for q < m,
-- so the two classifying maps agree exactly through dimension m − 1);
-- the classification of coherent C₂-actions by maps BC₂ → BAut(X) and
-- Aut(K(𝔽₂, n)) ≃ K(𝔽₂, n); and the consequence for translations of
-- μ(X, c : A → X).  Those are cited from the response.
------------------------------------------------------------------------
module CaTTExp.Parametricity.BC2Cochains where

open import CaTTExp.Prelude

-- Elements of C₂: true = g, false = e.
_·_ : Bool → Bool → Bool
true  · true  = false
true  · false = true
false · y     = y

-- A simplex of N(BC₂) of dimension r is a word of length r.
Simplex : Set
Simplex = List Bool

nondeg : Simplex → Bool
nondeg []          = true
nondeg (true ∷ w)  = nondeg w
nondeg (false ∷ _) = false

s : Nat → Simplex
s zero    = []
s (suc r) = true ∷ s r

-- Faces.  d₀ drops the first letter, d_r drops the last, and the
-- interior faces compose adjacent letters.
mapL : (Simplex → Simplex) → List Simplex → List Simplex
mapL f []       = []
mapL f (z ∷ zs) = f z ∷ mapL f zs

dropLast : Simplex → Simplex
dropLast []           = []
dropLast (x ∷ [])     = []
dropLast (x ∷ y ∷ w)  = x ∷ dropLast (y ∷ w)

interior : Simplex → List Simplex
interior []          = []
interior (x ∷ [])    = []
interior (x ∷ y ∷ w) = ((x · y) ∷ w) ∷ mapL (x ∷_) (interior (y ∷ w))

tail' : Simplex → Simplex
tail' []      = []
tail' (_ ∷ w) = w

-- A normalized 𝔽₂-cochain: any function, read as 0 on degenerate
-- simplices.
Cochain : Set
Cochain = Simplex → Bool

_⊕_ : Bool → Bool → Bool
true  ⊕ y = not y
false ⊕ y = y

val : Cochain → Simplex → Bool
val ψ w with nondeg w
... | true  = ψ w
... | false = false

sumVal : Cochain → List Simplex → Bool
sumVal ψ []       = false
sumVal ψ (w ∷ ws) = val ψ w ⊕ sumVal ψ ws

-- The mod-2 coboundary at a simplex of dimension ≥ 1: d₀, the
-- interior faces, d_r.
δ : Cochain → Simplex → Bool
δ ψ w = val ψ (tail' w) ⊕ (sumVal ψ (interior w) ⊕ val ψ (dropLast w))

------------------------------------------------------------------------
-- (1) Faces of s_r.

dropLast-s : (r : Nat) → dropLast (s (suc r)) ≡ s r
dropLast-s zero    = refl
dropLast-s (suc r) = cong (true ∷_) (dropLast-s r)

nondeg-s : (r : Nat) → nondeg (s r) ≡ true
nondeg-s zero    = refl
nondeg-s (suc r) = nondeg-s r

allDeg : List Simplex → Bool
allDeg []       = true
allDeg (w ∷ ws) = not (nondeg w) ∧ allDeg ws

prefix-g : (ws : List Simplex) → allDeg ws ≡ true →
           allDeg (mapL (true ∷_) ws) ≡ true
prefix-g [] _ = refl
prefix-g (w ∷ ws) h with nondeg w
... | true  = h
... | false = prefix-g ws h

-- Every interior face of s_r is degenerate.
interior-deg : (r : Nat) → allDeg (interior (s r)) ≡ true
interior-deg zero          = refl
interior-deg (suc zero)    = refl
interior-deg (suc (suc r)) = prefix-g (interior (s (suc r))) (interior-deg (suc r))

faces-sᵣ : (r : Nat) →
           (tail' (s (suc r)) ≡ s r) × (dropLast (s (suc r)) ≡ s r) ×
           (allDeg (interior (s (suc r))) ≡ true)
faces-sᵣ r = refl , dropLast-s r , interior-deg (suc r)

degenerate-sum : (ψ : Cochain) (ws : List Simplex) → allDeg ws ≡ true →
                 sumVal ψ ws ≡ false
degenerate-sum ψ [] _ = refl
degenerate-sum ψ (w ∷ ws) h with nondeg w
... | true  = ⊥-elim (false≢true h)
  where
  false≢true : false ≡ true → ⊥
  false≢true ()
... | false = degenerate-sum ψ ws h

------------------------------------------------------------------------
-- (2) The coboundary vanishes on every s_r, r ≥ 1.

⊕-self : (b : Bool) → b ⊕ (false ⊕ b) ≡ false
⊕-self true  = refl
⊕-self false = refl

δ-vanishes : (ψ : Cochain) (r : Nat) → δ ψ (s (suc r)) ≡ false
δ-vanishes ψ r
  rewrite degenerate-sum ψ (interior (s (suc r))) (interior-deg (suc r))
        | dropLast-s r
  = ⊕-self (val ψ (s r))

------------------------------------------------------------------------
-- (3) φ_m is a cocycle and not a coboundary.

length' : Simplex → Nat
length' []      = 0
length' (_ ∷ w) = suc (length' w)

-- φ m is true on every word of length m; read through val (as all
-- cochains are), it is 1 on s_m only, by nondeg-unique.
φ : Nat → Cochain
φ m w = length' w ==ℕ m

φ-cocycle : (m r : Nat) → δ (φ m) (s (suc r)) ≡ false
φ-cocycle m r = δ-vanishes (φ m) r

length-s : (m : Nat) → length' (s m) ≡ m
length-s zero    = refl
length-s (suc m) = cong suc (length-s m)

φ-on-sₘ : (m : Nat) → val (φ m) (s m) ≡ true
φ-on-sₘ m rewrite nondeg-s m | length-s m = eqrefl m
  where
  eqrefl : (n : Nat) → (n ==ℕ n) ≡ true
  eqrefl zero    = refl
  eqrefl (suc n) = eqrefl n

-- φ_m (m ≥ 1) differs from δψ for every (m−1)-cochain ψ, at s_m.
φ-not-coboundary : (m : Nat) (ψ : Cochain) →
                   ¬ (δ ψ (s (suc m)) ≡ val (φ (suc m)) (s (suc m)))
φ-not-coboundary m ψ eq with trans (sym (δ-vanishes ψ m)) (trans eq (φ-on-sₘ (suc m)))
... | ()

------------------------------------------------------------------------
-- (4) s_r is the only nondegenerate r-simplex.

nondeg-unique : (w : Simplex) → nondeg w ≡ true → w ≡ s (length' w)
nondeg-unique []          _ = refl
nondeg-unique (true ∷ w)  h = cong (true ∷_) (nondeg-unique w h)
nondeg-unique (false ∷ w) ()
