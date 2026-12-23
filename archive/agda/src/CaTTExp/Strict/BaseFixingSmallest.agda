------------------------------------------------------------------------
-- The smallest generic instance of the base-fixing question
-- (ledger S37(e′); notes/conjectures/answered/
-- notes/archive/conjectures/answered/gray-catt-base-fixing-decorations-prompt-2026-12-22.md, item 5;
-- answer: ...-analysis-2026-12-22.md §§1–2).
--
-- Base m = 1, parameter n = 0: f : x → y, apex X. Before the top entry
-- N₁(f) is chosen, the hom (x, X) of the comparison context is the free
-- category on the graph
--
--     N₁x --κx--> N₂x --N₂f--> f;N₂y <--f;κy-- f;N₁y
--
-- What is checked here:
--   (1) `no-forward`: with κ directed, there is no path N₁x → f;N₁y.
--       So (informally) σ(N₁ f) cannot be chosen in the directed comparison context.
--       This is (informally) why the generic construction of Proposition U4.6-rel
--       failed at its top entries.
--   (2) `reverse-transport`: after adjoining a formal inverse of f;κy
--       (marking κ invertible), there is the path κx ; N₂f ; (f;κy)⁻¹.
--       This is the term the answer's kernel file checks as
--       "top via reverse transport".
--   (3) `no-forward-without-inverse-of-fκy`: inverting κx alone does
--       not help, so the inverse used in (2) is the one on the far
--       face. This matches the kernel file's negative control
--       "(DES) needs v inv".
-- Only the 1-categorical shadow is formalized: paths in finite graphs.
-- The homotopical statements (Q2(a), Q2(b)) are not.
------------------------------------------------------------------------
module CaTTExp.Strict.BaseFixingSmallest where

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data V : Set where
  n1x n2x fn2y fn1y : V

-- Directed edges of the comparison hom.
data E : V → V → Set where
  κx  : E n1x n2x
  n2f : E n2x fn2y
  fκy : E fn1y fn2y

-- κ marked invertible: formal inverses of both κ edges.
data E⁺ : V → V → Set where
  fwd   : ∀ {a b} → E a b → E⁺ a b
  κx⁻¹  : E⁺ n2x n1x
  fκy⁻¹ : E⁺ fn2y fn1y

-- Only κx inverted.
data Eˣ : V → V → Set where
  fwd  : ∀ {a b} → E a b → Eˣ a b
  κx⁻¹ : Eˣ n2x n1x

data Path (R : V → V → Set) : V → V → Set where
  []  : ∀ {a} → Path R a a
  _∷_ : ∀ {a b c} → R a b → Path R b c → Path R a c
infixr 5 _∷_

-- The vertices other than f;N₁y.
data Near : V → Set where
  at-n1x  : Near n1x
  at-n2x  : Near n2x
  at-fn2y : Near fn2y

-- Directed edges, and edges with only κx inverted, stay Near.
stepE : ∀ {a b} → Near a → E a b → Near b
stepE at-n1x  κx  = at-n2x
stepE at-n2x  n2f = at-fn2y

stepEˣ : ∀ {a b} → Near a → Eˣ a b → Near b
stepEˣ n (fwd e) = stepE n e
stepEˣ at-n2x κx⁻¹ = at-n1x

pathE : ∀ {a b} → Near a → Path E a b → Near b
pathE n []       = n
pathE n (e ∷ p)  = pathE (stepE n e) p

pathEˣ : ∀ {a b} → Near a → Path Eˣ a b → Near b
pathEˣ n []      = n
pathEˣ n (e ∷ p) = pathEˣ (stepEˣ n e) p

not-near : ¬ Near fn1y
not-near ()

-- (1) With κ directed there is no arrow N₁x → f;N₁y.
no-forward : ¬ Path E n1x fn1y
no-forward p = not-near (pathE at-n1x p)

-- (3) Inverting κx alone does not help.
no-forward-without-inverse-of-fκy : ¬ Path Eˣ n1x fn1y
no-forward-without-inverse-of-fκy p = not-near (pathEˣ at-n1x p)

-- (2) With κ invertible: κx ; N₂f ; (f;κy)⁻¹.
reverse-transport : Path E⁺ n1x fn1y
reverse-transport = fwd κx ∷ fwd n2f ∷ fκy⁻¹ ∷ []
