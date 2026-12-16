------------------------------------------------------------------------
-- The collapse of identity summands (notes/collapse-lemma.md,
-- Lemma 3.1; ledger S60(c)).
--
-- For a pasting context Δ = ΣΘ₁ ∨ … ∨ ΣΘₘ and a set D of summands,
-- Δ_D is the wedge of the summands not in D, and ρ_D : Δ → Δ_D sends
-- every variable of a collapsed summand of dimension k to the canonical
-- k-fold identity on the identified object, and every other variable
-- to its copy. Lemma 3.1 says: if SC_𝔉(Δ, t → u) then
-- SC_𝔉(Δ_D, t[ρ_D] → u[ρ_D]), for every proper D.
--
-- What is checked here, by evaluation only (no general proof):
--  * `collapse` computes Δ_D and ρ_D generically from the pasting tree;
--  * `collapseOK` tests Lemma 3.1 with the two-tier side condition of
--    spec §2.2 (`graySideV`, the rule (COH-ord) reads) for every proper
--    subset D, and it is `true` on the heads listed below: the
--    interchanger and its coherence-case padding over ΣD¹ ∨ ΣD¹, the
--    whiskerings, the binary composite, and the Gray cube over
--    ΣD¹ ∨ ΣD¹ ∨ ΣD¹ (operation case, 4-cell); the vertical composite
--    has one summand, so it only checks D = ∅. Every collapsed summand
--    is ΣD¹ or a single 1-cell, so `idk` is exercised at k ≤ 2;
--  * `rho` is a well-typed substitution Δ → Δ_D (checked with the
--    sound checker `infer`, which decides the stronger rule
--    `graySide`) for every proper D on ΣD¹ ∨ ΣD¹ and on the cube;
--  * two collapsed heads are accepted by `infer`.
-- The general lemma (every head, every D) is on paper only.
------------------------------------------------------------------------
module CaTTExp.Gray.Collapse where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.CohCaseVar using (graySideV; A₁)
open import CaTTExp.Gray.CohCaseGap using (βα₂)
open import CaTTExp.Gray.Examples
  using (HComp; VComp; LW; RW; Comp₂; βα; αβ; vcomp; lw; rw; comp; Txz; fg; f'g')
import CaTTExp.Gray.Cube as Cube

------------------------------------------------------------------------
-- Canonical iterated identities on a term X.

mutual
  tyId : Nat → Tm → Ty
  tyId zero    X = ⋆
  tyId (suc k) X = arr (tyId k X) (idk k X) (idk k X)

  idk : Nat → Tm → Tm
  idk zero    X = X
  idk (suc k) X = coh (ctxOf leaf) (tyId (suc k) (var 0)) ⟪ X ∷ [] ⟫

------------------------------------------------------------------------
-- Dimensions of the variables a summand contributes, in context order
-- (target object, base 1-cell, then its own hom forest).

mutual
  dimsT : Nat → Tree → List Nat
  dimsT d (node cs) = d ∷ suc d ∷ dimsF (suc d) cs

  dimsF : Nat → List Tree → List Nat
  dimsF d []       = []
  dimsF d (c ∷ cs) = dimsT d c ++ dimsF d cs

private
  lenL : ∀ {a} {A : Set a} → List A → Nat
  lenL []       = 0
  lenL (_ ∷ xs) = suc (lenL xs)

  fresh : Nat → Nat → List Tm      -- var n, …, var (n + k − 1)
  fresh n zero    = []
  fresh n (suc k) = var n ∷ fresh (suc n) k

-- Surviving summands.
keep : List Tree → List Bool → List Tree
keep []       _             = []
keep (c ∷ cs) []            = c ∷ keep cs []
keep (c ∷ cs) (true  ∷ bs)  = keep cs bs
keep (c ∷ cs) (false ∷ bs)  = c ∷ keep cs bs

-- ρ_D on the summands, given the next fresh index n and the index cur
-- of the current (identified) object in Δ_D.
rhoF : Nat → Nat → List Tree → List Bool → List Tm
rhoF n cur []       _            = []
rhoF n cur (c ∷ cs) []           =
  fresh n (lenL (dimsT 0 c)) ++ rhoF (n + lenL (dimsT 0 c)) n cs []
rhoF n cur (c ∷ cs) (true  ∷ bs) =
  map (λ k → idk k (var cur)) (dimsT 0 c) ++ rhoF n cur cs bs
rhoF n cur (c ∷ cs) (false ∷ bs) =
  fresh n (lenL (dimsT 0 c)) ++ rhoF (n + lenL (dimsT 0 c)) n cs bs

collapseCtx : Tree → List Bool → Ctx
collapseCtx (node ts) bs = ctxOf (node (keep ts bs))

rho : Tree → List Bool → Sub
rho (node ts) bs = ⟪ var 0 ∷ rhoF 1 0 ts bs ⟫

------------------------------------------------------------------------
-- The test of Lemma 3.1 over every proper subset of summands.

subsets : Nat → List (List Bool)
subsets zero    = [] ∷ []
subsets (suc m) = map (true ∷_) (subsets m) ++ map (false ∷_) (subsets m)

summands : Tree → Nat
summands (node ts) = lenL ts

proper : List Bool → Bool
proper bs = not (all (λ b → b) bs)

collapseOK : Tree → Ty → Tm → Tm → Bool
collapseOK tr A t u =
  not (graySideV (ctxOf tr) A t u) ∨
  all (λ bs → not (proper bs) ∨
         graySideV (collapseCtx tr bs) (A [ rho tr bs ]ty) (t [ rho tr bs ]tm) (u [ rho tr bs ]tm))
      (subsets (summands tr))

------------------------------------------------------------------------
-- Instances. Each first checks that the original head is accepted, so
-- the test is not vacuous.

hcompT d1T vcompT lwT rwT comp2T cubeT : Tree
d1T    = node (leaf ∷ [])
hcompT = node (d1T ∷ d1T ∷ [])
vcompT = node (node (leaf ∷ leaf ∷ []) ∷ [])
lwT    = node (leaf ∷ d1T ∷ [])
rwT    = node (d1T ∷ leaf ∷ [])
comp2T = node (leaf ∷ leaf ∷ [])
cubeT  = node (d1T ∷ d1T ∷ d1T ∷ [])

_ : ctxOf hcompT ≡ HComp
_ = refl
_ : ctxOf cubeT ≡ Cube.Γ₃
_ = refl

-- interchanger χ : βα → αβ over ΣD¹ ∨ ΣD¹ (operation case)
_ : graySideV HComp A₁ βα αβ ≡ true
_ = refl
_ : collapseOK hcompT A₁ βα αβ ≡ true
_ = refl

-- the padded layering, coherence case
_ : graySideV HComp A₁ βα βα₂ ≡ true
_ = refl
_ : collapseOK hcompT A₁ βα βα₂ ≡ true
_ = refl

-- whiskerings, vertical composite and binary composite, as heads over
-- their own contexts (operation case)
private
  v : Nat → Tm
  v = var

lwA rwA vcA c2A : Ty
lwA = arr ⋆ (v 0) (v 3)
rwA = arr ⋆ (v 0) (v 5)
vcA = arr ⋆ (v 0) (v 1)
c2A = ⋆

_ : graySideV LW lwA (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) ≡ true
_ = refl
_ : collapseOK lwT lwA (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) ≡ true
_ = refl

_ : graySideV RW rwA (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) ≡ true
_ = refl
_ : collapseOK rwT rwA (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) ≡ true
_ = refl

_ : graySideV VComp vcA (v 2) (v 5) ≡ true
_ = refl
_ : collapseOK vcompT vcA (v 2) (v 5) ≡ true
_ = refl

_ : graySideV Comp₂ c2A (v 0) (v 3) ≡ true
_ = refl
_ : collapseOK comp2T c2A (v 0) (v 3) ≡ true
_ = refl

-- the Gray cube hex⁻ ⇛ hex⁺ over ΣD¹ ∨ ΣD¹ ∨ ΣD¹ (operation case, 4-cell)
cubeA : Ty
cubeA = arr (arr (arr ⋆ Cube.a0 Cube.a3) (Cube.C2.s (Cube.C3.Src Cube.hex⁻)) (Cube.C2.t (Cube.C3.Src Cube.hex⁻)))
            (Cube.C2.m (Cube.C3.Src Cube.hex⁻)) (Cube.C2.m (Cube.C3.Tgt Cube.hex⁻))

_ : graySideV Cube.Γ₃ cubeA (Cube.C3.M Cube.hex⁻) (Cube.C3.M Cube.hex⁺) ≡ true
_ = refl
_ : collapseOK cubeT cubeA (Cube.C3.M Cube.hex⁻) (Cube.C3.M Cube.hex⁺) ≡ true
_ = refl

------------------------------------------------------------------------
-- Two collapsed heads accepted by the certified checker (graySide).

-- χ with its first summand collapsed: an identity coherence on β over ΣD¹.
χ₁ : Tm
χ₁ = coh (collapseCtx hcompT (true ∷ false ∷ []))
         (arr (A₁ [ rho hcompT (true ∷ false ∷ []) ]ty)
              (βα [ rho hcompT (true ∷ false ∷ []) ]tm)
              (αβ [ rho hcompT (true ∷ false ∷ []) ]tm))
         (idₛ (collapseCtx hcompT (true ∷ false ∷ [])))

χ₁-wf = snd (from-just (infer (collapseCtx hcompT (true ∷ false ∷ [])) χ₁))

-- α ▷ g with g collapsed (E = 0): stays an operation case, over D¹.
rw₂ : Tm
rw₂ = coh (collapseCtx rwT (false ∷ true ∷ []))
          (arr (rwA [ rho rwT (false ∷ true ∷ []) ]ty)
               (comp (v 0) (v 1) (v 2) (v 5) (v 6) [ rho rwT (false ∷ true ∷ []) ]tm)
               (comp (v 0) (v 1) (v 3) (v 5) (v 6) [ rho rwT (false ∷ true ∷ []) ]tm))
          (idₛ (collapseCtx rwT (false ∷ true ∷ [])))

rw₂-wf = snd (from-just (infer (collapseCtx rwT (false ∷ true ∷ [])) rw₂))

------------------------------------------------------------------------
-- The encoding on one instance, written out: ΣD¹ ∨ ΣD¹ with the first
-- summand collapsed is ΣD¹ (y0 z1 g2 g'3 β4), and ρ sends x, y to y,
-- f, f' to 1_y, α to the 2-fold identity, and z, g, g', β to themselves.

_ : collapseCtx hcompT (true ∷ false ∷ []) ≡ ctxOf (node (d1T ∷ []))
_ = refl
_ : rho hcompT (true ∷ false ∷ [])
    ≡ ⟪ var 0 ∷ var 0 ∷ idk 1 (var 0) ∷ idk 1 (var 0) ∷ idk 2 (var 0)
              ∷ var 1 ∷ var 2 ∷ var 3 ∷ var 4 ∷ [] ⟫
_ = refl

-- Collapsing does not make every type accepted: the reverse interchanger
-- is rejected over ΣD¹ ∨ ΣD¹ and becomes the identity coherence on β only
-- after a summand is collapsed, as the lemma's coherence case says
-- (E = 1). Over the collapsed context a genuinely reversed cell is
-- still rejected: here the reverse of α ▷ g with g collapsed.
_ : graySideV HComp A₁ αβ βα ≡ false
_ = refl
_ : graySideV (collapseCtx hcompT (true ∷ false ∷ []))
              (A₁ [ rho hcompT (true ∷ false ∷ []) ]ty)
              (αβ [ rho hcompT (true ∷ false ∷ []) ]tm)
              (βα [ rho hcompT (true ∷ false ∷ []) ]tm) ≡ true
_ = refl
_ : graySideV (collapseCtx rwT (false ∷ true ∷ []))
              (rwA [ rho rwT (false ∷ true ∷ []) ]ty)
              (comp (v 0) (v 1) (v 3) (v 5) (v 6) [ rho rwT (false ∷ true ∷ []) ]tm)
              (comp (v 0) (v 1) (v 2) (v 5) (v 6) [ rho rwT (false ∷ true ∷ []) ]tm) ≡ false
_ = refl

------------------------------------------------------------------------
-- ρ_D is a well-typed substitution Δ → Δ_D for every proper D (on the
-- interchanger and the cube), checked by inferring the type of the
-- original head under ρ_D.

rhoTyped : Tree → Ty → Tm → Tm → Bool
rhoTyped tr A t u =
  all (λ bs → not (proper bs) ∨
         is-just (infer (collapseCtx tr bs) (coh (ctxOf tr) (arr A t u) (rho tr bs))))
      (subsets (summands tr))

_ : rhoTyped hcompT A₁ βα αβ ≡ true
_ = refl
_ : rhoTyped cubeT cubeA (Cube.C3.M Cube.hex⁻) (Cube.C3.M Cube.hex⁺) ≡ true
_ = refl
