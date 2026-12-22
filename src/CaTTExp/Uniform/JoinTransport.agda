------------------------------------------------------------------------
-- Exterior 1-whiskering does not commute with the join h in FreeP
-- (open-issues S36(a), (PW); researcher finding
-- notes/archive/conjectures/answered/free-model-invertibility-r3-2026-12-14.md §C.1).
--
-- On the pasting diagram Γ = [1] ∨ ΣD² ∨ ΣD²
--
--   x′ --p--> x ==(f₀,f₁; a₀,a₁ : f₀ ⇒ f₁; A : a₀ ⇛ a₁)==> y
--             y ==(g₀,g₁; b₀,b₁ : g₀ ⇒ g₁; B : b₀ ⇛ b₁)==> z
--
-- the two 4-cells
--
--   a = p ▷ h(A, B)      (lft 1 4 p (h A B))
--   b = h(p ▷ A, B)      (h (lft 1 3 p A) B)
--
-- are both typed cells of FreeP (`a-typed`, `b-typed`) and are not
-- equal (`a≠b`), in each of the four settings V, V + left split,
-- V + right split, V + both splits (`Result`). The split laws are
-- the schemas "20" and "21" of SigP with the literal crossing replaced
-- by an arbitrary 3-cell.
--
-- Distinctness is by the model of JoinTagModel, which reads a as X and
-- b as Y. Typedness uses Exact1's 0-cell theorem for the gluing
-- guards, with the 0-cell identified by FreeP0's model.
--
-- Scope, stated honestly:
--   * FreeP is P through degree four (SigP.equationsUpTo 4); the
--     guarded round-5 equations and everything in degree ≥ 5 are not
--     part of it. Both cells are of degree 4, and no degree-5 schema
--     can create an equality of 4-cells in V's presentation (degree-5
--     cells are between 4-cells, not equations of them), but that
--     statement about V is not formalized here.
--   * Type-checks in about three minutes (Agda 2.6.3), almost all of it
--     the degree-4 equation check `eqsLR-fail`.
--   * That a and b are parallel (the researcher's claim) is not
--     machine-checked here; only typedness and distinctness are.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Uniform.ListKit using (∈-++ˡ; ∈-++ʳ; ∈-++⁻)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import Agda.Builtin.String using (String; primStringEquality)
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.FreeP
import CaTTExp.Uniform.FreeP0 as F0
open import CaTTExp.Uniform.FreeGray using (lookupG)
open import CaTTExp.Uniform.Exact1 using (WF; wf?; wf-sound; pk; σ2; Named; eqsP)
open import CaTTExp.Uniform.Exact1Gray using (module Discharge)
open import CaTTExp.Uniform.JoinTagModel

module CaTTExp.Uniform.JoinTransport where

open Gen

------------------------------------------------------------------------
-- The pasting diagram.

gs : List Gen
gs = gen "x'" 0 "" "" ∷ gen "x" 0 "" "" ∷ gen "y" 0 "" "" ∷ gen "z" 0 "" "" ∷
     gen "p" 1 "x'" "x" ∷
     gen "f0" 1 "x" "y" ∷ gen "f1" 1 "x" "y" ∷
     gen "a0" 2 "f0" "f1" ∷ gen "a1" 2 "f0" "f1" ∷ gen "A" 3 "a0" "a1" ∷
     gen "g0" 1 "y" "z" ∷ gen "g1" 1 "y" "z" ∷
     gen "b0" 2 "g0" "g1" ∷ gen "b1" 2 "g0" "g1" ∷ gen "B" 3 "b0" "b1" ∷ []

p A B : Tm
p = v 1 "p" ; A = v 3 "A" ; B = v 3 "B"

a b : Tm
a = lft 1 4 p (cmp hO A B)
b = cmp hO (lft 1 3 p A) B

------------------------------------------------------------------------
-- The four settings.

private
  F F2 G : Tm
  F = v 3 "F" ; F2 = v 3 "F2" ; G = v 3 "G"

leftSplit rightSplit : Schema
leftSplit = schema "left split" (F ∷ F2 ∷ G ∷ [])
  (adjacent F F2 2 ∷ adjacent F G 1 ∷ [])
  (cmp iotaO (paste F F2) G)
  (vertical (ctx nothing (cmp iotaO F G) (just (paste F2 (tgt G))))
            (ctx (just (paste F (src G))) (cmp iotaO F2 G) nothing ∷ []))
rightSplit = schema "right split" (G ∷ F ∷ F2 ∷ [])
  (adjacent F F2 2 ∷ adjacent G F 1 ∷ [])
  (cmp iotaO G (paste F F2))
  (vertical (ctx (just (paste (src G) F)) (cmp iotaO G F2) nothing)
            (ctx nothing (cmp iotaO G F) (just (paste (tgt G) F2)) ∷ []))

data Setting : Set where
  V VL VR VLR : Setting

extra : Setting → List Schema
extra V   = []
extra VL  = leftSplit ∷ []
extra VR  = rightSplit ∷ []
extra VLR = leftSplit ∷ rightSplit ∷ []


------------------------------------------------------------------------
-- The checks, by computation. One model, for V with both splits; the
-- other settings have fewer equations (`Mono`).

eqsLR : List Schema
eqsLR = equationsUpTo 4 ++ leftSplit ∷ rightSplit ∷ []

eqsLR-fail : failing eqsLR ≡ []
eqsLR-fail = refl

opsP-fail : failingOps opsP ≡ []
opsP-fail = refl

-- The values of the generators: x′ is the marked object.
ρ : String → Maybe Val
ρ s with primStringEquality s "x'"
... | true = just (nt true true false false false , one)
... | false with primStringEquality s "p"
...   | true = just (nt true false false false false , one)
...   | false with primStringEquality s "A" ∨ primStringEquality s "B"
...     | true = just (nt false false true true true , one)
...     | false with primStringEquality s "a0" ∨ primStringEquality s "a1" ∨
                     primStringEquality s "b0" ∨ primStringEquality s "b1"
...       | true  = just (nt false false true false false , one)
...       | false = just (nt false false false false false , one)

gens-ok : T (all (genOK (envFrom ρ)) gs)
gens-ok = tt

module Sep where
  open ModelJ opsP eqsLR gs ρ opsP-fail eqsLR-fail gens-ok public
  open Free opsP eqsLR gs using (_≐_)

  -- The tags: a reads X, b reads Y.
  ev-a : evΓ a ≡ just (nt true false true true true , mX)
  ev-a = refl

  ev-b : evΓ b ≡ just (nt true false true true true , mY)
  ev-b = refl

  a≠b : ¬ (a ≐ b)
  a≠b = separate λ ()

------------------------------------------------------------------------
-- Typedness, in V; it carries over to V + S (`mono`).

private
  ρl ρh : String → String
  ρl s = if primStringEquality s "p" then "x'"
         else if primStringEquality s "f0" ∨ primStringEquality s "f1" ∨ primStringEquality s "a0" ∨
                 primStringEquality s "a1" ∨ primStringEquality s "A" then "x"
         else if primStringEquality s "g0" ∨ primStringEquality s "g1" ∨ primStringEquality s "b0" ∨
                 primStringEquality s "b1" ∨ primStringEquality s "B" then "y"
         else s
  ρh s = if primStringEquality s "p" then "x"
         else if primStringEquality s "f0" ∨ primStringEquality s "f1" ∨ primStringEquality s "a0" ∨
                 primStringEquality s "a1" ∨ primStringEquality s "A" then "y"
         else if primStringEquality s "g0" ∨ primStringEquality s "g1" ∨ primStringEquality s "b0" ∨
                 primStringEquality s "b1" ∨ primStringEquality s "B" then "z"
         else s

  wfG : WF gs
  wfG = wf-sound gs tt

  uniq : ∀ {g} → g ∈L gs → lookupG gs (gname g) ≡ just g
  uniq here = refl
  uniq (there here) = refl
  uniq (there (there here)) = refl
  uniq (there (there (there here))) = refl
  uniq (there (there (there (there here)))) = refl
  uniq (there (there (there (there (there here))))) = refl
  uniq (there (there (there (there (there (there here)))))) = refl
  uniq (there (there (there (there (there (there (there here))))))) = refl
  uniq (there (there (there (there (there (there (there (there here)))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there here))))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there (there here)))))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there (there (there here))))))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))) = refl
  uniq (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))) = refl

  -- A 0-generator is its own 0-boundary under ρl.
  obj-ρl : ∀ {x} → Named gs x 0 → ρl x ≡ x
  obj-ρl (_ , here , refl , _) = refl
  obj-ρl (_ , there here , refl , _) = refl
  obj-ρl (_ , there (there here) , refl , _) = refl
  obj-ρl (_ , there (there (there here)) , refl , _) = refl
  obj-ρl (_ , there (there (there (there m))) , refl , d) = ⊥-elim (pos m d)
    where
    pos : ∀ {g} → g ∈L _ → gdim g ≡ 0 → ⊥
    pos here ()
    pos (there here) ()
    pos (there (there here)) ()
    pos (there (there (there here))) ()
    pos (there (there (there (there here)))) ()
    pos (there (there (there (there (there here))))) ()
    pos (there (there (there (there (there (there here)))))) ()
    pos (there (there (there (there (there (there (there here))))))) ()
    pos (there (there (there (there (there (there (there (there here)))))))) ()
    pos (there (there (there (there (there (there (there (there (there here))))))))) ()
    pos (there (there (there (there (there (there (there (there (there (there here)))))))))) ()

module Typing where
  open Discharge gs wfG tt uniq
  open Free opsP eqsP gs
  open F0.Model0 opsP eqsP gs ρl ρh F0.opsP-ok F0.eqsP-ok tt using () renaming (sound to sound0)
  open F0.Values ρl ρh using (lo)

  -- A typed 0-cell whose FreeP0 0-source is n is ≐ to the generator n.
  zero-face : ∀ {x} n → Typed x → dim x ≡ 0 → lo x ≡ n → x ≐ v 0 n
  zero-face {x} n d e l with cell0 d e
  ... | k , o , eq = subst (λ m → x ≐ v 0 m) (trans (sym (obj-ρl o)) (trans (sym (cong fst (sound0 eq))) l)) eq

  typ-p : Typed p
  typ-p = t-gen (there (there (there (there here))))
  typ-A : Typed A
  typ-A = t-gen (there (there (there (there (there (there (there (there (there here)))))))))
  typ-B : Typed B
  typ-B = t-gen (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))

  typ-pA : Typed (lft 1 3 p A)
  typ-pA = typed-lft13 typ-p typ-A refl refl
          (≐-trans (zero-face "x" (t-t typ-p refl) refl refl)
                   (≐-sym (zero-face "x" (t-s (t-s (t-s typ-A refl) refl) refl) refl refl)))

  typed-h : ∀ {X} → Typed X → dim X ≡ 3 →
            tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (sF 2 (sF 3 B)) → Typed (cmp hO X B)
  typed-h {X} tx dx g = t-op {σ = σ2 X B} (snd (pk 24)) refl args (λ { here → g })
    where
    args : ArgsOK (σ2 X B) (v 3 "x0" ∷ v 3 "x1" ∷ [])
    args here = tx , dx
    args (there here) = typ-B , refl

  y-B : sF 1 (sF 2 (sF 3 B)) ≐ v 0 "y"
  y-B = zero-face "y" (t-s (t-s (t-s typ-B refl) refl) refl) refl refl

  typ-H : Typed (cmp hO A B)
  typ-H = typed-h typ-A refl (≐-trans (zero-face "y" (t-t (t-t (t-t typ-A refl) refl) refl) refl refl) (≐-sym y-B))

  b-typed : Typed b
  b-typed = typed-h typ-pA refl (≐-trans (zero-face "y" (t-t (t-t (t-t typ-pA refl) refl) refl) refl refl) (≐-sym y-B))

  a-typed : Typed a
  a-typed = t-op {σ = σ2 p (cmp hO A B)} (snd (pk 14)) refl args (λ { here → g })
    where
    args : ArgsOK (σ2 p (cmp hO A B)) (v 1 "x0" ∷ v 4 "x1" ∷ [])
    args here = typ-p , refl
    args (there here) = typ-H , refl
    g : tF 1 p ≐ sF 1 (sF 2 (sF 3 (sF 4 (cmp hO A B))))
    g = ≐-trans (zero-face "x" (t-t typ-p refl) refl refl)
                (≐-sym (zero-face "x" (t-s (t-s (t-s (t-s typ-H refl) refl) refl) refl) refl refl))

------------------------------------------------------------------------
-- Adding equations keeps derivations.

module Mono (es es′ : List Schema) (inc : ∀ {e} → e ∈L es → e ∈L es′) where
  module A = Free opsP es gs
  module B = Free opsP es′ gs

  mono-T : ∀ {x} → A.Typed x → B.Typed x
  mono-≐ : ∀ {x y} → x A.≐ y → x B.≐ y
  mono-T (A.t-gen m) = B.t-gen m
  mono-T (A.t-s d e) = B.t-s (mono-T d) e
  mono-T (A.t-t d e) = B.t-t (mono-T d) e
  mono-T (A.t-op m ns ha hg) = B.t-op m ns (λ k → mono-T (fst (ha k)) , snd (ha k)) (λ k → mono-≐ (hg k))
  mono-≐ (A.≐-refl d) = B.≐-refl (mono-T d)
  mono-≐ (A.≐-sym d) = B.≐-sym (mono-≐ d)
  mono-≐ (A.≐-trans d e) = B.≐-trans (mono-≐ d) (mono-≐ e)
  mono-≐ (A.≐-s d) = B.≐-s (mono-≐ d)
  mono-≐ (A.≐-t d) = B.≐-t (mono-≐ d)
  mono-≐ (A.≐-op m ns ha hg hb hh pw) =
    B.≐-op m ns (λ k → mono-T (fst (ha k)) , snd (ha k)) (λ k → mono-≐ (hg k))
                (λ k → mono-T (fst (hb k)) , snd (hb k)) (λ k → mono-≐ (hh k)) (λ k → mono-≐ (pw k))
  mono-≐ (A.≐-eq m ha hg) = B.≐-eq (inc m) (λ k → mono-T (fst (ha k)) , snd (ha k)) (λ k → mono-≐ (hg k))
  mono-≐ (A.≐-src m ns ha hg) = B.≐-src m ns (λ k → mono-T (fst (ha k)) , snd (ha k)) (λ k → mono-≐ (hg k))
  mono-≐ (A.≐-tgt m ns ha hg) = B.≐-tgt m ns (λ k → mono-T (fst (ha k)) , snd (ha k)) (λ k → mono-≐ (hg k))
  mono-≐ (A.≐-gsrc m e) = B.≐-gsrc m e
  mono-≐ (A.≐-gtgt m e) = B.≐-gtgt m e

------------------------------------------------------------------------
-- The result, in each setting.

private
  incl : ∀ {X : Set} xs (ys zs : List X) → (∀ {z} → z ∈L ys → z ∈L zs) →
         ∀ {z} → z ∈L (xs ++ ys) → z ∈L (xs ++ zs)
  incl []       ys zs h m         = h m
  incl (x ∷ xs) ys zs h here      = here
  incl (x ∷ xs) ys zs h (there m) = there (incl xs ys zs h m)

  extra⊆ : ∀ s {e} → e ∈L extra s → e ∈L (leftSplit ∷ rightSplit ∷ [])
  extra⊆ V ()
  extra⊆ VL here = here
  extra⊆ VR here = there here
  extra⊆ VLR m = m

module Result (s : Setting) where
  open Free opsP (equationsUpTo 4 ++ extra s) gs
  open Mono (equationsUpTo 4) (equationsUpTo 4 ++ extra s) (λ m → ∈-++ˡ (extra s) m)
  module Up = Mono (equationsUpTo 4 ++ extra s) eqsLR
                (incl (equationsUpTo 4) (extra s) (leftSplit ∷ rightSplit ∷ []) (extra⊆ s))

  a-typed : Typed a
  a-typed = mono-T Typing.a-typed

  b-typed : Typed b
  b-typed = mono-T Typing.b-typed

  a≠b : ¬ (a ≐ b)
  a≠b d = Sep.a≠b (Up.mono-≐ d)
