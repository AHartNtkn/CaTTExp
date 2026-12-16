------------------------------------------------------------------------
-- Congruence under a head is not conservative for a generic head
-- (ledger S66(c); notes/r222-full-kernel.md §2, Theorem 2.1).
--
-- The kernel here is the binder kernel (CaTTExp.Binder.TypingWith)
-- over the signature with one honest head h of arity
--     Γ_h = (x : ⋆, y : ⋆, f : x → y)     and type A_h = ⋆,
-- and no other heads, constants or binders. h has no rules beyond (op):
-- it is a "generic" head. The side condition of coh and the mark
-- judgment are parameters. The only hypothesis on the side condition is
-- (HF): it accepts only coherence types whose two endpoints are
-- head-free (`hf`). The side conditions of spec §1.4 and §2.2 read
-- variable sets and 𝔉-images of the endpoints, which heads do not have,
-- so (HF) is the reading under which they are sound; the binder
-- kernel's variable check alone does not satisfy it, see `Unsound` below
-- (ledger S69; the repaired `cattSide` does, `rejected-catt`).
--
-- Take Γ₀ = (a, b : ⋆, f : a → b, c : ⋆, g : b → c, d : ⋆, k : c → d),
-- the raw-parallel words w₀ = (f;g);k and w₁ = f;(g;k) (both literally
-- of type a → d, `w₀-ty`, `w₁-ty`), σᵢ = (a, d, wᵢ), and the kernel type
--     B = h[σ₀] → h[σ₁]          (well formed, `B-ty`).
-- In the surface T_≈ of R222, closed under congruence for every former
-- (including head arguments), w₀ ≈ w₁ by clause (i), so h[σ₀] ≈ h[σ₁]
-- and the identity 1_{h[σ₀]} (`id-ty`) inhabits B. That step is the
-- paper definition of ≈ and is not formalized here.
--
-- Main result (`no-inhabitant`): for every side condition satisfying
-- (HF) and every mark judgment, no kernel term has type B over Γ₀
-- (`Invariant.no-inhabitant`). Together with the paper step above, T_≈
-- with head congruence is not conservative for this signature, so any
-- proof of S66(c) has to use properties of the kernel's particular
-- heads (their universal properties), not only R222 and (op).
-- (HF) is a design choice (the repair of the head-free coherence-types item, thread "Forbid heads in coherence types"), not forced by
-- soundness: it also rejects sound coherences such as
-- h[x,y,f] → h[x,y,f], which stay derivable by substituting into a
-- head-free coherence (`id-ty`).
--
-- Proof: a colouring of object terms (h[σ₀] ↦ P, any other h[τ] ↦ Q,
-- everything else ↦ base) is respected by every derivable 1-cell
-- between objects (`col-tm`), because coherences over a pasting
-- context have variable endpoints at dimension 0 (by (HF)) and pasting
-- contexts are connected (`ps-conn`). No postulates.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syn
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.HeadSpec as HS
open import CaTTExp.Pasting P.∅ using (_⊢ps_∶_; pss; pse; psd; ps)
open import CaTTExp.Strict.PsFacts P.∅
  using (ps-facts; dang; lookup-wk; lookup-<; lookup-top; <→≢; <-trans; <-suc; n<suc; ==→≡)

module CaTTExp.Surface.HeadCongruence where

------------------------------------------------------------------------
-- The signature: one generic head.

data One : Set where
  h : One

private
  module S = Syn P.K One

  ArrS : S.Ctx
  ArrS = S.ε S.▸ S.⋆ S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.var 1)

  oneEq : (a b : One) → T true → a ≡ b
  oneEq h h _ = refl

genSpec : HS.HeadSpec P.K
genSpec = record
  { H         = One
  ; _==H_     = λ _ _ → true
  ; ==H-sound = oneEq
  ; hctx      = λ _ _ → ArrS
  ; hty       = λ _ _ → S.⋆
  ; hok       = λ _ y → y ==ℕ 0
  }

open HS.Laws P.∅ genSpec using (𝕊)
open Signature 𝕊
open import CaTTExp.Binder.Pasting 𝕊 using (embTy; embTm; embCtx; embSub; toPure-sound)

hd : Sub → Tm
hd ts = bnd h 0 ε ts

------------------------------------------------------------------------
-- Head-freeness.

mutual
  hfTy : Ty → Bool
  hfTy ⋆           = true
  hfTy (arr A t u) = hfTy A ∧ hfTm t ∧ hfTm u

  hfTm : Tm → Bool
  hfTm (var _)       = true
  hfTm (bvar _ _)    = true
  hfTm (coh Δ A σ)   = hfCtx Δ ∧ hfTy A ∧ hfSub σ
  hfTm (cst _)       = true
  hfTm (bnd _ _ _ _) = false

  hfSub : Sub → Bool
  hfSub ⟨⟩       = true
  hfSub (σ ,ₛ t) = hfSub σ ∧ hfTm t

  hfCtx : Ctx → Bool
  hfCtx ε             = true
  hfCtx (Γ ▸[ _ ] A) = hfCtx Γ ∧ hfTy A

------------------------------------------------------------------------
-- The example.

-- x0 y1 f2 z3 g4 ↦ f ; g
compPC : Ctx
compPC = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)

comp : Tm → Tm → Tm → Tm → Tm → Tm
comp x y f z g = coh compPC (arr ⋆ (var 0) (var 3)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g)

-- a0 b1 f2 c3 g4 d5 k6
Γ₀ : Ctx
Γ₀ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3)
       ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)

w₀ w₁ : Tm
w₀ = comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6)
w₁ = comp (var 0) (var 1) (var 2) (var 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6))

σ₀ σ₁ : Sub
σ₀ = ⟨⟩ ,ₛ var 0 ,ₛ var 5 ,ₛ w₀
σ₁ = ⟨⟩ ,ₛ var 0 ,ₛ var 5 ,ₛ w₁

Bty : Ty
Bty = arr ⋆ (hd σ₀) (hd σ₁)

------------------------------------------------------------------------
-- Colours.

data Col : Set where
  base cP cQ : Col

col : Tm → Col
col (bnd _ _ _ ts) = if ts ==Sub σ₀ then cP else cQ
col _              = base

------------------------------------------------------------------------
-- Pasting contexts are connected (pure syntax).

data Path (Γ : P.Ctx) : Nat → Set where
  p0    : Path Γ 0
  pstep : ∀ {f x y} → Path Γ x →
          P.lookup Γ f ≡ just (P.arr P.⋆ (P.var x) (P.var y)) →
          T (x <ℕ f) → T (y <ℕ f) → Path Γ y

private
  just-inj : ∀ {a} {A : Set a} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

path-wk : ∀ {Γ a} B → Path Γ a → Path (Γ P.▸ B) a
path-wk B p0 = p0
path-wk {Γ} B (pstep {f} p lf xf yf) =
  pstep (path-wk B p) (trans (lookup-wk Γ B f (lookup-< Γ f lf)) lf) xf yf

ps-conn : ∀ {Γ z C} → Γ ⊢ps z ∶ C → ∀ a → P.lookup Γ a ≡ just P.⋆ → Path Γ a
ps-conn pss a eq with a ==ℕ 0 in e
... | true  rewrite ==→≡ a 0 e = p0
... | false with eq
...   | ()
ps-conn (pse {Γ} {x} {A} d) a eq with a ==ℕ suc (P.len Γ)
... | true with eq
...   | ()
ps-conn (pse {Γ} {x} {A} d) a eq | false with a ==ℕ P.len Γ in e
... | true rewrite ==→≡ a (P.len Γ) e | just-inj eq =
  pstep {f = suc (P.len Γ)} (path-wk _ (path-wk P.⋆ (ps-conn d x dx)))
        (lookup-top (Γ P.▸ P.⋆) (P.arr P.⋆ (P.var x) (P.var (P.len Γ))))
        (<-suc x (P.len Γ) (lookup-< Γ x dx))
        (n<suc (P.len Γ))
  where
  dx : P.lookup Γ x ≡ just P.⋆
  dx = dang (ps-facts d)
... | false = path-wk _ (path-wk A (ps-conn d a eq))
ps-conn (psd d) a eq = ps-conn d a eq

------------------------------------------------------------------------
-- Lookups in embedded pasting contexts.

mapMb : Maybe P.Ty → Maybe Ty
mapMb nothing  = nothing
mapMb (just A) = just (embTy A)

lenE : ∀ Γ → len (embCtx Γ) ≡ P.len Γ
lenE P.ε       = refl
lenE (Γ P.▸ _) = cong suc (lenE Γ)

private
  ifM : ∀ (b : Bool) (x : P.Ty) (m : Maybe P.Ty) →
        (if b then just (embTy x) else mapMb m) ≡ mapMb (if b then just x else m)
  ifM true  _ _ = refl
  ifM false _ _ = refl

lookup-emb : ∀ Γ i → lookup (embCtx Γ) i ≡ mapMb (P.lookup Γ i)
lookup-emb P.ε       i = refl
lookup-emb (Γ P.▸ A) i =
  trans (cong (λ n → if i ==ℕ n then just (embTy A) else lookup (embCtx Γ) i) (lenE Γ))
        (trans (cong (if i ==ℕ P.len Γ then just (embTy A) else_) (lookup-emb Γ i))
               (ifM (i ==ℕ P.len Γ) A (P.lookup Γ i)))

lookup-emb-⋆ : ∀ Γ i → lookup (embCtx Γ) i ≡ just ⋆ → P.lookup Γ i ≡ just P.⋆
lookup-emb-⋆ Γ i e with P.lookup Γ i | lookup-emb Γ i
... | just P.⋆         | _  = refl
... | just (P.arr _ _ _) | e′ with trans (sym e′) e
...   | ()
lookup-emb-⋆ Γ i e | nothing | e′ with trans (sym e′) e
... | ()

lookup-emb-arr : ∀ Γ f x y → P.lookup Γ f ≡ just (P.arr P.⋆ (P.var x) (P.var y)) →
                 lookup (embCtx Γ) f ≡ just (arr ⋆ (var x) (var y))
lookup-emb-arr Γ f x y e = trans (lookup-emb Γ f) (cong (mapMb) e)

------------------------------------------------------------------------
-- Binder-context lookups.

lookup-<B : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
lookup-<B (Γ ▸[ _ ] B) i eq with i ==ℕ len Γ in e
... | true  rewrite ==→≡ i (len Γ) e = n<suc (len Γ)
... | false = <-suc i (len Γ) (lookup-<B Γ i eq)

------------------------------------------------------------------------
-- The invariant, for every side condition satisfying (HF).

module Invariant
  (side : Ctx → Ty → Tm → Tm → Bool)
  (mark : Ctx → BM.Mark → Tm → Bool)
  (hf   : ∀ Δ A t u → T (side Δ A t u) → T (hfTm t) × T (hfTm u))
  where

  open import CaTTExp.Binder.TypingWith 𝕊 side mark hiding (embTy; embTm; embCtx; embSub; toPure-sound)

  ConsCtx : Ctx → Set
  ConsCtx Γ = ∀ i u v → lookup Γ i ≡ just (arr ⋆ u v) → col u ≡ col v

  SubResp : Sub → Ctx → Set
  SubResp σ Δ = ∀ f x y → lookup Δ f ≡ just (arr ⋆ (var x) (var y)) →
                T (x <ℕ f) → T (y <ℕ f) → col (lookupₛ σ x) ≡ col (lookupₛ σ y)

  -- A head-free term of type ⋆ is an object variable.
  obj-var′ : ∀ {Δ t X} → Δ ⊢tm t ∶ X → X ≡ ⋆ → T (hfTm t) →
             Σ Nat λ i → (t ≡ var i) × (lookup Δ i ≡ just ⋆)
  obj-var′ (var-wf {i} _ eq) refl _ = i , refl , eq
  obj-var′ (coh-wf _ _ _ _ _) () _
  obj-var′ (cst-wf {k} _ _) _ _ = ⊥-elim k
  obj-var′ (bnd-wf _ _ _ _ _) _ ()

  obj-var : ∀ {Δ t} → Δ ⊢tm t ∶ ⋆ → T (hfTm t) → Σ Nat λ i → (t ≡ var i) × (lookup Δ i ≡ just ⋆)
  obj-var d = obj-var′ d refl

  sub-len : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → lenₛ σ ≡ len Δ
  sub-len (⟨⟩-wf _)    = refl
  sub-len (,-wf s _ _) = cong suc (sub-len s)

  private
    ext-lk : ∀ σ t x n → lenₛ σ ≡ n → T (x <ℕ n) → lookupₛ (σ ,ₛ t) x ≡ lookupₛ σ x
    ext-lk σ t x n refl p rewrite <→≢ x (lenₛ σ) p = refl

    arr-inj : ∀ {A t u A′ t′ u′} → arr A t u ≡ arr A′ t′ u′ → (A ≡ A′) × (t ≡ t′) × (u ≡ u′)
    arr-inj refl = refl , refl , refl

  col-path : ∀ σ Δ₀ {a} → SubResp σ (embCtx Δ₀) → Path Δ₀ a →
             col (lookupₛ σ a) ≡ col (lookupₛ σ 0)
  col-path σ Δ₀ r p0 = refl
  col-path σ Δ₀ r (pstep {f} {x} {y} p lf xf yf) =
    trans (sym (r f x y (lookup-emb-arr Δ₀ f x y lf) xf yf)) (col-path σ Δ₀ r p)

  mutual
    col-tm : ∀ {Γ s X u v} → ConsCtx Γ → Γ ⊢tm s ∶ X → X ≡ arr ⋆ u v → col u ≡ col v
    col-tm cΓ (var-wf {i} _ eq) e = cΓ i _ _ (trans eq (cong just e))
    col-tm cΓ (coh-wf {A = arr _ _ _} _ _ _ _ _) ()
    col-tm {Γ} cΓ (coh-wf {Δ} {⋆} {t} {u₀} {σ} (Δ₀ , eΔ , ps {x = z} d₀) _ (arr-wf dt du) ok s) e
      with hf Δ ⋆ t u₀ ok
    ... | (ht , hu) with obj-var dt ht | obj-var du hu
    ...   | (i , refl , li) | (j , refl , lj) with arr-inj e
    ...     | (_ , refl , refl) =
      trans (col-path σ Δ₀ r (ps-conn d₀ i (lookup-emb-⋆ Δ₀ i (subst (λ D → lookup D i ≡ just ⋆) (sym eD) li))))
            (sym (col-path σ Δ₀ r (ps-conn d₀ j (lookup-emb-⋆ Δ₀ j (subst (λ D → lookup D j ≡ just ⋆) (sym eD) lj)))))
      where
      eD : embCtx Δ₀ ≡ Δ
      eD = toPure-sound Δ eΔ
      r : SubResp σ (embCtx Δ₀)
      r = subst (SubResp σ) (sym eD) (col-sub cΓ s)
    col-tm cΓ (cst-wf {k} _ _) _ = ⊥-elim k
    col-tm cΓ (bnd-wf _ _ _ _ _) ()

    col-sub : ∀ {Γ σ Δ} → ConsCtx Γ → Γ ⊢sub σ ∶ Δ → SubResp σ Δ
    col-sub cΓ (⟨⟩-wf _) f x y ()
    col-sub cΓ (,-wf {σ} {Δ} {t} {ms} {A} s d _) f x y eq xf yf with f ==ℕ len Δ in e
    ... | true rewrite ==→≡ f (len Δ) e | just-inj eq =
      trans (cong col (ext-lk σ t x (len Δ) (sub-len s) xf))
            (trans (col-tm cΓ d refl) (sym (cong col (ext-lk σ t y (len Δ) (sub-len s) yf))))
    ... | false =
      trans (cong col (ext-lk σ t x (len Δ) (sub-len s) (<-trans x f (len Δ) xf fΔ)))
            (trans (col-sub cΓ s f x y eq xf yf)
                   (sym (cong col (ext-lk σ t y (len Δ) (sub-len s) (<-trans y f (len Δ) yf fΔ)))))
      where
      fΔ : T (f <ℕ len Δ)
      fΔ = lookup-<B Δ f eq

  -- Γ₀ is consistently coloured: its 1-cells run between variables.
  cons-Γ₀ : ConsCtx Γ₀
  cons-Γ₀ 0 u v ()
  cons-Γ₀ 1 u v ()
  cons-Γ₀ 2 _ _ refl = refl
  cons-Γ₀ 3 u v ()
  cons-Γ₀ 4 _ _ refl = refl
  cons-Γ₀ 5 u v ()
  cons-Γ₀ 6 _ _ refl = refl
  cons-Γ₀ (suc (suc (suc (suc (suc (suc (suc n))))))) u v ()

  -- The main result.
  no-inhabitant : ∀ {s} → Γ₀ ⊢tm s ∶ Bty → ⊥
  no-inhabitant d with col-tm cons-Γ₀ d refl
  ... | ()

------------------------------------------------------------------------
-- The instance: plain CaTT's variable check restricted to head-free
-- endpoints satisfies (HF), and over it the example's kernel facts hold.

open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.SyntaxLemmas K (Signature.B 𝕊) using (T∧)

hfSide : Ctx → Ty → Tm → Tm → Bool
hfSide Δ A t u = hfTy (arr A t u) ∧ cattSide Δ A t u

hfSide-HF : ∀ Δ A t u → T (hfSide Δ A t u) → T (hfTm t) × T (hfTm u)
hfSide-HF Δ A t u p =
  let (a , _) = T∧ {hfTy (arr A t u)} p
      (_ , b) = T∧ {hfTy A} a
      (c , d) = T∧ {hfTm t} b
  in c , d

module Example = Invariant hfSide varMark hfSide-HF
import CaTTExp.Binder.TypingWith 𝕊 hfSide varMark as TW

-- Over hfSide with the variable marks, B has no kernel inhabitant
-- (the general statement is Invariant.no-inhabitant).
no-inhabitant-hf : ∀ {s} → Γ₀ TW.⊢tm s ∶ Bty → ⊥
no-inhabitant-hf = Example.no-inhabitant

module Checks where
  open import CaTTExp.Binder.CheckWith 𝕊 hfSide varMark

  inferTy : Ctx → Tm → Maybe Ty
  inferTy Γ t = infer Γ t >>= λ r → just (fst r)

  wellTyped : Ctx → Tm → Bool
  wellTyped Γ t with ctx? Γ | inferTy Γ t
  ... | just w | just A = is-just (checkTy (sizeTy A) Γ w A)
  ... | _      | _      = false

  -- The two words are raw-parallel: literally the same type a → d.
  w₀-ty : inferTy Γ₀ w₀ ≡ just (arr ⋆ (var 0) (var 5))
  w₀-ty = refl

  w₁-ty : inferTy Γ₀ w₁ ≡ just (arr ⋆ (var 0) (var 5))
  w₁-ty = refl

  -- h[σ₀] and h[σ₁] are kernel objects.
  h₀-ty : inferTy Γ₀ (hd σ₀) ≡ just ⋆
  h₀-ty = refl

  h₁-ty : inferTy Γ₀ (hd σ₁) ≡ just ⋆
  h₁-ty = refl

  -- The identity on h[σ₀], whose type is ≈-equal to B.
  idc : Tm → Tm
  idc t = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ t)

  id-ty : inferTy Γ₀ (idc (hd σ₀)) ≡ just (arr ⋆ (hd σ₀) (hd σ₀))
  id-ty = refl

  -- The identity's type h[σ₀] → h[σ₀] is well formed.
  id-wf : wellTyped Γ₀ (idc (hd σ₀)) ≡ true
  id-wf = refl

  -- B is a kernel type over Γ₀: the certified checker returns a
  -- derivation of Γ₀ ⊢ty B.
  B-ty : is-just (ctx? Γ₀ >>= λ w → checkTy (sizeTy Bty) Γ₀ w Bty) ≡ true
  B-ty = refl

------------------------------------------------------------------------
-- Without (HF) the variable check is unsound for heads (ledger S69,
-- thread "Forbid heads in coherence types"): over the triple pasting
-- context the variable check alone (`varSide`, the binder kernel's
-- side condition before S69) accepts a "coherence"
-- h[(f;g);k] → h[f;(g;k)], which in particular inhabits B over Γ₀.
-- The repaired `cattSide` (head-free premise) rejects it.

module Unsound where
  open import CaTTExp.Binder.Typing 𝕊 using (varSide)
  import CaTTExp.Binder.CheckWith 𝕊 varSide varMark as Old
  import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark as New

  idΓ₀ : Sub
  idΓ₀ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5 ,ₛ var 6

  bad : Tm
  bad = coh Γ₀ Bty idΓ₀

  unsound-var : (Old.infer Γ₀ bad >>= λ r → just (fst r)) ≡ just Bty
  unsound-var = refl

  rejected-catt : (New.infer Γ₀ bad >>= λ r → just (fst r)) ≡ nothing
  rejected-catt = refl
