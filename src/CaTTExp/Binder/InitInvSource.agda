------------------------------------------------------------------------
-- The INIT inv-source defect at INIT's own formers, machine-checked
-- under the old positivity check, and its repair (kernel-soundness.md
-- §34.5; spec §9.3, "Positive contexts", the paragraph on marks;
-- notes/reviews/homotopy-canonicity-init-check-2026-12-22.md §1;
-- ledger S77(u)).
--
-- Δ(A) := (X : ⋆, d : A → X inv, p : ⊤ → X), A a parameter. The old
-- check (`oldPositive` below: CaTTExp.Binder.Init's positivity as it
-- was before the repair, verbatim, marks judged by `marksOKAt` alone)
-- accepts Δ(A), since its source A is free of X. Its models are the
-- objects equivalent to A with a point, which have no initial one.
--
-- `oldSig` is INIT's signature with that side condition (everything
-- else is initSig's). Over Γ = (A : ⋆, s : A → A inv, a b : ⊤ → A) the
-- certified checker (CheckWith, plain CaTT's side condition and the
-- variable-mark judgment) accepts, under the old check:
--
--   I := μΔ(A) : ⋆,  η_d : A → I,  η_p : ⊤ → I,
--   r_a := rec(A, s, a) : I → A,   r_b := rec(A, s, b) : I → A,
--   β_d,a := rec_d(A, s, a), β_d,b, β_p,a := rec_p(A, s, a), β_p,b,
--
-- the β cells being the naturality cylinders between η_d ; r_x and
-- s, and between η_p ; r_x and x (types checked well formed). In the
-- kernel's mark judgment η_d is inv, since d is marked inv (BREP-mark
-- at the generic operation); then β_d,x gives r_x ≅ η_d⁻¹ ; s for
-- x = a, b, and with β_p,x, a ≅ η_p ; η_d⁻¹ ; s ≅ b. That last step
-- needs η_d's mark and inverse, which this fragment (the variable-mark
-- judgment, no DES) does not have; the whole derivation is checked in
-- the integrated kernel (CaTTExp.KernelInvSourceDefect, exported from
-- the native checker: accepted by the pre-repair kernel, rejected by
-- the repaired one).
--
-- The repaired check (initSig, `invOK`: an inv-marked operation's
-- source and target are each ⊤ or a sort over no base) rejects Δ(A),
-- and with it every term above. It still accepts ℤ (source X) and a
-- marked operation out of ⊤; it rejects an inv operation out of a sort
-- over a base and into a different sort (the based counterexample
-- q : A → X₁ over A, d : X₁ → X), which the spec's slice reading also
-- rejects.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init
import CaTTExp.Binder.CheckWith

module CaTTExp.Binder.InitInvSource where

data NK : Set where
  ⊤c : NK

base : Base
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK Former as Syntax

𝕊new = initSig base

module C = Construction NK Former (λ b → b) (λ _ → true)

open import CaTTExp.Binder.Signature
open Signature 𝕊new using (Tm; Ty; Ctx; Sub; ε; _▸_; _▸[_]_; ⋆; arr; bvar; var; cst; bnd; coh; ⟨⟩; _,ₛ_; len; lookup; varMark; Mark; minv; mgrpd; mtrunc)
import CaTTExp.Binder.Typing as Ty

------------------------------------------------------------------------
-- The old positivity check, verbatim from before the repair.

oldPosFrom : Nat → Ctx → Bool
oldPosFrom m ε             = true
oldPosFrom m (Δ ▸[ ms ] A) = oldPosFrom m Δ ∧ C.marksOKAt m (len Δ) ms ∧ ((len Δ <ℕ m) ∨ C.entryOK m A)

-- The old based check: Init's basedOK with the old companion shape
-- (cmpShape₀, which did not ask that the right-hand side be free of
-- the accompanied entry).
oldInfo : Ctx → C.Info
oldInfo Δ = record (C.infoOf Δ) { cm = λ j → C.mapMT C.cmpShape₀ nothing (lookup Δ j) }

oldBasedOK : Ctx → Bool
oldBasedOK Δ = C.allBelow (len Δ) (C.okB (C.sorts Δ) (len Δ) (oldInfo Δ))

oldPositive : Ctx → Bool
oldPositive Δ = ((0 <ℕ C.sorts Δ) ∧ oldPosFrom (C.sorts Δ) Δ) ∧ oldBasedOK Δ

oldSig : Signature
oldSig = record 𝕊new { bside = λ b y Δ → oldPositive Δ ∧ C.sel b y Δ }

module Old = CaTTExp.Binder.CheckWith oldSig (Ty.cattSide oldSig) varMark
module New = CaTTExp.Binder.CheckWith 𝕊new (Ty.cattSide 𝕊new) varMark

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

------------------------------------------------------------------------
-- The signature.

X one : Tm
X   = bvar 0 0
one = cst ⊤c

-- Δ(A), with A the first variable of the context.
ΔA : Ctx
ΔA = ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ (var 0) X ▸ arr ⋆ one X

-- Γ = (A : ⋆, s : A → A inv, a : ⊤ → A, b : ⊤ → A).
Γ : Ctx
Γ = ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ (var 0) (var 0) ▸ arr ⋆ one (var 0) ▸ arr ⋆ one (var 0)

I ηd ηp ra rb : Tm
I  = bnd μ 0 ΔA ⟨⟩
ηd = bnd η 1 ΔA ⟨⟩
ηp = bnd η 2 ΔA ⟨⟩
ra = bnd rec 0 ΔA (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2)
rb = bnd rec 0 ΔA (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 3)

βd βp : Tm → Tm
βd x = bnd recY 1 ΔA (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ x)
βp x = bnd recY 2 ΔA (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ x)

oldTy newTy : Ctx → Tm → Maybe Ty
oldTy G t = Old.infer G t >>= λ r → just (fst r)
newTy G t = New.infer G t >>= λ r → just (fst r)

oldWf : Ctx → Tm → Bool
oldWf G t = ok (oldTy G t >>= λ A → Old.ctx? (G ▸ A) >>= λ _ → just tt)

------------------------------------------------------------------------
-- Under the old check: the signature is positive, and every piece of
-- the derivation is typed.

old-positive : oldPositive ΔA ≡ true
old-positive = refl

old-types :
    oldTy Γ I  ∷ oldTy Γ ηd ∷ oldTy Γ ηp ∷ oldTy Γ ra ∷ oldTy Γ rb ∷ []
  ≡ just ⋆ ∷ just (arr ⋆ (var 0) I) ∷ just (arr ⋆ one I)
  ∷ just (arr ⋆ I (var 0)) ∷ just (arr ⋆ I (var 0)) ∷ []
old-types = refl

-- The four β cells are typed, with well-formed types.
old-β : oldWf Γ (βd (var 2)) ∷ oldWf Γ (βd (var 3)) ∷ oldWf Γ (βp (var 2)) ∷ oldWf Γ (βp (var 3)) ∷ []
      ≡ true ∷ true ∷ true ∷ true ∷ []
old-β = refl

------------------------------------------------------------------------
-- Under the repaired check: Δ(A) is rejected, and so is every term.

new-rejects : C.positive ΔA ≡ false
new-rejects = refl

new-types :
    ok (newTy Γ I) ∷ ok (newTy Γ ηd) ∷ ok (newTy Γ ηp) ∷ ok (newTy Γ ra) ∷ ok (newTy Γ rb)
  ∷ ok (newTy Γ (βd (var 2))) ∷ ok (newTy Γ (βp (var 2))) ∷ []
  ≡ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
new-types = refl

------------------------------------------------------------------------
-- What the repair keeps and what else it rejects.

-- Kept: ℤ (source X), an inv operation out of ⊤, a marked cell over a
-- fixed source (marks on cells are unaffected).
kept : C.positive (ε ▸ ⋆ ▸ arr ⋆ one X ▸[ minv ∷ [] ] arr ⋆ X X)
     ∷ C.positive (ε ▸ ⋆ ▸[ minv ∷ [] ] arr ⋆ one X)
     ∷ C.positive (ε ▸ ⋆ ▸ arr ⋆ (var 0) X ▸ arr ⋆ (var 0) X
                     ▸[ minv ∷ [] ] arr (arr ⋆ (var 0) X) (bvar 0 1) (bvar 0 2))
     ∷ [] ≡ true ∷ true ∷ true ∷ []
kept = refl

-- Rejected: the defect at a fixed source, and a sort over a base as
-- the source of an inv operation into another sort (X₁ over A by q,
-- d : X₁ → X₀ inv: the slice counterexample of the review's §1). The
-- old check accepted both.
--   (X₀ : ⋆, X₁ : ⋆, q : X₁ → A, d : X₁ → X₀ inv, p : ⊤ → X₀)
ΔB₁ : Ctx
ΔB₁ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 1) (var 0) ▸[ minv ∷ [] ] arr ⋆ (bvar 0 1) (bvar 0 0) ▸ arr ⋆ one (bvar 0 0)

rejected : C.positive ΔA ∷ C.positive ΔB₁ ∷ oldPositive ΔB₁ ∷ [] ≡ false ∷ false ∷ true ∷ []
rejected = refl

------------------------------------------------------------------------
-- Marks over a base (collapses (ii) and (iii) of Init's `hdrOK` and
-- `invSrc`).

-- The composite x ; q of x : S → Y and q : Y → Z.
cmp : Tm → Tm → Tm → Tm → Tm → Tm
cmp S Y Z x q =
  coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3))
      (arr ⋆ (var 0) (var 3)) (⟨⟩ ,ₛ S ,ₛ Y ,ₛ x ,ₛ Z ,ₛ q)

idB : Tm → Tm
idB S = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ S)

-- (ii) In context (B : ⋆): X over B with a section,
--   Δs(ms) := (X : ⋆ marked ms, p : X → B, a : B → X, c : a ; p ⇒ 1_B inv).
-- With ms = trunc −2 (mtrunc 0) the generic model is contractible, so
-- rec into the model (B, 1_B, 1_B, …) gives a point of B for any B; with
-- grpd₁ every cell of B becomes invertible. The old check accepts both;
-- the repaired one rejects a mark on a sort over a base. Unmarked, the
-- section is accepted by both.
Γs : Ctx
Γs = ε ▸ ⋆

Δs : List Mark → Ctx
Δs ms = ε ▸[ ms ] ⋆ ▸ arr ⋆ X (var 0) ▸ arr ⋆ (var 0) X
          ▸[ minv ∷ [] ] arr (arr ⋆ (var 0) (var 0)) (cmp (var 0) X (var 0) (bvar 0 2) (bvar 0 1)) (idB (var 0))

sort-mark-old : oldPositive (Δs (mtrunc 0 ∷ [])) ∷ oldPositive (Δs (mgrpd 1 ∷ [])) ∷ oldPositive (Δs []) ∷ []
              ≡ true ∷ true ∷ true ∷ []
sort-mark-old = refl

-- Typed under the old check (μ, and η at the section and its companion).
sort-mark-old-typed :
    ok (oldTy Γs (bnd μ 0 (Δs (mtrunc 0 ∷ [])) ⟨⟩)) ∷ ok (oldTy Γs (bnd η 2 (Δs (mtrunc 0 ∷ [])) ⟨⟩))
  ∷ ok (oldTy Γs (bnd μ 0 (Δs (mgrpd 1 ∷ [])) ⟨⟩)) ∷ []
  ≡ true ∷ true ∷ true ∷ []
sort-mark-old-typed = refl

sort-mark-new : C.positive (Δs (mtrunc 0 ∷ [])) ∷ C.positive (Δs (mgrpd 1 ∷ [])) ∷ C.positive (Δs []) ∷ []
              ≡ false ∷ false ∷ true ∷ []
sort-mark-new = refl

sort-mark-new-typed :
    ok (newTy Γs (bnd μ 0 (Δs (mtrunc 0 ∷ [])) ⟨⟩)) ∷ ok (newTy Γs (bnd μ 0 (Δs []) ⟨⟩)) ∷ []
  ≡ false ∷ true ∷ []
sort-mark-new-typed = refl

-- (iii) A cell marked inv into a sort over a base: in context
-- (B : ⋆, s : ⊤ → B), X over B with a point a over s and a loop
-- l : a ⇒ a whose companion is c_l : (l ▹ p) ⇛ t. If t is not inv, the
-- mark on l gives t an inverse. Here t = 1 (the identity, so this
-- instance is harmless); the repaired check rejects every inv mark on a
-- cell into a sort over a base (stricter than the spec, which asks t to
-- be inv, a judgment `positive` does not have), and the old check
-- accepted every such mark, whatever t.
-- (The companion data are as in CaTTExp.Binder.InitCellBasedExamples.)
Γc : Ctx
Γc = ε ▸ ⋆ ▸ arr ⋆ one (var 0)

-- The whisker u ; q at dimension 1 and r ▹ q at dimension 2, for
-- u : ⊤ → Y, r : u ⇒ u, q : Y → Z (Derived's BK 0 n, wK 0 n).
whisk0 : Tm → Tm → Tm → Tm → Tm
whisk0 Y Z u q = cmp one Y Z u q

idc : Tm → Tm → Tm → Tm
idc S T u = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
                (⟨⟩ ,ₛ S ,ₛ T ,ₛ u)

ΔcBase : Ctx
ΔcBase = ε ▸ ⋆ ▸ arr ⋆ X (var 0) ▸ arr ⋆ one X
           ▸[ minv ∷ [] ] arr (arr ⋆ one (var 0)) (cmp one X (var 0) (bvar 0 2) (bvar 0 1)) (var 1)

-- The loop, marked ms, and an inv companion, read off by `okBased` by
-- its pasting context: positivity only (the companion's type is
-- InitCellBasedExamples' compTy; positivity reads its shape).
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊new K₁ as Cy

cTy : Ty
cTy = arr (arr (arr ⋆ one (var 0)) (Cy.rwT 0 0 (bvar 0 2) (arr ⋆ one X) (var 0) (bvar 0 1))
                                  (Cy.rwT 0 0 (bvar 0 2) (arr ⋆ one X) (var 0) (bvar 0 1)))
          (Cy.rwT 0 1 (bvar 0 4) (arr (arr ⋆ one X) (bvar 0 2) (bvar 0 2)) (var 0) (bvar 0 1))
          (idc one (var 0) (Cy.rwT 0 0 (bvar 0 2) (arr ⋆ one X) (var 0) (bvar 0 1)))

Δc : List Mark → Ctx
Δc ms = ΔcBase ▸[ ms ] arr (arr ⋆ one X) (bvar 0 2) (bvar 0 2) ▸[ minv ∷ [] ] cTy

cell-mark : oldPositive (Δc (minv ∷ [])) ∷ oldPositive (Δc []) ∷ C.positive (Δc (minv ∷ [])) ∷ C.positive (Δc []) ∷ []
          ≡ true ∷ true ∷ false ∷ true ∷ []
cell-mark = refl

cell-mark-typed : ok (oldTy Γc (bnd μ 0 (Δc (minv ∷ [])) ⟨⟩)) ∷ ok (newTy Γc (bnd μ 0 (Δc (minv ∷ [])) ⟨⟩))
                ∷ ok (newTy Γc (bnd μ 0 (Δc []) ⟨⟩)) ∷ []
                ≡ true ∷ false ∷ true ∷ []
cell-mark-typed = refl

------------------------------------------------------------------------
-- (iv) A companion that mentions its own entry (spec §9.3, (OP): s is
-- a term over the entries before d, so that d♭ := s[t] exists). In
-- context (B : ⋆):
--   Δf := (X, p : X → B, a : B → X, c : a ; p ⇒ a ; p inv).
-- The companion constrains nothing: a model is any (M, q, m) with
-- m : B → M and the identity-like c. Take q := 1_B, M := B, m := f for
-- any f : B → B. Then rec_f : μΔf → B is a model map, so its component
-- at the structure map gives rec_f ≅ p_μ (q = 1), and its component at
-- a gives η_a ; rec_f ≅ f. So f ≅ η_a ; p_μ for every f : B → B: any
-- two endomaps of B are joined by an invertible cell (1_B and a
-- constant map, if B has a point). The old check accepted Δf (and rec,
-- rec_y at p and a are typed below, the model's cells as variables);
-- the repaired companion shape (Init's `freshC`) rejects it. A
-- companion whose right side mentions only earlier entries is kept
-- (InitCellBasedExamples: 1_{a ; p} in c_l).
cmpBX : Tm
cmpBX = cmp (var 0) X (var 0) (bvar 0 2) (bvar 0 1)

Δf : Ctx
Δf = ε ▸ ⋆ ▸ arr ⋆ X (var 0) ▸ arr ⋆ (var 0) X ▸[ minv ∷ [] ] arr (arr ⋆ (var 0) (var 0)) cmpBX cmpBX

-- A model: (B, q : B → B, f : B → B, c_f : f ; q ⇒ f ; q inv).
Γf : Ctx
Γf = ε ▸ ⋆ ▸ arr ⋆ (var 0) (var 0) ▸ arr ⋆ (var 0) (var 0)
       ▸[ minv ∷ [] ] arr (arr ⋆ (var 0) (var 0)) (cmp (var 0) (var 0) (var 0) (var 2) (var 1)) (cmp (var 0) (var 0) (var 0) (var 2) (var 1))

σf : Sub
σf = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3

self-companion : oldPositive Δf ∷ C.positive Δf ∷ [] ≡ true ∷ false ∷ []
self-companion = refl

self-companion-typed :
    ok (oldTy Γf (bnd rec 0 Δf σf)) ∷ oldWf Γf (bnd recY 1 Δf σf) ∷ oldWf Γf (bnd recY 2 Δf σf)
  ∷ ok (newTy Γf (bnd rec 0 Δf σf)) ∷ []
  ≡ true ∷ true ∷ true ∷ false ∷ []
self-companion-typed = refl
