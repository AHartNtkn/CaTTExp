------------------------------------------------------------------------
-- Closed BREP (ledger S79, notes/catt-aesthetic-audit.md §3),
-- checked on examples by the certified checker of the closed-binder
-- signature `liftSig` (CaTTExp.Binder.Lift) built from BREP's
-- signature of CaTTExp.Binder.BrepExamples. Every statement is `refl`.
--
-- Checked:
--  * ℕ := ∀(X, z, s).X, zero, suc (p = 0: telescopes already closed):
--    the closed terms have the closed types; β at a model, closed over
--    its context (p = 3), has the open term's type after `unclose`.
--  * A parameter source, over Γ = (A : ⋆): ℕ_A := ∀(X, g : A → X).X,
--    Λ g : A → ℕ_A, and β at a model (B, h : A → B), with the
--    parameter context the whole of Γ. Each closed term has the type
--    of the open term, closed, and `unclose` returns the open term.
--  * Substitution A := ⊤ touches only the parameter arguments, and
--    the result is typed at the substituted type. Unclosing it gives
--    exactly the open term substituted.
--  * Negatives: an unclosed index (a free variable in the telescope),
--    a closed index whose reopened telescope fails BREP's own side
--    condition (not positive), and a body of the wrong type (rejected
--    by telescope well-formedness, in both forms) are rejected.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE

module CaTTExp.Binder.LiftExamples where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊

-- The open (BREP) side.
module O where
  open Signature BE.𝕊 public
  open import CaTTExp.Binder.Typing BE.𝕊 public using (cattSide)
  open import CaTTExp.Binder.CheckWith BE.𝕊 cattSide varMark public using (infer)

  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

-- The closed side.
module C where
  open Signature liftSig public
  open import CaTTExp.Binder.Typing liftSig public using (cattSide)
  open import CaTTExp.Binder.CheckWith liftSig cattSide varMark public using (infer)

  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (tag; comp)

-- Closing an open occurrence in Γ over the whole of Γ: parameter
-- context P := Γ (its variables become P's entries), arguments the
-- variables of Γ followed by the occurrence's own arguments.
vars : Nat → C.Sub
vars zero    = C.⟨⟩
vars (suc n) = vars n C.,ₛ C.var n

closeIn : O.Ctx → O.Tm → C.Tm
closeIn Γ (O.bnd b y Δ ts) =
  let n  = O.len Γ
      Pᶜ = fromMaybe C.ε (liftTel₀ n C.ε Γ)
  in C.bnd (b , n , 0) y (Pᶜ C.⧺ fromMaybe C.ε (liftTel₀ n Pᶜ Δ))
           (vars n C.++ₛ fromMaybe C.⟨⟩ (embSub ts))
closeIn Γ t = fromMaybe (C.var 0) (embTm t)

-- A binder-free context, as closed-binder syntax.
ctxᶜ : O.Ctx → C.Ctx
ctxᶜ Γ = fromMaybe C.ε (embTel Γ)

-- The index of an occurrence, and the occurrence with new arguments.
indexOf : C.Tm → C.Ctx
indexOf (C.bnd _ _ Δ _) = Δ
indexOf _               = C.ε

withArgs : C.Tm → C.Sub → C.Tm
withArgs (C.bnd b y Δ _) σ = C.bnd b y Δ σ
withArgs t               _ = t

-- A closed term (no free variable), closed with p = 0.
cl0 : O.Tm → C.Tm
cl0 t = fromMaybe (C.var 0) (liftTm₀ 0 C.ε t)

------------------------------------------------------------------------
-- p = 0: ℕ and its constructors, already closed.

ℕᶜ zeroᶜ sucᶜ : C.Tm
ℕᶜ    = cl0 BE.ℕ
zeroᶜ = cl0 BE.zero′
sucᶜ  = cl0 BE.suc′

_ : C.tyOf C.ε ℕᶜ ∷ C.tyOf C.ε zeroᶜ ∷ C.tyOf C.ε sucᶜ ∷ []
    ≡ just C.⋆ ∷ just (C.arr C.⋆ (C.cst BE.⊤c) ℕᶜ) ∷ just (C.arr C.⋆ ℕᶜ ℕᶜ) ∷ []
_ = refl

-- β at the model (A, a, f) for suc's body, closed over Γm.
βsuc : O.Tm
βsuc = O.bnd (brep kBeta pt) 0 BE.sTel BE.σm

_ : (C.tyOf (ctxᶜ BE.Γm) (closeIn BE.Γm βsuc) >>= λ A → just (uTy A)) ≡ O.tyOf BE.Γm βsuc
_ = refl

_ : is-just (O.tyOf BE.Γm βsuc) ≡ true
_ = refl

------------------------------------------------------------------------
-- A parameter source, over Γ = (A : ⋆).

ΓA : O.Ctx
ΓA = O.ε O.▸ O.⋆

X : O.Tm
X = O.bvar 0 0

-- ∀(X, g : A → X). X, the open form (A is var 0).
TθA : O.Ctx
TθA = O.ε O.▸ O.⋆ O.▸ O.arr O.⋆ (O.var 0) X O.▸ tag O.⋆ X

ℕA : O.Tm
ℕA = O.bnd (brep kAll pt) 0 TθA O.⟨⟩

-- Λ g : A → ℕ_A (W := A, body g).
lamTel : O.Ctx
lamTel = TθA O.▸ tag O.⋆ (O.var 0) O.▸ tag (O.arr O.⋆ (O.var 0) X) (O.bvar 0 1)

lamA : O.Tm
lamA = O.bnd (brep kLam pt) 0 lamTel O.⟨⟩

ΓA′ : C.Ctx
ΓA′ = C.ε C.▸ C.⋆

ℕAᶜ lamAᶜ : C.Tm
ℕAᶜ   = closeIn ΓA ℕA
lamAᶜ = closeIn ΓA lamA

-- The open forms check (BREP accepts a parameter source) ...
_ : O.tyOf ΓA ℕA ∷ O.tyOf ΓA lamA ∷ [] ≡ just O.⋆ ∷ just (O.arr O.⋆ (O.var 0) ℕA) ∷ []
_ = refl

-- ... and so do the closed forms, at the closed types. The ∀ in Λ's
-- type is a closed occurrence with parameter A, built by `lift`.
_ : C.tyOf ΓA′ ℕAᶜ ∷ C.tyOf ΓA′ lamAᶜ ∷ [] ≡ just C.⋆ ∷ just (C.arr C.⋆ (C.var 0) ℕAᶜ) ∷ []
_ = refl

-- The index of ℕ_A is closed: its telescope has no free variable.
_ : C.scTel? 0 (indexOf ℕAᶜ) ≡ true
_ = refl

-- unclose returns the open terms.
_ : uTm ℕAᶜ ∷ uTm lamAᶜ ∷ [] ≡ ℕA ∷ lamA ∷ []
_ = refl

-- β at the model (X := B, g := h) over Γβ = (A, B : ⋆, h : A → B),
-- closed over the whole context (p = 3).
Γβ : O.Ctx
Γβ = ΓA O.▸ O.⋆ O.▸ O.arr O.⋆ (O.var 0) (O.var 1)

βA : O.Tm
βA = O.bnd (brep kBeta pt) 0 lamTel (O.⟨⟩ O.,ₛ O.var 1 O.,ₛ O.var 2)

_ : is-just (O.tyOf Γβ βA) ≡ true
_ = refl

Γβ′ : C.Ctx
Γβ′ = C.ε C.▸ C.⋆ C.▸ C.⋆ C.▸ C.arr C.⋆ (C.var 0) (C.var 1)

_ : (C.tyOf Γβ′ (closeIn Γβ βA) >>= λ A → just (uTy A)) ≡ O.tyOf Γβ βA
_ = refl

------------------------------------------------------------------------
-- Substitution A := ⊤ touches only the parameter argument.

one : C.Sub
one = C.⟨⟩ C.,ₛ C.cst BE.⊤c

_ : ℕAᶜ C.[ one ]tm ≡ withArgs ℕAᶜ one
_ = refl

_ : C.tyOf C.ε (ℕAᶜ C.[ one ]tm) ∷ C.tyOf C.ε (lamAᶜ C.[ one ]tm) ∷ []
    ≡ just C.⋆ ∷ just (C.arr C.⋆ (C.cst BE.⊤c) (ℕAᶜ C.[ one ]tm)) ∷ []
_ = refl

-- Unclosing after substitution is the open term substituted.
_ : uTm (ℕAᶜ C.[ one ]tm) ∷ uTm (lamAᶜ C.[ one ]tm) ∷ []
    ≡ (ℕA O.[ O.⟨⟩ O.,ₛ O.cst BE.⊤c ]tm) ∷ (lamA O.[ O.⟨⟩ O.,ₛ O.cst BE.⊤c ]tm) ∷ []
_ = refl

------------------------------------------------------------------------
-- Negatives.

-- An index with a free variable (the open telescope used as a closed
-- one, with p = 0) is rejected.
_ : C.tyOf ΓA′ (C.bnd (brep kAll pt , 0 , 0) 0 (fromMaybe C.ε (embTel TθA)) C.⟨⟩) ≡ nothing
_ = refl

-- A closed, well-scoped index whose reopened telescope is not positive
-- (an object entry after an operation): rejected by BREP's own side
-- condition read through `reopen`, the only conjunct that fails here.
badPos : O.Ctx
badPos = O.ε O.▸ O.⋆ O.▸ O.arr O.⋆ (O.var 0) X O.▸ O.⋆ O.▸ tag O.⋆ X

badPosᶜ : C.Tm
badPosᶜ = closeIn ΓA (O.bnd (brep kAll pt) 0 badPos O.⟨⟩)

_ : C.scTel? 0 (indexOf badPosᶜ) ∷ O.bside (brep kAll pt) 0 (reopen 1 0 (indexOf badPosᶜ)) ∷ []
    ≡ true ∷ false ∷ []
_ = refl

_ : C.tyOf ΓA′ badPosᶜ ≡ nothing
_ = refl

-- A body of the wrong type: A → X is declared and the body is X : ⋆.
-- The tag entry is ill-formed, so both forms are rejected by the
-- telescope well-formedness premise (not by the side condition).
badTel : O.Ctx
badTel = TθA O.▸ tag O.⋆ (O.var 0) O.▸ tag (O.arr O.⋆ (O.var 0) X) X

_ : O.tyOf ΓA (O.bnd (brep kLam pt) 0 badTel O.⟨⟩) ≡ nothing
_ = refl

_ : C.tyOf ΓA′ (closeIn ΓA (O.bnd (brep kLam pt) 0 badTel O.⟨⟩)) ≡ nothing
_ = refl

------------------------------------------------------------------------
-- The re-closing obstruction (catt-aesthetic-audit.md §3.5). Over
-- ΓAB = (A, B : ⋆), close Λ g : A → ℕ_A over the whole context
-- (p = 2). Its type's ∀ is re-closed over (A, B), so it is NOT the
-- ∀ closed over (A) alone, although both unclose to the same open ∀.
-- So with re-closed targets, maps into ℕ_A closed over (A) come only
-- from Λ's whose parameter context is (A).

ΓAB : O.Ctx
ΓAB = ΓA O.▸ O.⋆

ΓAB′ : C.Ctx
ΓAB′ = ΓA′ C.▸ C.⋆

lamAB : C.Tm
lamAB = closeIn ΓAB lamA

codOf : Maybe C.Ty → C.Tm
codOf (just (C.arr _ _ u)) = u
codOf _                    = C.var 0

ℕAB : C.Tm
ℕAB = codOf (C.tyOf ΓAB′ lamAB)

_ : C.tyOf ΓAB′ lamAB ≡ just (C.arr C.⋆ (C.var 0) ℕAB)
_ = refl

_ : (ℕAB C.==Tm ℕAᶜ) ∷ (uTm ℕAB O.==Tm uTm ℕAᶜ) ∷ [] ≡ false ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- The repair: a declared target (catt-aesthetic-audit.md §3.5). Λ g
-- over the parameter context (A, B) declares ℕ_A, closed over (A)
-- alone, as its target (one tag entry after P). Its type is then
-- A → ℕ_A with exactly the closed ℕ_A of the parameter example: the
-- universal property of ℕ_A is reached from an occurrence whose
-- parameter context is larger than ℕ_A's.

-- ℕ_A inside the index: its parameter argument is P's entry 0 (A).
tgtℕA : C.Tm
tgtℕA = withArgs ℕAᶜ (C.⟨⟩ C.,ₛ C.bvar 0 0)

PAB : C.Ctx
PAB = fromMaybe C.ε (liftTel₀ 2 C.ε ΓAB)

-- Index: P = (A, B), one target, then Λ's telescope (own entries
-- shifted past P and the target: lift at 3, A is entry 0).
lamABt : C.Tm
lamABt = C.bnd (brep kLam pt , 2 , 1) 0
           (PAB C.⧺ (C.ε C.▸ C.arr C.⋆ tgtℕA tgtℕA) C.⧺ fromMaybe C.ε (liftTel₀ 3 C.ε lamTel))
           (vars 2)

_ : C.tyOf ΓAB′ lamABt ≡ just (C.arr C.⋆ (C.var 0) ℕAᶜ)
_ = refl

-- Unclosing forgets the target: the same open Λ as before.
_ : uTm lamABt ≡ lamA
_ = refl

-- A target whose argument is an index entry other than P (here the
-- target entry itself) is rejected. The reason here is that the index
-- is then ill-formed (the entry's type mentions the entry), which the
-- telescope premise rejects before `refsOK` matters; `refsOK` has no
-- negative example of its own.
badTgt : C.Tm
badTgt = withArgs ℕAᶜ (C.⟨⟩ C.,ₛ C.bvar 0 2)

_ : C.tyOf ΓAB′ (C.bnd (brep kLam pt , 2 , 1) 0
      (PAB C.⧺ (C.ε C.▸ C.arr C.⋆ badTgt badTgt) C.⧺ fromMaybe C.ε (liftTel₀ 3 C.ε lamTel)) (vars 2))
    ≡ nothing
_ = refl

------------------------------------------------------------------------
-- The comparison maps between close-then-substitute and
-- substitute-then-close (§3.5): over ΓAB, ℕ_A closed over (A) and the
-- same ∀ closed over (A, B) (`ℕAB` above, which unclosed is ℕ_A).
-- f : ℕ_A → ℕAB is Λ over (A, B) of ℕ_A's leg at the generic model,
-- declaring ℕ_A for its weight and closing its ∀ again (so ℕAB);
-- g : ℕAB → ℕ_A is Λ of ℕAB's leg, closing its weight again (a ⋆
-- placeholder entry) and declaring ℕ_A for its ∀. Both are typed. The
-- comparison cells f ; g ⇒ id, id ⇒ f ; g (and for g ; f), by η, Λ on
-- cells and β, are in CaTTExp.Binder.LiftCompositeExamples.

-- ℕAB inside an index over (A, B): arguments P's entries 0 and 1.
tgtℕAB : C.Tm
tgtℕAB = withArgs ℕAB (C.⟨⟩ C.,ₛ C.bvar 0 0 C.,ₛ C.bvar 0 1)

-- The leg of a closed ∀ (given by its index and parameter arguments)
-- at a model.
legOf : C.Tm → C.Sub → C.Sub → C.Tm
legOf (C.bnd (b , p , m) _ Δ _) ρ σ = C.bnd (brep kLeg pt , p , m) 0 Δ (ρ C.++ₛ σ)
legOf t _ _ = t

-- Λ's telescope after P and the targets (k of them): Δ = (X, g : A → X),
-- the θ-tag, then W and the body (X is entry q, g entry q + 1).
lamIdx : Nat → C.Tm → C.Tm → C.Ctx
lamIdx q W c =
  C.ε C.▸ C.⋆ C.▸ C.arr C.⋆ (C.bvar 0 0) (C.bvar 0 q) C.▸ C.arr C.⋆ (C.bvar 0 q) (C.bvar 0 q)
      C.▸ C.arr C.⋆ W W C.▸ C.arr (C.arr C.⋆ W (C.bvar 0 q)) c c

fAB : C.Tm
fAB = C.bnd (brep kLam pt , 2 , 1) 0
        (PAB C.⧺ (C.ε C.▸ C.arr C.⋆ tgtℕA tgtℕA) C.⧺ lamIdx 3 tgtℕA
           (legOf ℕAᶜ (C.⟨⟩ C.,ₛ C.bvar 0 0) (C.⟨⟩ C.,ₛ C.bvar 0 3 C.,ₛ C.bvar 0 4)))
        (vars 2)

gAB : C.Tm
gAB = C.bnd (brep kLam pt , 2 , 2) 0
        (PAB C.⧺ (C.ε C.▸ C.⋆ C.▸ C.arr C.⋆ tgtℕA tgtℕA) C.⧺ lamIdx 4 tgtℕAB
           (legOf ℕAB (C.⟨⟩ C.,ₛ C.bvar 0 0 C.,ₛ C.bvar 0 1) (C.⟨⟩ C.,ₛ C.bvar 0 4 C.,ₛ C.bvar 0 5)))
        (vars 2)

_ : C.tyOf ΓAB′ fAB ∷ C.tyOf ΓAB′ gAB ∷ []
    ≡ just (C.arr C.⋆ ℕAᶜ ℕAB) ∷ just (C.arr C.⋆ ℕAB ℕAᶜ) ∷ []
_ = refl
