------------------------------------------------------------------------
-- The uniform mark rules of CaTTExp.Uniform.MarksRepaired as clause
-- lists with positive bodies (ledger S37(c); notes/unified-engine.md
-- §2, spec §3.3/§3.6).
--
-- Atoms: "argument w is inv / ps* / iord / ord".  Head data (the case,
-- the bracketing trees, the top letters, the setting's switches) enter
-- only as Boolean constants (`gd`).
--
-- Results.
--   invV-clause, psV-clause, invT-clause, psT-clause :
--     each rule is the evaluation of an explicit positive body.
--   invU⇒invU⁺, psU⇒psU⁺ : the encoded combined rule
--       invU = if allOrd then invT else invV
--     reads "allOrd" both positively and negatively, so it is not a
--     positive clause list as written.  Its positive restatement
--       invU⁺ = invV ∨ (allOrd ∧ invT)
--     accepts everything invU accepts.  It is a change of rule: it also
--     keeps the V + S clauses when every object is `ord`.  Their
--     soundness there is the paper claim that every V + S clause is
--     sound in every model (spec §3.6; in MarksRepaired it is the
--     assumed field `Sem′.letter`), not proved here.  invU⁺ is monotone
--     in the argument marks (invU⁺-mono): the shape of the hypothesis
--     of CaTTExp.Binder.FreeModelMark, though no instantiation of that
--     module is built here.
--   Whether invU itself is monotone needs head data the encoding does
--   not tie together (that a V + S-accepted head is two-tier-accepted
--   when all objects become `ord`); this is why the restatement is
--   the one to take.
------------------------------------------------------------------------
module CaTTExp.Uniform.MarksRepairedClauses where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Gray.Marks ∅ using (IP; ip; jinv; jps; jpss; pos; grayInv; grayPs; psFac)
open import CaTTExp.Gray.Support ∅ using (map; any)
open import CaTTExp.Uniform.Marks using (Setting; innerLaw; rSplit; GCase; isCoh; isInner; isOp)
open import CaTTExp.Uniform.MarksRepaired hiding (Pos)

data Kind : Set where
  kinv kpss kiord kord : Kind

open import CaTTExp.PosFormula (Nat × Kind) public

valC : List Comp → Nat × Kind → Bool
valC cs (w , kinv)  = jinv (jdg (nthC w cs))
valC cs (w , kpss)  = jpss (jdg (nthC w cs))
valC cs (w , kiord) = isI (om (nthC w cs))
valC cs (w , kord)  = isO (om (nthC w cs))

------------------------------------------------------------------------
-- Bodies.

critB : BTree → Pos
critB (leaf d i) = gd (pos d) (atom (i , kinv))
critB (node l r) = gd (not (blocks l r)) (critB l ∨ᵖ critB r)

objB : BTree → Pos
objB t = allP (λ x → gd (not (pos (fst x))) (atom (snd x , kinv))) (leaves t)

psBinB : BTree → Pos
psBinB (node (leaf d₁ _) (leaf d₂ j)) = gd (pos d₁ ∧ pos d₂) (atom (j , kpss))
psBinB (leaf _ _)                     = no
psBinB (node (leaf _ _) (node _ _))   = no
psBinB (node (node _ _) _)            = no

grayInvUB : BTree → Pos
grayInvUB t = critB t ∨ᵖ (objB t ∨ᵖ psBinB t)

-- Two-tier Gray rules on a factor list given as (dimension, index).
gInvFacB gObjB gPsAnyB : List (Nat × Nat) → Pos
gInvFacB g = anyP (λ x → gd (pos (fst x)) (atom (snd x , kinv))) g
gObjB    g = allP (λ x → gd (not (pos (fst x))) (atom (snd x , kinv))) g
gPsAnyB  g = anyP (λ x → gd (pos (fst x)) (atom (snd x , kpss))) g

gPsFacB : Bool → List (Nat × Nat) → Pos
gPsFacB seen []            = no
gPsFacB seen ((d , i) ∷ g) =
  gd (seen ∧ pos d) (atom (i , kpss)) ∨ᵖ gPsFacB (seen ∨ pos d) g

gInvB gPsB : List (Nat × Nat) → Pos
gInvB g = gInvFacB g ∨ᵖ (gObjB g ∨ᵖ gPsFacB false g)
gPsB  g = gInvB g ∨ᵖ gPsAnyB g

iordB : Head → Pos
iordB h = atom (tgt h , kiord)

allOrdB : Head → Pos
allOrdB h = allP (λ i → atom (i , kord)) (objs h)

innFacB : Setting → Maybe (Nat × Nat) → Pos
innFacB S nothing        = no
innFacB S (just (l , r)) = gd (innerLaw S) (atom (l , kinv)) ∨ᵖ gd (rSplit S) (atom (r , kinv))

innerOKB : Head → Pos
innerOKB h = gd (not (innerTop h)) yes ∨ᵖ iordB h

kindB : Setting → Head → TopL → LKind → Pos
kindB S h ℓ grayL = grayInvUB (tree ℓ)
kindB S h ℓ cylL  = atom (mover ℓ , kinv)
kindB S h ℓ joinL =
  atom (mover ℓ , kinv) ∧ᵖ (iordB h ∨ᵖ gd (if leftSide ℓ then innerLaw S else rSplit S) yes)

letterB : Setting → Head → TopL → Pos
letterB S h ℓ = gd (pure ℓ) (kindB S h ℓ (kind ℓ))

invVB psVB : Setting → Head → Pos
invVB S h =
  gd (isCoh (case h)) yes
  ∨ᵖ (gd (isInner (case h)) (iordB h ∨ᵖ innFacB S (elemIC h))
  ∨ᵖ gd (isOp (case h)) (allP (letterB S h) (liftTops h) ∧ᵖ innerOKB h))
psVB S h = gd (isOp (case h)) (allP (letterB S h) (liftTops h) ∧ᵖ innerOKB h)

invTB psTB : Head → Pos
invTB h = gd (isCoh (case h)) yes
        ∨ᵖ (gd (isInner (case h)) yes ∨ᵖ gd (isOp (case h)) (allP gInvB (grayTops h)))
psTB h = gd (isOp (case h)) (allP gPsB (grayTops h))

invU⁺B psU⁺B : Setting → Head → Pos
invU⁺B S h = invVB S h ∨ᵖ (allOrdB h ∧ᵖ invTB h)
psU⁺B  S h = psVB S h ∨ᵖ (allOrdB h ∧ᵖ psTB h)

------------------------------------------------------------------------
-- Evaluation agrees with the encoded rules.

module Eval (S : Setting) (h : Head) (cs : List Comp) where
  private v = valC cs

  crit-eval : ∀ t → crit cs t ≡ evalP v (critB t)
  crit-eval (leaf d i) = sym (gd-eval v (pos d) (atom (i , kinv)))
  crit-eval (node l r) =
    trans (cong (not (blocks l r) ∧_) (cong₂ _∨_ (crit-eval l) (crit-eval r)))
          (sym (gd-eval v (not (blocks l r)) (critB l ∨ᵖ critB r)))

  objL-eval : ∀ g →
    all (λ x → not (pos (fst x)) ∧ jinv (jdg (nthC (snd x) cs))) g
      ≡ evalP v (allP (λ x → gd (not (pos (fst x))) (atom (snd x , kinv))) g)
  objL-eval []      = refl
  objL-eval (x ∷ g) =
    cong₂ _∧_ (sym (gd-eval v (not (pos (fst x))) (atom (snd x , kinv)))) (objL-eval g)

  psBin-eval : ∀ t → psBin cs t ≡ evalP v (psBinB t)
  psBin-eval (node (leaf d₁ _) (leaf d₂ j)) =
    trans (sym (∧-assoc (pos d₁) (pos d₂) (jpss (jdg (nthC j cs)))))
          (sym (gd-eval v (pos d₁ ∧ pos d₂) (atom (j , kpss))))
  psBin-eval (leaf _ _)                   = refl
  psBin-eval (node (leaf _ _) (node _ _)) = refl
  psBin-eval (node (node _ _) _)          = refl

  grayInvU-eval : ∀ t → grayInvU cs t ≡ evalP v (grayInvUB t)
  grayInvU-eval t =
    cong₂ _∨_ (crit-eval t) (cong₂ _∨_ (objL-eval (leaves t)) (psBin-eval t))

  -- two-tier Gray rules on facs
  gInvFac-eval : ∀ g →
    any (λ x → pos (fst x) ∧ jinv (snd x)) (facs cs g) ≡ evalP v (gInvFacB g)
  gInvFac-eval []      = refl
  gInvFac-eval (x ∷ g) =
    cong₂ _∨_ (sym (gd-eval v (pos (fst x)) (atom (snd x , kinv)))) (gInvFac-eval g)

  gObj-eval : ∀ g →
    all (λ x → not (pos (fst x)) ∧ jinv (snd x)) (facs cs g) ≡ evalP v (gObjB g)
  gObj-eval []      = refl
  gObj-eval (x ∷ g) =
    cong₂ _∧_ (sym (gd-eval v (not (pos (fst x))) (atom (snd x , kinv)))) (gObj-eval g)

  gPsFac-eval : ∀ seen g → psFac seen (facs cs g) ≡ evalP v (gPsFacB seen g)
  gPsFac-eval seen []            = refl
  gPsFac-eval seen ((d , i) ∷ g) =
    cong₂ _∨_
      (trans (sym (∧-assoc seen (pos d) (jpss (jdg (nthC i cs)))))
             (sym (gd-eval v (seen ∧ pos d) (atom (i , kpss)))))
      (gPsFac-eval (seen ∨ pos d) g)

  gPsAny-eval : ∀ g →
    any (λ x → pos (fst x) ∧ jpss (snd x)) (facs cs g) ≡ evalP v (gPsAnyB g)
  gPsAny-eval []      = refl
  gPsAny-eval (x ∷ g) =
    cong₂ _∨_ (sym (gd-eval v (pos (fst x)) (atom (snd x , kpss)))) (gPsAny-eval g)

  gInv-eval : ∀ g → grayInv (facs cs g) ≡ evalP v (gInvB g)
  gInv-eval g = cong₂ _∨_ (gInvFac-eval g) (cong₂ _∨_ (gObj-eval g) (gPsFac-eval false g))

  gPs-eval : ∀ g → grayPs (facs cs g) ≡ evalP v (gPsB g)
  gPs-eval g = cong₂ _∨_ (gInv-eval g) (gPsAny-eval g)

  allGInv-eval : ∀ gs → all (λ g → grayInv (facs cs g)) gs ≡ evalP v (allP gInvB gs)
  allGInv-eval []       = refl
  allGInv-eval (g ∷ gs) = cong₂ _∧_ (gInv-eval g) (allGInv-eval gs)

  allGPs-eval : ∀ gs → all (λ g → grayPs (facs cs g)) gs ≡ evalP v (allP gPsB gs)
  allGPs-eval []       = refl
  allGPs-eval (g ∷ gs) = cong₂ _∧_ (gPs-eval g) (allGPs-eval gs)

  innFac-eval : ∀ e → innFac S e cs ≡ evalP v (innFacB S e)
  innFac-eval nothing        = refl
  innFac-eval (just (l , r)) =
    cong₂ _∨_ (sym (gd-eval v (innerLaw S) (atom (l , kinv))))
              (sym (gd-eval v (rSplit S) (atom (r , kinv))))

  innerOK-eval : innerOK h cs ≡ evalP v (innerOKB h)
  innerOK-eval = cong (_∨ iordTgt h cs) (sym (gd-yes v (not (innerTop h))))

  kind-eval : ∀ ℓ → kindInv S h cs ℓ ≡ evalP v (kindB S h ℓ (kind ℓ))
  kind-eval ℓ with kind ℓ
  ... | grayL = grayInvU-eval (tree ℓ)
  ... | cylL  = refl
  ... | joinL =
    cong (jinv (jdg (nthC (mover ℓ) cs)) ∧_)
      (cong (iordTgt h cs ∨_)
        (sym (gd-yes v (if leftSide ℓ then innerLaw S else rSplit S))))

  letter-eval : ∀ ℓ → letterInv S h cs ℓ ≡ evalP v (letterB S h ℓ)
  letter-eval ℓ = trans (cong (pure ℓ ∧_) (kind-eval ℓ))
                        (sym (gd-eval v (pure ℓ) (kindB S h ℓ (kind ℓ))))

  allLetter-eval : ∀ ls → all (letterInv S h cs) ls ≡ evalP v (allP (letterB S h) ls)
  allLetter-eval []       = refl
  allLetter-eval (ℓ ∷ ls) = cong₂ _∧_ (letter-eval ℓ) (allLetter-eval ls)

  opPart : (isOp (case h) ∧ all (letterInv S h cs) (liftTops h) ∧ innerOK h cs)
             ≡ evalP v (gd (isOp (case h)) (allP (letterB S h) (liftTops h) ∧ᵖ innerOKB h))
  opPart = trans (cong (isOp (case h) ∧_) (cong₂ _∧_ (allLetter-eval (liftTops h)) innerOK-eval))
                 (sym (gd-eval v (isOp (case h)) (allP (letterB S h) (liftTops h) ∧ᵖ innerOKB h)))

  invV-clause : invV S h cs ≡ evalP v (invVB S h)
  invV-clause =
    cong₂ _∨_ (sym (gd-yes v (isCoh (case h))))
      (cong₂ _∨_
        (trans (cong (isInner (case h) ∧_) (cong (iordTgt h cs ∨_) (innFac-eval (elemIC h))))
               (sym (gd-eval v (isInner (case h)) (iordB h ∨ᵖ innFacB S (elemIC h)))))
        opPart)

  psV-clause : psV S h cs ≡ evalP v (psVB S h)
  psV-clause = opPart

  invT-clause : invT h cs ≡ evalP v (invTB h)
  invT-clause =
    cong₂ _∨_ (sym (gd-yes v (isCoh (case h))))
      (cong₂ _∨_ (sym (gd-yes v (isInner (case h))))
        (trans (cong (isOp (case h) ∧_) (allGInv-eval (grayTops h)))
               (sym (gd-eval v (isOp (case h)) (allP gInvB (grayTops h))))))

  psT-clause : psT h cs ≡ evalP v (psTB h)
  psT-clause = trans (cong (isOp (case h) ∧_) (allGPs-eval (grayTops h)))
                     (sym (gd-eval v (isOp (case h)) (allP gPsB (grayTops h))))

  allOrd-eval : ∀ is → all (λ i → isO (om (nthC i cs))) is ≡ evalP v (allP (λ i → atom (i , kord)) is)
  allOrd-eval []       = refl
  allOrd-eval (i ∷ is) = cong (isO (om (nthC i cs)) ∧_) (allOrd-eval is)

------------------------------------------------------------------------
-- The combined rule is contained in its positive restatement.

private
  ∨-inl : ∀ {a} b → T a → T (a ∨ b)
  ∨-inl {true} b _ = tt
  ∨-inr : ∀ a {b} → T b → T (a ∨ b)
  ∨-inr true  _ = tt
  ∨-inr false y = y
  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ y = y
  toT : ∀ {a b} → a ≡ b → T a → T b
  toT refl x = x

invU⇒invU⁺ : ∀ S h cs → T (invU S h cs) → T (evalP (valC cs) (invU⁺B S h))
invU⇒invU⁺ S h cs x with allOrd h cs in eo
... | true  = ∨-inr (evalP (valC cs) (invVB S h))
                (∧-intro (toT (trans (sym eo) (Eval.allOrd-eval S h cs (objs h))) tt)
                         (toT (Eval.invT-clause S h cs) x))
... | false = ∨-inl (evalP (valC cs) (allOrdB h ∧ᵖ invTB h)) (toT (Eval.invV-clause S h cs) x)

psU⇒psU⁺ : ∀ S h cs → T (psU S h cs) → T (evalP (valC cs) (psU⁺B S h))
psU⇒psU⁺ S h cs x with allOrd h cs in eo
... | true  = ∨-inr (evalP (valC cs) (psVB S h))
                (∧-intro (toT (trans (sym eo) (Eval.allOrd-eval S h cs (objs h))) tt)
                         (toT (Eval.psT-clause S h cs) x))
... | false = ∨-inl (evalP (valC cs) (allOrdB h ∧ᵖ psTB h)) (toT (Eval.psV-clause S h cs) x)

-- Monotonicity in the argument marks.
BelowC : List Comp → List Comp → Set
BelowC c₁ c₂ = ∀ a → T (valC c₁ a) → T (valC c₂ a)

invU⁺-mono : ∀ S h {c₁ c₂} → BelowC c₁ c₂ →
             T (evalP (valC c₁) (invU⁺B S h)) → T (evalP (valC c₂) (invU⁺B S h))
invU⁺-mono S h b = evalP-mono b (invU⁺B S h)

psU⁺-mono : ∀ S h {c₁ c₂} → BelowC c₁ c₂ →
            T (evalP (valC c₁) (psU⁺B S h)) → T (evalP (valC c₂) (psU⁺B S h))
psU⁺-mono S h b = evalP-mono b (psU⁺B S h)
