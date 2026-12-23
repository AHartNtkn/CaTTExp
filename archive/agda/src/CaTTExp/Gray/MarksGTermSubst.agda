------------------------------------------------------------------------
-- Substitution for the kernel's term-mark judgment
-- (CaTTExp.Gray.MarksGTermJudge; ledger S21 (c), S72;
-- notes/marking-alternatives.md §12).
--
-- `judgeM-[]`: the substitution lemma of Gray.MarksGSubst, extended to
-- term marks. A substitution σ respects the marks (`RespM`) when every
-- variable marked inv (ps) and every term marked inv (ps) in the source
-- is sent to a term judged inv (ps) in the target, and grpd-marked
-- objects go to grpd-marked object variables as in Gray.MarksGSubst.
-- Then each component (inv, ps) of the judgment of t implies the same
-- component for t[σ].
--
-- This is CaTTExp.Gray.MarksTermSubst (over the full-support
-- Gray.Marks) ported to MarksG. There is no fuel and no fuel shift:
-- MarksG's judgment is structural and has no ps* component.
--
-- Parameters as for Gray.MarksGSubst: the signature, the
-- coherence-case predicate cc (the kernel uses ccV) and the side
-- condition of the typing judgment, which the proof never reads (the
-- kernel uses SupportG ∅ ccV's sideG). Constants must be closed.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Gray.MarksGTermSubst
  (𝕊 : Signature)
  (cc : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → List (List Nat) → List (List Nat) → Bool)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.Gray.SupportG 𝕊 cc
open import CaTTExp.Gray.MarksG 𝕊 cc
open import CaTTExp.Gray.MarksGTermJudge 𝕊 cc
open import CaTTExp.Gray.MarksGSubst 𝕊 cc side
  using (_⇒B_; IP≤; Pw; []; _∷_; typeOf; typeOf-sound; dim-[]; endsTy-[];
         mapS; subTms-∘; FR; grayInv-mono; grayPs-mono)
open import CaTTExp.TypingWith 𝕊 side
open import CaTTExp.Subst 𝕊 side

------------------------------------------------------------------------
-- Boolean helpers.

private
  ∨-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-mono {true}  {c = true}  f g p = tt
  ∨-mono {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-mono {false} {c = true}  f g p = tt
  ∨-mono {false} {c = false} f g p = g p

  ∧-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-mono {true} {c = true}  f g p = g p
  ∧-mono {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-mono {false} f g ()

  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  pw-++ : ∀ {A R} {xs ys xs' ys' : List A} → Pw R xs ys → Pw R xs' ys' → Pw R (xs ++ xs') (ys ++ ys')
  pw-++ []      q = q
  pw-++ (r ∷ p) q = r ∷ pw-++ p q

  hd-[] : ∀ A σ → hdAtLeast 1 (just A) ⇒B hdAtLeast 1 (just (A [ σ ]ty))
  hd-[] A σ p rewrite dim-[] A σ = p

  nth-mono : ∀ w {xs ys} → Pw IP≤ xs ys → IP≤ (nthIP w xs) (nthIP w ys)
  nth-mono w       []       = (λ p → p) , (λ p → p)
  nth-mono zero    (r ∷ _)  = r
  nth-mono (suc w) (_ ∷ p)  = nth-mono w p

  all-same : ∀ {A : Set} {p q : A → Bool} (xs : List A) →
             (∀ x → p x ⇒B q x) → all p xs ⇒B all q xs
  all-same []       f _ = tt
  all-same (x ∷ xs) f   = ∧-mono (f x) (all-same xs f)

  closed-ends : ∀ A {s C} → ScTy 0 A → endsTy A ≡ just (s , var C) → ⊥
  closed-ends ⋆ _ ()
  closed-ends (arr ⋆ a (var C)) (_ , _ , ()) refl
  closed-ends (arr (arr A s' t') _ _) (a , _ , _) eq = closed-ends (arr A s' t') a eq

  objRule-closed : ∀ ms A → ScTy 0 A → objRule ms (just A) ≡ false
  objRule-closed ms A sc with endsTy A in eq
  ... | nothing              = refl
  ... | just (s , var C)     = ⊥-elim (closed-ends A sc eq)
  ... | just (s , coh _ _ _) = refl
  ... | just (s , cst _)     = refl

------------------------------------------------------------------------
-- (OBJ-k) and (INV⇒PS) are built into judgeM for every term.

inv-objM : ∀ ms tm Γ t → objRule ms (typeOf Γ t) ⇒B jinv (judgeM ms tm Γ t)
inv-objM ms tm Γ (var x)               p = ∨-r {hasTM isInvM tm (var x)} (∨-r p)
inv-objM ms tm Γ (cst k)               p = ∨-r {hasTM isInvM tm (cst k)} p
inv-objM ms tm Γ (coh Θ ⋆ γ)           ()
inv-objM ms tm Γ (coh Θ (arr A t u) γ) p = ∨-r {hasTM isInvM tm (coh Θ (arr A t u) γ)} (∨-r p)

ps-invM : ∀ ms tm Γ t → (jinv (judgeM ms tm Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judgeM ms tm Γ t)
ps-invM ms tm Γ (var x)               p = ∨-r {hasTM isPsM tm (var x)} (∨-r p)
ps-invM ms tm Γ (cst k)               p = ∨-r {hasTM isPsM tm (cst k)} p
ps-invM ms tm Γ (coh Θ ⋆ γ)           ()
ps-invM ms tm Γ (coh Θ (arr A t u) γ) p =
  ∨-r {hasTM isPsM tm (coh Θ (arr A t u) γ)}
    (∧-intro (∧-snd {jinv (judgeM ms tm Γ (coh Θ (arr A t u) γ))} p)
             (∨-r {psC ms Θ A t u (judgeSubM ms tm Γ γ) (subTms γ)} (∧-fst p)))

------------------------------------------------------------------------
-- Marked substitutions, with term marks on both sides.

-- The object part of a marked substitution: grpd-marked object
-- variables go to grpd-marked object variables.
GrpdResp : Marks → Marks → Sub → Set
GrpdResp ms ms' σ = ∀ C h → T (hasMark (grpdLe h) ms C) →
                    Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms' D))

record RespM (ms : Marks) (tm : TMarks) (ms' : Marks) (tm' : TMarks) (Δ : Ctx) (σ : Sub) : Set where
  field
    r-inv  : ∀ x → T (hasMark isInvM ms x) → T (jinv (judgeM ms' tm' Δ (lookupₛ σ x)))
    r-ps   : ∀ x → T (hasMark isPsM ms x)  → T (jps  (judgeM ms' tm' Δ (lookupₛ σ x)))
    r-tinv : ∀ u → T (hasTM isInvM tm u)   → T (jinv (judgeM ms' tm' Δ (u [ σ ]tm)))
    r-tps  : ∀ u → T (hasTM isPsM tm u)    → T (jps  (judgeM ms' tm' Δ (u [ σ ]tm)))
    r-grpd : GrpdResp ms ms' σ
open RespM public

-- The monotonicity lemmas of the rule premises read only the object
-- part (Gray.MarksGSubst states them over its Resp, which also carries
-- inv/ps hypotheses over `judge`; they are restated here over the
-- object part alone).
module _ {ms ms' σ} (g : GrpdResp ms ms' σ) where

  objGrpd-[] : ∀ h t → objGrpd ms h t ⇒B objGrpd ms' h (t [ σ ]tm)
  objGrpd-[] h (var C) p with g C h p
  ... | D , e , m rewrite e = m
  objGrpd-[] h (coh _ _ _) ()
  objGrpd-[] h (cst _) ()

  objRule-[] : ∀ A → objRule ms (just A) ⇒B objRule ms' (just (A [ σ ]ty))
  objRule-[] A p with endsTy A in eq
  ... | just (s , b) rewrite endsTy-[] A σ eq | dim-[] A σ =
        ∧-intro (objGrpd-[] (dim A ∸ 1) b (∧-fst p)) (∧-snd {objGrpd ms (dim A ∸ 1) b} p)

  private
    objAtM-[] : ∀ o ts h → objAtM ms (nthTm o ts) h ⇒B objAtM ms' (nthTm o (mapS (_[ σ ]tm) ts)) h
    objAtM-[] o       []       h ()
    objAtM-[] zero    (t ∷ ts) h p = objGrpd-[] h t p
    objAtM-[] (suc o) (t ∷ ts) h p = objAtM-[] o ts h p

  facOf-pw : ∀ cs ts os gs {xs ys} → Pw IP≤ xs ys →
             Pw FR (facOf ms cs xs ts os gs) (facOf ms' cs ys (mapS (_[ σ ]tm) ts) os gs)
  facOf-pw cs ts []       gs       p = []
  facOf-pw cs ts (o ∷ os) []       p = []
  facOf-pw cs ts (o ∷ os) (w ∷ gs) p =
    (refl , nth-mono w p , objAtM-[] o ts) ∷ facOf-pw cs ts os gs p

  invC-mono : ∀ Θ A t u ts {cs cs'} → Pw IP≤ cs cs' →
              invC ms Θ A t u cs ts ⇒B invC ms' Θ A t u cs' (mapS (_[ σ ]tm) ts)
  invC-mono Θ A t u ts p =
    ∨-mono {cohG Θ A t u} {_} {cohG Θ A t u} (λ q → q)
      (∧-mono {opCaseC Θ A t u} {_} {opCaseC Θ A t u} (λ q → q)
        (all-same (topT (homs Θ)) (λ gs → grayInv-mono (facOf-pw (cells Θ) ts (tailN (objs Θ)) gs p))))

  psC-mono : ∀ Θ A t u ts {cs cs'} → Pw IP≤ cs cs' →
             psC ms Θ A t u cs ts ⇒B psC ms' Θ A t u cs' (mapS (_[ σ ]tm) ts)
  psC-mono Θ A t u ts p =
    ∧-mono {opCaseC Θ A t u} {_} {opCaseC Θ A t u} (λ q → q)
      (all-same (topT (homs Θ)) (λ gs → grayPs-mono (facOf-pw (cells Θ) ts (tailN (objs Θ)) gs p)))

------------------------------------------------------------------------
-- The substitution lemma.

module _ (closed : Closed) where

  mutual
    judgeM-[] : ∀ {ms tm ms' tm' Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → RespM ms tm ms' tm' Δ σ →
                IP≤ (judgeM ms tm Γ t) (judgeM ms' tm' Δ (t [ σ ]tm))
    judgeM-[] {ms} {tm} {ms'} {tm'} {Γ} {Δ} {var x} {A} {σ} (var-wf w eq) sd r =
      inv-part , ps-part
      where
      s-wf : Δ ⊢tm lookupₛ σ x ∶ A [ σ ]ty
      s-wf = lookup-sub closed w eq sd
      ty-s : typeOf Δ (lookupₛ σ x) ≡ just (A [ σ ]ty)
      ty-s = typeOf-sound s-wf
      J : IP
      J = judgeM ms' tm' Δ (lookupₛ σ x)
      obj : objRule ms (lookup Γ x) ⇒B jinv J
      obj p = inv-objM ms' tm' Δ (lookupₛ σ x)
                (subst (λ m → T (objRule ms' m)) (sym ty-s)
                  (objRule-[] (r-grpd r) A (subst (λ m → T (objRule ms m)) eq p)))
      inv-part : jinv (judgeM ms tm Γ (var x)) ⇒B jinv J
      inv-part p = ∨-case {hasTM isInvM tm (var x)} p (r-tinv r (var x)) λ q →
                   ∨-case {hasMark isInvM ms x} q (r-inv r x) obj
      ps-part : jps (judgeM ms tm Γ (var x)) ⇒B jps J
      ps-part p = ∨-case {hasTM isPsM tm (var x)} p (r-tps r (var x)) λ q →
        ∨-case {hasMark isPsM ms x} q (r-ps r x) λ q′ →
        ps-invM ms' tm' Δ (lookupₛ σ x)
          (∧-intro (inv-part (∧-fst q′))
            (subst (λ m → T (hdAtLeast 1 m)) (sym ty-s)
              (hd-[] A σ (subst (λ m → T (hdAtLeast 1 m)) eq
                (∧-snd {hasTM isInvM tm (var x) ∨ (hasMark isInvM ms x ∨ objRule ms (lookup Γ x))} q′)))))
    judgeM-[] {ms} {tm} {ms'} {tm'} {Γ} {Δ} {coh Θ (arr A t u) γ} {_} {σ} (coh-wf p w a ok γd) sd r =
      inv-part , ps-part
      where
      B : Ty
      B = arr A t u
      pw : Pw IP≤ (judgeSubM ms tm Γ γ) (judgeSubM ms' tm' Δ (γ ∘ σ))
      pw = judgeSubM-[] γd sd r
      e : B [ γ ]ty [ σ ]ty ≡ B [ γ ∘ σ ]ty
      e = assoc-ty B γ σ (subst (λ n → ScTy n B) (sym (snd (sub-sc closed γd))) (ty-sc closed a))
      ets : mapS (_[ σ ]tm) (subTms γ) ≡ subTms (γ ∘ σ)
      ets = sym (subTms-∘ γ σ)
      obj : objRule ms (just (B [ γ ]ty)) ⇒B objRule ms' (just (B [ γ ∘ σ ]ty))
      obj q = subst (λ X → T (objRule ms' (just X))) e (objRule-[] (r-grpd r) (B [ γ ]ty) q)
      invS : invC ms Θ A t u (judgeSubM ms tm Γ γ) (subTms γ)
             ⇒B invC ms' Θ A t u (judgeSubM ms' tm' Δ (γ ∘ σ)) (subTms (γ ∘ σ))
      invS q = subst (λ ts → T (invC ms' Θ A t u (judgeSubM ms' tm' Δ (γ ∘ σ)) ts)) ets
                 (invC-mono (r-grpd r) Θ A t u (subTms γ) pw q)
      psS : psC ms Θ A t u (judgeSubM ms tm Γ γ) (subTms γ)
            ⇒B psC ms' Θ A t u (judgeSubM ms' tm' Δ (γ ∘ σ)) (subTms (γ ∘ σ))
      psS q = subst (λ ts → T (psC ms' Θ A t u (judgeSubM ms' tm' Δ (γ ∘ σ)) ts)) ets
                (psC-mono (r-grpd r) Θ A t u (subTms γ) pw q)
      J : IP
      J = judgeM ms' tm' Δ (coh Θ B (γ ∘ σ))
      inv-part : jinv (judgeM ms tm Γ (coh Θ B γ)) ⇒B jinv J
      inv-part q = ∨-case {hasTM isInvM tm (coh Θ B γ)} q (r-tinv r (coh Θ B γ))
                     λ q′ → ∨-r {hasTM isInvM tm' (coh Θ B (γ ∘ σ))} (∨-mono invS obj q′)
      hdS : hdAtLeast 1 (just (B [ γ ]ty)) ⇒B hdAtLeast 1 (just (B [ γ ∘ σ ]ty))
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] (B [ γ ]ty) σ q)
      ps-part : jps (judgeM ms tm Γ (coh Θ B γ)) ⇒B jps J
      ps-part q = ∨-case {hasTM isPsM tm (coh Θ B γ)} q (r-tps r (coh Θ B γ))
                    λ q′ → ∨-r {hasTM isPsM tm' (coh Θ B (γ ∘ σ))}
                             (∧-mono hdS (∨-mono psS inv-part) q′)
    judgeM-[] {ms} {tm} {ms'} {tm'} {Γ} {Δ} {cst c} {_} {σ} (cst-wf _ _) sd r =
      inv-part , ps-part
      where
      inv-part : jinv (judgeM ms tm Γ (cst c)) ⇒B jinv (judgeM ms' tm' Δ (cst c))
      inv-part q = ∨-case {hasTM isInvM tm (cst c)} q (r-tinv r (cst c))
                     (λ o → ⊥-elim (subst T (objRule-closed ms (ty c) (closed c)) o))
      ps-part : jps (judgeM ms tm Γ (cst c)) ⇒B jps (judgeM ms' tm' Δ (cst c))
      ps-part q = ∨-case {hasTM isPsM tm (cst c)} q (r-tps r (cst c))
                    (λ q′ → ps-invM ms' tm' Δ (cst c)
                              (∧-intro (inv-part (∧-fst q′)) (∧-snd {jinv (judgeM ms tm Γ (cst c))} q′)))

    judgeSubM-[] : ∀ {ms tm ms' tm' Γ Δ Θ γ σ} → Γ ⊢sub γ ∶ Θ → Δ ⊢sub σ ∶ Γ → RespM ms tm ms' tm' Δ σ →
                   Pw IP≤ (judgeSubM ms tm Γ γ) (judgeSubM ms' tm' Δ (γ ∘ σ))
    judgeSubM-[] (⟨⟩-wf _)    sd r = []
    judgeSubM-[] (,-wf γd td) sd r = pw-++ (judgeSubM-[] γd sd r) (judgeM-[] td sd r ∷ [])

------------------------------------------------------------------------
-- Term marks are read at every term except an object-typed coh, which
-- has no typing derivation.

hasTM-inv : ∀ ms tm Γ u → T (hasTM isInvM tm u) → (∀ Θ γ → u ≡ coh Θ ⋆ γ → ⊥) →
            T (jinv (judgeM ms tm Γ u))
hasTM-inv ms tm Γ (var x)               p _  = ∨-l {hasTM isInvM tm (var x)} p
hasTM-inv ms tm Γ (cst k)               p _  = ∨-l {hasTM isInvM tm (cst k)} p
hasTM-inv ms tm Γ (coh Θ ⋆ γ)           p no = ⊥-elim (no Θ γ refl)
hasTM-inv ms tm Γ (coh Θ (arr A t u) γ) p _  = ∨-l {hasTM isInvM tm (coh Θ (arr A t u) γ)} p

tm-notObj : ∀ {Δ t A Θ γ} → Δ ⊢tm t ∶ A → t ≡ coh Θ ⋆ γ → ⊥
tm-notObj (var-wf _ _) ()
tm-notObj (coh-wf _ _ _ _ _) ()
tm-notObj (cst-wf _ _) ()

private
  if-case : ∀ {A : Set} (P : A → Set) b (x y : A) → P x → P y → P (if b then x else y)
  if-case P true  x y px py = px
  if-case P false x y px py = py

sub-notObj : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → ∀ i Θ γ → lookupₛ σ i ≡ coh Θ ⋆ γ → ⊥
sub-notObj (⟨⟩-wf _) i Θ γ ()
sub-notObj {σ = σ ,ₛ t} (,-wf sd td) i Θ γ =
  if-case (λ u → u ≡ coh Θ ⋆ γ → ⊥) (i ==ℕ lenₛ σ) t (lookupₛ σ i)
    (tm-notObj td) (sub-notObj sd i Θ γ)
