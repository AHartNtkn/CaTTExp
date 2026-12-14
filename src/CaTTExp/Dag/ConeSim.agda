{-# OPTIONS --termination-depth=2 #-}
------------------------------------------------------------------------
-- The shared-table cone construction (CaTTExp.Dag.ConeD) agrees with
-- ConeRCS (CaTTExp.ConeRC, ConeGenS with fillCore and eqCore), for the
-- oracle `rcTab ents orRC rc1`.
--
-- Main result (cone-sim, at the end): if the run on node ids returns a
-- context KD, then ConeGenS returns a context K that KD stands for
-- (EntryOK: RepTy plus the fuel check, entry by entry), and the
-- evaluation of K is the context the term table gives for KD:
--
--   Tele 0 ΓD Γ → D.coneO ΓD ≡ ret KD →
--     Σ K. S.coneO ≡ ret K × All2 (EntryOK (length KD)) KD K
--                          × evCtx K ≡ ctxL (D.revR (map evR KD) [])
--
-- (S = ConeGenS split (fillCore rc) eqCore Γ, so with split = true this
-- is ConeRCS rc Γ.) It is one-directional: if the run fails or misses,
-- nothing is claimed.
--
-- The hypotheses are decidable properties of the tables (to be
-- discharged for a concrete table, e.g. by refl): the term table
-- is decreasing, every node passes its local check (AllOK), the node
-- v0n is the variable 0, and ΓD stands for the diagram Γ (Tele 0 ΓD Γ:
-- entry i of ΓD stands for entry i of Γ, with variables below i). The key maps
-- bnode and rnode are not trusted (a node they return is checked to
-- have the item asked for).
--
-- The proof follows ConeGenS function by function. Sim relates an Out
-- of ConeGenS with an Out of the run: when the run returns a node, the
-- construction returns the expression the node stands for (when the
-- run fails, nothing is claimed).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure hiding (build)
open import CaTTExp.Cones
open import CaTTExp.ConeRC
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.ExTable
open import CaTTExp.Dag.Lemmas using (just-inj; _⊎_; inl; inr)
import CaTTExp.Dag.Unfold
import CaTTExp.Dag.TmEq
import CaTTExp.Dag.ExSem
import CaTTExp.Dag.RCTab
import CaTTExp.Dag.ConeD

module CaTTExp.Dag.ConeSim
  (Rt : Nat → Maybe Item)
  (X : Nat → Maybe XNode)
  (vnode : Nat → Maybe Nat)
  (bnode : Nat → Nat → Nat → Maybe Nat)
  (rnode : Nat → Nat → Maybe Nat)
  (v0n : Nat)
  (ents : List Entry)
  (split : Bool)
  (Γ : ExCtx)
  (dec : CaTTExp.Dag.Unfold.Decreasing Rt)
  (ok : CaTTExp.Dag.ExSem.AllOK Rt X vnode v0n)
  (v0 : CaTTExp.Dag.ExSem.itOf Rt X vnode v0n v0n ≡ just (xv 0))
  where

open CaTTExp.Dag.Unfold Rt
open CaTTExp.Dag.TmEq Rt
open CaTTExp.Dag.ExSem Rt X vnode v0n
open CaTTExp.Dag.RCTab Rt
module D = CaTTExp.Dag.ConeD Rt X vnode bnode rnode v0n ents split (length Γ)

rc : RC
rc = rcTab ents orRC rc1

module S = ConeGenS split (fillCore rc) eqCore Γ

------------------------------------------------------------------------
-- Relating outcomes

SimG : ∀ {A B : Set} → (B → A → Set) → Out A → Out B → Set
SimG Rel o (ret m)  = Σ _ (λ e → (o ≡ ret e) × Rel m e)
SimG Rel o (miss _) = ⊤
SimG Rel o fail     = ⊤

module _ {A A' B B' : Set} {Rel : B → A → Set} {Rel' : B' → A' → Set} where
  bindG : ∀ {o : Out A} {d : Out B} {k : A → Out A'} {k' : B → Out B'} →
          SimG Rel o d → (∀ e m → Rel m e → SimG Rel' (k e) (k' m)) →
          SimG Rel' (o ⟫= k) (d ⟫= k')
  bindG {d = ret m}  (e , (refl , r)) h = h e m r
  bindG {d = miss q} _ h = tt
  bindG {d = fail}   _ h = tt

module _ {A A' B B' : Set} {Rel : B → A → Set} {Rel' : B' → A' → Set} where
  -- A step of the run whose counterpart in the construction is pure.
  pureBindG : ∀ {e : A} {o : Out A'} {d : Out B} {k' : B → Out B'} →
              SimG Rel (ret e) d → (∀ m → Rel m e → SimG Rel' o (k' m)) →
              SimG Rel' o (d ⟫= k')
  pureBindG {d = ret m}  (e' , (refl , r)) h = h m r
  pureBindG {d = miss q} _ h = tt
  pureBindG {d = fail}   _ h = tt

simG-ret : ∀ {A B : Set} {Rel : B → A → Set} {o : Out A} {d : Out B} {m : B} →
           SimG Rel o d → d ≡ ret m → Σ A (λ e → (o ≡ ret e) × Rel m e)
simG-ret s refl = s

module _ {A B : Set} {Rel : B → A → Set} where
  pureG : ∀ {e : A} (d : Out B) → (∀ m → d ≡ ret m → Rel m e) → SimG Rel (ret e) d
  pureG (ret m)  h = _ , (refl , h m refl)
  pureG (miss q) h = tt
  pureG fail     h = tt

  retG : ∀ {e : A} {m : B} → Rel m e → SimG Rel (ret e) (ret m)
  retG r = _ , (refl , r)

  ifG : ∀ (d : Out Bool) {b} {x y : Out A} {dx dy : Out B} →
        (∀ c → d ≡ ret c → c ≡ b) → SimG Rel x dx → SimG Rel y dy →
        SimG Rel (if b then x else y) (d ⟫= λ c → if c then dx else dy)
  ifG (ret true)  h sx sy rewrite sym (h true refl)  = sx
  ifG (ret false) h sx sy rewrite sym (h false refl) = sy
  ifG (miss q)    h sx sy = tt
  ifG fail        h sx sy = tt

  ifG′ : ∀ (c : Bool) {x y : Out A} {dx dy : Out B} →
         SimG Rel x dx → SimG Rel y dy → SimG Rel (if c then x else y) (if c then dx else dy)
  ifG′ true  sx sy = sx
  ifG′ false sx sy = sy

------------------------------------------------------------------------
-- The oracle and fillCore

orRC-just : ∀ (r₁ r₂ : RC) Δ A t u {w} → r₁ Δ A t u ≡ just w → (r₁ orRC r₂) Δ A t u ≡ just w
orRC-just r₁ r₂ Δ A t u e with r₁ Δ A t u
orRC-just r₁ r₂ Δ A t u refl | just w = refl

orRC-nothing : ∀ (r₁ r₂ : RC) Δ A t u → r₁ Δ A t u ≡ nothing → (r₁ orRC r₂) Δ A t u ≡ r₂ Δ A t u
orRC-nothing r₁ r₂ Δ A t u e with r₁ Δ A t u
orRC-nothing r₁ r₂ Δ A t u refl | nothing = refl

fillCore-just : ∀ (r : RC) K a b {w} → r (evCtx K) (evTy K (tyE K a)) (ev K a) (ev K b) ≡ just w →
                fillCore r K a b ≡ ret (raw w a b)
fillCore-just r K a b e with r (evCtx K) (evTy K (tyE K a)) (ev K a) (ev K b)
fillCore-just r K a b refl | just w = refl

------------------------------------------------------------------------
-- Contexts

infixr 5 _∷₂_
data All2 {A B : Set} (P : A → B → Set) : List A → List B → Set where
  []₂  : All2 P [] []
  _∷₂_ : ∀ {a b as bs} → P a b → All2 P as bs → All2 P (a ∷ as) (b ∷ bs)

EntryOK : Nat → DTy → ExTy → Set
EntryOK N D A = RepTy N D A × T (evTyOK 64 D)

record CtxOK (K : ExCtx) (KD : List DTy) : Set where
  field
    rel : All2 (EntryOK (length KD)) KD K
    inv : Inv (length KD) K
    pos : T (0 <ℕ length KD)

ctxGoR-L : ∀ acc L → D.ctxGoR (ctxL acc) L ≡ ctxL (D.revR L acc)
ctxGoR-L acc []       = refl
ctxGoR-L acc (A ∷ As) = ctxGoR-L (A ∷ acc) As

------------------------------------------------------------------------
-- One stage of the construction: ConeGenS.At K against ConeD.AtD KD.

module AtSim (K : ExCtx) (KD : List DTy) (cok : CtxOK K KD) where
  open CtxOK cok

  N : Nat
  N = length KD

  v0r : Rep N v0n (v 0)
  v0r = rv v0 pos

  open TyRep ok v0r {K} inv
  open EvRep dec ok v0r {K} inv
  open Sound dec

  module SA = S.At K
  module DA = D.AtD KD

  Sim : Out Ex → Out Nat → Set
  Sim = SimG (Rep N)

  -- A node stands for an expression only if it is a node of the table.
  node-ok : ∀ {m e} → Rep N m e → Σ XNode (λ nd → (X m ≡ just nd) × T (okNode m nd))
  node-ok r with rep-node r
  ... | nd , xe = nd , (xe , ok _ nd xe)

  ev-sim : ∀ m e → Rep N m e → ev K e ≡ ⟦ evOf m ⟧
  ev-sim m e r with node-ok r
  ... | nd , (xe , c) =
    evRep (fuelOf K) m e r
      (lt64 (hvOf m) (subst (λ z → T (z <ℕ 64)) (sym (hvOf-of xe))
        (∧-fst (∧-snd {XNode.ht nd <ℕ 64} (okG-of ok xe)))))
    where
    lt64 : ∀ a → T (a <ℕ 64) → T (a <ℕ fuelOf K)
    lt64 a p = go a 64 _ p
      where
      go : ∀ a b c → T (a <ℕ b) → T (a <ℕ b + c)
      go zero    (suc b) c _ = tt
      go (suc a) (suc b) c p = go a b c p

  evTy-sim : ∀ {D' A} → EntryOK N D' A → evTy K A ≡ ⟦ evR D' ⟧ty
  evTy-sim {D'} (r , p) = evTyRep (fuelOf K) r (evTyOK-mono 64 (fuelOf K) D' (le64 (suc (maxL (map dimE K) + (maxL (weights K) + maxL (weights K))))) p)
    where
    le64 : ∀ c → T (64 <ℕ suc (64 + c))
    le64 c = go 64 c
      where
      go : ∀ a c → T (a <ℕ suc (a + c))
      go zero    c = tt
      go (suc a) c = go a c

  tyE-ok : ∀ m e → Rep N m e → EntryOK N (tyOf m) (tyE K e)
  tyE-ok m e r with node-ok r
  ... | nd , (xe , c) =
    tyE-rep m e r , subst (λ D' → T (evTyOK 64 D')) (sym (tyOf-of xe))
                      (∧-snd {XNode.hv nd <ℕ 64} (∧-snd {XNode.ht nd <ℕ 64} (okG-of ok xe)))

  evCtxGo-sim : ∀ {L LD} acc → All2 (EntryOK N) LD L → evCtxGo K L acc ≡ D.ctxGoR acc (map evR LD)
  evCtxGo-sim acc []₂       = refl
  evCtxGo-sim acc (p ∷₂ qs) rewrite evTy-sim p = evCtxGo-sim _ qs

  evCtx-sim : evCtx K ≡ ctxL (D.revR (map evR KD) [])
  evCtx-sim = trans (evCtxGo-sim ε rel) (ctxGoR-L [] (map evR KD))

  ----------------------------------------------------------------------
  -- Faces

  dim-sim : ∀ {m e} → Rep N m e → SA.dimK e ≡ DA.dimK m
  dim-sim {m} {e} r = dim-rep (tyE-rep m e r)

  sE-sim : ∀ {m e} → Rep N m e → Rep N (DA.sE m) (SA.sE e)
  sE-sim {m} {e} r = src-rep v0r (tyE-rep m e r)

  tE-sim : ∀ {m e} → Rep N m e → Rep N (DA.tE m) (SA.tE e)
  tE-sim {m} {e} r = tgt-rep v0r (tyE-rep m e r)

  iter-sim : ∀ k {m e} → Rep N m e → Rep N (DA.iter k DA.sE m) (SA.iter k SA.sE e)
  iter-sim zero    r = r
  iter-sim (suc k) r = iter-sim k (sE-sim r)

  private
    face-gen : ∀ b r {m e} (dS dD : Nat) → dS ≡ dD → Rep N m e →
               Rep N (if r <ℕ dD then (if b then DA.iter (dD ∸ r) DA.sE m
                                       else DA.tE (DA.iter (dD ∸ suc r) DA.sE m)) else m)
                     (if r <ℕ dS then (if b then SA.iter (dS ∸ r) SA.sE e
                                       else SA.tE (SA.iter (dS ∸ suc r) SA.sE e)) else e)
    face-gen b r dS .dS refl rp with r <ℕ dS
    ... | false = rp
    face-gen true  r dS .dS refl rp | true = iter-sim (dS ∸ r) rp
    face-gen false r dS .dS refl rp | true = tE-sim (iter-sim (dS ∸ suc r) rp)

  face-sim : ∀ b r {m e} → Rep N m e → Rep N (DA.face b r m) (SA.face b r e)
  face-sim b r {m} {e} rp = face-gen b r (SA.dimK e) (DA.dimK m) (dim-sim rp) rp

  ----------------------------------------------------------------------
  -- Equality, composites, fills

  eq-sim : ∀ {a b ea eb} → Rep N a ea → Rep N b eb → ∀ c → DA.eq a b ≡ ret c → c ≡ SA.eq ea eb
  eq-sim {a} {b} {ea} {eb} ra rb c e = go (dEqT D.eqFuel (evOf a) (evOf b)) refl e
    where
    go : ∀ mb → dEqT D.eqFuel (evOf a) (evOf b) ≡ mb → D.fromM mb ≡ ret c → c ≡ SA.eq ea eb
    go (just x) eb' refl rewrite ev-sim a ea ra | ev-sim b eb rb = dEqT-ok D.eqFuel (evOf a) (evOf b) eb'

  mkBn-sim : ∀ k {a b ea eb} → Rep N a ea → Rep N b eb → ∀ m → D.mkBn k a b ≡ ret m → Rep N m (bn k ea eb)
  mkBn-sim k {a} {b} ra rb m e = go (bnode k a b) e
    where
    go : ∀ mm → D.mkBnI k a b mm ≡ ret m → Rep N m (bn k _ _)
    go (just m') e' with isX (itOf m') (xbn k a b) in ie
    go (just m') refl | true = rbn (isX-sound _ _ (subst T (sym ie) tt)) ra rb

  mkBn-simO : ∀ k {a b ea eb} → Rep N a ea → Rep N b eb → Sim (ret (bn k ea eb)) (D.mkBn k a b)
  mkBn-simO k ra rb = pureG _ (mkBn-sim k ra rb)

  private
    rawD-sim : ∀ w {a b ea eb} → Rep N a ea → Rep N b eb → Sim (ret (raw ⟦ w ⟧ ea eb)) (D.rawD w a b)
    rawD-sim w {a} {b} ra rb = pureG _ (λ m e → go (rnode a b) m e)
      where
      go : ∀ mm m → D.rawDI w a b mm ≡ ret m → Rep N m (raw ⟦ w ⟧ _ _)
      go (just m') m e' with isX (itOf m') (xraw w a b) in ie
      go (just m') m refl | true = rraw (isX-sound _ _ (subst T (sym ie) tt)) ra rb

    rawT-sim : ∀ w {a b ea eb} → Rep N a ea → Rep N b eb → Sim (ret (raw w ea eb)) (D.rawT w a b)
    rawT-sim w {a} {b} {ea} {eb} ra rb = pureG _ (λ m e → go (rnode a b) m e)
      where
      goJ : ∀ m' mi → itOf m' ≡ mi → ∀ m → D.rawTJ w a b m' mi ≡ ret m → Rep N m (raw w ea eb)
      goJ m' (just (xraw w' a' b')) ei m e'
        with (a' ==ℕ a) ∧ ((b' ==ℕ b) ∧ (⟦ w' ⟧ ==Tm w)) in ce
      goJ m' (just (xraw w' a' b')) ei .m' refl | true =
        let c = subst T (sym ce) tt
            q = ∧-snd {a' ==ℕ a} c
        in subst (λ z → Rep N m' (raw z ea eb))
             (==Tm-sound _ _ (∧-snd {b' ==ℕ b} q))
             (rraw (trans ei (cong just (cong₂ (xraw w') (==ℕ-sound a' a (∧-fst c))
                                                          (==ℕ-sound b' b (∧-fst q)))))
                   ra rb)
      go : ∀ mm m → D.rawTI w a b mm ≡ ret m → Rep N m (raw w ea eb)
      go (just m') m e' = goJ m' (itOf m') refl m e'

  private
    cong₄ : ∀ {A B C E F : Set} (f : A → B → C → E → F) {a a' b b' c c' e e'} →
            a ≡ a' → b ≡ b' → c ≡ c' → e ≡ e' → f a b c e ≡ f a' b' c' e'
    cong₄ f refl refl refl refl = refl

  fill-sim : ∀ {a b ea eb} → Rep N a ea → Rep N b eb → Sim (SA.fillE ea eb) (DA.fillE a b)
  fill-sim {a} {b} {ea} {eb} ra rb =
    go (tabD D.eqFuel ents (D.revR (map evR KD) []) (evR (tyOf a)) (evOf a) (evOf b)) refl
    where
    cl = D.revR (map evR KD) []
    eA : evTy K (tyE K ea) ≡ ⟦ evR (tyOf a) ⟧ty
    eA = evTy-sim (tyE-ok a ea ra)
    qL : ∀ (r : RC) → r (evCtx K) (evTy K (tyE K ea)) (ev K ea) (ev K eb) ≡
                      r (ctxL cl) ⟦ evR (tyOf a) ⟧ty ⟦ evOf a ⟧ ⟦ evOf b ⟧
    qL r = cong₄ r evCtx-sim eA (ev-sim a ea ra) (ev-sim b eb rb)
    qG : ∀ (r : RC) → r (evCtx K) (evTy K (tyE K ea)) (ev K ea) (ev K eb) ≡
                      r (D.ctxGoR ε (map evR KD)) ⟦ evR (tyOf a) ⟧ty ⟦ evOf a ⟧ ⟦ evOf b ⟧
    qG r = cong₄ r (evCtxGo-sim ε rel) eA (ev-sim a ea ra) (ev-sim b eb rb)

    go₁ : ∀ mw → rc1 (D.ctxGoR ε (map evR KD)) ⟦ evR (tyOf a) ⟧ty ⟦ evOf a ⟧ ⟦ evOf b ⟧ ≡ mw →
          rcTab ents (ctxL cl) ⟦ evR (tyOf a) ⟧ty ⟦ evOf a ⟧ ⟦ evOf b ⟧ ≡ nothing →
          Sim (SA.fillE ea eb) (DA.fillRC1 a b mw)
    go₁ nothing  _ _ = tt
    go₁ (just w) e₁ e₀ =
      subst (λ o → Sim o (D.rawT w a b))
        (sym (fillCore-just rc K ea eb
          (trans (orRC-nothing (rcTab ents) rc1 _ _ _ _ (trans (qL (rcTab ents)) e₀))
                 (trans (qG rc1) e₁))))
        (rawT-sim w ra rb)

    go : ∀ mt → tabD D.eqFuel ents cl (evR (tyOf a)) (evOf a) (evOf b) ≡ mt →
         Sim (SA.fillE ea eb) (DA.fillGo a b mt)
    go nothing _ = tt
    go (just (just w)) e =
      subst (λ o → Sim o (D.rawD w a b))
        (sym (fillCore-just rc K ea eb
          (orRC-just (rcTab ents) rc1 _ _ _ _
            (trans (qL (rcTab ents)) (tabD-ok dec D.eqFuel ents cl (evR (tyOf a)) (evOf a) (evOf b) e)))))
        (rawD-sim w ra rb)
    go (just nothing) e =
      go₁ _ refl (tabD-ok dec D.eqFuel ents cl (evR (tyOf a)) (evOf a) (evOf b) e)

  retS : ∀ {m e} → Rep N m e → Sim (ret e) (ret m)
  retS = retG {Rel = Rep N}

  ifS : ∀ (d : Out Bool) {b} {x y : Out Ex} {dx dy : Out Nat} →
        (∀ c → d ≡ ret c → c ≡ b) → Sim x dx → Sim y dy →
        Sim (if b then x else y) (d ⟫= λ c → if c then dx else dy)
  ifS = ifG {Rel = Rep N}

  ifS′ : ∀ (c : Bool) {x y : Out Ex} {dx dy : Out Nat} →
         Sim x dx → Sim y dy → Sim (if c then x else y) (if c then dx else dy)
  ifS′ = ifG′ {Rel = Rep N}

  bindS : ∀ {o : Out Ex} {d : Out Nat} {k : Ex → Out Ex} {k' : Nat → Out Nat} →
          Sim o d → (∀ e m → Rep N m e → Sim (k e) (k' m)) → Sim (o ⟫= k) (d ⟫= k')
  bindS = bindG {Rel = Rep N} {Rel' = Rep N}

  ----------------------------------------------------------------------
  -- fixS, fixT, transport, compose

  fixS-sim : ∀ r {L W eL eW} → Rep N L eL → Rep N W eW → Sim (SA.fixS r eL eW) (DA.fixS r L W)
  fixS-sim r {L} {W} rL rW =
    ifS (DA.eq L (DA.face true r W)) (eq-sim rL (face-sim true r rW))
      (retS rW)
      (bindS (fill-sim rL (face-sim true r rW)) (λ e m rm → mkBn-simO r rm rW))

  fixT-sim : ∀ r {W Q eW eQ} → Rep N W eW → Rep N Q eQ → Sim (SA.fixT r eW eQ) (DA.fixT r W Q)
  fixT-sim r {W} {Q} rW rQ =
    ifS (DA.eq (DA.face false r W) Q) (eq-sim (face-sim false r rW) rQ)
      (retS rW)
      (bindS (fill-sim (face-sim false r rW) rQ) (λ e m rm → mkBn-simO r rW rm))

  transportGo-sim : ∀ m {L Q LD QD} → (∀ r → Rep N (LD r) (L r)) → (∀ r → Rep N (QD r) (Q r)) →
                    ∀ f r {W eW} → Rep N W eW →
                    Sim (SA.transportGo m L Q f r eW) (DA.transportGo m LD QD f r W)
  transportGo-sim m hL hQ zero    r rW = retS rW
  transportGo-sim m hL hQ (suc f) r rW =
    ifS′ (m <ℕ r) (retS rW)
      (bindS (fixS-sim r (hL r) rW) (λ e₁ m₁ r₁ →
        bindS (fixT-sim r r₁ (hQ r)) (λ e₂ m₂ r₂ → transportGo-sim m hL hQ f (suc r) r₂)))

  transport-sim : ∀ m {L Q LD QD} → (∀ r → Rep N (LD r) (L r)) → (∀ r → Rep N (QD r) (Q r)) →
                  ∀ {W eW} → Rep N W eW → Sim (SA.transport m L Q eW) (DA.transport m LD QD W)
  transport-sim m hL hQ rW = transportGo-sim m hL hQ m 1 rW

  compose-sim : ∀ j {X' Y eX eY} → Rep N X' eX → Rep N Y eY → Sim (SA.compose j eX eY) (DA.compose j X' Y)
  compose-sim zero    rX rY = mkBn-simO 0 rX rY
  compose-sim (suc j) rX rY =
    bindS (transport-sim j (λ r → face-sim true r rX) (λ r → face-sim false r rX) rY) (λ e₁ m₁ r₁ →
      bindS (fixS-sim (suc j) (face-sim false (suc j) rX) r₁) (λ e₂ m₂ r₂ → mkBn-simO (suc j) rX r₂))

  ----------------------------------------------------------------------
  -- nz, projections, and the mutual block P, Ps, liftG, R, Tc

  ifS″ : ∀ {b b'} {x y : Out Ex} {dx dy : Out Nat} → b ≡ b' →
         Sim x dx → Sim y dy → Sim (if b' then x else y) (if b then dx else dy)
  ifS″ {b} refl sx sy = ifS′ b sx sy

  -- A step of the run that the construction does purely.
  pureBind : ∀ {o : Out Ex} {e : Ex} (d : Out Nat) {k' : Nat → Out Nat} →
             (∀ m → d ≡ ret m → Rep N m e) → (∀ m → Rep N m e → Sim o (k' m)) → Sim o (d ⟫= k')
  pureBind (ret m)  h k = k m (h m refl)
  pureBind (miss q) h k = tt
  pureBind fail     h k = tt

  private
    node-claim : ∀ {m e} → Rep N m e → Σ XNode (λ nd → (X m ≡ just nd) × T (okNode m nd))
    node-claim = node-ok

    ht64 : ∀ {m e} → Rep N m e → T (htOf m <ℕ 64)
    ht64 r with node-ok r
    ... | nd , (xe , c) = subst (λ z → T (z <ℕ 64)) (sym (htOf-of xe)) (∧-fst (okG-of ok xe))

  nz-sim : ∀ f {m e} → Rep N m e → T (htOf m <ℕ f) → D.nzD f m ≡ SA.nz e
  nz-sim (suc f) {m} (rv x p) h = subst (λ z → D.nzI f m z ≡ true) (sym x) refl
  nz-sim (suc f) {m} (rraw x ra rb) h = subst (λ z → D.nzI f m z ≡ false) (sym x) refl
  -- (No `with` here or below: abstracting over a goal that mentions
  -- tyE of a composite makes Agda normalise it, which is exponential.)
  nz-sim (suc f) {m} (rbn {k = k} {a} {b} {ea} {eb} x ra rb) h =
    let nd = fst (node-of x)
        xe = fst (snd (node-of x))
        c  = okIt-of ok xe (snd (snd (node-of x)))
        hn = subst (λ z → T (z <ℕ suc f)) (htOf-of xe) h
        ht = ∧-fst (∧-snd {tyokB m nd k a b} c)
        ha = <-pred (htOf a) (XNode.ht nd) f (∧-fst ht) hn
        hb = <-pred (htOf b) (XNode.ht nd) f (∧-snd {htOf a <ℕ XNode.ht nd} ht) hn
        dm = sym (dim-sim (rbn x ra rb))
    in trans (cong (D.nzI f m) x)
         (cong₂ _∨_ (cong₂ _∧_ (cong₂ _==ℕ_ (sym (dim-sim ra)) dm) (nz-sim f ra ha))
                    (cong₂ _∧_ (cong₂ _==ℕ_ (sym (dim-sim rb)) dm) (nz-sim f rb hb)))

  nzK-sim : ∀ {m e} → Rep N m e → DA.nz m ≡ SA.nz e
  nzK-sim r = nz-sim 64 r (ht64 r)

  vD-sim : ∀ j → Sim (ret (v j)) (D.vD N j)
  vD-sim j = pureG {Rel = Rep N} (D.vD N j) (λ m e → go (vnode j) m e)
    where
    go : ∀ mm m → D.vDI N j mm ≡ ret m → Rep N m (v j)
    go (just m') m e with isX (itOf m') (xv j) ∧ (j <ℕ N) in ce
    go (just m') .m' refl | true =
      let c = subst T (sym ce) tt in rv (isX-sound _ _ (∧-fst c)) (∧-snd {isX (itOf m') (xv j)} c)

  pr-sim : ∀ i → Sim (ret (v (suc (length Γ + i)))) (DA.pr i)
  pr-sim i = vD-sim (suc (length Γ + i))

  -- The run reads a node's item once; these rewrite it.
  isVar-nv : ∀ {u k a b} → itOf u ≡ just (xbn k a b) → DA.isVar u ≡ nothing
  isVar-nv x = cong D.isVarI x

  isVar-raw : ∀ {u w a b} → itOf u ≡ just (xraw w a b) → DA.isVar u ≡ nothing
  isVar-raw x = cong D.isVarI x

  isVar-v : ∀ {u i} → itOf u ≡ just (xv i) → DA.isVar u ≡ just i
  isVar-v x = cong D.isVarI x

  private
    simD : ∀ {o : Out Ex} {d d' : Out Nat} → d ≡ d' → Sim o d' → Sim o d
    simD refl s = s

    simS : ∀ {o o' : Out Ex} {d : Out Nat} → o ≡ o' → Sim o' d → Sim o d
    simS refl s = s

  -- Relating the lambdas of liftG: the r-th face, with the top replaced.
  topL : ∀ {mS mD Pt ePt} b {T' eT'} → mS ≡ mD → Rep N Pt ePt → Rep N T' eT' →
         ∀ r → Rep N (if r ==ℕ mD then T' else DA.face b r Pt) (if r ==ℕ mS then eT' else SA.face b r ePt)
  topL b refl rPt rT' r = if-rep (r ==ℕ _) rT' (face-sim b r rPt)

  mutual
    P-sim : ∀ f {u eu} → Rep N u eu → Sim (SA.P f eu) (DA.P f u)
    P-sim zero r = tt
    P-sim (suc f) {u} (rv {i = i} x p) = simD (cong (DA.PI (suc f) u) (isVar-v x)) (pr-sim i)
    P-sim (suc f) {u} r@(rbn x ra rb) = simD (cong (DA.PI (suc f) u) (isVar-nv x)) (P-nv f r)
    P-sim (suc f) {u} r@(rraw x ra rb) = simD (cong (DA.PI (suc f) u) (isVar-raw x)) (P-nv f r)

    -- P on a node that is not a variable.
    P-nv : ∀ f {u eu} → Rep N u eu →
           Sim (if SA.nz eu then SA.lift f eu
                else (SA.P f (SA.tE eu) ⟫= λ Pt → SA.Tc f eu ⟫= λ Tu → SA.fillE Pt Tu))
               (DA.PI (suc f) u nothing)
    P-nv f r =
      ifS″ (nzK-sim r) (liftG-sim true f r)
        (bindS (P-sim f (tE-sim r)) (λ e₁ m₁ r₁ →
          bindS (Tc-sim f r) (λ e₂ m₂ r₂ → fill-sim r₁ r₂)))

    Ps-sim : ∀ f {u eu} → Rep N u eu → Sim (SA.Ps f eu) (DA.Ps f u)
    Ps-sim zero r = tt
    Ps-sim (suc f) {u} (rv {i = i} x p) = simD (cong (DA.PsI (suc f) u) (isVar-v x)) (pr-sim i)
    Ps-sim (suc f) {u} r@(rbn x ra rb) = simD (cong (DA.PsI (suc f) u) (isVar-nv x)) (Ps-nv f r)
    Ps-sim (suc f) {u} r@(rraw x ra rb) = simD (cong (DA.PsI (suc f) u) (isVar-raw x)) (Ps-nv f r)

    Ps-nv : ∀ f {u eu} → Rep N u eu →
            Sim (if split ∧ SA.nz eu then SA.liftG false f eu else SA.P (suc f) eu)
                (DA.PsI (suc f) u nothing)
    Ps-nv f {u} r = ifS″ (cong (split ∧_) (nzK-sim r)) (liftG-sim false f r) (P-sim (suc f) r)

    liftG-sim : ∀ full f {u eu} → Rep N u eu → Sim (SA.liftG full f eu) (DA.liftG full f u)
    liftG-sim full f {u} (rv x p) = simD (cong (DA.liftGI full f u) x) tt
    liftG-sim full f {u} (rraw x ra rb) = simD (cong (DA.liftGI full f u) x) tt
    liftG-sim full f {u} r@(rbn {k = k} {a} {b} {ea} {eb} x ra rb) =
      simD (cong (DA.liftGI full f u) x)
        (ifS″ (cong (λ z → split ∧ z) (cong₂ _∧_ (cong (suc k <ℕ_) (sym (dim-sim ra)))
                                                 (cong (suc k <ℕ_) (sym (dim-sim rb)))))
          (hsplit-sim f {k = k} r ra rb (SA.dimK (bn k ea eb)) (dim-sim r))
          (straight-sim full f {k = k} r ra rb (SA.dimK (bn k ea eb)) (dim-sim r)))

    hsplit-sim : ∀ f {u eu k a b ea eb} → Rep N u eu → Rep N a ea → Rep N b eb →
                 ∀ mS → mS ≡ DA.dimK u →
      Sim (SA.transport (mS ∸ 1)
                        (λ r → SA.face true r eu) (λ r → SA.face false r eu)
                        (bn (suc k) (bn k ea (SA.face true (suc k) eb)) (bn k (SA.face false (suc k) ea) eb))
             ⟫= λ u″ → SA.fillE u″ eu ⟫= λ w → SA.P f u″ ⟫= λ Pu′ →
               SA.R f (mS) w ⟫= λ Rw →
               SA.P f (SA.tE eu) ⟫= λ Pt → SA.Tc f eu ⟫= λ Tu →
               SA.transport (mS)
                 (λ r → if r ==ℕ mS then Pt else SA.face true r Pt)
                 (λ r → if r ==ℕ mS then Tu else SA.face false r Pt)
                 (bn (mS) Pu′ Rw))
          (D.mkBn k a (DA.face true (suc k) b) ⟫= λ x → D.mkBn k (DA.face false (suc k) a) b ⟫= λ y →
           D.mkBn (suc k) x y ⟫= λ u′ →
           DA.transport (DA.dimK u ∸ 1) (λ r → DA.face true r u) (λ r → DA.face false r u) u′ ⟫= λ u″ →
           DA.fillE u″ u ⟫= λ w → DA.P f u″ ⟫= λ Pu′ → DA.R f (DA.dimK u) w ⟫= λ Rw →
           DA.P f (DA.tE u) ⟫= λ Pt → DA.Tc f u ⟫= λ Tu →
           D.mkBn (DA.dimK u) Pu′ Rw ⟫= λ W →
           DA.transport (DA.dimK u) (λ r → if r ==ℕ DA.dimK u then Pt else DA.face true r Pt)
                                    (λ r → if r ==ℕ DA.dimK u then Tu else DA.face false r Pt) W)
    hsplit-sim f {u} {eu} {k} {a} {b} {ea} {eb} r ra rb .(DA.dimK u) refl =
      pureBind _ (mkBn-sim k ra (face-sim true (suc k) rb)) (λ x rx →
      pureBind _ (mkBn-sim k (face-sim false (suc k) ra) rb) (λ y ry →
      pureBind _ (mkBn-sim (suc k) rx ry) (λ u′ ru′ →
      bindS (transport-sim (DA.dimK u ∸ 1) (λ r' → face-sim true r' r) (λ r' → face-sim false r' r) ru′)
        (λ e₁ u″ r₁ →
      bindS (fill-sim r₁ r) (λ e₂ w r₂ →
      bindS (P-sim f r₁) (λ e₃ Pu′ r₃ →
      bindS (R-sim f (DA.dimK u) r₂) (λ e₄ Rw r₄ →
      bindS (P-sim f (tE-sim r)) (λ e₅ Pt r₅ →
      bindS (Tc-sim f r) (λ e₆ Tu r₆ →
      pureBind _ (mkBn-sim (DA.dimK u) r₃ r₄) (λ W rW →
      transport-sim (DA.dimK u) (topL true refl r₅ r₅) (topL false refl r₅ r₆) rW))))))))))

    straight-sim : ∀ (full : Bool) f {u eu k a b ea eb} → Rep N u eu → Rep N a ea → Rep N b eb →
                   ∀ mS → mS ≡ DA.dimK u →
      Sim (SA.Ps f ea ⟫= λ Pa → SA.Ps f eb ⟫= λ Pb →
           SA.R f k (SA.face false (suc k) eb) ⟫= λ Rb →
           SA.compose k Pa Rb ⟫= λ X' → SA.compose (suc k) Pb X' ⟫= λ W₀ →
           SA.P f (SA.tE eu) ⟫= λ Pt → SA.Tc f eu ⟫= λ Tu →
           SA.transport (if full then mS else (mS ∸ 1))
             (λ r → if r ==ℕ mS then Pt else SA.face true r Pt)
             (λ r → if r ==ℕ mS then Tu else SA.face false r Pt) W₀)
          (DA.Ps f a ⟫= λ Pa → DA.Ps f b ⟫= λ Pb →
           DA.R f k (DA.face false (suc k) b) ⟫= λ Rb →
           DA.compose k Pa Rb ⟫= λ X' → DA.compose (suc k) Pb X' ⟫= λ W₀ →
           DA.P f (DA.tE u) ⟫= λ Pt → DA.Tc f u ⟫= λ Tu →
           DA.transport (if full then DA.dimK u else (DA.dimK u ∸ 1))
             (λ r → if r ==ℕ DA.dimK u then Pt else DA.face true r Pt)
             (λ r → if r ==ℕ DA.dimK u then Tu else DA.face false r Pt) W₀)
    straight-sim full f {u} {eu} {k} r ra rb .(DA.dimK u) refl =
      bindS (Ps-sim f ra) (λ e₁ Pa r₁ →
      bindS (Ps-sim f rb) (λ e₂ Pb r₂ →
      bindS (R-sim f k (face-sim false (suc k) rb)) (λ e₃ Rb r₃ →
      bindS (compose-sim k r₁ r₃) (λ e₄ X' r₄ →
      bindS (compose-sim (suc k) r₂ r₄) (λ e₅ W₀ r₅ →
      bindS (P-sim f (tE-sim r)) (λ e₆ Pt r₆ →
      bindS (Tc-sim f r) (λ e₇ Tu r₇ →
      transport-sim (if full then DA.dimK u else (DA.dimK u ∸ 1))
        (topL true refl r₆ r₆) (topL false refl r₆ r₇) r₅)))))))

    R-sim : ∀ f j {w ew} → Rep N w ew → Sim (SA.R f j ew) (DA.R f j w)
    R-sim f zero    rw = retS rw
    R-sim f (suc j) rw =
      bindS (P-sim f (face-sim true j rw)) (λ e₁ p r₁ →
        bindS (R-sim f j rw) (λ e₂ q r₂ → mkBn-simO j r₁ r₂))

    Tc-sim : ∀ f {u eu} → Rep N u eu → Sim (SA.Tc f eu) (DA.Tc f u)
    Tc-sim f {u} {eu} r = subst (λ j → Sim (SA.R f j eu) (DA.R f (DA.dimK u) u)) (sym (dim-sim r))
                            (R-sim f (DA.dimK u) r)

  ----------------------------------------------------------------------
  -- PK, TK and projTy

  PK-sim : ∀ {u eu} → Rep N u eu → Sim (SA.PK eu) (DA.PK u)
  PK-sim = P-sim fuel

  TK-sim : ∀ {u eu} → Rep N u eu → Sim (SA.TK eu) (DA.TK u)
  TK-sim = Tc-sim fuel

  projTy-sim : ∀ x {AD A} → RepTy N AD A →
               SimG (RepTy N) (S.projTy K x A) (D.projTy KD x AD)
  projTy-sim x tob =
    pureBindG {Rel = Rep N} {Rel' = RepTy N} (vD-sim (length Γ)) (λ c rc →
    pureBindG {Rel = Rep N} {Rel' = RepTy N} (vD-sim x) (λ vx rvx →
    retG {Rel = RepTy N} (thom tob rc rvx)))
  projTy-sim x (thom rA rs rt) =
    bindG {Rel = Rep N} {Rel' = RepTy N} (PK-sim rt) (λ ept pt rpt →
    pureBindG {Rel = Rep N} {Rel' = RepTy N} (vD-sim x) (λ vx rvx →
    bindG {Rel = Rep N} {Rel' = RepTy N} (TK-sim rvx) (λ el l rl →
    retG {Rel = RepTy N} (thom (tyE-rep pt ept rpt) rpt rl))))

------------------------------------------------------------------------
-- Lists and numbers

private
  subst₂ : ∀ {A B : Set} (P : A → B → Set) {a a' b b'} → a ≡ a' → b ≡ b' → P a b → P a' b'
  subst₂ P refl refl p = p

  ret-inj : ∀ {A : Set} {a b : A} → ret a ≡ ret b → a ≡ b
  ret-inj refl = refl

  bind-inv : ∀ {A B : Set} (d : Out A) {k : A → Out B} {r : B} →
             (d ⟫= k) ≡ ret r → Σ A (λ m → (d ≡ ret m) × (k m ≡ ret r))
  bind-inv (ret m) e = m , (refl , e)
  bind-inv (miss q) ()
  bind-inv fail ()

  if-inv : ∀ {A : Set} b {x : Out A} {r : A} → (if b then x else fail) ≡ ret r → T b × (x ≡ ret r)
  if-inv true  e = tt , e
  if-inv false ()

  length-snoc : ∀ {A : Set} (xs : List A) y → length (xs ++ y ∷ []) ≡ suc (length xs)
  length-snoc []       y = refl
  length-snoc (x ∷ xs) y = cong suc (length-snoc xs y)

  ++-[] : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  ++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  nth-snoc-lt : ∀ {A : Set} (d : A) xs y i → T (i <ℕ length xs) → nth d (xs ++ y ∷ []) i ≡ nth d xs i
  nth-snoc-lt d (x ∷ xs) y zero    p = refl
  nth-snoc-lt d (x ∷ xs) y (suc i) p = nth-snoc-lt d xs y i p

  nth-snoc-eq : ∀ {A : Set} (d : A) xs y → nth d (xs ++ y ∷ []) (length xs) ≡ y
  nth-snoc-eq d []       y = refl
  nth-snoc-eq d (x ∷ xs) y = nth-snoc-eq d xs y

  All2-len : ∀ {A B : Set} {P : A → B → Set} {as bs} → All2 P as bs → length as ≡ length bs
  All2-len []₂       = refl
  All2-len (p ∷₂ qs) = cong suc (All2-len qs)

  All2-snoc : ∀ {A B : Set} {P : A → B → Set} {as bs a b} → All2 P as bs → P a b →
              All2 P (as ++ a ∷ []) (bs ++ b ∷ [])
  All2-snoc []₂       q = q ∷₂ []₂
  All2-snoc (p ∷₂ qs) q = p ∷₂ All2-snoc qs q

  All2-map : ∀ {A B : Set} {P Q : A → B → Set} {as bs} → (∀ {a b} → P a b → Q a b) →
             All2 P as bs → All2 Q as bs
  All2-map f []₂       = []₂
  All2-map f (p ∷₂ qs) = f p ∷₂ All2-map f qs

  lt-s : ∀ n → T (n <ℕ suc n)
  lt-s zero    = tt
  lt-s (suc n) = lt-s n

  lt-ss : ∀ n → T (n <ℕ suc (suc n))
  lt-ss zero    = tt
  lt-ss (suc n) = lt-ss n

  lt-add : ∀ n l → T (n <ℕ suc (n + l))
  lt-add zero    l = tt
  lt-add (suc n) l = lt-add n l

  +-suc : ∀ n l → suc (n + l) ≡ n + suc l
  +-suc zero    l = refl
  +-suc (suc n) l = cong suc (+-suc n l)

  lt-cases : ∀ i n → T (i <ℕ suc n) → T (i <ℕ n) ⊎ (i ≡ n)
  lt-cases zero    zero    _ = inr refl
  lt-cases zero    (suc n) _ = inl tt
  lt-cases (suc i) zero    ()
  lt-cases (suc i) (suc n) p with lt-cases i n p
  ... | inl q = inl q
  ... | inr q = inr (cong suc q)

  entry-mono : ∀ {N M D A} → T (N <ℕ suc M) → EntryOK N D A → EntryOK M D A
  entry-mono le (r , p) = repTy-mono le r , p

  -- The type a node claims passes evTyOK 64 (every node passes its
  -- local check; a missing node claims ob).
  evTyOK-tyOf : ∀ m → T (evTyOK 64 (tyOf m))
  evTyOK-tyOf m with X m in xe
  ... | nothing = tt
  ... | just nd =
      ∧-snd {XNode.hv nd <ℕ 64} (∧-snd {XNode.ht nd <ℕ 64}
        (∧-snd {okIt m nd (XNode.it nd)} (ok m nd xe)))

------------------------------------------------------------------------
-- Extending a context by one variable

-- CtxOK without the condition that the context is not empty.
record CtxOK₀ (K : ExCtx) (KD : List DTy) : Set where
  field
    rel₀ : All2 (EntryOK (length KD)) KD K
    inv₀ : Inv (length KD) K

toOK₀ : ∀ {K KD} → CtxOK K KD → CtxOK₀ K KD
toOK₀ c = record { rel₀ = CtxOK.rel c ; inv₀ = CtxOK.inv c }

extendI-ok : ∀ {K KD BD B KD'} → CtxOK₀ K KD → RepTy (length KD) BD B →
             ∀ mm → vnode (length KD) ≡ mm → D.extendI KD BD mm ≡ ret KD' →
             (KD' ≡ KD ++ BD ∷ []) × CtxOK₀ (K ++ B ∷ []) (KD ++ BD ∷ [])
extendI-ok c rB nothing ve ()
extendI-ok {K} {KD} {BD} {B} {KD'} c rB (just m) ve e =
  sym (ret-inj (snd ie)) ,
  record { rel₀ = subst (λ M → All2 (EntryOK M) (KD ++ BD ∷ []) (K ++ B ∷ [])) (sym (length-snoc KD BD)) rel′
         ; inv₀ = subst (λ M → Inv M (K ++ B ∷ [])) (sym (length-snoc KD BD)) inv′ }
  where
  open CtxOK₀ c
  N₀ = length KD
  ie = if-inv (tyOf m ==D BD) e
  tyEq : tyOf m ≡ BD
  tyEq = ==D-sound (tyOf m) BD (fst ie)
  lenK : N₀ ≡ length K
  lenK = All2-len rel₀

  rel′ : All2 (EntryOK (suc N₀)) (KD ++ BD ∷ []) (K ++ B ∷ [])
  rel′ = All2-snoc (All2-map (entry-mono (lt-ss N₀)) rel₀)
                   (repTy-mono (lt-ss N₀) rB , subst (λ D' → T (evTyOK 64 D')) tyEq (evTyOK-tyOf m))

  inv′ : Inv (suc N₀) (K ++ B ∷ [])
  inv′ i n lt vn with lt-cases i N₀ lt
  ... | inl p =
    subst (RepTy (suc N₀) (tyOf n)) (sym (nth-snoc-lt ob K B i (subst (λ L → T (i <ℕ L)) lenK p)))
      (repTy-mono (lt-ss N₀) (inv₀ i n p vn))
  ... | inr refl =
    subst₂ (RepTy (suc N₀))
      (trans (sym tyEq) (cong tyOf (just-inj (trans (sym ve) vn))))
      (trans (sym (nth-snoc-eq ob K B)) (cong (nth ob (K ++ B ∷ [])) (sym lenK)))
      (repTy-mono (lt-ss N₀) rB)

extend-ok : ∀ {K KD BD B KD'} → CtxOK₀ K KD → RepTy (length KD) BD B →
            D.extend KD BD ≡ ret KD' →
            (KD' ≡ KD ++ BD ∷ []) × CtxOK₀ (K ++ B ∷ []) (KD ++ BD ∷ [])
extend-ok {KD = KD} c rB e = extendI-ok c rB (vnode (length KD)) refl e

------------------------------------------------------------------------
-- The diagram: entry i of ΓD stands for entry i of Γ, with variables
-- below i.

infixr 5 _∷t_
data Tele : Nat → List DTy → ExCtx → Set where
  []t  : ∀ {N} → Tele N [] []
  _∷t_ : ∀ {N D A Ds As} → RepTy N D A → Tele (suc N) Ds As → Tele N (D ∷ Ds) (A ∷ As)

tele-app : ∀ {N Ds As Es Bs} → Tele N Ds As → Tele (N + length Ds) Es Bs →
           Tele N (Ds ++ Es) (As ++ Bs)
tele-app {N} {Es = Es} {Bs = Bs} []t t = subst (λ M → Tele M Es Bs) (+-zero N) t
  where
  +-zero : ∀ n → n + 0 ≡ n
  +-zero zero    = refl
  +-zero (suc n) = cong suc (+-zero n)
tele-app {N} {Es = Es} {Bs = Bs} (_∷t_ {Ds = Ds} r ts) t =
  r ∷t tele-app ts (subst (λ M → Tele M Es Bs) (sym (+-suc N (length Ds))) t)

tele-all : ∀ {N Ds As} → Tele N Ds As → All2 (RepTy (N + length Ds)) Ds As
tele-all []t = []₂
tele-all {N} (_∷t_ {Ds = Ds} {As = As} r ts) =
  repTy-mono (lt-add N (suc (length Ds))) r
  ∷₂ subst (λ M → All2 (RepTy M) Ds As) (+-suc N (length Ds)) (tele-all ts)

extendAll-ok : ∀ {K KD Bs Bs' KD'} → CtxOK₀ K KD → Tele (length KD) Bs Bs' →
               D.extendAll KD Bs ≡ ret KD' → CtxOK₀ (K ++ Bs') KD'
extendAll-ok {K} c []t e = subst₂ CtxOK₀ (sym (++-[] K)) (ret-inj e) c
extendAll-ok {K} {KD} {B ∷ Bs} {B' ∷ Bs'} c (r ∷t ts) e with bind-inv (D.extend KD B) e
... | KD″ , (e₁ , e₂) with extend-ok c r e₁
... | eq , c′ =
  subst (λ L → CtxOK₀ L _) (++-assoc K (B' ∷ []) Bs')
    (extendAll-ok (subst (CtxOK₀ (K ++ B' ∷ [])) (sym eq) c′)
                  (subst (λ M → Tele M Bs Bs') (sym (trans (cong length eq) (length-snoc KD B))) ts)
                  e₂)

------------------------------------------------------------------------
-- build, and the main result

build-ok : ∀ x {K KD As AsD KD'} → CtxOK K KD → All2 (RepTy (length KD)) AsD As →
           D.build x KD AsD ≡ ret KD' →
           Σ ExCtx (λ K' → (S.build x K As ≡ ret K') × CtxOK K' KD')
build-ok x {K} c []₂ e = K , (refl , subst (CtxOK K) (ret-inj e) c)
build-ok x {K} {KD} {A ∷ As} {AD ∷ AsD} c (rA ∷₂ rs) e with bind-inv (D.projTy KD x AD) e
... | BD , (e₁ , e₂) with bind-inv (D.extend KD BD) e₂
... | KD″ , (e₃ , e₄) with simG-ret (AtSim.projTy-sim K KD c x rA) e₁
... | B , (eS , rB) with extend-ok (toOK₀ c) rB e₃
... | eq , c₀ with build-ok (suc x) {K ++ B ∷ []} {KD″} {As} {AsD} cK rs′ e₄
  where
  lenEq : length KD″ ≡ suc (length KD)
  lenEq = trans (cong length eq) (length-snoc KD BD)
  cK : CtxOK (K ++ B ∷ []) KD″
  cK = record { rel = CtxOK₀.rel₀ c₀′ ; inv = CtxOK₀.inv₀ c₀′
              ; pos = subst (λ L → T (0 <ℕ L)) (sym lenEq) tt }
    where c₀′ = subst (CtxOK₀ (K ++ B ∷ [])) (sym eq) c₀
  rs′ : All2 (RepTy (length KD″)) AsD As
  rs′ = subst (λ M → All2 (RepTy M) AsD As) (sym lenEq) (All2-map (repTy-mono (lt-ss (length KD))) rs)
... | K′ , (eB , cK′) =
  K′ , (trans (cong (λ o → o ⟫= λ B₁ → S.build (suc x) (K ++ B₁ ∷ []) As) eS) eB , cK′)

-- Main result: when the run on node ids returns a context KD, ConeRCS
-- (ConeGenS split with fillCore and eqCore, for the oracle rc) returns
-- a context K that KD stands for, entry by entry, and the evaluation of
-- K is the context the term table gives for KD.
cone-sim : ∀ {ΓD KD} → Tele 0 ΓD Γ → D.coneO ΓD ≡ ret KD →
           Σ ExCtx (λ K → (S.coneO ≡ ret K) ×
                          (All2 (EntryOK (length KD)) KD K ×
                           (evCtx K ≡ ctxL (D.revR (map evR KD) []))))
cone-sim {ΓD} {KD} tele e with bind-inv (D.extendAll [] (ΓD ++ dob ∷ [])) e
... | K₀ , (e₁ , e₂) with build-ok 0 {Γ ++ ob ∷ []} {K₀} {Γ} {ΓD} c₁ rs e₂
  where
  c₀ : CtxOK₀ (Γ ++ ob ∷ []) K₀
  c₀ = extendAll-ok {K = []} {KD = []}
         (record { rel₀ = []₂ ; inv₀ = λ i n () })
         (tele-app tele (tob ∷t []t)) e₁
  lenΓ : length ΓD ≡ length Γ
  lenΓ = All2-len (tele-all tele)
  lenK₀ : length K₀ ≡ suc (length ΓD)
  lenK₀ = trans (All2-len (CtxOK₀.rel₀ c₀)) (trans (length-snoc Γ ob) (cong suc (sym lenΓ)))
  c₁ : CtxOK (Γ ++ ob ∷ []) K₀
  c₁ = record { rel = CtxOK₀.rel₀ c₀ ; inv = CtxOK₀.inv₀ c₀
              ; pos = subst (λ L → T (0 <ℕ L)) (sym lenK₀) tt }
  rs : All2 (RepTy (length K₀)) ΓD Γ
  rs = subst (λ M → All2 (RepTy M) ΓD Γ) (sym lenK₀)
         (All2-map (repTy-mono (lt-ss (length ΓD))) (tele-all tele))
... | K , (eB , cK) = K , (eB , (CtxOK.rel cK , AtSim.evCtx-sim K KD cK))
