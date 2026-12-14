------------------------------------------------------------------------
-- Running the sharing-aware cone construction (CaTTExp.Dag.ConeD) on
-- tables written as strings, and what an accepted run proves.
--
-- coneCertified: if runCone accepts, then ConeGenS split (ConeRCS when
-- split = true), with the oracle rcTab R ents orRC rc1 (R the decoded
-- term table rs, ents the decoded entries: oracleOf rs es), returns a context
-- K, and the evaluation of K is the unfolding of the query table qs at
-- qg (Run.queryCtxOf). A context certificate for the same query table
-- (Dag.Sound.certifiedCtxQ) then shows that evCtx K is well formed.
--
-- What is checked, all by evaluation of one boolean (runCone):
--   * the term table is decreasing, and so is the query table;
--   * every expression node passes its local check (ExSem.okNode);
--   * the node v0n is the variable 0;
--   * the diagram's node types ΓD stand for Γ (ConeSim.Tele, decided);
--   * the run D.coneO ΓD returns a context KD;
--   * the term-table context g lists the evaluations of KD's types, by
--     ids, and the query context qg equals it (Dag.QEq).
-- The tables, the key maps (vnode, bnode, rnode) and the oracle entries
-- are untrusted: the theorem holds for whatever they decode to. The
-- oracle is rcTab of the decoded entries (an RC like any other; the
-- construction does not trust it either).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure hiding (build)
open import CaTTExp.Cones
open import CaTTExp.ConeRC
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.ExTable
open import CaTTExp.Dag.NatMap
open import CaTTExp.Dag.Run using (nums; natmap; unpack; itemOf; rty; big; qtabOf; queryCtxOf)
open import CaTTExp.Dag.Sound using (found-ok)
open import CaTTExp.Dag.Lemmas using (true-T; is-just-sound)
open import Agda.Builtin.Nat using (_*_; mod-helper)
open import Agda.Builtin.String using (String)
import CaTTExp.Dag.ExSem
import CaTTExp.Dag.ConeD
import CaTTExp.Dag.ConeSim
import CaTTExp.Dag.Unfold
import CaTTExp.Dag.QEq
import CaTTExp.Dag.RCTab
import CaTTExp.Dag.TmEq

module CaTTExp.Dag.ConeRun where

------------------------------------------------------------------------
-- Decoding (untrusted plumbing)

dtyL : DTy → List Nat → DTy
dtyL A (s ∷ t ∷ xs) = dtyL (dhom A s t) xs
dtyL A _            = A

-- A node: [tag, x, y, z, ev, ht, hv, sn, tn, then its type's (source,
-- target) pairs, bottom first]; tag 0 = xv x, 1 = xbn x y z,
-- 2 = xraw x y z.
parseX : List Nat → Maybe XNode
parseX (0 ∷ x ∷ y ∷ z ∷ e ∷ h ∷ hv ∷ s ∷ t ∷ qs₀) = just (xnode (xv x) (dtyL dob qs₀) e h hv s t)
parseX (1 ∷ x ∷ y ∷ z ∷ e ∷ h ∷ hv ∷ s ∷ t ∷ qs₀) = just (xnode (xbn x y z) (dtyL dob qs₀) e h hv s t)
parseX (2 ∷ x ∷ y ∷ z ∷ e ∷ h ∷ hv ∷ s ∷ t ∷ qs₀) = just (xnode (xraw x y z) (dtyL dob qs₀) e h hv s t)
parseX _ = nothing

nodeOf : Nat → Maybe XNode
nodeOf x = parseX (unpack x)

headN : List Nat → Maybe Nat
headN (m ∷ _) = just m
headN []      = nothing

-- The key maps are hash tables (a NatMap key must be below 16·4^16, so
-- keys are hashed mod 2^34):
-- a key hashes to a bucket holding (key, node) rows, scanned for the
-- key. Collisions only cost time; a wrong row is never trusted (the run
-- checks the node it gets).
hmod : Nat
hmod = 17179869184

hk : Nat → Nat
hk n = mod-helper 0 (hmod ∸ 1) n (hmod ∸ 1)

key2 : Nat → Nat → Nat
key2 a b = hk (a * 16777259 + b)

key3 : Nat → Nat → Nat → Nat
key3 k a b = key2 (key2 k a) b

find2 : Nat → Nat → List Nat → Maybe Nat
find2 a b (a' ∷ b' ∷ m ∷ xs) = if (a' ==ℕ a) ∧ (b' ==ℕ b) then just m else find2 a b xs
find2 a b _                  = nothing

find3 : Nat → Nat → Nat → List Nat → Maybe Nat
find3 k a b (k' ∷ a' ∷ b' ∷ m ∷ xs) =
  if (k' ==ℕ k) ∧ ((a' ==ℕ a) ∧ (b' ==ℕ b)) then just m else find3 k a b xs
find3 k a b _                       = nothing

-- Oracle entries: g, a type (its dimension, then its pairs), t, u, w.
mutual
  entriesGo : Nat → List Nat → List Entry
  entriesGo zero    xs       = []
  entriesGo (suc f) []       = []
  entriesGo (suc f) (g ∷ xs) = entriesK f g (rty xs)

  entriesK : Nat → Nat → Σ RTy (λ _ → List Nat) → List Entry
  entriesK f g (A , t ∷ u ∷ w ∷ ys) = entry g A t u w ∷ entriesGo f ys
  entriesK f g (A , _)              = []

entriesOf : List String → List Entry
entriesOf ss = entriesGo big (nums ss)

-- Diagram node types: each as its dimension, then its pairs.
mutual
  dtysGo : Nat → List Nat → List DTy
  dtysGo zero    xs       = []
  dtysGo (suc f) []       = []
  dtysGo (suc f) (d ∷ xs) = dtysK f d dob xs

  dtysK : Nat → Nat → DTy → List Nat → List DTy
  dtysK f zero    A ys           = A ∷ dtysGo f ys
  dtysK f (suc d) A (s ∷ t ∷ ys) = dtysK f d (dhom A s t) ys
  dtysK f (suc d) A _            = []

dtysOf : List String → List DTy
dtysOf ss = dtysGo big (nums ss)

------------------------------------------------------------------------
-- The check, on decoded tables passed as arguments

fromJ : ∀ {A : Set} (m : Maybe A) → T (is-just m) → A
fromJ (just a) _ = a

module Tables (Rt Xt Vt Bt Ct Qt : NatMap) (ents : List Entry) (v0n : Nat)
              (split : Bool) (Γ : ExCtx) where

  RofC : Nat → Maybe Item
  RofC k = itemOf (lookupN k Rt)

  QofC : Nat → Maybe Item
  QofC = qtabOf Qt

  XofC : Nat → Maybe XNode
  XofC n = nodeOf (lookupN n Xt)

  vnodeC : Nat → Maybe Nat
  vnodeC i = headN (unpack (lookupN i Vt))

  bnodeC : Nat → Nat → Nat → Maybe Nat
  bnodeC k a b = find3 k a b (unpack (lookupN (key3 k a b) Bt))

  rnodeC : Nat → Nat → Maybe Nat
  rnodeC a b = find2 a b (unpack (lookupN (key2 a b) Ct))

  open CaTTExp.Dag.ExSem RofC XofC vnodeC v0n public
  module U  = CaTTExp.Dag.Unfold RofC
  module UQ = CaTTExp.Dag.Unfold QofC
  module D  = CaTTExp.Dag.ConeD RofC XofC vnodeC bnodeC rnodeC v0n ents split (length Γ)
  open CaTTExp.Dag.TmEq RofC using (ctxL) public
  open CaTTExp.Dag.QEq QofC RofC using (qeqCOK) public

  okDI : Nat → Maybe Item → Bool
  okDI k (just it) = decItem k it
  okDI k nothing   = true

  okXI : Nat → Maybe XNode → Bool
  okXI n (just nd) = okNode n nd
  okXI n nothing   = true

  decOK qdecOK nodesOK v0OK : Bool
  decOK   = allN (λ k x → okDI k (itemOf x)) Rt
  qdecOK  = allN (λ k x → okDI k (itemOf x)) Qt
  nodesOK = allN (λ n x → okXI n (nodeOf x)) Xt
  v0OK    = isX (itOf v0n) (xv 0)

  ----------------------------------------------------------------------
  -- Deciding Tele (ΓD stands for Γ), with proofs.

  repV : ∀ N m i (mi : Maybe XIt) → itOf m ≡ mi → Maybe (Rep N m (v i))
  repV N m i (just (xv j)) e with j ==ℕ i in ej | i <ℕ N in ei
  ... | true | true =
    just (rv (trans e (cong (λ z → just (xv z)) (==ℕ-sound j i (subst T (sym ej) tt))))
             (subst T (sym ei) tt))
  ... | _    | _    = nothing
  repV N m i _ e = nothing

  rbnM : ∀ {N m k a b ea eb} → itOf m ≡ just (xbn k a b) →
         Maybe (Rep N a ea) → Maybe (Rep N b eb) → Maybe (Rep N m (bn k ea eb))
  rbnM e (just ra) (just rb) = just (rbn e ra rb)
  rbnM e _         _         = nothing

  mutual
    repD : ∀ N m e → Maybe (Rep N m e)
    repD N m (v i)        = repV N m i (itOf m) refl
    repD N m (bn k ea eb) = repBn N m k ea eb (itOf m) refl
    repD N m _            = nothing

    repBn : ∀ N m k ea eb (mi : Maybe XIt) → itOf m ≡ mi → Maybe (Rep N m (bn k ea eb))
    repBn N m k ea eb (just (xbn k' a b)) e with k' ==ℕ k in ek
    ... | true  = rbnM (trans e (cong (λ z → just (xbn z a b)) (==ℕ-sound k' k (subst T (sym ek) tt))))
                       (repD N a ea) (repD N b eb)
    ... | false = nothing
    repBn N m k ea eb _ e = nothing

  thomM : ∀ {N A A' s s' t t'} → Maybe (RepTy N A A') → Maybe (Rep N s s') → Maybe (Rep N t t') →
          Maybe (RepTy N (dhom A s t) (hom A' s' t'))
  thomM (just r) (just rs) (just rt) = just (thom r rs rt)
  thomM _        _         _         = nothing

  repTyD : ∀ N D A → Maybe (RepTy N D A)
  repTyD N dob          ob            = just tob
  repTyD N (dhom D s t) (hom A s' t') = thomM (repTyD N D A) (repD N s s') (repD N t t')
  repTyD N _            _             = nothing

  module Tl (dec : U.Decreasing) (ok : AllOK) (v0 : itOf v0n ≡ just (xv 0)) where
    open CaTTExp.Dag.ConeSim RofC XofC vnodeC bnodeC rnodeC v0n ents split Γ dec ok v0 public
      using (Tele; []t; _∷t_; cone-sim)

  ----------------------------------------------------------------------
  -- The term-table context g lists the given types (by ids).

  chainD : ∀ (f g : Nat) (mi : Maybe Item) → RofC g ≡ mi → ∀ L →
           Maybe (U.Decreasing → U.⟦ g ⟧c ≡ ctxL L)
  chainD f g (just E) e [] = just (λ dec → U.Irr.⟦⟧c-E dec e)
  chainD (suc f) g (just (S c A)) e (B ∷ Bs) with A ==R B in eA | chainD f c (RofC c) refl Bs
  ... | true | just h =
    just (λ dec → trans (U.Irr.⟦⟧c-S dec e)
                        (cong₂ _▸_ (h dec) (cong U.⟦_⟧ty (==R-sound A B (subst T (sym eA) tt)))))
  ... | _    | _      = nothing
  chainD f g _ e L = nothing

  qfuel : Nat
  qfuel = big

module Check (Rt Xt Vt Bt Ct Qt : NatMap) (ents : List Entry) (v0n : Nat)
             (split : Bool) (Γ : ExCtx) (ΓD : List DTy) (g qg : Nat) where
  open Tables Rt Xt Vt Bt Ct Qt ents v0n split Γ

  -- Tele, decided without the table hypotheses (Tele does not use them;
  -- it is instantiated with any proofs to name it).
  mutual
    teleGo : ∀ N Ds As → Maybe (∀ dec ok v0 → Tl.Tele dec ok v0 N Ds As)
    teleGo N []       []       = just (λ dec ok v0 → Tl.[]t)
    teleGo N (D ∷ Ds) (A ∷ As) = teleK (repTyD N D A) (teleGo (suc N) Ds As)
    teleGo N _        _        = nothing

    teleK : ∀ {N D A Ds As} → Maybe (RepTy N D A) → Maybe (∀ dec ok v0 → Tl.Tele dec ok v0 (suc N) Ds As) →
            Maybe (∀ dec ok v0 → Tl.Tele dec ok v0 N (D ∷ Ds) (A ∷ As))
    teleK (just r) (just t) = just (λ dec ok v0 → Tl._∷t_ r (t dec ok v0))
    teleK _        _        = nothing

  resOK : Out (List DTy) → Bool
  resOK (ret KD) = is-just (chainD (suc g) g (RofC g) refl (D.revR (map evR KD) []))
  resOK _        = false

  allOK : Bool
  allOK = decOK ∧ (qdecOK ∧ (nodesOK ∧ (v0OK ∧ (is-just (teleGo 0 ΓD Γ) ∧
          (resOK (D.coneO ΓD) ∧ qeqCOK qfuel qg g)))))

  private
    resOK-ret : ∀ o → T (resOK o) → Σ (List DTy) (λ KD → o ≡ ret KD)
    resOK-ret (ret KD) _ = KD , refl

  module _ (p : T allOK) where
    private
      p₁ = ∧-snd {decOK} p
      p₂ = ∧-snd {qdecOK} p₁
      p₃ = ∧-snd {nodesOK} p₂
      p₄ = ∧-snd {v0OK} p₃
      p₅ = ∧-snd {is-just (teleGo 0 ΓD Γ)} p₄
      p₆ = ∧-snd {resOK (D.coneO ΓD)} p₅

      dec : U.Decreasing
      dec k it e = found-ok itemOf okDI (λ _ → tt) Rt (∧-fst p) k e

      decQ : UQ.Decreasing
      decQ k it e = found-ok itemOf okDI (λ _ → tt) Qt (∧-fst p₁) k e

      ok : AllOK
      ok n nd e = found-ok nodeOf okXI (λ _ → tt) Xt (∧-fst p₂) n e

      v0 : itOf v0n ≡ just (xv 0)
      v0 = isX-sound (itOf v0n) (xv 0) (∧-fst p₃)

      tele : Tl.Tele dec ok v0 0 ΓD Γ
      tele = fromJ (teleGo 0 ΓD Γ) (∧-fst p₄) dec ok v0

      run = resOK-ret (D.coneO ΓD) (∧-fst p₅)
      KD = fst run

      sim = Tl.cone-sim dec ok v0 tele (snd run)

      chain : U.⟦ g ⟧c ≡ ctxL (D.revR (map evR KD) [])
      chain = fromJ (chainD (suc g) g (RofC g) refl (D.revR (map evR KD) []))
                    (subst (λ o → T (resOK o)) (snd run) (∧-fst p₅)) dec

      qeq : UQ.⟦ qg ⟧c ≡ U.⟦ g ⟧c
      qeq = CaTTExp.Dag.QEq.Sound.qeqCOK-sound QofC RofC decQ dec qfuel qg g p₆

    -- What an accepted run proves.
    cone-run : Σ ExCtx (λ K →
                 (ConeGenS.coneO split (fillCore (CaTTExp.Dag.RCTab.rcTab RofC ents orRC rc1)) eqCore Γ ≡ ret K) ×
                 (evCtx K ≡ UQ.⟦ qg ⟧c))
    cone-run = fst sim , (fst (snd sim) , trans (snd (snd (snd sim))) (trans (sym chain) (sym qeq)))

------------------------------------------------------------------------
-- The same run with no query table: the result is compared with the
-- term-table context g itself (used by Dag.ConeOracle.soundConeSelf,
-- where g carries its own typing claims). Decreasing is a hypothesis
-- here, since the caller's table check (Dag.Run.tablesOK) gives it.

module Self (Rt Xt Vt Bt Ct : NatMap) (ents : List Entry) (v0n : Nat)
            (split : Bool) (Γ : ExCtx) (ΓD : List DTy) (g : Nat) where
  open Tables Rt Xt Vt Bt Ct Rt ents v0n split Γ
  open Check Rt Xt Vt Bt Ct Rt ents v0n split Γ ΓD g g using (teleGo; resOK)

  allOKS : Bool
  allOKS = nodesOK ∧ (v0OK ∧ (is-just (teleGo 0 ΓD Γ) ∧ resOK (D.coneO ΓD)))

  private
    resOK-ret : ∀ o → T (resOK o) → Σ (List DTy) (λ KD → o ≡ ret KD)
    resOK-ret (ret KD) _ = KD , refl

  module _ (dec : U.Decreasing) (p : T allOKS) where
    private
      p₁ = ∧-snd {nodesOK} p
      p₂ = ∧-snd {v0OK} p₁

      ok : AllOK
      ok n nd e = found-ok nodeOf okXI (λ _ → tt) Xt (∧-fst p) n e

      v0 : itOf v0n ≡ just (xv 0)
      v0 = isX-sound (itOf v0n) (xv 0) (∧-fst p₁)

      tele : Tl.Tele dec ok v0 0 ΓD Γ
      tele = fromJ (teleGo 0 ΓD Γ) (∧-fst p₂) dec ok v0

      run = resOK-ret (D.coneO ΓD) (∧-snd {is-just (teleGo 0 ΓD Γ)} p₂)
      KD = fst run

      sim = Tl.cone-sim dec ok v0 tele (snd run)

      chain : U.⟦ g ⟧c ≡ ctxL (D.revR (map evR KD) [])
      chain = fromJ (chainD (suc g) g (RofC g) refl (D.revR (map evR KD) []))
                    (subst (λ o → T (resOK o)) (snd run) (∧-snd {is-just (teleGo 0 ΓD Γ)} p₂)) dec

    cone-self : Σ ExCtx (λ K →
                  (ConeGenS.coneO split (fillCore (CaTTExp.Dag.RCTab.rcTab RofC ents orRC rc1)) eqCore Γ ≡ ret K) ×
                  (evCtx K ≡ U.⟦ g ⟧c))
    cone-self = fst sim , (fst (snd sim) , trans (snd (snd (snd sim))) (sym chain))

------------------------------------------------------------------------
-- Entry point for generated modules.

runCone : (rs xs vs bs cs qs es : List String) (v0n : Nat) (split : Bool) (Γ : ExCtx)
          (gs : List String) (g qg : Nat) → Bool
runCone rs xs vs bs cs qs es v0n split Γ gs g qg =
  go (natmap (nums rs)) (natmap (nums xs)) (natmap (nums vs)) (natmap (nums bs))
     (natmap (nums cs)) (natmap (nums qs)) (entriesOf es) (dtysOf gs)
  where
  go : NatMap → NatMap → NatMap → NatMap → NatMap → NatMap → List Entry → List DTy → Bool
  go Rt Xt Vt Bt Ct Qt ents ΓD = Check.allOK Rt Xt Vt Bt Ct Qt ents v0n split Γ ΓD g qg

-- The oracle: rcTab of the decoded entries over the decoded term
-- table, then rc1.
oracleOf : List String → List String → RC
oracleOf rs es = CaTTExp.Dag.RCTab.rcTab (λ k → itemOf (lookupN k (natmap (nums rs)))) (entriesOf es) orRC rc1

-- An accepted run: the cone construction, with that oracle, returns a
-- context whose evaluation is the query context.
coneCertified : ∀ (rs xs vs bs cs qs es : List String) v0n split Γ gs g qg →
                runCone rs xs vs bs cs qs es v0n split Γ gs g qg ≡ true →
                Σ ExCtx (λ K →
                  (ConeGenS.coneO split (fillCore (oracleOf rs es)) eqCore Γ ≡ ret K) ×
                  (evCtx K ≡ queryCtxOf qs qg))
coneCertified rs xs vs bs cs qs es v0n split Γ gs g qg acc =
  Check.cone-run (natmap (nums rs)) (natmap (nums xs)) (natmap (nums vs)) (natmap (nums bs))
    (natmap (nums cs)) (natmap (nums qs)) (entriesOf es) v0n split Γ (dtysOf gs) g qg (true-T acc)

-- With a context certificate for the same query table
-- (Dag.Sound.certifiedCtxQ): the context the construction returns
-- evaluates to a well-formed context.
wellFormed : ∀ (rs xs vs bs cs qs es : List String) v0n split Γ gs g qg →
             runCone rs xs vs bs cs qs es v0n split Γ gs g qg ≡ true →
             queryCtxOf qs qg ⊢ctx →
             Σ ExCtx (λ K →
               (ConeGenS.coneO split (fillCore (oracleOf rs es)) eqCore Γ ≡ ret K) ×
               (evCtx K ⊢ctx))
wellFormed rs xs vs bs cs qs es v0n split Γ gs g qg acc wf
  with coneCertified rs xs vs bs cs qs es v0n split Γ gs g qg acc
... | K , (eK , eC) = K , (eK , subst _⊢ctx (sym eC) wf)
