------------------------------------------------------------------------
-- The oracle of a cone run is a sound RC oracle (open-issues G6, the
-- oracle caveat).
--
-- CaTTExp.Dag.ConeRun proves that ConeRCS, with the oracle
-- oracleOf rs es = rcTab R ents orRC rc1 decoded from the strings,
-- returns a context K. That theorem holds for whatever the strings
-- decode to. This module adds what makes the oracle a correct one:
--
--   SoundRC rc: whenever rc answers a query (Δ, A, t, u) with t and u
--   typed at A in Δ, the answer w is typed at t → u (arr A t u) in Δ.
--
--   rc1-sound    : SoundRC rc1 (the graph filler, GraphFillerTotal.total)
--   orRC-sound   : SoundRC r₁ → SoundRC r₂ → SoundRC (r₁ orRC r₂)
--   rcTab-sound  : for a term table with typing claims that the DAG
--                  checker accepts (Dag.Run.tablesOK), and entries whose
--                  answers carry an accepted claim of type arr B s r in
--                  their context (entsOK), SoundRC (rcTab ents);
--                  entriesTyped: each entry is typed (no hypotheses on
--                  the query terms needed).
--   oracleSound  : the end-to-end statement on strings: if runOracle
--                  accepts, then SoundRC (oracleOf rs es).
--   tableTyped   : and every entry, unfolded, is a typed answer to its
--                  query (a certificate for an answer table on its own,
--                  e.g. one the descent computed: tools/rc_cert.py).
--   soundCone    : joins oracleSound with ConeRun.wellFormed: there is
--                  a sound RC oracle with which ConeRCS returns a
--                  well-formed context.
--   soundConeSelf: the same conclusion from one boolean (runSound) over
--                  one item table, with no query table and no separate
--                  context certificate (the final context is the table
--                  context g, which carries its own typing claims).
--
-- The claims strings js and fs are certificate data for the same item
-- table rs that the cone run uses (they are untrusted, like everything
-- else the generator writes).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Cones
open import CaTTExp.ConeRC
open import Agda.Builtin.String using (String)
open import CaTTExp.GraphFillerTotal using (path; fill₁; total)
open import CaTTExp.Derived using (tm-ty)
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.NatMap
open import CaTTExp.Dag.Trie using (Trie)
open import CaTTExp.Dag.ExTable using (Entry; entry)
open import CaTTExp.Dag.Run using (nums; natmap; claims; itemOf; Rof; Jof; Fof; tablesOK; queryCtxOf)
open import CaTTExp.Dag.Sound using (module Concrete; module Generic)
open import CaTTExp.Dag.Lemmas using (true-T; just-inj)
open import CaTTExp.Dag.ConeRun using (oracleOf; entriesOf; dtysOf; runCone; wellFormed; module Self)
open import CaTTExp.Dag.ExTable using (DTy)
import CaTTExp.Dag.RCTab
import CaTTExp.Dag.Unfold
import CaTTExp.Dag.Check

module CaTTExp.Dag.ConeOracle where

SoundRC : RC → Set
SoundRC rc = ∀ {Δ A t u w} → Δ ⊢tm t ∶ A → Δ ⊢tm u ∶ A → rc Δ A t u ≡ just w →
             Δ ⊢tm w ∶ arr A t u

------------------------------------------------------------------------
-- Combining oracles

orRC-sound : ∀ {r₁ r₂} → SoundRC r₁ → SoundRC r₂ → SoundRC (r₁ orRC r₂)
orRC-sound {r₁} {r₂} h₁ h₂ {Δ} {A} {t} {u} dt du e with r₁ Δ A t u in eq
... | just w′ = subst (λ x → Δ ⊢tm x ∶ arr A t u) (just-inj e) (h₁ dt du eq)
... | nothing = h₂ dt du e

------------------------------------------------------------------------
-- RC(1): the graph filler

private
  obj-var : ∀ {Δ b} → Δ ⊢tm b ∶ ⋆ → Σ Nat (λ c → b ≡ var c)
  obj-var {b = var i}       _  = i , refl
  obj-var {b = coh Θ₀ C₀ σ₀}   ()
  obj-var {b = cst k}       _  = ⊥-elim k

  eqList-sound : ∀ xs ys → T (eqList xs ys) → xs ≡ ys
  eqList-sound []       []       _ = refl
  eqList-sound (x ∷ xs) (y ∷ ys) p =
    cong₂ _∷_ (==ℕ-sound x y (∧-fst p)) (eqList-sound xs ys (∧-snd {x ==ℕ y} p))
  eqList-sound []       (_ ∷ _)  ()
  eqList-sound (_ ∷ _)  []       ()

  tgt-obj : ∀ {Δ a b t} → Δ ⊢tm t ∶ arr ⋆ a b → Δ ⊢tm b ∶ ⋆
  tgt-obj dt with tm-ty dt
  ... | arr-wf _ db = db

rc1-sound : SoundRC rc1
rc1-sound {Δ} {⋆}                          dt du ()
rc1-sound {Δ} {arr (arr B x y) s r}        dt du ()
rc1-sound {Δ} {arr ⋆ (coh Θ₀ C₀ σ₀) b}        dt du ()
rc1-sound {Δ} {arr ⋆ (cst k) b}            dt du ()
rc1-sound {Δ} {arr ⋆ (var a) b} {t} {u} {w} dt du e with obj-var (tgt-obj dt)
... | c , refl with eqList (path t) (path u) in ep
...   | true  = subst (λ x → Δ ⊢tm x ∶ arr (arr ⋆ (var a) (var c)) t u) (just-inj e)
                  (total dt du (eqList-sound (path t) (path u) (true-T ep)))
...   | false with e
...     | ()

------------------------------------------------------------------------
-- An answer table whose entries carry accepted typing claims

module Tab (K : Nat) (Rt : NatMap) (Jt : Trie NatMap) (Ft : NatMap) where
  private
    R = Rof K Rt Jt Ft
    J = Jof K Rt Jt Ft
    F = Fof K Rt Jt Ft
  open CaTTExp.Dag.Unfold R
  open CaTTExp.Dag.RCTab R using (rcTab)
  open CaTTExp.Dag.Check K R J F using (isCtx; eqRM)
  open Generic K R J F using (eqRM-sound)

  entsOK : List Entry → Bool
  entsOK []                       = true
  entsOK (entry g B s r n ∷ es) = (isCtx (R g) ∧ eqRM (J g n) (arrᵣ B s r)) ∧ entsOK es

  rcTab-sound : T (tablesOK K Rt Jt Ft) → ∀ es → T (entsOK es) → SoundRC (rcTab es)
  rcTab-sound ok [] p dt du ()
  rcTab-sound ok (entry g B s r n ∷ es) p {Δ} {A} {t} {u} {w} dt du e
    with (Δ ==Ctx ⟦ g ⟧c) ∧ ((A ==Ty ⟦ B ⟧ty) ∧ ((t ==Tm ⟦ s ⟧) ∧ (u ==Tm ⟦ r ⟧))) in eq
  ... | false = rcTab-sound ok es (∧-snd {isCtx (R g) ∧ eqRM (J g n) (arrᵣ B s r)} p) dt du e
  ... | true  =
    subst (λ x → Δ ⊢tm x ∶ arr A t u) (just-inj e)
      (subst₄ (λ Γ X a b → Γ ⊢tm ⟦ n ⟧ ∶ arr X a b) (sym eΔ) (sym eA) (sym et) (sym eu)
        (snd (Concrete.root-sound K Rt Jt Ft ok g n (arrᵣ B s r) cg ej)))
    where
    q  = true-T eq
    p₀ = ∧-fst p
    cg : T (isCtx (R g))
    cg = ∧-fst p₀
    ej : J g n ≡ just (arrᵣ B s r)
    ej = eqRM-sound (J g n) (arrᵣ B s r) (∧-snd {isCtx (R g)} p₀)
    q₁ = ∧-snd {Δ ==Ctx ⟦ g ⟧c} q
    q₂ = ∧-snd {A ==Ty ⟦ B ⟧ty} q₁
    eΔ : Δ ≡ ⟦ g ⟧c
    eΔ = ==Ctx-sound Δ ⟦ g ⟧c (∧-fst q)
    eA : A ≡ ⟦ B ⟧ty
    eA = ==Ty-sound A ⟦ B ⟧ty (∧-fst q₁)
    et : t ≡ ⟦ s ⟧
    et = ==Tm-sound t ⟦ s ⟧ (∧-fst q₂)
    eu : u ≡ ⟦ r ⟧
    eu = ==Tm-sound u ⟦ r ⟧ (∧-snd {t ==Tm ⟦ s ⟧} q₂)
    subst₄ : ∀ {X Y Z W : Set} (P : X → Y → Z → W → Set) {x x′ y y′ z z′ v v′} →
             x ≡ x′ → y ≡ y′ → z ≡ z′ → v ≡ v′ → P x y z v → P x′ y′ z′ v′
    subst₄ P refl refl refl refl h = h

  -- Every entry, read in ordinary syntax, is a typed answer to its query.
  EntryTyped : Entry → Set
  EntryTyped (entry g B s r n) = ⟦ g ⟧c ⊢tm ⟦ n ⟧ ∶ arr ⟦ B ⟧ty ⟦ s ⟧ ⟦ r ⟧

  AllE : (Entry → Set) → List Entry → Set
  AllE P []       = ⊤
  AllE P (e ∷ es) = P e × AllE P es

  entriesTyped : T (tablesOK K Rt Jt Ft) → ∀ es → T (entsOK es) → AllE EntryTyped es
  entriesTyped ok []                       p = tt
  entriesTyped ok (entry g B s r n ∷ es) p =
    snd (Concrete.root-sound K Rt Jt Ft ok g n (arrᵣ B s r) (∧-fst p₀)
           (eqRM-sound (J g n) (arrᵣ B s r) (∧-snd {isCtx (R g)} p₀))) ,
    entriesTyped ok es (∧-snd {isCtx (R g) ∧ eqRM (J g n) (arrᵣ B s r)} p)
    where p₀ = ∧-fst p

------------------------------------------------------------------------
-- On strings

runOracle : Nat → (rs js fs es : List String) → Bool
runOracle K rs js fs es = go (natmap (nums rs)) (claims (nums js)) (natmap (nums fs))
  where
  go : NatMap → Trie NatMap → NatMap → Bool
  go Rt Jt Ft = tablesOK K Rt Jt Ft ∧ Tab.entsOK K Rt Jt Ft (entriesOf es)

oracleSound : ∀ K (rs js fs es : List String) → runOracle K rs js fs es ≡ true →
              SoundRC (oracleOf rs es)
oracleSound K rs js fs es acc =
  orRC-sound (Tab.rcTab-sound K Rt Jt Ft (∧-fst p) (entriesOf es)
               (∧-snd {tablesOK K Rt Jt Ft} p))
             rc1-sound
  where
  Rt = natmap (nums rs)
  Jt = claims (nums js)
  Ft = natmap (nums fs)
  p  = true-T acc

-- Every entry of an accepted table is a typed answer to its query.
tableTyped : ∀ K (rs js fs es : List String) → runOracle K rs js fs es ≡ true →
             Tab.AllE K (natmap (nums rs)) (claims (nums js)) (natmap (nums fs))
               (Tab.EntryTyped K (natmap (nums rs)) (claims (nums js)) (natmap (nums fs)))
               (entriesOf es)
tableTyped K rs js fs es acc =
  Tab.entriesTyped K Rt Jt Ft (∧-fst p) (entriesOf es) (∧-snd {tablesOK K Rt Jt Ft} p)
  where
  Rt = natmap (nums rs)
  Jt = claims (nums js)
  Ft = natmap (nums fs)
  p  = true-T acc

-- The whole statement: a sound oracle (the witness is oracleOf rs es,
-- so oracleSound and wellFormed give the explicit version) with which the cone construction
-- returns a well-formed context.
soundCone : ∀ K (rs js fs xs vs bs cs qs es : List String) v0n split Γ gs g qg →
            runOracle K rs js fs es ≡ true →
            runCone rs xs vs bs cs qs es v0n split Γ gs g qg ≡ true →
            queryCtxOf qs qg ⊢ctx →
            Σ RC (λ rc → SoundRC rc × Σ ExCtx (λ K′ →
              (ConeGenS.coneO split (fillCore rc) eqCore Γ ≡ ret K′) × (evCtx K′ ⊢ctx)))
soundCone K rs js fs xs vs bs cs qs es v0n split Γ gs g qg okO okC wf =
  oracleOf rs es , (oracleSound K rs js fs es okO , wellFormed rs xs vs bs cs qs es v0n split Γ gs g qg okC wf)

------------------------------------------------------------------------
-- One self-contained check (G6(b)): the cone run, the oracle and the
-- final context, all over one item table with typing claims, decoded
-- once. No query table and no separate context certificate: the run's
-- final context is the table context g (ConeRun.Self), and g carries
-- its own claims.

runSound : Nat → (rs js fs xs vs bs cs es gs : List String) (v0n : Nat) (split : Bool)
           (Γ : ExCtx) (g : Nat) → Bool
runSound K rs js fs xs vs bs cs es gs v0n split Γ g =
  go (natmap (nums rs)) (claims (nums js)) (natmap (nums fs)) (natmap (nums xs))
     (natmap (nums vs)) (natmap (nums bs)) (natmap (nums cs)) (entriesOf es) (dtysOf gs)
  where
  go : NatMap → Trie NatMap → NatMap → NatMap → NatMap → NatMap → NatMap →
       List Entry → List DTy → Bool
  go Rt Jt Ft Xt Vt Bt Ct ents ΓD =
    tablesOK K Rt Jt Ft ∧ (Tab.entsOK K Rt Jt Ft ents ∧
      (CaTTExp.Dag.Check.isCtx K (Rof K Rt Jt Ft) (Jof K Rt Jt Ft) (Fof K Rt Jt Ft) (Rof K Rt Jt Ft g) ∧
       Self.allOKS Rt Xt Vt Bt Ct ents v0n split Γ ΓD g))

soundConeSelf : ∀ K (rs js fs xs vs bs cs es gs : List String) v0n split Γ g →
                runSound K rs js fs xs vs bs cs es gs v0n split Γ g ≡ true →
                Σ RC (λ rc → SoundRC rc × Σ ExCtx (λ K′ →
                  (ConeGenS.coneO split (fillCore rc) eqCore Γ ≡ ret K′) × (evCtx K′ ⊢ctx)))
soundConeSelf K rs js fs xs vs bs cs es gs v0n split Γ g acc =
  oracleOf rs es ,
  (orRC-sound (Tab.rcTab-sound K Rt Jt Ft tabs ents (∧-fst p₁)) rc1-sound ,
   (fst run , (fst (snd run) , subst _⊢ctx (sym (snd (snd run))) wg)))
  where
  Rt = natmap (nums rs)
  Jt = claims (nums js)
  Ft = natmap (nums fs)
  ents = entriesOf es
  ΓD = dtysOf gs
  R = Rof K Rt Jt Ft
  isCtx = CaTTExp.Dag.Check.isCtx K R (Jof K Rt Jt Ft) (Fof K Rt Jt Ft)
  p  = true-T acc
  tabs = ∧-fst p
  p₁ = ∧-snd {tablesOK K Rt Jt Ft} p
  p₂ = ∧-snd {Tab.entsOK K Rt Jt Ft ents} p₁
  cg : T (isCtx (R g))
  cg = ∧-fst p₂
  wg = fst (snd (Concrete.sem K Rt Jt Ft tabs g)) cg
  run = Self.cone-self Rt (natmap (nums xs)) (natmap (nums vs)) (natmap (nums bs)) (natmap (nums cs))
          ents v0n split Γ ΓD g (Concrete.dec K Rt Jt Ft tabs) (∧-snd {isCtx (R g)} p₂)
