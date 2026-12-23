# Check of Lemma S in `u-coprod-and-set-grpd-terms.md` (PR 2636)

*2026-12-23, thread "Derive groupoid marks from the core", at the coordinator's request. Independent reading of §1 (Lemma S), by hand, argument level. Ledger E32 (1), S74(b). §§2–4 (Lemma D, G0's data, (U-⊔)) were not read here.*

## Verdict

**Lemma S holds.** It is (O-init-g) at k = 1 (`grpd-k-cotensor.md` §6), with Core(X) in the place of T_k and no parameters. Both points the coordinator named come out as the note hopes.

## 1. The point the author left open: does the core's lifting rule read a mix mark?

Yes, it reads one, but it builds that mark itself, so no clause about object data is involved.
- (CORE-uni) (spec §6.9) puts t := m ∘ (h, 1_I) : (W, I ▸ Y ⊗ I). It takes mix(W | I) on t from **(MIX-intro)**, by evidence intro(e).
- The premise of (MIX-intro) asks that each square sq(t; a, b) be `inv`, for generic a : (X, ⟦D¹⟧ ▸ W) and b : (⟦D¹⟧, Y′ ▸ I). That square is the interchanger of h ∘ a with b in Y ⊗ I. It is `inv` by (INV-fac), because h ∘ a is `inv`, and that is exactly (CORE-uni)'s own premise at the generic 1-cell a.
- So the rule uses neither the target clause, nor (CONN), nor any (GLB) restriction. It quantifies over all generic X anyway, so dropping (GLB) from (MIX-intro), as planned, changes nothing here.
- In Lemma S step 1, the premise at W := K^{k_j} is met as follows:
  1. the components of a generic 1-cell into K^{k_j} are last-gap cells into K = Core(X), so they are `inv` by use_1 with the datum of (CORE-grpd);
  2. by (LAM-inv) the 1-cell itself is `inv`;
  3. the whisker by o_j ∘ ι^{k_j} keeps it `inv`, by (INV-fac).

  This is evidence, which (CORE-uni) accepts ("bare or by evidence"). At k_j = 0 the source is ⊤, and ⊤ is `grpd_1` by T-lim at the empty diagram.

## 2. No `trunc 0` of the same type

Steps 1–4 use (CORE-uni), (CORE-grpd), (LAM-inv), (INV-fac), INIT-J1, INIT-J2 and the retract lemma. None of them has a `trunc` premise. In detail:
- INIT-J1 into (K, o′) needs only the operations o′_j.
- INIT-J2 needs ι ∘ rec and 1_X to be model morphisms from η to η. The comparison cells of ι ∘ rec are rec's comparisons whiskered by ι, composed with ω_j. All of these are `inv`.
- The retract lemma at k = 1 reads use_1 at Core(X) and (GRPD-intro). Neither mentions truncation.
- (PW) is not needed, since no higher cells of model morphisms are used.

So "set-level" in the title describes ℕ and 2. It is not used as a premise. Lemma S gives `grpd_1` for any parameter-free INIT carrier whose sources are finite products of ⊤ and X, with no truncation assumed.

## 3. Small points

- **L1.** Step 3 should say that INIT-J2 is applied to ι ∘ rec and 1_X as model morphisms η → η, with the comparison cells named as above.
- **L2.** Say that the lemma is (O-init-g) at k = 1 through the core. Then readers know the spec already has it in that form, and the plan's T3 can cite it.
- **L3.** The remark "if it reads a mix mark, that mark … ports to evidence or to ≡" can be replaced by §1 above: the mark is intro(e), already evidence.

## Items

| Item | Owner |
|---|---|
| L1–L3 (wording) | "Check kernel derivations and research answers" |
| §§2–4 of the note (Lemma D, G0's data, (U-⊔)): not read here | the coordinator assigns a reader |
