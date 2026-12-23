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

## 4. §§2–4: Lemma D, G0's data, (U-⊔) [second part, same day, at the coordinator's request]

**Verdict: all three hold, with precisions D1, G1, G2.** Each step is also read below in the form without marks (S101, `kernel-without-marks-rules.md`). There an invertibility is an element of Inv(t) := (c : a ≡ b, d : |c| ≡ t), a fibration structure is an element of a type such as Cocart_T(p), built by (FIB-coind), and (S-conj) is transport by (ind).

### Lemma D (disjointness)

- *Step 1.*
  - The datum over A is 1_A with the identity adjunction. In ≡ form it is an element of Cocart_A(1_A) by (FIB-coind): ℓ := 1, the unit and counit are identities, and the triangle is `coh`. The hom levels are identities again, so the corecursion is guarded and trivial.
  - **D1. The datum over B, ∅ → B, needs ∅ to be strict.** That is, Y → ∅ implies Y ≅ ∅. The comma (∅ ↓ B) and [I, ∅] must be initial before "every component is the map out of ∅" makes sense. This is derivable, and the note should say how. Y ⊗ ∅ ≅ ∅, because ⊗ is closed. So Y × ∅ ≅ ∅ by (×-out): maps out of Y × ∅ are multimaps (Y, ∅ ▸ Z), the mix condition is vacuous, and these are maps out of Y ⊗ ∅. A map f : Y → ∅ makes Y a retract of Y × ∅ by (1, f) and π₁. A retract of an initial object is initial. In ≡ form the retraction cell is the β of the product, by the witness `cmp`.
- *Steps 2–4.* Correct.
  - DESC₀ gives the glued E with an element of Inv for R(E, gp) ≅ e.
  - DESC-univ gives an element of Inv for colim(A, ∅) → E.
  - A ⊔ ∅ ≅ A follows from the two universal properties.
  - Pasting gives A ×_{A⊔B} B ≅ i_b*E ≅ ∅.
  - In ≡ form every "≅" is an element of Inv built by `cmp` or `lift`, composed by comp, and inverted by (ind) (N 3.4). No mark is read.

### §3, G0's data at a `grpd_1` base

At C with datum (s_C, ε_C), which in ≡ form is ε_C : d ∘ s_C ≡ 1, and any p : E → C:
- ℓ(e, f) := 1_e, with unit (1_e, f⁻¹) in the comma.
  - The unit is invertible because f⁻¹ is the inverse of f. In ≡ form, Inv(f) comes from Lemma U (u_C with ε_C) and the inverse from (ind). Correct.
  - This is the homotopy-invariant reading. The lift ends at e, not over c, and the unit, being invertible, makes up the difference. That is what "left adjoint with invertible unit" asks.
- The counit ε := ev ∘ ([I, E] ⊗ m).
  - m is used only as a multimap (I, I ▸ I) through ⊗. So no mix mark and no (CONN) is used. Correct.
  - Its components are images of m's square, which m sends to an identity, so they are `coh`.
  - Its naturality cells at an arrow φ of [I, E]^♮ are the fillers of φ, which are invertible because φ is in the marked cotensor (the witness `lift` of N). So ε is a pseudo transformation, as (CF-1) asks.
- **G1.** "The triangle cells, which are cells of C" is wrong as stated, and the conclusion stands anyway. The triangle εℓ ∘ ℓη ≅ 1 is a cell of [I, E]. Both of its factors are identities: ε at 1_e, and ℓ of the unit, which is degenerate. So it is a coherence (`coh`, in ≡ form refl up to coherence), and C's datum is not needed there. C's datum is used for f⁻¹ and nowhere else at level 0.
- **G2. The element of Cocart_C(p) also needs the hom levels and (CF-wh).**
  - Hom_E(x, y) → Hom_C(px, py) must be a cartesian fibration (CF-hom), and dist-pres must hold.
  - Hom_C(px, py) is `grpd_1`: its datum is C's datum on the hom, by P5.
  - So the dual of the same construction applies there, and so on at every level.
  - The term is therefore a guarded instance of (FIB-coind) whose step is §3's four pieces and their dual. It is still closed in (s_C, ε_C) and p, as the note says. But the checker has to build it as a corecursive term, not as four terms. dist-pres holds because every whisker of a lift by an arrow is again an identity on an identity.

### §4, (U-⊔)

All seven steps are correct.
- Step 1 uses §3 at C = ⊤ for A → ⊤ and B → ⊤, then DESC₀ and DESC-univ over Γ₂, with q = [!, !].
- Step 2 needs Lemma S for 2, through 2 ≃ μ(X; x₀, x₁), and then §3 at 2 with G2.
- Steps 3–4: DESC₁ is full faithfulness on maps of fibrations over the colimit, used in both directions, and DESC₂ with (LIFT-inv) gives the two cancellations. So v is invertible.
- Steps 5–7 are DESC-univ, pullback pasting along ψ_a and ψ_b, and the coproduct's uniqueness on the two legs.

**The note's correction to the plan is right.** (DESC₁) at (W, f) over A ⊔ B would need f to be cocartesian over a base that is not a groupoid, and an arbitrary f is not.

In ≡ form:
- the descent rules' comparisons are elements of Inv with the witness `cmp`;
- v's invertibility is data: v′ and the two DESC₂ cells, so the witness `data`;
- k's invertibility is the transport of c ∘ (φ_a ⊔ φ_b)'s element along the uniqueness cell, by (ind).

**What the checker builds over ⊤ ⊔ ⊤.**
- The element of Cocart_2(g) for g : W → 2 is the corecursive term of G2 at C = 2.
- It needs 2's `grpd_1` datum. That datum is Lemma S's retract datum, transported along 2 ≃ μ(X; x₀, x₁), so it is a closed term in Core_def(μ), its (CORE-uni) lifts and INIT-J2.
- Nothing in it is a mark or a clause about object data.

| Item | Owner |
|---|---|
| D1 (∅ strict, derivation to add), G1, G2 (the hom levels in the cocart term), wording | "Check kernel derivations and research answers" |
| The corecursive Cocart term of G2, in the checker | "Build a runnable kernel checker and dogfood proofs" |
