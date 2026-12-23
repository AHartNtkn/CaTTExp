# What survives without the fibration types

*2026-12-23, ledger E28, E32. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **checked** (`reviews/without-fibration-types-s3-check-2026-12-23.md`, `reviews/without-fibration-types-check-2026-12-23.md`), with their points applied. It concerns the kernel after the removal of Cocart, Cart, Dist, DistPres, CC, (proj), (inst), (fib), (FIB-tr), (tr-mark), (tr-lift), (DESC₀), (DESC_{k+1}) and (DESC-univ). The first split below is computed from `derived-rules.toml`. The second comes from one model.*

## 0. Outcome

1. The calculus of invertible cells, chapter 8's rows, (MIX-intro), and the maps into Core survive.
2. Everything else in the table of derived rules loses its proof. It falls into two groups:
   - **true in every model of the kind in §3.** A finite notion of transport and descent could give it back;
   - **false in the model of §3.** No rule about fibrations gives it back, if that rule holds in that model. It needs a rule that tests something at a generic point.
3. **(W) is not derivable from the remaining rules without (G-abs) and without (wh)**, by the same model. (wh) fails there too: for f : ∅ → B, F_f is all of B. So the question of `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md` is answered in house for the new kernel, and the prompt is withdrawn. It also described rules that are leaving.
4. (G-abs) can still be replaced by the operation (wh) of `g-abs-uses.md` §9. Every use of (G-abs) that keeps a proof is served by it (§4).

## 1. What keeps its proof

| Group | Results |
|---|---|
| Invertible cells | (S-conj), also for cylinders, (DES), (DES-inv), (COMP), (INV-fac), (INV-obj), (OP-inv), (CYL-ind), pseudo cells |
| Chapter 8 | (×-out), the unit row, the shape-pair row, marked evaluation, transport between gaps, (a′), (SLOT-coh⊗), (cut), (MIX-intro) |
| BREP | (BREP-label) |
| Object data | (GRPD-intro), (GRPD-intro-rel), use_k at the last gap |
| Core | (CORE-uni), (CORE-cons), (CORE-η). **Not** (CORE-tail) and (CORE-grpd) |
| Groupoids | the source clause with the groupoid on the left; Lemma A1, and with it the source clause on the right, **by (G-abs), or by (wh)** |
| Points | the equivalence of (W) and (wh); the reductions of (W) to loop objects; (T) from (W), that is, (T-hom-pt) for groupoids |

These use only the calculus of ≡, limits, residuals, FULL at Inv tests, and (G-abs) or (wh).

## 2. What loses its proof

| Result | Why | In the model of §3 |
|---|---|---|
| homs of a suspension; **(CORE-tail), (CORE-grpd)** | (FIB-tr), DESC₀ | true |
| DJ-cocart_L, DJ-sec, DJ-uni | certificates, (tr-lift) | true, once they can be stated |
| Lemmas D⁺, D⁻ | DESC₀, (INV-pt) | true, once they can be stated |
| use_k at every gap for k ≥ 2; the target clause | (EQ-pt), D^± | true |
| the k-cores T_k for k ≥ 2; (O-colim), (O-init-g), (T-init), (O-pd) | (EQ-pt), D^±, (LOC-fib), descent | true |
| universal coproducts (U-⊔), (DESC-tr), (LOC-fib) | descent. (U-⊔) survives along product projections, by residuals and (C1′) | true |
| **(EQ-pt), (INV-pt), Lemma GM** in its general proof | (tr-lift), (tr-cc), descent | **false** |
| **cells over a groupoid** (`g-abs-uses.md` §5) and the derived (GLB) | certificates, (tr-cc) | **false** |
| **Theorem C, C°** (components at points) | (EQ-pt) | **false** |
| **(T-hom-pt)** for a general C | D^±, (INV-pt) | **false** |

*In the note `g-abs-fixed-marks.md` (the researchers' answer):* §§2–5, 7 and 8 use D^±, (EQ-pt), cell detection or universal coproducts. §6 uses (EQ-pt) and cell detection. So all of them are now relative to those rules. Their statements about (G-abs) in the old kernel stay correct.

*`inner-gap-without-globes.md` §4.1, `eq-pt-derivation.md`, `localisation-from-descent.md`, `k-core-theorem.md`, `k-core-inputs.md`, `derive-connections.md`:* proofs in the old kernel. The last one was read and not proved (`reviews/derive-connections-check-2026-12-23.md`), and I agree with that reading: a residual by a trailing input does not keep cartesian fibrations. I withdraw its theorem.

## 3. A model without tests at points

*The model.* Take 𝒦 := Fun({0 → 1}, Cat_ω): an object is a functor X₀ → X₁. Limits, colimits, ⊗, residuals and initial models are computed as in the ω-categories of an ∞-topos, here Fun({0 → 1}, Spaces). ⊤ is ⊤ → ⊤, so a point of X is a point of X₀. Read contexts as spaces of data, and a variable x : ⊤ → L as ranging over the points of L₀.

*FULL holds.* Let S be a set of points of L₀ closed under paths. Let F be the full subcategory of L₀ on S, mapping to L₁, that is, F := (S → L₁). It is full in L on all cells. A map h : W → L lifts to F iff the points of W₀ land in S. A point of F is a point in S. These are (FULL-form), (FULL-pr), (FULL-uni) and (FULL-lift).

*The other remaining rules.* (coh), (SLOT-coh), BREP, (A1), (C1′), (CONN) and the rules for ≡ are statements about all objects, and they hold in the ω-categories of every ∞-topos, to the extent assumed in `primitive-rules.md` §4. (G-abs) is excluded: see below.

*One weak reading.* A former that contains FULL sees only the points of X₀. `linv_p` is of this kind, so (∅ → I) carries `linv_2`. "True" for (T-init) with free sorts that carry `linv_p` means true with this reading.

*What fails.* Let B := (∅ → ⊤). It has no points, so every statement at a generic point of B holds vacuously.
- (W): ∅ → B is a map of groupoids, its fibre at every point of B is contractible, and it is not invertible. So Lemma GM and (EQ-pt) fail too: this map is monic and fully faithful, and every point of B lifts.
- (INV-pt), cells over a groupoid, (GLB), Theorem C: a cell between maps B → Z is a cell of Z₁. It is invertible at every point of B, and at every ΣA → B, and it need not be invertible.
- (T-hom-pt): (∅ → S²) has no points, and it is not 1-truncated.
- (G-abs): a section over B is not given by its values at points.

*Consequences.*
- None of these follows from the remaining rules without (G-abs).
- Fibrations and their descent, stated without tests at points, hold in this model. **So no finite definition of transport alone gives these results back.** They came from one clause: `dist` is tested at generic points.

*What it does not show.* It does not separate the statements marked "true". Whether those can be derived from the remaining rules is open.

## 4. (G-abs) and (wh) after the removal

*(wh) in the general form* (`reviews/g-abs-uses-s9-wh-check-2026-12-23.md`, strengthening): B is a groupoid, P is arbitrary, f : P → B. Over F_f, the points with contractible fibre, f is invertible.

*Lemma GM from (wh).* Let m : M → U be monic, U a groupoid, and let a generic point u lift. The fibre M_u is monic over ⊤ and has a point, so it is contractible. By (wh), m is invertible. ∎ This does not use transport or descent.

*Lemma A1 from (wh).* As in `g-abs-uses.md` §3: the degeneracy D_{j−1}C → D_jC is monic (`collage-rule.md` §5, Proposition 3, step 2, which uses only the calculus of invertible cells), D_jC is a groupoid by the last gap, and a generic point lifts.

So (wh) replaces (G-abs) in everything that keeps a proof. What (G-abs) gives beyond it is data at a generic point, which no derivation uses.

## 5. Open questions, in plain terms

*O2–O4 have a proposed answer:* `core-and-points-operations.md`.

| Question | Behaviour we want back | Owner |
|---|---|---|
| O1. A finite notion of transport and descent | the "true" rows of §2, first (CORE-tail) and (CORE-grpd): the core of an object is a groupoid | "Settle the kernel mark judgment" |
| O2. Is Core(Y) a groupoid by the remaining rules? | as above, without fibrations. Only the homs of a suspension ΣY between its two poles are needed | this thread |
| O3. Which test at points should the kernel have? | (EQ-pt), (INV-pt) and (T-hom-pt). Both (wh) and (EQ-pt) are finite: they speak of one map and FULL. (EQ-pt) gives (INV-pt), by `collage-rule.md` Proposition 3, whose proof uses no transport. Together, (wh) and (EQ-pt) do not visibly give cells over a groupoid | this thread |
| O4. Does (EQ-pt) give (wh), or the other way round? | one rule in place of two | this thread |
