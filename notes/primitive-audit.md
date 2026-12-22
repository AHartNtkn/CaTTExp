# Audit: kernel primitives that standard definitions could replace (ledger S78)

*Thread "Audit kernel primitives for missed definitions", 2026-12-16. Anthony, after S74: "I am surprised the truncation definition was missed. How was that possible, and was there anything else that obvious?"*

Markers: **[proved here]**, **[sketch]**, **[cited]**, **[conj]** as in `universe-free-principles.md`.

## 0. Answer

- **How truncation was missed (§1).** `trunc n` entered the kernel as one more atom in the object-mark family beside `grpd_k`, and every later question about it was asked *inside* the mark system: is the mark sound, can its intro quantify over one level instead of all, which formers preserve it. Nobody asked the question HoTT answers first, "can this predicate be a type of data?". The one-level attempt used genericity in X, failed, and went to the outbox; Q2 was then proved semantically. The syntactic route that works (naturality of the filler, HoTT's path-induction step) was found only when Anthony asked. The simplification audits of 2026-12-15 were compiled from the ledger, so they could only list blockers already on it, and `trunc n` was not on it.
- **Something else that obvious (§2): yes, the other object marks.** `grpd_k` and `linv_p` are definable from SUB, which was adopted on 2026-12-16 and already contains their coreflections (the k-core). "C is `grpd_k`" is the datum `s_C : C → C^{≃k}, ε_C : ι ∘ s_C ⇒ 1_C` with ε_C `inv`. That datum is a property, and (OBJ-k), (GRPD-intro), the entailments, (O-colim) and (O-init-g) become lemmas or substitutions. With S74 this removes **every object mark**: marks remain only on cells (`inv`, `ps`). S74's own note (`trunc-definable.md` §5.3) said `grpd_k` stays primitive because one generic cell cannot carry it. That is true of a generic-cell datum, but a *map into a sub-object* carries it, and SUB is that sub-object. It is the same failure: a former was added (SUB) and no one went back over the older primitives it makes definable.
- **One smaller item (§3).** The `t⁻ˡ inv`, `t⁻ʳ inv` half of (DES-inv) is derivable in the evidence layer by inv-intro. It can be stated as an admissible shortcut of the mark judgment, not a rule.
- **Checked and not definable by a known route (§4).** `inv` itself, `ps`, A1, C1′, (a′), DESC and DESC-tr, FULL, SUB's own SUB-grpd clause, (T-init), (O-pd), the colimit heads. Each is either content (a fact about Cat_ω that no other rule implies), already owned by an open ledger row, or both. §4 gives the reason for each one.

## 1. How the truncation definition was missed

From the repository history (`grpd-locality.md` §9, `object-marks.md`, `simplification-blockers.md`, `trunc-definable.md` §1):

1. **Marks came first.** Invertibility markings were adopted early on, as in published CaTT variants with marked variables (ICaTT). When object-level properties were needed for ordinary mathematics, they were added as more marks: `grpd_k`, `trunc n`, `linv_p`, collected as one family of object atoms (S36), with a decision procedure, an entailment table and one closure clause per former. That frame makes "is C n-truncated?" a *judgment*. Its natural questions are soundness, closure and decidability, and the notes answered all three.
2. **The reduction attempt asked a mark question.** The ∀-over-every-level scheme Trunc_n was the obvious thing to shrink. The attempt (2026-12-15) asked whether (TRUNC-intro) could quantify over one level, and tried to reach higher levels by genericity in X (a higher cell into C as a level-(n+1) cell of 𝒦(X ⊗ Dʲ, C)). That failed, because a filler of u ∘ q to v ∘ q need not factor through q. The question went to the outbox (`retired/generic-cell-characterization-of-truncation.md`) and was then answered semantically in-house (Q2). The kernel kept the scheme, because a semantic proof does not give a syntactic derivation.
3. **The HoTT definition was not consulted.** HoTT defines isTrunc by recursion through identity types, and the hub-and-spoke presentation needs only one level plus the "p = c(a)⁻¹ · c(b)" argument. In this kernel that argument's path induction is the Gray naturality cell of the filler. Every ingredient (finite limits P_m(C), Gray naturality, (OBJ-k)) was in place before 2026-12-15. The missing step was to read `trunc n` as data. No note compared the h-level machinery to HoTT's definitions, although `universe-free-principles.md` compared the universe jobs.
4. **The audits could not catch it.** `simplification-blockers.md` and `design-preference-audit.md` were compiled from the ledger. They map blockers that someone had already recorded. `trunc n` was not recorded as a candidate, so neither audit could find it. `design-preference-audit.md` did list the mark menu as an objection, but proposed reducing it to schemes and certificates, again inside the mark frame.
5. **New formers were not checked against old primitives.** SUB (2026-12-16) contains the k-cores, the coreflections onto `grpd_k`, and its own note derives T-init-grpd from "μΔ is a retract of its core". Nobody turned this around to define `grpd_k` itself, which is §2.

**What changes in practice (process, adopted here).** (i) The audit below goes through each primitive in `spec/kernel-summary.md` and asks whether a standard definition (HoTT, ∞-category theory, or a former the kernel now has) replaces it. It does not start from the ledger. (ii) A new ledger row **S78** keeps this audit open. Any thread that adds a former re-runs §2's question for the remaining primitives ("does this former make an existing primitive definable?") and records the answer in S78.

## 2. `grpd_k` and `linv_p` from SUB [sketch]

Notation as in spec §6.9. For k ≥ 1, the **k-core** is C^{≃k} := Sub(C; [], …, []; inv) with k − 1 empty levels, with ι : C^{≃k} → C. For p ≥ 1, the **p-low core** is C^{lp} := Sub(C; [inv], …, [inv]; ∅) with p − 1 levels marked `inv` and empty tail.

**Definition.**
```
(C : ⋆)^{grpd_k}  :=  C : ⋆,  s_C : C → C^{≃k},  ε_C : ι ∘ s_C ⇒ 1_C,  ε_C inv
(C : ⋆)^{linv_p}  :=  C : ⋆,  s_C : C → C^{lp},  ε_C : ι ∘ s_C ⇒ 1_C,  ε_C inv
```
The datum says that C is a retract of its sub-object, with an invertible cell. The marks on the right are cell marks. No object atom is used.

**SUB's own clause must not mention the atom.** (SUB-grpd) currently concludes `Sub(L; π) grpd_{n+1}` when τ = inv. Restate it as its use rule, a cell-mark clause:
```
(SUB-tail)   τ = inv,  θ a cell of 𝒦(W, Sub(L; π)) of level > n   ⟹   θ inv
```
This is (OBJ-k) at the sub-object and nowhere else, and it is sound by the same argument as (SUB-grpd): Sub(L; π) ∈ Cat_n, and Cat_n is an exponential ideal for the lax hom (Campion Thm 3.14) **[cited, as in spec §3.3]**. The `grpd_{n+1}` datum of Sub(L; π) is then derived: s := ⟨1_{Sub}⟩ by SUB-uni at h = 1_{Sub}, whose tail premise is (SUB-tail), and ε := ε_{1} from SUB-uni.

**Derived rules.**
- **(OBJ-k), use.** Let C carry the `grpd_k` datum, and let θ be a cell of 𝒦(W, C) of level ≥ k. Then s_C ∘ θ is a cell of 𝒦(W, C^{≃k}) of level ≥ k, so it is `inv` by (SUB-tail), and ι ∘ s_C ∘ θ is `inv` by (OP-inv) (whiskering preserves `inv`). Conjugating by ε_C relates the two: the Gray cell of ε_C ⊗ θ has boundary built from ι ∘ s_C ∘ θ, θ and the components of ε_C, and it is `inv` because its argument ε_C is `inv` (an invertible transformation has invertible naturality cells, Lemma L; in the kernel this is a (COH) clause with an `inv` argument). Then θ is `inv` by (INV-fac). **[sketch]** To check when writing it out: the exact (COH) clause that makes ε_C ⊗ θ `inv` for unmarked θ, at every level of θ.
- **(GRPD-intro)** is SUB-uni at h := 1_C. Its tail premise is exactly (GRPD-intro)'s premise (generic level-k cells of 𝒦(X, C) are `inv`), and its output ⟨1_C⟩, ε_{1_C} is the datum. So (GRPD-intro) becomes a substitution into SUB-uni, as (TRUNC-intro) became a substitution in S74.
- **Entailments.** `grpd_k ⇒ grpd_{k′}` (k ≤ k′): compose s_C with the comparison C^{≃k} → C^{≃k′} given by SUB-uni at ι (its premise is (SUB-tail)). `grpd_1 ⇒ linv_p`: SUB-uni into C^{lp} at h := 1_C; its level-j premises are (OBJ-k) at k = 1. `linv_p ⇒ linv_{p′}` (p′ ≤ p): SUB-uni at ι.
- **`linv_p`, use.** For a cell θ of 𝒦(⊤, C) of dimension 1 ≤ d < p: s_C ∘ θ is a d-cell of 𝒦(⊤, C^{lp}), so ι ∘ s_C ∘ θ is `inv` by (SUB-mark), and θ is `inv` by conjugation with ε_C as above. This is exactly `linv_p`'s reading (on C's own cells, not on every 𝒦(X, C)), and SUB-mark is likewise stated only at 𝒦(⊤, –).
- **(O-init-g), (O-colim) and T-init-grpd** become lemmas that compute the datum. T-init-grpd is already derived over SUB in spec §6.9 ("μΔ is a retract of (μΔ)^≃", `groupoid-core.md` §3.1). With the definition, that retract *is* the datum. For (O-colim), each vertex leg factors through S^{≃k} by SUB-uni (the vertex is `grpd_k`), the μ-marked gluing cells are `inv`, so the factored legs form a cocone into S^{≃k}. couni gives s_S, and the composite ι ∘ s_S is compared with 1_S by couni's uniqueness on cells, which gives ε_S **[sketch]**.
- **Per-former clauses** ((T-lim), (T-hom), (T-exp), … at `grpd_k`) are already admissible through (GRPD-intro) (S51(d)). They now produce the datum by SUB-uni.

**It is the right notion [sketch].** ι : C^{≃k} → C is a monomorphism in Cat_ω (a sub-ω-category). For a monomorphism, the space of pairs (s, ε : ι s ≃ 1) is empty or contractible, so the datum is a property. It holds iff ι is an equivalence, iff C ∈ Cat_{k−1}, which is `grpd_k`'s semantic reading. The same holds for C^{lp} and `linv_p`.

**Costs, which need work before adoption.**
1. **The coherence mark judgment reads object atoms.** (COH)'s clauses (OBJ-k) and (OBJ-seg) decide `inv` for a coherence with the object marks of its context, through F(Δ, μ_γ). With the datum, the kernel must recognise a context telescope (C, s_C, ε_C) as conferring `grpd_k`, or take the evidence-layer route: (OBJ-seg)'s single-head derivation becomes a conjugation. The checker already does this for `trunc n` (K16: the atom is a surface shortcut whose witness the kernel re-checks). The same pattern applies here: keep the atom as notation that elaborates to the telescope, and read (OBJ-k) off the telescope syntactically. Decidability is unaffected.
2. **BREP carriers marked `grpd`.** INIT instances such as ‖A‖_n and S¹ use carriers X : ⋆^{grpd}. As a datum, the carrier would need a constructor s_X : X → X^{≃k}, and X^{≃k} is not in BREP's positive target class (X, ⊤, Hom, cotensors, finite limits). Either add SUB of X to the target class (Sub is covariant in L, since functors preserve `inv` cells; and the k-core is a right adjoint, so it preserves limits) and check positivity and soundness, or keep `grpd` as a BREP-mark on carriers. The second keeps one use of the mark, at generic models only, and is the conservative option.
3. **SUB becomes load-bearing.** Today SUB is the third binding former, kept because the core is not derivable from the others (Conjecture C, outbox `groupoid-core-definability.md`). With this definition, all object-level invertibility enters through (SUB-tail), so SUB cannot later be dropped. If Conjecture C is refuted (the core is derivable), the definition goes through that derivation instead.
4. **Agda.** `Binder/SubOnly` encodes SUB-grpd as a former mark. (SUB-tail) as a cell-mark clause, and (OBJ-k) derived from the datum, need encoding (rule 9).

**Adopted (2026-12-16, ledger S78(a), `grpd-datum.md`)**, with corrections from an independent check: (OBJ-k) from the datum needs Tθ by evidence and an induction for whiskers (proved for j ≤ 2, j ≥ 3 modulo boundary shapes); the atom stays as a decidable shortcut and the bare substitution rule keeps the atom check (datum-only images go through (S-sub)); (T-init) and (O-pd) become cell clauses; BREP's carrier mark stays until the Sub target-class extension is written out (S78(a3)).

**Net effect if adopted.** Spec §3.2's object-atom family, its entailment table and its decision procedure (`Uniform/ObjectMarks.agda`) leave the kernel. The kernel's marks are `inv` and `ps` on cells. Object properties are telescopes of data, which is HoTT's style. The only places objects get invertibility are (SUB-tail), A1 and C1′ (chapter 8), and the mark clauses of (COH).

## 3. (DES-inv)'s `t⁻ˡ inv` is admissible through the evidence layer [withdrawn]

*Correction (2026-12-16, thread "Derive groupoid marks from the core", after an independent check): the argument below does not close. The composite r′ needs the inverse of ρ_t to be `inv`, which is (DES-inv) at ρ_t or evidence one dimension up, without end, and evidence terms are finite. (DES-inv) stays a closure rule; spec §3.3 says why (`grpd-datum.md` §8). The text is kept for the record.*

Spec §3.3 keeps `t⁻ˡ inv`, `t⁻ʳ inv` as a closure rule of Inv because "no other rule makes an inverse invertible". The evidence layer (§3.7) does. For t inv with (DES) data:
- s′ := t, with l′ := λ_t : t⁻ˡ ; t → 1, `inv` by (DES);
- s := t, with r′ : t ; t⁻ˡ → 1 the composite t ; t⁻ˡ ⇒ (t ; t⁻ˡ) ; (t ; t⁻ʳ) ⇒ t ; t⁻ʳ ⇒ 1 of ρ_t⁻ (DES on ρ_t), λ_t whiskered by t and t⁻ʳ with associators, and ρ_t. Each factor is `inv`, so r′ is `inv` by (INV-fac).

So `t⁻ˡ inv by inv(t⁻ˡ; t, t, r′, λ_t; …)`, and the same for t⁻ʳ. The rule remains useful as a decidable shortcut in the bare judgment, where composites involving t⁻ˡ would otherwise need evidence. The change is in its status: (DES-inv) is an admissible shortcut of the evidence layer, not a primitive closure rule. Spec wording to fix; nothing in the kernel's strength changes.

## 4. The rest of the kernel, checked

Each primitive of `spec/kernel-summary.md`, and why it stays primitive. "Content" means a fact about Cat_ω that the other rules do not imply.

| Primitive | Standard definition tried | Verdict |
|---|---|---|
| `inv` on cells, (DES) | HoTT's isEquiv / bi-invertibility as data; a walking-equivalence object J with D¹ → J | Deliberate. Data invertibility exists as the evidence layer (§3.7). The mark is kept for decidability: the saturation theorem shows no decidable judgment is closed under inv-intro. J as a free object needs an `inv`-marked constructor, so it is circular. Not a miss. |
| `ps` on cells | Pseudo hom as a SUB of the lax hom | Circular: the profile would need `ps` itself. Prop. 8.2 shows ps cannot be certified from data. Content. |
| `grpd_k`, `linv_p` | k-core retract (SUB) | **Definable, §2.** New row S78(a). |
| `trunc n` | hub-and-spoke filler | Done (S74). |
| (T-init), (O-pd) witness heads | HoTT proves ℕ is a set by encode–decode | Being derived (S74(b), lemma W). Owned. |
| Colimit heads | colim as μ(Cocone) | Being removed (S37(e′)). Owned. |
| FULL | pullback of a sub-object | No limit is a full sub-object on a property of points (spec §6.8). Comprehension on points needs a classifier or a primitive, and universes are excluded. Content given standard 5. |
| SUB | derivation of the core from mixed-variance formers | Open as Conjecture C (outbox prompt ready). Owned. |
| DESC, DESC-tr | HoTT gets descent from univalence | No universes (standard 5), so descent is an axiom, as in an ∞-topos. DESC-tr's derivation from DESC + INIT is blocker 9 of `simplification-blockers.md`. Owned (UFREE). |
| A1 (I → ⊤ `inv`) | ⟦D⁰⟧ ≃ ⊤ by INIT | Not derivable: I is the unit of the multimap judgment, and "the unit is terminal" (semicartesianness) is a property of Gray's tensor, not of representable multicategories in general. Content. |
| C1′ (A × W as ⊗ with mixed cells inverted) | — | Content (proved and verified 2026-11-18). |
| (a′) (C/⟦Dⁿ⟧ → lax cotensor `inv`) | Yoneda between the multimap judgment and 𝒦 | **Not derivable by any known route (§4.1).** It is the higher-level half of the time-slot reading, the bridge between chapter 8's cells and the ambient cells. Semantically automatic. It leaves only if the multimap judgment does (S40, option S2). Underivability: S78(e), owner "Derive groupoid marks from the core" since 2026-12-22. |
| Schemes Inv, Ps, Grpd_k | — | Grpd_k goes with §2. Inv and Ps are the cell marks above. |
| (COH) mark clauses | — | Decision procedure for `inv` on coherences. Not a definition target. |

### 4.1 (a′): checked in detail (2026-12-16)

The table first listed (a′) as a plausible Yoneda candidate. It is not, and the repository already shows why (`chapter8-brep.md` §7.4–7.9; four rounds and three independent checks).

- **What can be derived.** The level-0 time-slot reading (spec §8.1) identifies multimaps (W, ⟦Dⁿ⟧ ▸ T) with ambient n-cells between maps W → T, on points. From it, both comparison maps exist. κ_n : T/⟦Dⁿ⟧ → L_n(T) is the reading of e^r followed by lim's Λ. The other map, L_n(T) → T/⟦Dⁿ⟧, is the right row applied to the reading of L_n's universal cone. The composite L_n → T/⟦Dⁿ⟧ → L_n ≅ 1 is also derivable, because cells into L_n are read by its horn form, which uses plain cells of T.
- **What cannot.** The other composite, T/⟦Dⁿ⟧ → L_n → T/⟦Dⁿ⟧ ≅ 1, is a 1-cell into a right residual. By the right row's cut, that is a two-slot multimap (T/⟦Dⁿ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T). The two maps have the same reading as ambient cells, up to β. Turning "same reading" into an invertible cell between the multimaps needs the reading to be faithful up to invertible cells, which is a level-1 statement. The kernel has no rule that does this. Every route tried (Prop. P step 3, Prop. P′ step 2, Prop. P″ step 5) ends at this cell (`chapter8-brep.md` §7.8).
- **BREP's higher clause does not supply it.** T/⟦Dⁿ⟧ is the BREP instance ∀().(e : (Φ, ⟦Dⁿ⟧ ▸ T)), and (C4) gives Λ on cells "with W ⊗ Dᵏ for W". At the residual, Λ's body has a multimap entry over the cylinder. That body is a multimap with an extra disk slot, so it is again a cell of the multimap judgment, the thing in question.
- **So (a′) is the bridge axiom.** The kernel has two notions of an n-cell between maps W → T: ambient cells (the CaTT judgment, which L_n represents at every level) and time-slot multimaps (which T/⟦Dⁿ⟧ represents at every level). The level-0 reading identifies them on points, and (a′) is exactly the rest. In any model where multimaps are maps out of a tensor, the level-0 reading, natural in W and T, gives W ⊗′ Dⁿ ≅ W ⊗ Dⁿ in the homotopy category by Yoneda, so (a′) holds. This is why it is semantically automatic and still syntactically a rule. It is the same situation as kernel summary §11 item 1 (chapter 8 is a second system), not a missed definition.
- **The more general form.** The smallest statement of the bridge is (a′), indexed by n alone. The alternative is to state the time-slot reading as an equivalence at every level, which is one rule replacing two: the level-0 reading and (a′). That is a rephrasing, not a reduction, and it is recorded here for S40. Removing the bridge means removing the duplicate cell notion, which is S40's option S2 (no multimap judgment). That option depends on S43(b) (`simplification-blockers.md` blocker 5, owned by UFREE).
- **Underivability (S78(e), open, this thread).** No proof that (a′) is underivable. A countermodel cannot be a standard one, by the Yoneda remark above. It has to be a syntactic or gluing model in which the time-slot reading is not faithful on cells, and in which every row and cut is still sound. Not posed to researchers: the question is about this kernel's syntax and cannot be stated self-containedly (rule 2; `chapter8-brep.md` §7.8). What closes it: such a model, or a derivation, or S40 option S2 making the question moot. *(2026-12-22, from "Settle chapter 8's multimap judgment": (SLOT-coh) does not change this. The probe-pair row at (D¹, Dⁿ) is not an instance of the bare or cell form: (SLOT-coh)'s device is the free planar multicategory on a planar pasting context's nodes, with objects opaque, and D¹ ⊗ Dⁿ → Dⁿ⁺¹ is a lax map between free shapes, not a node, list map or `inv` cell; `Binder/SlotCohSide`'s `okTm` refuses probe and shape heads. Probe corollas are free-shape monoidality (kernel-soundness §34.9 item 4), not planar substitution. Neither the spine form nor the (HR) cylinder form produces maps between free shapes. A derivation would need a rule whose device includes the shapes' Gray structure.)*

## 5. Open items (ledger S78)

- **(a)** Adopt §2: spec §3.2, §3.3 ((OBJ-k) and (OBJ-seg) read the telescope), §3.9 (Grpd_k scheme and (GRPD-intro) become a substitution), §6.9 ((SUB-grpd) restated as (SUB-tail)), §9.1 ((O-colim) and (O-init-g) as lemmas), the kernel summary, and the checker (atom as surface shortcut, as K16). It needs the (OBJ-k) derivation written out, including the lax direction of the naturality cell, and an independent check. Decide cost 2 (BREP carriers) on evidence: try the positivity extension first, and fall back to BREP-mark.
- **(b)** Agda: (SUB-tail) as a cell-mark clause in `Binder/SubOnly`, and (OBJ-k) from the datum over an abstract interface, in the style of `Locality/TruncDefined.agda`, with a non-vacuity model.
- **(c)** Spec wording for (DES-inv) (§3).
- **(e)** (a′): not derivable by any known route; it is the bridge between the two cell notions (§4.1). Open: underivability, by a non-standard model, or a derivation. Owner: "Derive groupoid marks from the core" (since 2026-12-22). Moot if S40 option S2 is adopted.
- **(d)** Standing: any thread that adds a former checks it against the remaining primitives in §4 and records the result here.
