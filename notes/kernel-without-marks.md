# A kernel without marks

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Anthony asked: "Is there a good reason to have marks at all? Have alternative designs been thoroughly considered?" The key lemmas of §3 are machine-checked (`rocq/Design/InvertibleCells.v`, no axioms; it is added in a pull request of its own, after its honesty review). Everything else is argument level. **First independent check, 2026-12-23: holds with gaps G1–G5** (`reviews/kernel-without-marks-check-2026-12-23.md`). They are repaired in the text below, and the repairs are unchecked. A second check is running. The rule-by-rule draft, the fibration structures, conservativity and the surface are in `kernel-without-marks-rules.md`. The spec is not changed.*

## 0. Result

**No good reason was found to have a mark judgment, and the November comparison missed the design that replaces it.**

- *What cannot go.* The kernel needs one primitive notion of invertible cell. No finite context without it contains an invertible cell that is not an identity (§2).
- *What can go.* Everything built on top: the judgment `Γ ⊢ t inv` and its propagation rules, `!`, `can`, the evidence grammar, the projections t⁻ˡ, t⁻ʳ, λ, ρ, the mark `ps`, gap marks, and the marks of opaque definitions.
- *What replaces it.* A second cell type. Beside t → u there is **t ≡ u**, the type of invertible cells, with cylinder induction as its induction rule, a coercion |c| : t → u, which is definable, and one rule that makes such a cell from an arrow with a reason to be invertible, such as finite inverse data. "t is invertible" is then a short piece of ordinary data: c : a ≡ b with d : |c| ≡ t.

**Why November missed it.** `archive/marking-alternatives.md` §4.3 rejected marked arrow types because an invertible t cannot be substituted for x : a → b without subtyping, duplicated terms or a separate judgment. There is a fourth way: substitute |c|. The coercion is a term, so types stay unique. November also had no cylinder induction. That rule is what makes the closure rules derivable.

**What stays.** The fibration structures `cocart` and `cart`, with `dist`, `dist-pres` and `cc`. They are towers of data over all levels of homs, not statements that a cell is invertible (`fixed-marks-kernel.md`). Their `inv` entries become ≡-entries. The labels μ on the index of a limit or a colimit also stay. They say which entries of a cone are ≡ and which are →, and say nothing about the diagram. The same holds for the label for the gap mark on the diagram of A\ᵐC (`kernel-without-marks-rules.md` §7), and for the labels on the entries of a signature. **One marked context form remains:** `inv` on a cell variable of the planar contexts of (SLOT-coh), which that rule's side condition reads. It is not propagated by any rule, and it goes if the coherences over such contexts are derived for every type (`kernel-without-marks-rules.md` §4).

## 1. What reads a mark today

"Gone" means that no rule is left.

| Rule or place | Reads or concludes | With ≡ |
|---|---|---|
| marked declaration x^inv, (S-mark), substitution into it | `inv` | a variable c : t ≡ u, and ordinary substitution |
| (DES), (DES-inv), (S-proj) at `inv` | `inv` | gone: derived (§3) |
| (COH-inv) | concludes | the witness `coh` (§1.1) |
| F(Δ, μ_γ), (OP-inv), (INV-fac), (INV-obj) | `inv` | gone: derived (§3) |
| (INV⇒PS), (OP-ps), (PS-fac), x^ps | `ps` | gone: `ps` is ≡-data for one cell (§4) |
| (LIFT-inv) | `inv` | the witness `lift` |
| β, E and the other comparison cells of formers | conclude | arrows as now, with the witness `cmp`. comp has type ≡ |
| (A1), (C1′), (a′) | conclude | **primitive:** constants, with a witness |
| (CYL-ind) | c `inv`; A a type or a mark judgment | (ind). A is a type, fibration types included. No condition on gap marks |
| INIT and BREP entries marked `inv` | `inv` | entries of type ≡. `inv` on a unary (OP) is finite inverse data |
| FULL at `inv`, `ps` | mark of c(x) | Inv(c(x)), Inv(□_{c(x)}) (§1.2) |
| gap marks `mix`, (MIX-intro) | `inv` of one square | ≡-data for □_t (Lemma M of `object-mark-certificates.md`) |
| object marks | already data (S90(o)) | the same data, with ε : d ∘ s ≡ 1 |
| planar pasting contexts, "`inv` cells in any slot" | `inv` | the label `inv` on arrow variables, and an element of Inv for each cell put in (G4; `kernel-without-marks-rules.md` §4) |
| descent: κ_v, boundary cells, R_μ(…) ≅ e | `inv` | ≡ |
| (MIX-intro) at generic X, Y | conclusion `mix` | derived: the premise at the evaluations |
| (GLB), (CONN) | conclusion `mix` | **primitive:** witnesses for □_t. The graded target clause is derived from them (spec §8.1) |
| (DESC₀), (FIB-tr), (LOC-fib) | comparison cells `inv` | **primitive formers:** their comparison cells have the witness `cmp` |
| (opq-mark), and the bit that (CYL-ind) reads | marks | gone: the type of an opaque definition says it |

### 1.1 The rules

*Revised 2026-12-23, after `ind-without-marks.md` §§3–5 and the attack at degenerate instances (`reviews/kernel-without-marks-degenerate-instances-2026-12-23.md`, P1–P17). The first version gave coherences of the coherence case the type t ≡ u, and had |·| as a primitive. The two versions are interderivable (`ind-without-marks.md` §3.1; checked, N1 of `reviews/kernel-without-marks-revised-check-2026-12-23.md`). That check says that §§1.1–1.2 hold, with notes N1–N4. N2 and N3 are written in below, as wording.*

```
A, B ::= ⋆ | t →_A u | t ≡_B u           For →, A is ⋆ or an arrow type. For ≡, any type but a fibration type, and also parallel multimaps.

(coh)    as now: CaTT's rule for L, operation case and coherence case, at arrow types
(refl)   a : B                                                       ⟹  refl_a : a ≡_B a
(ind)    Γ, b : B, c : a ≡_B b ⊢ A,   d : A[a, refl_a],
         b₀ : B,   c₀ : a ≡_B b₀                                     ⟹  ind(A; d; b₀, c₀) : A[b₀, c₀],
                                                                         comp(A; d) : ind(A; d; a, refl_a) ≡ d
(path)   t : a → b,   w a witness for t                              ⟹  path(t; w) : a ≡ b,    path°(t; w) : |path(t; w)| ≡ t
(LIFT)   as now, for arrows

|c| := ind(a → b; 1_a; b, c)                 for c : a ≡_A b with A = ⋆ or an arrow type, or between multimaps
Inv(t) := (c : a ≡ b, d : |c| ≡ t)           for t : a → b
```

A **witness** says why t is invertible. There is one form for each primitive source of invertible cells, and no form for composites, inverses or whiskers, which are theorems (§3):

| Witness | For t | Now |
|---|---|---|
| `coh` | a coherence term in the coherence case, (SLOT-coh) included | (COH-inv) |
| `cmp` | a comparison cell of a former: β, cone, ε, E, β_t, and those of (DESC), (FIB-tr) and (LOC-fib) | "every comparison cell of a former is `inv`" |
| `lift(i)` | lift θ at a row of (LIFT), k ≥ 1, with i : Inv(θ), componentwise if θ is a tuple | (LIFT-inv) |
| `data(s, s′; l, r)` | any arrow, with s, s′ : b → a, l : s ; t ≡ 1_b, r : t ; s′ ≡ 1_a | evidence inv(t; …) |
| `const` | the maps of (A1), (C1′), (a′), and □ of the two connections, (CONN) | the same rules |
| `glb(…; σ)` | □_t[σ], with the premises of (GLB) in a context of their own, where U, its datum and A are bound, as b and c are in (ind). σ is the substitution into the context at hand | (GLB) |

- *Every arrow term of the present kernel stays as it is,* apart from the projections t⁻ˡ, t⁻ʳ, λ, ρ. The rule (path) is the only one that makes a ≡-cell, besides refl and ind.
- **(coh≡)** below abbreviates path(κ; coh) for a coherence κ : t → u of the coherence case, and **(inv)** abbreviates (path) with the witness `data`.
- *No exception in (coh).* The type of a coherence contains arrow terms built from variables and coherences only. The present exception for the projections goes, and none replaces it.
- *Two inverses in `data`.* One inverse is enough for the rule (`ind-without-marks.md` Prop. 2). With two, the same telescope can also be a hypothesis, because it is a property (3.1). With one it is not.
- *(ind) into a telescope* is derived. For A = (A₁, A₂) take ind for A₁ first. Its value at refl is joined to d₁ by comp. Move d₂ along that cell and take ind for A₂ with this base (`ind-without-marks.md` §1.2). Inv(t) is a telescope of two entries, so §3 uses this throughout. Goals with further variables that depend on b and c are derived too (Prop. 1 there), which covers the motives with functions in the Rocq file.
- *Nothing computes.*

**Conditions.**
- **(coh)** The context Δ is a pasting context with arrow variables only. The planar contexts of (SLOT-coh) keep the label `inv` on cell variables. The variables are arrows, and a substitution comes with an element of Inv(x[σ]) for each labelled x (`kernel-without-marks-rules.md` §4).
- **(ind)** b and c are fresh, and a and B do not mention them. With both ends fixed, every c : a ≡ a would be refl.
- **The motive A** is a cell type, a multimap type, or a fibration type (`kernel-without-marks-rules.md` §3). It is not ⋆ (P9), and nothing is lost by that: the constant object d, with comp := refl, already satisfies the rule at ⋆, and any other value would be ≡ to d (`canonicity-without-marks.md` Prop. 4, unchecked).
- **The label mix in the motive.** For now, no part of A that depends on b or c contains a diagram with the label mix, on a cone target or on a signature entry, so A(b)\ᵐC(b) and [⟦D¹⟧, E(b)]^♮ are not allowed there. (CYL-ind) has the same condition on gap marks, and Theorem 5.1 of the rules note needs the two to agree (C1 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`). The condition can go in both kernels once the argument of `kernel-without-marks-soundness.md` §3, point 4, is read.
- **Entries with a fibration structure.** If b : B carries elements of fibration types, they are moved with it: the premise gives d at one choice of them, and ind gives the conclusion at any choice at the end b₀. This is the present clause of (CYL-ind). The fibration types are Cocart, Cart, Dist, DistPres and CC, and no others. It is sound because these five are properties.
- **(path)** In `data`, l and r are ≡-cells, and s and s′ need not be equal. With arrows in their place every adjunction would be an equivalence.
- **(LIFT)** The witness `lift(i)` is available in every row at k ≥ 1, FULL included. The lift of a ≡-cell c is path(lift |c|; lift(c, refl)), so it agrees with the lift of |c|.
- **Signatures.** No entry of a signature has type ≡. An entry that should be invertible is an arrow with a label `inv`, `ps` or `mix`, under the present table of allowed labels, and the context is computed to contain the entries of Inv(r) or Inv(□_r). An entry d : |c| ≡ r would be an ind-term about sorts, which has no polarity, and an entry S ≡ T would give A ≡ B for all A and B (P4).
- **Labels.** A label ≡ in the index of a limit or colimit is on a variable of positive dimension. On an object variable it would make any two objects ≡ (P3). A label mix is on a multimap entry of a cone target or of a signature. Index contexts have no variable of type ≡. A variable that the present kernel declares `inv` in an index becomes an arrow variable with the label ≡, so the clause "a variable declared `inv` in Γ counts as marked" (spec §9.2) is no longer needed.
- **(GLB)** U, its datum and A are fresh variables.
- **No coinduction.** No rule concludes a cell of type ≡ from a certificate, and no rule presents the walking ≡-cell by an infinite tower. This is also a condition on every rule added later.

### 1.2 FULL

```
Γ, x : ⊤ → L ⊢ Π(x) = Inv(c₁(x)), …, Inv(c_n(x)), Q₁(x), …, Q_m(x)      Qⱼ fibration types      ⟹  Full(L; x. Π),  ι
q : ⊤ → Full                                                             ⟹  pr(q) : Π(q ; ι)
h : W → L,   Γ, w : ⊤ → W ⊢ π : Π(w ; h)                                 ⟹  ⟨h; π⟩,  ε : ι ∘ ⟨h; π⟩ → h   with witness cmp
u, u′ parallel k-cells of 𝒦(W, Full), k ≥ 0,  α : ι·u → ι·u′              ⟹  ᾱ : u → u′,  E_α : ι·ᾱ → α   with witness cmp
```
- The last rule is (FULL-lift), and the first version of this note left it out. It is what FULL adds to limits: the cells of Full are **all** lax cells of L between the selected points (`kernel-without-marks-full-and-cores.md` §1).
- Every use of FULL in the spec is at such a list Π (§1 item 4 there). Each Inv(c) is a property by Theorem 3.2, and the fibration types by their certificates. So the rule has no premise about properties. The first version allowed any telescope Π with a proof that it is a property. No use needs it, and it is not known whether it adds strength.
- pr(q) names the point q, so nothing is read off c(q). The disagreement between (FULL-mark) and its decision procedure at a body that ignores its point (S93) cannot arise.
- pr(w ; ⟨h; π⟩) and π are joined along ε, because Π is a property. This is derived.

## 2. Something has to be primitive

> **Theorem 2.1.** Let Γ be a finite context of the core with only arrow types and ⋆, and let t be a cell of Γ that is invertible in every model, in the weakest (coinductive) sense. Then the image of t in the free strict ω-category on Γ is an identity. In particular no variable of Γ is invertible.

*Proof.* Let F be the free strict ω-category on Γ, and n := dim Γ. F is a model. All cells of F of dimension above n are identities. Go down from n. Let t : a → b be an invertible k-cell, with s ; t → 1_b invertible. That (k+1)-cell is an identity, by the case k + 1, or because k + 1 > n. So s ; t = 1_b. The number of times each k-dimensional generator occurs in a cell of F is well defined and adds up under composition. It is 0 for 1_b, hence 0 for t. A k-cell without k-dimensional generators is an identity. ∎

So the walking equivalence is not a finite context of arrows. As a context of arrows it is an infinite tower. ICaTT and Benjamin–Champin–Markakis each get a finite walking equivalence only by adding a primitive, a type of invertibility and marked generators.

## 3. The closure rules are theorems

`rocq/Design/InvertibleCells.v` takes ≡, refl, ind with comp **as a cell**, and (inv) as section variables, over one level of cells with units and associativity up to ≡. It proves the following. `Print Assumptions` reports no axioms. The module `Instance` shows that the assumptions hold together with a cell that is not invertible.

Write Inv(t) := (c : a ≡ b, d : |c| ≡ t).

| | Statement | Name | Replaces |
|---|---|---|---|
| 3.1 | Finite inverse data for t are a property | `data_prop` | the property certificate of Inv |
| 3.2 | Inv(t) is a property | `Inv_prop` | the comparison of two pieces of evidence |
| 3.3 | \|p\| ≡ \|q\| lifts to p ≡ q, with its comparison | `co_lift_full` | |
| 3.4 | Inv(t) holds iff t has finite inverse data | `Inv_of_data`, `data_of_Inv` | inv-intro and (DES) |
| 3.5 | An inverse is invertible | `Inv_inverse` | (DES-inv) |
| 3.6 | A composite of invertible cells is invertible | `Inv_comp` | (OP-inv) for two cells |
| 3.7 | An operation applied to an invertible cell is invertible, if it is at the identity | `Inv_factor` | (INV-fac), (INV-obj) |
| 3.8 | t ≡ t′ carries Inv(t) to Inv(t′) | `Inv_conj` | (S-conj) |
| 3.9 | An inverse that the user supplied is ≡ to the derived one | `supplied_inverse` | the β-rule of S92 |

*What the file does not cover.* It uses Rocq's types where the kernel has telescopes, and Rocq's sums for them. It is not an encoding of the kernel. Two steps from it to the kernel are by hand:
- *(INV-fac), (INV-obj).* Work over the context Δ_g of the generator g = x₁ ⊗ … ⊗ xₙ alone, and substitute at the end. This is Claim 1 of `kernel-shortcuts.md` §5. Δ_g is a row of disks glued at objects. So the target of a factor xᵢ of positive dimension occurs in no other variable, and neither does the target of the last 1-cell when all dᵢ = 0. Take that factor as |c|, with c : s ≡ t. Then (t, c) is one entry in the sense of (ind), over the rest of Δ_g, and nothing else moves. At refl the source and target of g have the same value in 𝔉, and each contains every remaining variable. So (coh≡) joins them, and g is invertible there. This is the premise of 3.7.
- *(OP-inv) in general.* (coh≡) joins the coherence to a composite of whiskered top generators. A whiskering is an operation on the one cell |c| : a → b that it whiskers. Its other arguments depend on the boundary of a and b, and not on b, so 3.7 applies at one entry. Then use 3.6.

*On G1.* The first version took the factor in the full context of the coherence, where later variables can use its target. The check is right that (ind) at one entry does not apply there, and that the telescope form would be needed. Going to Δ_g first avoids it. The telescope form is still derivable: Proposition 0 of `cylinder-induction.md`, with its moves as ≡-cells. Their composites are concatenations by (ind), so (OP-inv) is not used and there is no circle. With it, (INV-obj) needs only one invertible factor, in any place.

## 4. `ps` is a statement about one cell

Let t be a cell between maps B → C with hd(t) ≥ 1. Let ev_B be the universal arrow of B, over [⟦D¹⟧, B], and

    □_t := ev_B ⊗ t.

> **Proposition 4.1.** t is `ps` iff □_t is invertible. So `ps` can be notation for Inv(□_t).

*Proof.* (⇒) (PS-fac), since ev_B comes before t and has positive dimension. (⇐) Let y be a cell of dimension d ≥ 1 into B, over W.
1. Along the collapse q : Dᵈ⁻¹ ⊗ D¹ → Dᵈ, y is an arrow between maps W ⊗ Dᵈ⁻¹ → B. So it is ev_B restricted along a map ŷ, up to ≡.
2. The restriction of □_t along ŷ is invertible, and so is its Gray cell with the top cell of Dᵈ⁻¹, by (INV-fac).
3. Let g be the top generator of Q := Dᵈ⁻¹ ⊗ D¹. The cell of step 2 is the value at g ⊗ e_t of one map with shape input Q ⊗ ⟦Dʰ⟧, h := hd(t), by the shape-pair row (spec §8.4), since Gray tensors of shape contexts are associative. So it is ≡ to y[q(g)] ⊗ t. The term q(g) is a composite over Dᵈ of the top cell with degenerate cells, since q sends e ⊗ D¹, for e a proper face, to a degenerate cell. So (coh≡) over the pasting context Dᵈ joins q(g) to the top cell, up to the unitors on the boundary. (ind) carries this through – ⊗ t, and 3.8 carries invertibility to y ⊗ t. ∎

*Corrected 2026-12-23.* Step 3 cited (SLOT-coh⊗), which has left the kernel (S96). It was the wrong rule: the objects and slots do not move here, only a shape does. The shape-pair row and a coherence over a disk are enough. The new step is unchecked.

The two rules follow. (PS-fac) is (⇐). For (OP-ps), (coh≡) joins ev_B ⊗ coh[γ] to one composite whose top generators are ev_B ⊗ g[γ]. Each is invertible, by (INV-fac) if g[γ] is, and by (PS-fac) if a factor is `ps`. Then (OP-inv).

*Agreement with November.* Prop. 8.2 of `marking-alternatives.md` says that `ps` cannot be certified without a hypothesis. This still holds: Inv(□_t) is then the hypothesis. That note concluded that `ps` is forced as a mark. It is forced as a *hypothesis*, and with cotensors the hypothesis is ordinary data. In the bare core, without cotensors, `ps` cannot be written this way. So Theorems 3.5.1 and 3.5.2 (pseudo is L plus marks) become statements about the core with ≡-data on the cells □_x.

## 5. The candidates compared

**(M) Marks,** the present kernel. **(E) Evidence only.** No judgment `!`. Inv(t) has evidence terms, a variable may be evidence for any term, and each rule is an evidence former. **(W) Walking equivalence.** t is invertible if it is a map out of an object 𝔼. **(P) The type ≡.**

### 5.1 Why (P) and not (E)

(E) works, and is better than (M). It is decidable, since evidence is checked and never searched for. The kernel review's reason for keeping both forms ("`inv` closed under explicit inverse data is not decidable") concerns a judgment without evidence, so it does not apply. What (E) still needs, and (P) does not:
- a rule to compare two pieces of evidence (`kernel-soundness.md` §55.1). In (P), d ≡ d′ is a type like any other, and 3.2 is a theorem;
- a condition against infinite towers (No Inv templates). In (P) an element of a ≡ b is finite data, so no condition is needed;
- projections of evidence with their marks. In (P) the inverse is a term given by ind.

(P) is (E) with evidence turned into cells.

### 5.2 (W) is circular, or it is (P)

- *Built from the other formers.* INIT and the cotensors state their universal properties by invertible cells. So 𝔼 as an INIT object uses the notion it should define. By Theorem 2.1 it has no finite presentation by arrows. The infinite one is the coinductive equivalence, on which the two models disagree (`kernel-soundness.md` §55.2).
- *"t extends along ι : ⟦D¹⟧ → 𝔼 up to an invertible cell"* asks for the same about that cell, one level up, without end.
- *"t is literally ι ; ê"* is well founded. Then ê is an element of a type of invertible cells and ι ; ê is its coercion. That is (P).
- *In (P), 𝔼 costs nothing.* The INIT object on two points and c : a ≡ b is ≡ ⊤, by ind. So maps out of 𝔼 are points of the target, and an arrow is invertible when it is ≡ to a degenerate one. This is the idea that the datum of `grpd_k` uses.

### 5.3 The November objections

| Objection to evidence | Answer |
|---|---|
| Two pieces of evidence give two inverses, joined only by a cell | True. The cell is a library term (3.2). The present kernel has it too, for t `inv` by evidence. An elaborator that builds evidence in one way writes the same inverse each time |
| A supplied inverse is forgotten | It is ≡ to the derived one (3.9), and the user's s is still there to use. No β-rule |
| Every use carries evidence | The elaborator writes it. It runs the present decision procedure and outputs a term |
| Marked arrow types need subtyping or duplicate terms | \|c\| does it. A coherence stays an arrow, and (path) gives its ≡-cell |

### 5.4 Side by side

| | (M) | (E) | (W) | (P) |
|---|---|---|---|---|
| Primitive | the judgment, about ten propagation rules, `ps`, gap marks, evidence, projections, (CYL-ind) | Inv evidence with a head per rule, comparison of evidence, (CYL-ind) | 𝔼 with full faithfulness, or as (P) | ≡, refl, (ind), (path) |
| (coh) reads | nothing in Δ. t⁻ˡ, λ, … as exceptions in types | the same, carrying evidence | ι ; ê as an exception | nothing in Δ, and no exception |
| Pseudo, gap, `grpd_k` | judgment; judgment; data | Inv of one term; the same; data | the same as (E) | ≡-data; ≡-data; data |
| Decidable | yes, with a decision procedure in the kernel | yes, no search | yes, if ê is displayed | yes, no search |
| Infinite towers count as invertible | unless forbidden | unless forbidden | if 𝔼 is presented | no |
| Definitional equality | projections compute (S92) | can be avoided | none | none |

## 6. Metatheory of (P)

- **Decidability.** Each term names its rule and carries every premise. The only comparisons are syntactic, and (coh) is decided in 𝔉(Δ) as now. The search for marks moves to the elaborator.
- **Translation to and from (M)** [argued]. *From (P):* c : t ≡ u goes to a cell with evidence, (ind) to (CYL-ind) at a cell type or at "the cell carries `inv`", and path(t; w) to t with the evidence that w names. For c, c′ : t ≡ u, c ≡ c′ goes to an `inv` cell between their cells. This is right by 3.3, which is derivable in (M) too. *From (M),* without towers and user schemes: a derivation of `t inv` goes to an element of Inv(t), by §3. So (P) proves the same invertibilities, and (P) is sound wherever (M) without towers is.
- **Soundness, directly.** Read t ≡ u as the space of paths from t to u in the space of cells. (ind) is path induction. It needs each former to be natural in its parameters along paths, as (CYL-ind) does now. (path) at inverse data is completeness: a cell with a left and a right inverse up to paths comes from a path. This holds in the inductive model C and in the coinductively complete D. So the split between the two in `kernel-soundness.md` §46, and its table of rules that fail in C at towers, no longer applies to `inv`.
- **Canonicity** [argued, unchecked]. `kernel-soundness.md` §55.3: the row for ≡ is the ind case of §46.3, and the rows for mark transfer at `inv` and `ps` go. I compared it with the rules here in `kernel-without-marks-rules.md` §8.
- **Interchange stays directed.** Read ≡ as equality in the free strict Gray category on a pasting context, whose only invertible cells are identities. All rules of §1.1 for the core hold there, and the reverse interchanger has no value.

**What is lost.**
1. *Invertibility by an infinite tower.* A coinductive tower gives no element of a ≡ b. No kernel derivation uses one (`inv-certificates-uses.md`), and the coinduction rule for the fibration structures never concludes `inv`. DJ_L at full height is the one argument outside the kernel that does (S95 (b)).
2. *Short terms.* Each use of invertibility is written out.
3. *Work.* The mark judgment of the spec, `rocq/Kernel/Marks.v` and the checker's marks are replaced.

**Published neighbours.**
- ICaTT ([arXiv:2602.16602](https://arxiv.org/abs/2602.16602)) adds a type witnessing coinductive invertibility. This is (E).
- Benjamin–Champin–Markakis ([arXiv:2606.30254](https://arxiv.org/abs/2606.30254)) mark generators. This is (M) at the level of computads.
- Riehl–Shulman ([arXiv:1705.07442](https://arxiv.org/abs/1705.07442)) have hom types beside identity types. An isomorphism is an arrow with a left and a right inverse up to *identities*, which is finite and a proposition, and completeness says that isomorphisms are identities (recalled in Buchholtz–Weinberger, [arXiv:2105.01724](https://arxiv.org/abs/2105.01724), §2.2). This is (P) in dimension (∞,1). I took the shape of (inv) and the statements 3.1–3.3 from there.
- *A Judgmental Construction of Directed Type Theory* ([arXiv:2510.17494](https://arxiv.org/abs/2510.17494)) reaches the symmetric part through a modality for the core. That needs modes, which November excluded (their type formers have β and η).

No published CaTT variant has ≡ with an induction rule. The kernel already accepted that rule as (CYL-ind). So (P) is no further from the published style than (M) is, and it has fewer rules.

## 7. Worked examples

1. **An equivalence given by data.** x : a → b, y : b → a, l : y ; x ≡ 1, r : x ; y ≡ 1. (M): x is not `inv` by the judgment. It needs evidence inv(x; y, y, l, r; !, !). (P): path(x; y, y, l, r) : a ≡ b.
2. **Pseudo naturality.** α : F → G between maps B → C.
   - (M): declare α^ps. The naturality cell at f is `inv` by (PS-fac), and its inverse is (f ⊗ α)⁻ˡ.
   - (P): declare α with Inv(□_α). For f : x → y in B, take the point f̂ of [⟦D¹⟧, B]. Restricting along f̂ gives Inv(f ⊗ α), and ind gives the inverse.
   - A lax α is α alone, in both.
3. **A composite.** p : a ≡ b, q : b ≡ c, used as arrows. (M): `(p ; q) inv` by (OP-inv). (P): p · q by ind on q, with |p · q| ≡ |p| ; |q| (3.6).
4. **A ring object.** (C, s, ε : d ∘ s ≡ 1) in both. Each equation witness θ gets an element of Inv(θ) from the datum.
5. **A supplied inverse after substitution.** In (M), x⁻ˡ with x replaced by t with evidence inv(t; s, …) *is* s, by computation. In (P) it is the inverse given by ind, and 3.9 joins it to s.
6. **The pentagon.** Its two sides are composites of |α|'s, which are arrow terms, and the filler has type |α| ; |α| ≡ |α| ; |α| ; |α| in the first version. In the revised rules α is an arrow, and the pentagon is CaTT's coherence word for word, with the witness `coh`.

**`inv` cells in (SLOT-coh)** can be contracted by (ind). This derives the clause "`inv` cells in any slot" for types with bare heads only, so the clause stays for now. See `kernel-without-marks-rules.md` §4.

## 8. For the present kernel, whatever is decided

- **S92 needs no new rule at `inv`.** From inv(t; s, s′, l, r): t⁻ˡ ≅ t⁻ˡ ; (t ; s′) ≅ (t⁻ˡ ; t) ; s′ ≅ s′ ≅ (s ; t) ; s′ ≅ s, by λ, r and l. So the projections can stop computing.
- **Declaring that a given term u is `inv` (E32 (5)) needs no new rule.** Declare y^inv of the type of u, and θ : y → u with θ^inv. Then u is `inv` by (S-conj).

## 9. Open items

The current list is `kernel-without-marks-rules.md` §10.
