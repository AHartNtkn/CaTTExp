# A kernel without marks

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Anthony asked: "Is there a good reason to have marks at all? Have alternative designs been thoroughly considered?" The key lemmas of §3 are machine-checked (`rocq/Design/InvertibleCells.v`, no axioms; it is added in a pull request of its own, after its honesty review). Everything else is argument level. **First independent check, 2026-12-23: holds with gaps G1–G5** (`reviews/kernel-without-marks-check-2026-12-23.md`). They are repaired in the text below, and the repairs are unchecked. A second check is running. The rule-by-rule draft, the fibration structures, conservativity and the surface are in `kernel-without-marks-rules.md`. The spec is not changed.*

## 0. Result

**No good reason was found to have a mark judgment, and the November comparison missed the design that replaces it.**

- *What cannot go.* The kernel needs one primitive notion of invertible cell. No finite context without it contains an invertible cell that is not an identity (§2).
- *What can go.* Everything built on top: the judgment `Γ ⊢ t inv` and its propagation rules, `!`, `can`, the evidence grammar, the projections t⁻ˡ, t⁻ʳ, λ, ρ, the mark `ps`, gap marks, and the marks of opaque definitions.
- *What replaces it.* A second cell type. Beside t → u there is **t ≡ u**, the type of invertible cells, with cylinder induction as its induction rule, a coercion |c| : t → u, and one rule that makes such a cell from finite inverse data. "t is invertible" is then a short piece of ordinary data: c : a ≡ b with d : |c| ≡ t.

**Why November missed it.** `archive/marking-alternatives.md` §4.3 rejected marked arrow types because an invertible t cannot be substituted for x : a → b without subtyping, duplicated terms or a separate judgment. There is a fourth way: substitute |c|. The coercion is a term, so types stay unique. November also had no cylinder induction. That rule is what makes the closure rules derivable.

**What stays.** The fibration structures `cocart` and `cart`, with `dist`, `dist-pres` and `cc`. They are towers of data over all levels of homs, not statements that a cell is invertible (`fixed-marks-kernel.md`). Their `inv` entries become ≡-entries. The labels μ on the index of a limit or a colimit also stay. They say which entries of a cone are ≡ and which are →, and say nothing about the diagram. The same holds for the label for the gap mark on the diagram of A\ᵐC (`kernel-without-marks-rules.md` §7).

## 1. What reads a mark today

"Gone" means that no rule is left.

| Rule or place | Reads or concludes | With ≡ |
|---|---|---|
| marked declaration x^inv, (S-mark), substitution into it | `inv` | a variable c : t ≡ u, and ordinary substitution |
| (DES), (DES-inv), (S-proj) at `inv` | `inv` | gone: derived (§3) |
| (coh), coherence case, with (COH-inv) | concludes | the coherence has type t ≡ u (§1.1) |
| F(Δ, μ_γ), (OP-inv), (INV-fac), (INV-obj) | `inv` | gone: derived (§3) |
| (INV⇒PS), (OP-ps), (PS-fac), x^ps | `ps` | gone: `ps` is ≡-data for one cell (§4) |
| (LIFT-inv) | `inv` | (LIFT) is stated for → and for ≡ |
| β, E, comp and the other comparison cells | conclude | their type is ≡ |
| (A1), (C1′) | conclude | they conclude ≡-data |
| (CYL-ind) | c `inv`; A a type or a mark judgment | c : a ≡ b; A a type. Its side condition on marks is empty |
| INIT and BREP entries marked `inv` | `inv` | entries of type ≡. `inv` on a unary (OP) is finite inverse data |
| FULL at `inv`, `ps` | mark of c(x) | a property given by a telescope (§1.2) |
| gap marks `mix`, (MIX-intro) | `inv` of one square | ≡-data for □_t (Lemma M of `object-mark-certificates.md`) |
| object marks | already data (S90(o)) | the same data, with ε : d ∘ s ≡ 1 |
| planar pasting contexts, "`inv` cells in any slot" | `inv` | ≡-variables, read as identities (G4). Derived from the bare rule if the side condition may read ind (`kernel-without-marks-rules.md` §4) |
| descent: κ_v, boundary cells, R_μ(…) ≅ e | `inv` | ≡ |
| (MIX-intro) at generic X, Y | conclusion `mix` | derived: the premise at the evaluations |
| (GLB) | conclusion `mix` | **primitive:** its premise gives Inv(□_t) |
| `tgt` at higher (p, q) | conclusion `mix` | **primitive:** from the data to Inv(□_t) |
| (DESC₀), (FIB-tr), (LOC-fib), (a′) | comparison cells `inv` | **primitive formers** whose comparison outputs have type ≡ or Inv |
| (opq-mark), and the bit that (CYL-ind) reads | marks | gone: the type of an opaque definition says it |

### 1.1 The rules

```
A, B ::= ⋆ | t →_A u | t ≡_A u           t, u : A.   For →, A is ⋆ or an arrow type. For ≡, any A.

(coh→)   operation case:   ⟦t⟧ = ∂⁻τ_Δ, ⟦u⟧ = ∂⁺τ_Δ                  ⟹  coh_{Δ, t→u}[σ] : (t → u)[σ]
(coh≡)   coherence case:   ⟦t⟧ = ⟦u⟧, all variables on both sides     ⟹  coh_{Δ, t≡u}[σ] : (t ≡ u)[σ]
(|·|)    c : t ≡_A u,  A = ⋆ or an arrow type                        ⟹  |c| : t →_A u
(ind)    Γ, b : B, c : a ≡ b ⊢ A,   d : A[a, refl_a],   c : a ≡ b     ⟹  ind(A; d; b, c) : A[b, c],
                                                                         comp : ind(A; d; a, refl_a) ≡ d
(inv)    t : a → b,  s, s′ : b → a,  l : s ; t ≡ 1_b,  r : t ; s′ ≡ 1_a
                                                                     ⟹  path(t; s, s′, l, r) : a ≡ b,   |path(…)| ≡ t
(LIFT)   as now, for → and for ≡
```
- refl_t is the coherence x ≡ x over the disk, and 1_t := |refl_t|. So refl needs no rule.
- The pasting context Δ of (coh→) and (coh≡) has only arrow variables, as now. The planar contexts of (SLOT-coh) may also have ≡-variables, in the places where they have `inv` cells now.
- *(ind) into a telescope* is derived. For A = (A₁, A₂) take ind for A₁ first. Its value at refl is joined to d₁ by comp. Move d₂ along that cell, by (ind) at an ≡-type, and take ind for A₂ with this base. Inv(t) is a telescope of two entries, so §3 uses this throughout.
- In the type of a coherence, operation symbols and binding formers stay forbidden. The one exception is |κ| for a coherence κ, whose value in 𝔉(Δ) is the identity. It replaces the present exception for t⁻ˡ, t⁻ʳ, λ, ρ. A reversed coherence needs none, since swapping t and u gives a coherence again.
- Nothing computes. ind, path and |·| have comparison cells or none.
- |·| could be defined from ind with base 1_t. It is kept primitive because (coh) has to recognise it.
- (ind) is the present (CYL-ind) at one entry. (inv) is the present inv-intro with finite evidence. So **≡ adds one type former and one coercion.** For the claim that it adds nothing in strength, see Theorem 5.1 of `kernel-without-marks-rules.md`. That theorem does not cover FULL at an arbitrary property.

### 1.2 FULL

```
Γ, x : ⊤ → L ⊢ Π(x) a telescope,   Γ, x, π, π′ : Π(x) ⊢ z : π ⇝ π′ a cylinder        ⟹  Full(L; x. Π; z),  ι
q : ⊤ → Full                                                                             ⟹  pr(q) : Π(q ; ι)
h : W → L,   Γ, w : ⊤ → W ⊢ π : Π(w ; h)                                                 ⟹  ⟨h; π⟩,  ε : ι ∘ ⟨h; π⟩ ≡ h
```
The premise z says that Π is a property. It is a cylinder and not a list of ≡-cells: d : |c| ≡ t and d′ : |c′| ≡ t have different types, so the entry of z at d lies over its entry at c. At Π := (c : a ≡ b, d : |c| ≡ t), z is Theorem 3.2, a library term. pr(q) names the point q, so nothing has to be read off c(q). The disagreement between (FULL-mark) and its decision procedure at a body that ignores its point (S93) cannot arise. A fibration structure in Π needs its own certificate, as now.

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
3. q sends every cell e ⊗ D¹, for e a proper face of Dᵈ⁻¹, to a degenerate cell. So a coherence across the collapse joins the cell of step 2 to y ⊗ t. The collapse is a map of shape inputs, so this is an instance of (SLOT-coh⊗) and not of plain (coh≡). ∎

*Dependence.* If (SLOT-coh⊗) leaves the kernel (S96), step 3 needs its cell from the replacement.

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
| Marked arrow types need subtyping or duplicate terms | \|c\| does it. One coherence has one type: ≡ in the coherence case, → in the operation case |

### 5.4 Side by side

| | (M) | (E) | (W) | (P) |
|---|---|---|---|---|
| Primitive | the judgment, about ten propagation rules, `ps`, gap marks, evidence, projections, (CYL-ind) | Inv evidence with a head per rule, comparison of evidence, (CYL-ind) | 𝔼 with full faithfulness, or as (P) | ≡, \|·\|, (ind), (inv) |
| (coh) reads | nothing in Δ. t⁻ˡ, λ, … as exceptions in types | the same, carrying evidence | ι ; ê as an exception | nothing in Δ. \|κ\| as the exception |
| Pseudo, gap, `grpd_k` | judgment; judgment; data | Inv of one term; the same; data | the same as (E) | ≡-data; ≡-data; data |
| Decidable | yes, with a decision procedure in the kernel | yes, no search | yes, if ê is displayed | yes, no search |
| Infinite towers count as invertible | unless forbidden | unless forbidden | if 𝔼 is presented | no |
| Definitional equality | projections compute (S92) | can be avoided | none | none |

## 6. Metatheory of (P)

- **Decidability.** Each term names its rule and carries every premise. The only comparisons are syntactic, and (coh) is decided in 𝔉(Δ) as now. The search for marks moves to the elaborator.
- **Translation to and from (M)** [argued]. *From (P):* c : t ≡ u goes to a cell with evidence, |c| to that cell, (ind) to (CYL-ind) at a cell type or at "the cell carries `inv`", (inv) to inv(t; s, s′, l, r; …), and (coh≡) to a coherence with (COH-inv). For c, c′ : t ≡ u, c ≡ c′ goes to an `inv` cell between their cells. This is right by 3.3, which is derivable in (M) too. *From (M),* without towers and user schemes: a derivation of `t inv` goes to an element of Inv(t), by §3. So (P) proves the same invertibilities, and (P) is sound wherever (M) without towers is.
- **Soundness, directly.** Read t ≡ u as the space of paths from t to u in the space of cells. (ind) is path induction. It needs each former to be natural in its parameters along paths, as (CYL-ind) does now. (inv) is completeness: a cell with a left and a right inverse up to paths comes from a path. This holds in the inductive model C and in the coinductively complete D. So the split between the two in `kernel-soundness.md` §46, and its table of rules that fail in C at towers, no longer applies to `inv`.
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
6. **The pentagon.** Its two sides are composites of |α|'s, which are arrow terms, and the filler has type |α| ; |α| ≡ |α| ; |α| ; |α|. The device reads each |α| as an identity.

**≡-variables in (SLOT-coh)** can be contracted by (ind), so the clause "`inv` cells in any slot" is derivable under a condition. This does not extend to (SLOT-coh⊗). See `kernel-without-marks-rules.md` §4.

## 8. For the present kernel, whatever is decided

- **S92 needs no new rule at `inv`.** From inv(t; s, s′, l, r): t⁻ˡ ≅ t⁻ˡ ; (t ; s′) ≅ (t⁻ˡ ; t) ; s′ ≅ s′ ≅ (s ; t) ; s′ ≅ s, by λ, r and l. So the projections can stop computing.
- **Declaring that a given term u is `inv` (E32 (5)) needs no new rule.** Declare y^inv of the type of u, and θ : y → u with θ^inv. Then u is `inv` by (S-conj).

## 9. Open items

The current list is `kernel-without-marks-rules.md` §10.
