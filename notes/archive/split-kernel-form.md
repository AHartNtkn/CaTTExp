# The kernel-facing form of the split marks (2026-12-16, ledger S63)

> **Archived 2026-12-22.** The kernel form of the `split` mark. Split marks are marks of uniform L and are not in the two-tier kernel.

*Thread "Revisit trust policy, split_F and the universe cost". Prompted by point 4 of the external review Anthony forwarded on 2026-12-16 ("generalizing `lsplit`/`rsplit` into a parametric kernel mark `split_F` … feels like formal generalization mistaken for conceptual simplicity"). Revisits ledger S55 (`no-go-reexamined.md` §3, §4.4), which put the parametric mark `split_F` into spec §2.3 on 2026-12-15. Background: S48 (`split-marks-review.md`, `design-decisions.md` §11–12).*

## 0. Result

- **The kernel has one equational split mark, `split`**: every law of the family Split (left and right, every inner cut k ≥ 1, every degree) holds for the inner crossings into the object. Together with `iord` and `ord`, the object marks on the inner letters are again a five-point lattice per object: none, `iord`, `split`, `iord` + `split`, `ord`.
- **The selection family `split_F` leaves the kernel and becomes two theorems** about it (§3):
  - *Family theorem* (S55, already proved at argument level and independently checked): for every decidable set F of Split schemas, V + F is admissible, its equality and reachability are decidable, and the reading ParObsSplit_F is closed under every genuine finite lax limit.
  - *Degree compactness* (new, argued here): a derivation whose types have dimension at most N uses `split` only through the Split schemas of degree at most N + 1. So every judgment proved about a `split` object holds, with the same terms, in every model where that object satisfies only those finitely many schemas.
- **What is given up**: writing, inside the system, a hypothesis "C satisfies exactly the selection F" for a proper selection F, and instantiating a lemma at such an object. No development and no named class of models needs that (§2.3), and the degree-bounded part of it is recovered semantically by degree compactness.
- If the kernel comparison (thread "Compare uniform L and two-tier L as the kernel", `kernel-uniform-vs-two-tier.md`) ends with every object `ord` by default, `split` stays available for non-`ord` objects and nothing here changes. If two-tier L becomes the kernel, `split` is vacuous there (`ord` entails it) and drops out with the rest of the non-`ord` machinery.

## 1. What S55 put into the kernel

Spec §2.3 (2026-12-15): a *schema* is a triple (side, cut k ≥ 1, degree d) with all its substitution instances; a *selection* F is a set of schemas given by a decidable predicate on triples; the mark `(C : ⋆)^{split_F}` says that every law of every schema in F holds for the inner crossings into C; `split := split_Split`. Entailments: `ord` ⇒ `split_F`, and `split_F` ⇒ `split_G` for G ⊆ F, "decided by comparing the predicates, which the kernel does only for the finite descriptions it is given". The per-object filter keeps a split instance iff its schema is in the landing object's selection. The justification was standard 4: inside Split, the two obstructions to equational marks (undecidable admissibility, r8; non-closure under unions, r9) vanish, so the most general family is available.

## 2. Options (standard 3)

### 2.1 The three options

- **A. Parametric `split_F` in the kernel** (S55, the current spec).
- **B. One mark `split` in the kernel; the selection family as metatheory** (adopted here).
- **C. No split mark; `iord` and `ord` only** (S48's option B, the state between 2026-12-14 and the inner-split answer).

### 2.2 Worked examples

1. *The inner strip.* In an object C, the two routes u, v of the crossing of a composite against the paste of crossings (spec §2.3 example (b)) are equal iff the left split at that cut and degree holds in C.
   - A: accepted when C is `split_F` with F containing (left, 1, 4), or `ord`.
   - B: accepted when C is `split` or `ord`. By degree compactness, the lemma holds in every model where C satisfies the Split schemas of degree ≤ 4 (and the proof only reads one of them, below).
   - C: accepted only when C is `ord`. The lemma is not available for objects whose inner interchange is directed but functorial in each variable.
2. *Inverting directed Eckmann–Hilton from one invertible input* (spec §3.6 example (a)).
   - A, B: from `split` (A: a selection containing the relevant schema) and an `inv` input, or from `iord`.
   - C: from `iord` only.
3. *Using a lemma proved under a weaker hypothesis.* A lemma L is proved about an object C that is `split_{left}` in A. It is to be used at an object D.
   - A: D must derivably carry `split_G` with {left} ⊆ G. The kernel has to decide G ⊇ {left}. For the selections written as finite descriptions this is a syntactic check, but for arbitrary decidable predicates inclusion is Π₁ and undecidable, so A needs a fixed description language with decidable inclusion, which S55 left unstated.
   - B: L is proved about a `split` C, and D must be `split` or `ord`. The extra generality of the left-only statement is not available inside the system; degree compactness says L holds semantically wherever D satisfies the schemas of degree ≤ N + 1.
   - C: L needs C `ord` (if it uses a split law at all), and D must be `ord`.
4. *Mark inference* (spec Q3.3, option B: the surface infers the weakest marks a proof needs).
   - A: the marks on one object range over none, `iord`, every selection F, and their combinations with `iord`, and `ord`. That lattice is infinite (selections are arbitrary decidable predicates), so "find the minimal assignments" is no longer a search over a finite lattice. It would need a separate analysis of which schemas a proof uses.
   - B: five points per object. The search Q3.3 describes is finite and decidable.
   - C: three points per object.
5. *A model class.* Gray categories' interchangers are functorial in each variable (the inner-split answer §9: algebras of V + Split are exactly the V-algebras with interchangers functorial in each variable at every cut). That is the class `split` names. No class is known whose objects satisfy a proper nonempty sub-selection of Split and no more. T₁₂ satisfies exactly the two degree-4 schemas and fails the degree-5 ones (r9 Response 2), but T₁₂ is a construction of the project, not a class anyone has asked about, and S48 removed its two marks for that reason.

### 2.3 Comparison

| | A. `split_F` parametric | B. one `split` + theorems | C. `iord`, `ord` only |
|---|---|---|---|
| Hypotheses expressible about inner interchange | every decidable selection | none, `split`, `iord`, `ord` and combinations | none, `iord`, `ord` |
| Consequences of a split law available at non-`ord` objects | yes | yes | no |
| Entailment and substitution checks | inclusion of selections: needs a description language with decidable inclusion | lattice of five points | lattice of three points |
| Mark inference (Q3.3 B) | infinite lattice | finite | finite |
| Generality of a proof about `split` objects | stated in the system | stated semantically (degree compactness) | n/a |
| Named model class for the extra hypotheses | none known | Gray-like interchange (functorial in each variable) | n/a |
| Kernel text | selection language, per-object union of selections, predicate comparison | one mark, one filter | none |

**Why B.** Standard 4 says to default to the most general version until there is a concrete reason to specialize. Three concrete reasons apply to A's extra generality, and none to `split` itself:
1. *A is not fully specified as a decidable system.* Its entailment `split_F ⇒ split_G` needs G ⊆ F decided, and inclusion of decidable predicates is undecidable. Making A decidable means fixing a description language for selections (for example finite unions of boxes sides × cut-range × degree-range) and proving inclusion decidable for it. That language is a design choice with no model class behind it.
2. *A breaks the finiteness that mark inference relies on* (example 4).
3. *The generality is not lost.* What A states in the system, B states as a theorem about the system. The family theorem says every selection is a sound and decidable extension, and degree compactness says that every proof about `split` objects is already a proof about objects satisfying a finite selection. Nothing that a development needs depends on the selection being written inside the system (§2.2 example 5; S48's overturn condition has not been met by any development).

B over C is the comparison S48 already made (`design-decisions.md` §12): `split` is canonical (the whole family, self-dual under D_all), names a real class (Gray-like interchange), and is strictly weaker than `ord` for every consequence of a split law, so standard 4 keeps it.

**What would overturn this.** A development or a named class of objects that needs, as a hypothesis inside the system, a proper sub-selection of Split that `split` cannot replace. Then A comes back, with a description language that has decidable inclusion. Adding it is a conservative extension of B (§3.3), so no proof written under B would break.

## 3. The theorems that replace the parameter

### 3.1 The family theorem (S55)

For every set F of Split schemas (each schema with all its substitution instances) given by a decidable predicate:
- V + F is admissible, by the charge invariant of the inner-split answer (§10 there), which survives omitting schemas;
- equality and reachability in F_{V+F}(Γ) are decidable, uniformly in Γ (only step 5 of the answer's §7.3 depends on F, and it needs only membership in F);
- ParObsSplit_F is closed under every genuine finite lax limit, with any marking, degree-bounded selections included;
- the per-object filter (keep an instance iff its schema is in the landing object's selection) gives a decidable, admissible theory V + F(Δ).

Status: argued and independently checked (`no-go-reexamined.md` §3.2, §4.4). Agda: the selection lattice, its closure under the mirror, monotonicity of the mark rules in the selection, and `ord` carrying every selection, on the degree-4 cut-1 rule data (`Uniform/SplitSelect.agda`).

### 3.2 Degree compactness (new)

**Lemma D (degree locality).** Let S be a set of Split schemas and Δ a finite pasting context. For every n, the n-skeleton of F_{V+S}(Δ) depends only on the schemas of S of degree ≤ n. That is, if S and S′ contain the same schemas of degree ≤ n, the identity on generators induces an isomorphism of the n-skeleta of F_{V+S}(Δ) and F_{V+S′}(Δ), compatible with the projections to 𝔉(Δ).

*Argument.* A schema of degree d is an equation between two d-cells (the operands of I_d have degree d − 1; inner-split answer §2). In a theory presented dimension by dimension, an equation between d-cells identifies d-cells and makes some (d + 1)-cells parallel. It never identifies cells of dimension below d. The admissible theories of spec §2.3 are presented this way (generators with explicit boundaries, requirement 1), and the answer's equality procedure is recursive in the same sense: "Equations in lower degrees are evaluated when normalizing the arguments and flanks of a higher call" (answer §2), never the other way round. So the cells of dimension ≤ n, and equality between them, are generated by the generators and the equations of degree ≤ n. ∎ [argued; independent check owed, S63(a)]

**Theorem D (degree compactness).**
1. *Acceptance.* The side condition of a coherence head Δ ⊢ t →_A u, with t, u of dimension n, holds in F(Δ, μ_Δ^eq) computed with Split iff it holds computed with Split_{≤n+1}, the schemas of degree ≤ n + 1. *Proof.* The vertices of the search are n-cells, witnesses are paths of letters between them, and their values are (n + 1)-cells; the forced condition compares values. Everything the side condition reads lies in the (n + 1)-skeleton, so Lemma D applies. ∎
2. *Marks.* The clauses that read `split` (spec §3.6: (INN-fac_S), the split branch of (OP-inv_S′)(iii)) are sound for an (n + 1)-cell letter when the split schemas of its own degree hold at the landing objects. *Argument.* In the strict-inverse semantics of §3.6, the inverse of I(A, B) with A invertible is I(A⁻¹, B) after transport, and both inverse equations are equations of (n + 1)-cells obtained from the split law at degree n + 1 and the unit law. [argued]
3. *Derivations.* Let 𝒟 be a derivation in which every type has dimension ≤ N. Read every `split` mark in 𝒟 as `split_{≤N+1}` (the selection of all schemas of degree ≤ N + 1). Then 𝒟 is still a derivation, with the same terms. *Proof.* By 1 and 2 at each rule instance, and the former rules for marks (T-lim, (O-init)) hold for every selection (§3.1). ∎
4. *Corollary (semantic generality).* Every judgment derived about `split` objects, with types of dimension ≤ N, is valid in every model in which those objects satisfy only the Split schemas of degree ≤ N + 1 (in the ParObsSplit reading). That is a finite set of schemas.

**Remark (finer selections).** Degree compactness bounds the schemas a proof can use by degree. A finer report, the schemas a proof actually uses, exists for judgments that read the side condition only through equalities and reachability: the checker's witnesses are finite paths of listed instances, each of one schema, and those schemas suffice. For the forced condition it is not clear: with fewer schemas, F(Δ) is finer and may have more simple witnesses, so a head forced under Split may fail to be forced under the used schemas alone. Whether "the schemas the checker's witnesses use, closed under what the forced condition needs" is computable and suffices is open (S63(b)). The degree bound always suffices.

### 3.3 Conservativity of the parametric extension

Let K_sel be the kernel with A's marks `split_F` added (the spec text of 2026-12-15). Then K_sel is conservative over the kernel with `split` alone, for judgments whose contexts carry no proper selection mark. *Argument.* In such a context, a proper selection mark on an object term can be derived only by entailment from `split` or `ord`, or by a former rule from components that carry it, and by induction on the former rules every such object also carries `split` or `ord`. The acceptance and mark rules are monotone in the selection (`SplitSelect.invF-mono` on the rule data; spec §2.3 "Substitution only strengthens" in general), so each use of a selection mark can be replaced by a use of `split` on the same object. ∎ [argued]

So adding A later, if something needs it, breaks no proof written under B.

## 4. What changes

- Spec §0.4, §2.3, §3.2, §3.6, §3.9, Q3.3 and the README table: `split_F` replaced by `split`; §2.3 states the family theorem and degree compactness as theorems about the kernel.
- `no-go-reexamined.md` §3.2's proposal is annotated: adopted on 2026-12-15, then moved to metatheory here.
- `Uniform/SplitSelect.agda` is unchanged in content. Its header now says it formalizes the metatheory of selections (the family's lattice and the monotonicity behind §3.3), not a kernel mark.
- Ledger: S55 updated, S63 opened with (a) the independent check of Lemma D and Theorem D, (b) the finer-selection remark.
