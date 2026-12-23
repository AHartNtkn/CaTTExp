# What is in the kernel for an ad hoc reason

*2026-12-23, thread "Rebuild invertible cells in CaTT style" (S105). Anthony: everything added on a "no finite list can say it" justification is to be removed, and reproducing its behaviour becomes an open question. This is the list for the whole sheet. The reasons are read from the notes and the spec. Nothing is removed from the spec by this note.*

**The test for keeping a rule** (Anthony, same day): it gives a result that we want. That a model refutes a rule shows only that it is not derivable, and is no reason to keep it.

**Kinds.**
- **N**: the stated reason is that no finite data, or no finite list, can express it.
- **L**: a closed list that grew one item at a time.
- **S**: it is there only so that another rule can mention it.
- **–**: none of these. The last column then says what it is.

## 1. To remove

| Item | Kind | The reason given | What happens to it | Open question, owner |
|---|---|---|---|---|
| five fibration types, (proj), (inst), (fib), certificates, stages | N | "`cocart` has one clause for each level of homs … No finite list of rules replaces that" (`fixed-marks-kernel.md` §3) | removed | fibrations by finite transport data. "Settle the kernel mark judgment" |
| (FIB-tr), λ_c, λ°_c, (tr-mark), (tr-lift) | S, L | "It is not derivable from (CF-1), (CF-hom) and (CF-wh), which lift only families that factor through B × ⟦D¹⟧" (sheet §7). So it repairs the definition of the fibration types | removed with them, if transport is the definition | does (tr-lift) follow from transport on the lax comma? The same thread |
| `gp°` and the structures attached to fillers | S | they supply elements of the fibration types | removed with them | the same |
| the list Q(b) and the fibration motive in (ind) | S | "This clause is primitive. It says that the five fibration types are properties" (spec §3.2) | removed | none once a fibration is a context |
| the five witnesses `coh`, `data`, `lift`, `cmp`, `const` | L | one for each old source of marks | removed: cells have type ≡ from the start | `invertible-cells-by-coherence.md` §5. This thread |
| refl, (ind), comp, path, path° | – | an eliminator from type theory, not a CaTT rule | removed: derived from the coherence rule | the same, §4 |
| label `inv` on a (CELL) of a signature (**out of the spec** 2026-12-23) | N | "It cannot go: … no finite list of plain entries says that a cell is invertible" (`signatures-reduced.md` §2) | an entry r : u ≡ v | `uniform-kernel-from-literature.md` §2.1, with the condition of `invertible-cells-by-coherence.md` §4. "Rewrite the kernel summary sheet" |
| labels `ps`, `mix`, and `inv` on operations; their table of conditions (**out of the spec** 2026-12-23) | L | each came with a use | derived from the row above | the same |
| label `inv` in planar contexts | L | "an exception for \|c\|" | an entry c : x ≡ y | this thread |
| labels μ on an index (**out of the spec** 2026-12-23) | S | they say which entries of a cone are invertible | the cone is given as a context, with entries of type ≡ | "Rewrite the kernel summary sheet" |
| label `mix(A\|Φ)` in A\ᵐC | S | the square has the apex inside a cotensor, so it is not a cone entry | removed with (C1′), see §2 | this thread |
| `linv_p` on a sort, p ≥ 2 (**out of the spec** 2026-12-23) | – | none given | **no wanted result found** (`why-primitive.md` §0). Removed with V_d(F) | none |
| V_d(F) among the `lim` objects, label `linv_p` on a sort (**out of the spec** 2026-12-23) | S | V_d is allowed only for `linv_p` on sorts (`why-primitive.md` §2) | removed from signatures | which uses of `linv_p` on a carrier remain (T-init, F_k)? This thread |
| `grpd_k` on a unary operation p : S → T (**out of the spec** 2026-12-23) | – | "for a family of groupoids over a directed X" (spec §9.3) | **no wanted result found**, no instance is named. Removed | none |
| the class `acc`, (PAR) (**out of the spec** 2026-12-23) | L | formation classes extended case by case: colimits, ⊗, ×, homs, nested μ | sources are `lim` objects or lists of them | derived for colimits, ⊗ and every nested signature in use (rose trees). Not covered: P × (U ⊗ V), and nested signatures with boundaries that are not recursors. **No use of either was found** (`brep-without-higher-cells.md` §4) |
| (DESC_{k+1}), k ≥ 1, at directed θ | – | completes the equivalence | **no wanted result found**. At θ of type ≡ it stays | none. Its owner confirms that no use is known, and that it follows from k = 0 [argued]: a k-cell E → E′ over S is a map from E into the fibrewise lax cotensor of E′ by ⟦Dᵏ⟧, which is a fibration (Gepner–Heine 2608.02592, Cor. 2.3.24) and is stable under restriction |
| (higher) for BREP | S | states the universal property at each dimension | derived from uniqueness for maps and one statement about shapes, unchecked | `brep-without-higher-cells.md` §7. "Rewrite the kernel summary sheet" |
| base parts of entries (d♭, d°, β♭, r°) | – | they give the value of an entry in a fixed model | **stay**, in a shorter form. Without them a target over Γ is unsound: (X, a : ⊤ → X, p : X → Z) has no initial model | `brep-without-higher-cells.md` §5 |
| filler tables of limits (**out of the spec** 2026-12-23) | S | the leg over a composite needs a filler, because the cone is computed from Θ | not needed if the cone is given as a context | tables for descent data stay open. The same thread |
| (G-abs) | S | its only use left is (T-hom-pt) | one operation of fixed arity, or nothing | is (wh) derivable? "Check the strict inner interchange proof". *Answer: nothing. Statements are made over the core, with (gen)* |
| (CONN) | L | two particular maps added to `const` on 2026-12-22 | removed. No proof that survives uses it (`core-and-points-operations.md` §3), and no wanted result was found (`wanted-results.md`) | none |
| the closed list of operation symbols in §5 | L | it lists what §7 needs | after the removals only the operations of descent are left | – |

## 2. Not of this kind, but not uniform yet

| Item | What it is | What to do |
|---|---|---|
| FULL | the sub-object on the points with a given property. Wanted: the full subcategory of objects with a property, with all arrows between them. Its introduction rule binds a point, which no CaTT operation does | the full image of a family of objects, an initial model, with the operations (img) and (gen): `full-by-image.md`. It covers properties of families of objects too, with a cone entry over a groupoid |
| (A1) | the empty list of inputs is ⊤. Wanted: evaluating a two-input map at a point ⊤ → A | keep the statement. It would be better as part of (SLOT-coh): an input ⊤ may be dropped. "Settle chapter 8's multimap judgment" |
| (C1′), with the label `mix(A\|Φ)` | × is ⊗ with its mixed cells inverted. Function objects do not need it: a cone has an entry e : A × W → C, and A\ᵐC is its universal object | the label goes. **(C1′) stays**, as an operation. Wanted: the arrows of A\ᵐB are the natural transformations given by components and invertible squares (`full-by-image.md` §5) |
| `mix(P\|Q)` | a definition, Inv(□_t). Wanted: a pseudo-natural transformation, and through (C1′) an arrow of A\ᵐB | keep the definition. It is no rule: §2.1. Its graded target clause is dropped |
| (eqv) | an arrow with an inverse is an invertible cell. Wanted: using an equivalence that a user has proved | keep, as one operation: `invertible-cells-by-coherence.md` §2.1 |
| (SLOT-coh): invertible cells anywhere, directed cells only in last slots | the condition was extended case by case. After the change the first half is the contraction | one condition for directed cells is open. "Settle chapter 8's multimap judgment" |
| (DESC-univ) beside (DESC_{k+1}) | descent along the base, and for maps. One of them may follow from the other | open, S59. "Extend classifiers and fibration colimits" |
| the rules at v = −, by the duality D | every rule of §7 is there twice, through a program | shrinks with §7. Whether v = − follows from v = + is open |

### 2.1 `mix` and its clauses

*2026-12-23. The coordinator asked whether `mix` is still a rule, and who needs its graded target clause. Argument level.*

**`mix` is an abbreviation.** t mix(P|Q) stands for the two entries of Inv(□_t). (C1′) is the only rule that mentions it, and there it is written out. Its clauses are lemmas about □_t:

| Clause | What it is now |
|---|---|
| closure under cuts | substitution |
| *conj* | induction on t ≡ t′, one instance of the coherence rule |
| (MIX-intro) | substitution of the universal arrows. The version that tests X only at ⊤ and ΣA′ is gone, since it was a test at points |
| *source*, groupoid on the left | the arrow of P is some \|c\|. Contracting c makes □_t an identity: one coherence |
| *source*, groupoid on the right | the same, once an arrow (⟦D¹⟧, V ▸ U) into a groupoid U is some \|c\|. That is D¹ ⊗ U ≃ D¹ × U, **open**, with "Verify the repaired inner interchange proof" |
| *target, graded* | **dropped**, see below |

**The graded target clause.** It says: P with `linv_p`, Q with `linv_q`, Z with `grpd_{p+q}` give t mix(P|Q). Its proof used the test at a generic point. I looked for a result in `wanted-results.md` that uses it, and found none:
- *Functions into sets and groupoids,* for example the diagonal of ℕ → (ℕ → ℕ): the function object A\ᵐC has its evaluation out of A × A\ᵐC directly. With A\C, the source clause at ℕ is enough.
- *Natural transformations into an ordinary category:* the user gives invertible squares, which exist because homs are sets, or uses A\ᵐC from the start.
- *L-×,* A × W and A ⊗ W have the same maps into a `grpd_{p+q}` object, is a restatement of the clause and is used by nothing on the list. It goes too.

If a use turns up, the statement to derive is the case p = q = 1: into an (∞,1)-category, every map out of A ⊗ W is one out of A × W. It would need cells of level 2 into a `grpd_2` object at an inner gap, which is the open item above one level up.

### 2.2 Fewer rules: answers to `rules-from-wanted-results.md` §4

*2026-12-23, argument level, unchecked.*

**1. The binder of BREP goes (its §4.1). Agreed.** The rules are: limits, with Λ, β and uniqueness, and initial models, with η, rec and uniqueness. No premise is over a variable model.
- *The step in doubt: does a derived rule need β at an open term?* I searched the spec and the notes that prove derived rules for (BREP-β) and Λ over a signature. Every use found builds an operation or a datum of μΔ (`binder-representability.md` Prop. B.1, `generic-model-labels.md`, `grpd-datum.md` §§(iii), (v)), or is about the binder itself (`chosen-cells.md`, `signatures-reduced.md` §1). η gives the first kind directly, and the second kind goes with the rule. This was a search for the names of the rules, so a use under another name could be missed. "Rewrite the kernel summary sheet" found one: the type of a model morphism needs the terms s inside a signature to be natural in the model (`sheet-section-6-two-forms.md`).
- *That use does not need the binder.* It is enough that s passes only through `lim` expressions, objects over Γ included. Then its naturality is built by recursion on s, from the cells of the model morphism and the uniqueness of limits and of initial models. Sources and targets already have this condition, so it is one condition for everything that a signature contains. All signatures in use meet it, Img(g) included. A term that passes through X\X is excluded. There a model morphism does not act, and the binder's rule rests on parametricity.
- *Uniqueness in every dimension* needs no rule for cells. It follows from rec and uniqueness at all models, applied to the models of loops (Prop. B.1, step 5). For limits it is `brep-without-higher-cells.md` §2.
- *It also removes a cost.* That (BREP-β) holds for every open term is Theorem R, the hardest part of the soundness proof. Without the binder the soundness of the rules does not need it.

**2. One coherence rule (its §4.2). Agreed that it is one rule. The pattern may not be restricted to a plain pasting context.**
- (coh) is the case Δ = Θ of (coh′), with nothing contracted, so one rule should be displayed.
- *Why cells of type ≡ must stay in Θ.* Move a cell d : P(a, refl) ≡ Q(a, refl) along c : a ≡ y, where P and Q are terms with other formers. Only c is contracted. What is left is the type P(a, refl) ≡ Q(a, refl), over a context that contains d. It has to be an instance A₀[ρ]. The pattern is "p, q, d : p ≡ q, with the type p ≡ q", and it has a cell of type ≡. Over a plain Θ, A₀ would be an identity between two coherences of equal value, and d cannot be used. The argument in §4.2 there says that the disk pattern has no cell of type ≡. That is true only when d is an arrow.
- Induction for such d could still be built by recursion on the dimension, as before (coh-β). That is longer, and gains one word in the rule.

**3. Substitution of multimaps is a coherence (its §4.5). Agreed.** It is the operation case over a tree, and a chain gives CaTT's composite. The list of allowed heads then goes.

**4. One notion of pasting context.** This bears on its §4.3, which would drop directed cells from planar contexts. It would leave two kinds of context: chains with directed cells, and trees without. The present condition gives one:

> A **pasting context** is a linear tree of multimaps, with a pasting diagram of cells at each vertex that has no input to its right. SC is decided in the free structure on it.

When every multimap has one input this is a chain ΣΘ₁ ∨ … ∨ ΣΘₙ, which is a pasting context of CaTT. So the condition "nothing to the right" is part of one definition, and the argument of §4.3 there is a proof that the general case is sound. *Checked* (`reviews/one-pasting-context-check-2026-12-23.md`): items 3 and 4 hold. The two devices are one if the planar one is stated hom by hom, as a Gray tensor of the diagrams at the vertices, grafted along the tree. The list former ⟪–⟫ stays a head.

*The exception for inner gaps.* One more shape is accepted: the cells of a single multimap, all in one gap g. I had proposed to derive it. The check finds that this costs something: 1_a holds only up to ≡, and |c| in an inner gap is no longer a coherence, so it cannot stand inside a pattern. So the shape stays.

*A definition that contains both cases* (proposal, unchecked). A list of two shapes suggests that the definition is not yet the right one. Fix a gap g between the leaves of the tree. A vertex *touches* g if g lies between two of its inputs, before its first one or after its last one, with nothing of the vertex's own subtree on the other side.

> A **pasting context at g** is a linear tree of multimaps, with a pasting diagram of cells in the gap g at each vertex that touches g.

With g the last gap, the vertices that touch it are those with nothing to their right. With one vertex, it is the exception. New are the trees where g is an inner gap and several vertices touch it: the left neighbour's right edge, the meeting vertex, and the right neighbour's left edge. To check: that the order of the Gray tensor factors is determined there, and that the device is sound. If it is not, the two shapes stay as they are.

### 2.3 Are initial objects not limits?

*2026-12-23. Anthony's question, about dropping the binder ∀Δ.X. Argument level, unchecked. It weighs three designs. (c) is `rules-from-wanted-results.md` §6.*

**They are.** The initial object of a category is the limit of its identity functor. So an initial model is the limit over all models, and ∀Δ.X says exactly this. The unification is real. The question is what a cone over *all models* is, when a rule has to ask for one.

- Over a finite diagram a cone is finite data: a leg for each object and a cell for each arrow.
- Over all models it is a map c_σ : W → A for each model σ, a cell h ∘ c_σ ≡ c_τ for each morphism h, a cell for each composable pair, and so on in every dimension. That is not finite data.
- The binder asks for the legs only, as one term c over a variable model. It then assumes the rest: (BREP-β) says that every such term is natural. So the rule is "initial models are limits", together with "every term that can be written is natural in the model". The second part is parametricity, and it is a separate assumption.

**In the other direction it is a theorem.** Suppose only that μΔ is initial. Let c be a family over a variable model X, natural along the one map rec_X : μΔ → X. Then f := c[μΔ, η] is the unique map W → μΔ with rec_X ∘ f ≡ c. So initial models are limits, for all families that are known to be natural. By §2.2, item 1, naturality is derived for every term that passes only through `lim` expressions. What the binder adds is naturality for the other terms, for example one through X\X.

| | (a) binder, trimmed | (b) two rules | (c) one rule with a direction |
|---|---|---|---|
| Ideas | limit over a finite diagram inside a variable model | limit; initial model | structure on an object; morphism of structures; the first or the last one |
| Rules | object with legs, Λ, β, uniqueness, and (BREP-cone) at Φ = X. The last cannot be derived (`binder-representability.md` B.2) | universal structure, existence, uniqueness, each twice | universal structure, existence, uniqueness |
| Premises | over a variable model | over Γ | over Γ |
| Assumed beyond the wanted results | naturality of every open term | nothing known | nothing known |
| Soundness | needs Theorem R (parametricity) | first and last structures exist in Cat_ω | the same |
| Canonicity by gluing | (BREP-β) has to be shown again in the glued model, so parametricity again (`kernel-soundness.md`, step 3 of the plan after row 8) | the glued model needs its own limits and initial models | the same |
| "An initial model is a limit" | is the rule | theorem, for natural families | theorem, for natural families |

**Recommendation: (c).** (a) replaces two rules by one, but needs a cone clause for one case and a strong assumption about all terms. (c) also has one rule, and makes no such assumption. (b) is (c) written out twice.

**Is the direction a second rule in disguise?** It is one idea with two instances, and neither instance gives the other.
- *What is shared:* the notion of signature, of structure, and of morphism, σ_d ; T(h) ≡ S(h) ; τ_d, and all three clauses. A cone over a diagram is a structure whose targets are over Γ. Nothing in the clauses depends on the direction except which end of the morphism is the universal one.
- *What differs* is the condition: for the first structure every *target* preserves limits, for the last one every *source* preserves colimits. The two conditions are mirror images. This is like the operation case in CaTT, whose condition asks one thing of the source and the mirror image of the target. It is unlike it in one respect: in CaTT both ends occur in one instance, and here an instance has one direction.
- *It has to be there.* The ambient has no duality that exchanges the two. In Cat_ω, A × – preserves colimits and A ⊔ – does not preserve limits.

**One condition to look at again.** In (c) the last structure is allowed only when targets are over Γ. The mirror image of the first condition would also allow the carrier in a target. That gives coinductive objects, X → A × X for example. The counterexample to final models in spec §9.3 has a source that does not preserve colimits, so it does not apply. The wider condition is simpler and stronger. Whether the strength is wanted is not settled: streams are derived already, and infinite trees whose branching depends on the label are not, without descent (`coinductive.md` §4). `wanted-results.md` does not mention coinductive objects, and it should say yes or no. Until then the restriction stays.

**The four comparisons** (§7 there). I take both reductions. A product is the tensor with its mixed cells inverted, for lists of any length, and (A1) and (C1′) are lengths 0 and 2. Img and Core are inverse to each other, which is (img) and (gen).

## 3. Not of this kind

- **The type t ≡ u.** This one needs saying plainly. The spec does justify it by "no finite context of arrows presents an invertible cell" (§3.1, "Something has to be primitive"). That is reason N, and the paragraph should go. The type itself is the cell type of Brunerie's type theory, which has CaTT's one rule. It has a finite rule, stands for no infinite data, and nothing in the kernel is an exception because of it. So I propose to keep the type, with the coherence rule as its only rule, and to drop the justification.
- **(coh)**, contexts, substitution: CaTT.
- **BREP** at a limit and at an initial model, with (LIFT): the universal properties. Closed data and a substitution, like coh.
- **(DESC₀)**: gluing objects over a colimit. It has content that the universal property of the colimit does not have.
- **Multimaps and planar composites**: no statement about single maps gives A\C.
- **`grpd_k` and `trunc n` on a fixed object**: abbreviations for two or three ordinary entries. No rule mentions them. As labels on sorts they are abbreviations too, and go with the labels.
- **Opaque definitions**: they hide a body and add no strength.

## 4. Order

1. The fibration types and what hangs on them (first four rows). Under way in "Settle the kernel mark judgment".
2. Sheet §4 and chapter 3: witnesses, (ind), planar label, comparison cells of type ≡. This thread, on top of 1.
3. Signatures and cones: labels, `acc`, V_d, filler tables of limits. "Rewrite the kernel summary sheet", on top of 2.
