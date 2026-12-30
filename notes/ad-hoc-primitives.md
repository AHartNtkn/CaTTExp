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
| five fibration types, (proj), (inst), (fib), certificates, stages | N | "`cocart` has one clause for each level of homs … No finite list of rules replaces that" (`archive/fixed-marks-kernel.md` §3) | removed | done: Fib(X), a finite list of cells (sheet §7) |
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
| (DESC-univ) beside (DESC_{k+1}) | descent along the base, and for maps. One of them may follow from the other | done: (DESC-maps), one finite operation (sheet §7) |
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

*A use has turned up in the literature list, and the case p = q = 1 is derived for it in `literature-rows-written-out.md` §6 (unread).* If a use turns up, the statement to derive is the case p = q = 1: into an (∞,1)-category, every map out of A ⊗ W is one out of A × W. It would need cells of level 2 into a `grpd_2` object at an inner gap, which is the open item above one level up.

### 2.2 Fewer rules: answers to `rules-from-wanted-results.md` §4

*2026-12-23, argument level, unchecked.*

**1. The binder of BREP (its §4.1).** *Revised 2026-12-23.* I had agreed to drop it, with two reasons that do not count: that its β is hard to prove sound, and that no listed result uses it at an open term. The first is a reason for having a rule. The question is taken up again in §2.3. What the search found stays useful:
- In the present spec, β at an open term is used to build the operations and data of μΔ, and to type a model morphism: the terms s inside a signature have to be natural in the model (`archive/sheet-section-6-first-or-last.md`). With (nat) of §2.3 that cell is given for every s, and a signature needs no condition on the terms inside it.
- Uniqueness in every dimension needs no rule for cells (Prop. B.1, step 5 of `binder-representability.md`; `brep-without-higher-cells.md` §2 for limits).

**2. One coherence rule (its §4.2). Agreed that it is one rule. The pattern may not be restricted to a plain pasting context.**
- (coh) is the case Δ = Θ of (coh′), with nothing contracted, so one rule should be displayed.
- *Why cells of type ≡ must stay in Θ.* Move a cell d : P(a, refl) ≡ Q(a, refl) along c : a ≡ y, where P and Q are terms with other formers. Only c is contracted. What is left is the type P(a, refl) ≡ Q(a, refl), over a context that contains d. It has to be an instance A₀[ρ]. The pattern is "p, q, d : p ≡ q, with the type p ≡ q", and it has a cell of type ≡. Over a plain Θ, A₀ would be an identity between two coherences of equal value, and d cannot be used. The argument in §4.2 there says that the disk pattern has no cell of type ≡. That is true only when d is an arrow.
- Induction for such d could still be built by recursion on the dimension, as before (coh-β). That is longer, and gains one word in the rule.

**3. Substitution of multimaps is a coherence (its §4.5). Agreed.** It is the operation case over a tree, and a chain gives CaTT's composite. The list of allowed heads then goes.

**4. One notion of pasting context.** This bears on its §4.3, which would drop directed cells from planar contexts. It would leave two kinds of context: chains with directed cells, and trees without. The present condition gives one:

> A **pasting context** is a linear tree of multimaps, with a pasting diagram of cells at each vertex that has no input to its right. SC is decided in the free structure on it.

When every multimap has one input this is a chain ΣΘ₁ ∨ … ∨ ΣΘₙ, which is a pasting context of CaTT. So the condition "nothing to the right" is part of one definition, and the argument of §4.3 there is a proof that the general case is sound. *Checked* (`reviews/one-pasting-context-check-2026-12-23.md`): items 3 and 4 hold. The two devices are one if the planar one is stated hom by hom, as a Gray tensor of the diagrams at the vertices, grafted along the tree. The list former ⟪–⟫ stays a head.

*The exception for inner gaps.* One more shape is accepted: the cells of a single multimap, all in one gap g. I had proposed to derive it. The check finds that this costs something: 1_a holds only up to ≡, and |c| in an inner gap is no longer a coherence, so it cannot stand inside a pattern. So the shape stays.

*One definition for all cases:* `one-pasting-rule.md` §1. A context is a planar tree, a vertex may have its cells in any one gap, and the word of inputs decides whether the whole is a cell and in which gap. "Nothing to the right" and the inner-gap shape are both cases, and (eqv) can be stated in every gap. This is the form to use.

*The unit.* That note offers to replace (A1) by a unit case of the coherence rule: an input ⊤ counts as no input, and the empty context pastes to a point of ⊤. I would keep (A1) as an operation. Both are sound and assume the same thing. But the unit case puts a limit into the condition of the coherence rule, and needs an exception, that ⊤ is not the target of an entry. As an operation, (A1) is length 0 of "a product is the tensor with its mixed cells inverted", next to (C1′) at length 2 (§2.3, end). What the unit case would add is that the laws of weakening are coherences and may stand inside a pattern. If a derivation needs that, the choice should be made again.

### 2.3 Are initial objects not limits?

> **The rule on the sheet has changed since** (`morphisms-by-contraction.md`): (nat) is a contraction rule, and the type of a morphism needs no program. The (nat) of this section is the derived (nat-c).

*2026-12-23. Anthony's question, about dropping the binder ∀Δ.X. Second version. The first counted "parametricity is hard to prove" against the binder. Anthony: "hard to prove is why it's worth building it in in the first place." Only something false counts against a rule. Argument level, unchecked, except where a source is named.*

**They are.** The initial object of a category is the limit of its identity functor, so an initial model is the limit over all models. A cone over all models is a leg for each model, a cell for each morphism, and so on in every dimension. The binder asks for the legs, as one term c over a variable model, and gives the rest: every open term is natural in the model.

**Is anything false with it?** Nothing is known to be. In Cat_ω it is Theorem R (`theorem-r-proof.md`, argued). For the operations of the new kernel it follows from the same argument, taken pointwise in diagrams (`canonicity-new-kernel-assembled.md`, row "BREP-β at open terms"). I looked for a counterexample among the new formers. Terms that branch on a variable object would give one, and without universes there are none.

#### The rule: the first or last structure, and naturality

From `rules-from-wanted-results.md` §§6.2, 6.3, with one repair. Σ is a signature with carrier X. A structure is an instance of Σ, and a morphism h : σ → τ has a cell σ_d ; T(h) ≡ S(h) ; τ_d for each entry.
```
(form)     U : ⋆,   υ : Σ[U]
(lift)     σ : Σ[A]                       ⟹   [σ] : υ → σ  (first)    [σ] : σ → υ  (last)
(unit)     [υ] ≡ 1
(nat)      Γ, Σ ⊢ c : S ▸ T,  h : σ → τ   ⟹   nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ],    and for cells c of every dimension, relative to their ends
(nat-β)    nat_c(1_σ)  ≡  the coherence cell  c[σ] ; T(1) ≡ S(1) ; c[σ],                 σ any structure, and for cells c of every dimension
```
- *Covariant* expressions, a grammar (corrected 2026-12-23 after `reviews/sheet-section-6-draft-check-2026-12-23.md` §1; "a map acts on it" is not enough, since it admits X ↦ (X → 2) → 2):
  ```
  F ::= K | X | μΣ′ | ∀Σ′        K over Γ;   Σ′ first, with X only in sources;   Σ′ last, with X only in targets
  ```
  "X" is any carrier of Σ, and "only in" speaks of the types of the entries. The terms inside are free. The action of h on μΣ′ and ∀Σ′ is the lift of the structure that h moves. ⊤, limits and A\F, F/A, A\ᵐF are cases of ∀Σ′. Tensors, products with K, |X|, coproducts and pushouts are cases of μΣ′. ∀Σ′ may itself be coinductive, as in streams of X.
- *`lim`* expressions are those without μΣ′. *Linear* expressions are X itself, S ⊗ K, K ⊗ S, K × S, S ×_G K over a groupoid G, |S| and |S|_k, for S linear and K over Γ. |W| is needed for the core, which is the last structure of (W, e : |W| → Y). It is linear because |–| is a left adjoint. **Changed 2026-12-23:** the core is the last groupoid over Y, with the datum Inv(ev₁) allowed on the carrier. So |S| is no source any more, and linear expressions are X and N ×_P X (`what-could-still-go.md` §1.2, `sheet-as-one-design.md` §7).
- *First:* every target is `lim`, and a **base** t, a structure over Γ, is displayed. Structures come with a morphism to t, and morphisms are over t. The structure map p : X → t may be used in the types of entries, as in (SORT) of the sheet. At the base itself p is 1, and in the type of a morphism p is moved by the cell that says the morphism is over t. When no object over Γ occurs in a target, t is ⊤ and is left out. *Without t the rule is false:* (X, z : ⊤ → X, p : X → A) has no first structure when A has two elements, since p(z) is preserved. A constant target does not preserve the empty limit.
- *Last:* in each entry **exactly one** source is linear, and the other sources are over Γ. Targets are covariant. *Without "exactly one" the rule is false:* (X, m : (X, X ▸ A)) has no last structure, already for sets.
- There is no condition on the terms inside Σ, which may use opaque definitions. With `lim` targets only, *last* would give the same polynomial examples in another form: the conatural numbers, X → ⊤ ⊔ X, are also a : X → {zero, succ} with b : X ×_A E → X. What would be lost are targets that are not polynomial, such as finite sets of elements of X, as in transition systems with finite branching.
- *First* is the initial model. *Last* is the following. With targets over Γ this is the limit, and with X in the targets it is a coinductive object.
- Uniqueness follows from (nat) at c := [X] and (unit), at every level (Lemma U below).
- The premise of (nat) is over exactly Γ, Σ. A further variable whose type mentions X, such as p : ⊤ → X or f : X → A, is not allowed: the statement could not be formed, or would be false.
- **It is enough to state (nat) and (nat-β) for maps c** (`reviews/sheet-section-6-draft-check-2026-12-23.md` §2). A cell c between multimaps is a multimap with one more source ⟦D¹⟧, by (shape), and ⟦D¹⟧ is over Γ. So (nat) for that map gives (nat) for the cell, with the ends compared by the lemma below. The same holds for ⟦Dᵏ⟧. The text of the rule then has one dimension only. What follows about cells c is a consequence.
- **In (nat) the term c may be a cell of any dimension, directed or not. h is always a morphism, never a cell between morphisms.** For θ : c → c′ the statement is that θ[σ] ; T(h) and S(h) ; θ[τ] agree, with ends moved by nat_c(h) and nat_c′(h). S and T act only on the map h, which is defined for every covariant expression.
  - *Cells k : h ≡ h′ of type ≡ need no clause.* Contract h′ and k.
  - *Directed cells k : h → h′ are not covered.* The action S(k) does not even exist for S(X) = X ⊗ A: it would need X ⊗ A ⊗ ⟦D¹⟧ → X ⊗ ⟦D¹⟧ ⊗ A, which reverses the Gray cell (`kernel-combination-attack.md` §3, F1). Nothing here uses it: the lemmas below and canonicity use cells c, and only morphisms h.
  - *Directed k under (PW),* chapter 9's condition, which gives a structure P := [⟦D¹⟧, τ] on [⟦D¹⟧, B] and makes k a morphism k̂ : σ → P. Say that the wanted statement is c[σ] ; T(k) ≡ S(k) ; c[τ].
    - *If S is over Γ it is derived [argued, unread].* The constant arrows are a morphism const : τ → P. So (nat) gives c[P] ≡ c[τ] ; T(const). With (nat) along k̂, c[σ] ; T(k) ≡ c[P] ; T(ev) is the identity cell of c[τ], as S(k) is the identity.
    - *Update 2026-12-23 [argued, read]:* if S and T are right-strong, it is derived when all cells of T(B) above some finite dimension are invertible (`naturality-along-directed-cells.md` §5), and with no bound when c is built through right-strong expressions (§5a there). With no bound on dimension it is open.
    - *If S contains X* (as first written: open). By (nat) along k̂ it is enough to have it at P. There it is known along S(const) only. It holds for each c without opaque parts for which it can be built from the entries. In general, a transformation that is natural along maps need not be natural along cells, so (nat) for maps does not give it by a formal argument. It would be a further clause, to be judged by what it gives. No result on the list needs it so far.
- **(nat) and (nat-β) are stated for every signature whose sources and targets are covariant expressions,** also for one that has no first or last structure. The lemma below uses this, for a signature with an entry A → X. Theorem R proves it in this generality.

**Why (nat-β) is needed, at every structure.** Without it canonicity fails, and not only its proof. An earlier version of this section asked for it only at h = [υ]. That is too weak ("Find what was smuggled into the kernel", `rules-from-wanted-results.md` §6.2):
- Take Σ := (X, E : 1_X ≡ 1_X). Its first structure is ∅, so a clause at [υ] says nothing about terms with a source S(X).
- There is a second reading of (nat): nat_c(h) moved along S(E_τ) ; c[τ]. All other clauses hold.
- For the circle with its rotation, the cell for c = 1_X and h = 1 is then the loop of the circle at the base point, where the first reading gives the trivial one. No rule says which it is.
- The clause at every 1_σ excludes the second reading. The version at [υ] follows from it, by moving along [υ] ≡ 1.

This is the same defect that (coh-β) repairs for the coherence rule, and the repair is the same: say what the new cell is at an identity. The binder needs such a clause too. It is (C3) of `binder-representability.md` §2, that the cone cell along an identity is the identity.

> **Lemma [argued, read; step 2 repaired and read again].** (nat-β) determines nat_c(h) for every signature Σ, every S and T, and every h.

*Proof.* Add the second candidate as a second former nat′. Then δ := nat′⁻¹ ; nat is a term, and (nat) applies to it. δ(h) is a loop at S(h) ; c[τ], a map S(A) → T(B), for h : (A, σ) → (B, τ).
1. Put A and σ into the context. Over it, let Σ_σ be the signature with carrier B and entries τ : Σ[B], h : A → B, and the cells h_d. Then δ is a cell over Σ_σ. Its source S(A) is over the context, and its target is T(B).
2. (A, σ, 1_σ) is a structure of Σ_σ, and there is a morphism m over h from it to (B, τ, h). It is built entry by entry, and it is 1 at h = 1_σ.
   - At the entry h it is 1 ; h ≡ h. At τ_d it is h_d.
   - At the entry h_d the ends σ_d ; T(h) and S(h) ; τ_d are moved along m. Here it matters how the type of a morphism is computed: τ_d is moved by m's own component h_d, and not by nat_{τ_d}(m) (see "The type of a morphism" below). What moves T(h) and S(h) is a cell of (nat) over the entries before d, and by the lemma for those entries it is the expected one. So both sides are h_d once, and a coherence fills the square. The same holds at entries r that are cells.
   - *An earlier version moved τ_d by (nat) and was circular:* it used nat_d(h) ≡ h_d, which is a consequence of the lemma. Found and repaired in `reviews/theorem-r-new-packages-check-2026-12-23.md` §6, where the proof is in full.
3. (nat) one level up, for δ along this morphism, says that δ(h) is δ(1_σ) ; T(h), up to the squares of its ends. By (nat-β) δ(1_σ) is trivial. A trivial loop moved along cells is trivial. ∎

- This is the Yoneda argument: a morphism out of σ is reached from 1_σ. No first or last structure is used, so it holds for both directions alike, and there is no condition on S and T beyond that maps act on them. It includes the source |X| and the target ⊤ ⊔ X, which the proof in `rules-from-wanted-results.md` leaves out.
- It uses (nat) for Σ_σ, which has the entry h : A → X and cells between maps S(A) → T(X). So (nat) must be stated for every covariant signature, and not only for those that have a first or last structure.
- For a cell c the argument is the same, one dimension up each time. So (nat-β) is needed at cells of every dimension. If it stopped at dimension n − 2, a second reading with an n-cell loop E : 1_X ≡ … on the sphere would come back at c of dimension n − 1 (`canonicity-new-kernel-assembled.md` §10.3).
- In particular nat at an entry d of Σ is h_d.

**Composites.** nat_c(f ; h) is the composite of nat_c(f) and nat_c(h). Fix f : ρ → σ and σ in the context, and vary h : σ → τ as in the lemma. The two cells differ by a loop, and at h = 1_σ it is trivial by (nat-β). So it is trivial at every h.

**Uniqueness at every level.** This needs no structure on [⟦Sⁿ⟧, A].

> **Lemma U [argued, unchecked].** Morphisms υ → σ (first), or σ → υ (last), with cells of type ≡ between them, form a contractible object: there is one, any two are joined by a cell, any two such cells with the same ends are joined, and so on.

*Proof.* Say the direction is *first*.
1. (nat) at the terms that make up [–], with (unit), gives for each morphism h a cell k(h) : h ≡ [σ] of morphisms.
2. Let ℓ : h ≡ h′ be a cell of morphisms. We want W(ℓ) : ℓ ≡ k(h) ; k(h′)⁻¹. It is there for h′ = h and ℓ = 1, by a coherence with k(h) for a variable. The rest is the following remark, for the list of entries (h′, ℓ).
   - *The list is made of pairs (y, c : w ≡ y).* The map h′ goes with ℓ_X, and h′_d with ℓ_d. For d the term w is not h_d but h_d composed with coherences, so the list does not contract to (h, 1) itself. (Gap found and repaired by "Rewrite the kernel summary sheet".)
   - *A statement P(y, c) that holds at one point of such a list holds at every point.* For one pair: from (y₀, c₀) to (w, refl) contract (y, c) with p : P(y, c) as a later variable, and use it at (y₀, c₀, p₀). From (w, refl) to any (y, c) contract once more. For a longer list, move the pairs one after the other from the first to the last. The later pairs are variables too, so they are moved along. Each stays a point of its own pair, and it does not matter which.
3. Two cells ℓ, ℓ′ with the same ends are joined by W(ℓ) ; W(ℓ′)⁻¹. For the next level use the remark for (ℓ′, m : ℓ ≡ ℓ′), with W in place of k. And so on. ∎

This is the usual argument that a type with a centre and a contraction is contractible at every level. It is about cells of type ≡. A directed cell between maps out of U is a map into [⟦D¹⟧, A] or out of ⟦D¹⟧ ⊗ U, and the lemma applies to the structure given there.

**The type of a morphism is computed by a total program** (premise P2 of `decidability-new-kernel.md`). At a limit in T, and at an entry that is a cell, the ends are terms u that have to be moved along h. The program moves
- an entry d by h_d, and a term over Γ by the identity;
- a composite or a coherence by pasting the cells of its arguments. One instance of the coherence rule for each argument, one after the other (`reviews/section-6-and-last-structures-check-2026-12-23.md` §1), when all object arguments are covariant; otherwise by the next line (A1 there);
- everything else, that is S(h), T(h), other formers and opaque definitions, by nat_u(h), one instance of the rule with u displayed.

So terms need no restriction. The first line cannot be replaced by nat_d(h): that these agree is a result of the lemma above, whose proof uses the program. *It is not circular:*
- For an entry d of Σ, the terms u inside its type are over the earlier part Σ_{<d}. So nat_u(h) uses h only as a morphism of Σ_{<d}, whose type comes earlier.
- The type of nat_u(h) needs S′(h) and T′(h) for u : S′ → T′. S′ and T′ are entries' types in the cone of the limit T, so they are smaller than T. The terms inside them are treated in the same way.
- So the program recurses on the pair (length of Σ, size of T), and stops.

The coherence cell in (nat-β) is built with it: T(1) ≡ 1 at a limit T uses (nat-β) for the terms u inside T, which is an earlier instance.

#### What naturality gives a user

1. *Two programs that agree in every model.* Σ := (X, z : ⊤ → X, s : A × X → X), with U = List A and [σ] the fold from the right. Let c : List A → X be the fold from the left, written with an accumulator. It is a recursion into X\X, applied to z. At υ it is a map List A → List A, namely reverse. (nat) at [σ] says c[σ] ≡ reverse ; [σ]: *in every model, folding from the left is reversing and then folding from the right.* It was enough to compute c once, on lists. c passes through X\X, where a morphism of models does not act, so the cell is not built by recursion on c.
2. *Opaque definitions.* A library exports o, a map W → X for every model X of Σ, and hides its body. A user can still conclude o[σ] ; h ≡ o[τ]. Without (nat) this cannot be proved at all from the arity and type of o, so the library would have to export the cell, for each o, in every dimension.
3. *Maps given on generalised elements.* Σ := (W, a : W → A), last structure W = A. Let c : W → B be a term over a variable W and a. (nat) at [σ] = a says c ≡ a ; c[υ]. So an operation that turns each generalised element of A into one of B **is** a map A → B, and the user need not check naturality. This is the Yoneda lemma as one uses it on paper. The binder does not visibly give it: W stands on the wrong side there.

#### Coinductive objects

Wanted, by the default to the most general version. The same rule gives them, as last structures with X in a target.
- *Streams:* hd : X → A, tl : X → X. A structure (C, h, t) gives [σ] : C → Str A with [σ] ; hd ≡ h and [σ] ; tl ≡ t ; [σ]. For C = ℕ, h = 1 and t = suc this is n ↦ (n, n + 1, …). Uniqueness is coinduction: interleaving the even and the odd part of a stream gives the stream back, because both maps are morphisms from one structure.
- *Trees whose branching depends on the label:* a : X → A and b : X ×_A E → X, for E → A over a groupoid A. For A = {leaf, node} with fibres ∅ and 2 these are the finite and infinite binary trees. They are not derivable now without a rule for coproducts (`coinductive.md` §4).

*Soundness.* I tried to break the argument of §6.3 there at entries that are cells, and did not. A cell r between terms S(X) → T(X) is a map S(X) ⊗ ⟦Dᵏ⟧ → T(X) with given ends. Its source is linear, so on a colimit of structures it is given by its values on the pieces, and the ends agree since the terms are natural. No limit of the targets is used. Conditions of this kind on accessible functors give accessible categories. So structures form a presentable category, and it has a last object.

*Invertibility by an infinite tower is never identified with ≡.* That rule would be false in the model ("Prove the whole kernel sound", PR 3019), and the sheet should say so.  An object of cells that are invertible by an infinite tower of data can now be formed. But no rule gives a cell of type ≡ from an element of it, since (eqv) asks for l and r of type ≡.

#### Comparison

| | (a) binder | (b) two rules | (c) first or last, no naturality | (c) with (nat) |
|---|---|---|---|---|
| Known to be false | nothing | nothing | nothing | nothing, with (nat-β) |
| Limits and initial models in one rule | yes | no | yes | yes |
| Every open term natural in models | yes | no | no | yes |
| Operations on generalised elements are maps | not visibly | no | no | yes |
| Coinductive objects | no | no | yes | yes |
| Condition on terms inside a signature | none | yes | yes | none on terms, only on the types of entries |
| Clauses | form, leg, cone, intro, β, uniqueness | universal structure, existence, uniqueness, each twice | form, lift, uniqueness | form, lift, unit, nat, nat-β |

**Recommendation: (c) with (nat).** It contains the binder: ∀Δ.Φ is the limit Φ[U], and Λ c is c[υ]. It gives more, and it says separately two things that BREP says together: that universal objects exist, and that what is defined for a variable structure is natural. The second is what one expects of an internal language of ω-categories.

**Is the direction a second rule in disguise?** It is one idea with two instances, and neither gives the other. Signature, structure, morphism and every clause are shared. Only the condition differs, and the two conditions are mirror images: targets preserve limits, or sources preserve colimits. The ambient has no duality that exchanges them, so the direction has to be chosen. (X, s : X → X) meets both conditions, and has the first structure ∅ and the last structure ⊤.

**Checked, all at argument level. The rule can go into the spec (2026-12-23)**
1. (nat) at the last structure. **Read: it holds** (`reviews/first-or-last-structure-check-2026-12-23.md` §§1, 2), with last structures computed pointwise as the limit of a tower. The packages of Theorem R for descent, the full image, (full) and the one coherence rule are written.
2. (nat-β): the lemma above. Three readings. The first two found no fault. The third found step 2 circular and repaired it by the program for the type of a morphism (`reviews/theorem-r-new-packages-check-2026-12-23.md` §6). The repaired step was read by "Review the conservativity reduction proof" and holds (`reviews/first-or-last-structure-check-2026-12-23.md` §8).
3. The comparison with BREP. **Read: the rule contains BREP, and BREP with (C3) gives it back** (`reviews/binder-and-one-rule-check-2026-12-23.md` §§3, 6.1). The same review found a second loss without (nat): the type of a morphism has no clause for an opaque definition inside a signature.
4. Existence of last structures, with entries that are cells. **Read for `lim` targets: it holds** (same review, §§2, 4). By colimits of structures it also holds for other targets, such as ⊤ ⊔ X, whose last structure is the conatural numbers, in presentable models (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.2).
   - *Targets that are not `lim`.* In a presentable model every covariant expression made from the present clauses gives an accessible functor, so the last structure exists. In the gluing used for canonicity it can't be built as the limit of a tower, since such a target need not preserve that limit. The construction there does not use the tower: the C-part is the last structure over G(U_syn), in a slice of the presentable model (`canonicity-new-kernel-assembled.md` §§9.1, 10.4). It needs the comparison T_C(G X) → G(T X), which exists for `lim` targets as an equivalence and for initial models by initiality. That extension to targets that are not `lim` is argued here. **Read 2026-12-23 (`canonicity-new-kernel-assembled.md` §12): it holds.** The comparison exists in this direction for every covariant T, with colimits through their universal property, and T_C is accessible.
5. Lemma U and "Composites" above. **Read: they hold in both directions** (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.3). Step 2 of Lemma U was corrected after that by another reader, and the author of this section checked the correction.
6. Whether an object of cells with inverses all the way up, formed as a last structure, clashes with (eqv), where the depth is finite. The argument above says no. Owner: "Prove the whole kernel sound".
7. Canonicity with (nat), (nat-β) and last structures. **Argued: it holds, in both directions** (`canonicity-new-kernel-assembled.md` §10). **Read: it holds** (`reviews/canonicity-first-last-structures-check-2026-12-23.md`).

**The comparisons** (§7 there, and `one-comparison-principle.md`). What is left is (prod), (img) and (cells).
- (prod): a product is the tensor with its mixed cells inverted, for lists of any length. (A1) and (C1′) are lengths 0 and 2.
- (full), that Img and Core are inverse to each other, is split into (img) and (cells), and is then a theorem.
- (C2) is a theorem from descent, (gen) and (img) (argued there, unread).
- (cells) takes the place of (gen). The next section has the final form.

### 2.4 The rules about objects and their cells: final form

*2026-12-23, set B of `one-comparison-principle.md`, which has passed one reading. Argued. The signature of D, its orientation, and Cell(X) are **read, and hold** (`reviews/disks-and-cell-object-check-2026-12-23.md`). The three rows are done:*
- *soundness, also in a context, and that the fibre of D over n is the n-globe:* `reviews/cells-rule-soundness-2026-12-23.md`;
- *canonicity:* `canonicity-new-kernel-assembled.md` §§13, 13.1. It does not need G to preserve Cell;
- *naturality:* `theorem-r-proof.md` P8′. Cell is computed pointwise, since ℕ and D are constant.

*In the spec since 2026-12-23 (chapter 6 §6.8, sheet §6).*

**Two objects, both made by the rule of §2.3.**
```
D  :=  first (X;   p : X → ℕ;   a : ⊤ → X;   s, t : ℕ → X;   c : p ; s → p ; t)          base (ℕ; 1; 0; suc, suc; 1)
Cell(X)  :=  Core(last (W;   q : W → ℕ,   e : D ×_ℕ W → X))
```
- *D is the family of all disks.* Over 0 it is a point. Over n + 1 it has two points s, t, and an arrow s → t for each point of Dⁿ, with a cell for each cell of Dⁿ. That is the suspension of Dⁿ. The base says that a is over 0 and s, t are over the successors. There is no recursion into objects, so no universe is hidden in it: it is one signature.
- *Cell(X) is the groupoid of all cells of X*, of every dimension. A map from a groupoid W is a dimension for each w and a cell of X of that dimension. ℕ is a groupoid, so D ×_ℕ W is a linear source. (An equivalent form is one last structure with sources |W| and D ×_ℕ |W|.) Cell(f) : Cell(X) → Cell(Y) is the lift of e ; f.

**The two rules.**
```
(img)      g₀ : G → Core(L),   i : Inv(G → G ×_{Core(L)} G)                     ⟹   Inv( G → Core(Img(ι ∘ g₀)) )
(cells)    f : X → Y,   i : Inv(Cell(f))                                       ⟹   Inv(f)
```
In words: *a full image has no objects besides the given ones*, and *a map is an equivalence if it is one on cells of every dimension.* Each is one operation symbol for each component of Inv, with a finite arity.

**Is D made from what the kernel has?** Yes: ℕ, D, |–|, fibre products over a groupoid and Cell are all instances of the first-or-last rule. (cells) mentions no numeral and no scheme.

**Does it make another rule redundant?**

| Rule | With (img) and (cells) |
|---|---|
| (gen), (full) | theorems (`one-comparison-principle.md` §1) |
| (img) | no derivation known: (cells) compares objects and can't tell what the objects of an initial model are |
| (prod), so (A1) and (C1′) | not redundant. In the model 𝒬, (cells) holds and (prod) fails |
| (eqv) | not redundant: it is about one arrow with given inverses, and (cells) has Inv in its premise |
| descent | not redundant: it makes new fibrations |

**By the standard for additions** (spec §0.7).
- *Does it give a wanted result?* Yes: a map that is bijective on cells of every dimension is an equivalence, and full faithfulness with essential surjectivity as a test for equivalence in general.
- *Is it a special case of something better?* I know of nothing better. It says that an object is made of its cells, which is what an ω-category is.
- *Is an earlier choice at fault?* The rule is needed because `⋆` has objects whose only elimination is by maps out of them. In CaTT there is one object, and its cells are all there is. So the question doesn't arise there. It arises for any theory with a type of objects.
- *What it does not say.* A cell with inverses all the way up is not made invertible: Inv(Cell(f)) has finite data.

## 3. Not of this kind

- **The type t ≡ u.** This one needs saying plainly. The spec does justify it by "no finite context of arrows presents an invertible cell" (§3.1, "Something has to be primitive"). That is reason N, and the paragraph should go. The type itself is the cell type of Brunerie's type theory, which has CaTT's one rule. It has a finite rule, stands for no infinite data, and nothing in the kernel is an exception because of it. So I propose to keep the type, with the coherence rule as its only rule, and to drop the justification.
- **(coh)**, contexts, substitution: CaTT.
- **BREP** at a limit and at an initial model, with (LIFT): the universal properties. Closed data and a substitution, like coh.
- **(DESC₀)**: gluing objects over a colimit. It has content that the universal property of the colimit does not have.
- **Multimaps and planar composites**: no statement about single maps gives A\C.
- **`grpd_k` and `trunc n` on a fixed object**: abbreviations for two or three ordinary entries. No rule mentions them. As labels on sorts they are abbreviations too, and go with the labels.
- **Opaque definitions**: they hide a body and add no strength.

## 4. Order

1. The fibration types and what hangs on them (first four rows). **Done (2026-12-23):** Fib(X) is a finite list of cells, and descent is (DESC) and (DESC-maps) (sheet §7).
2. Sheet §4 and chapter 3: witnesses, (ind), planar label, comparison cells of type ≡. This thread, on top of 1.
3. Signatures and cones: labels, `acc`, V_d, filler tables of limits. "Rewrite the kernel summary sheet", on top of 2.
