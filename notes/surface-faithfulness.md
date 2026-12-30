# What the surface may identify, and why it adds nothing to the kernel

*2026-12-23, thread "Settle what the surface may identify". Ledger S66, S99, S101, S105. This is the one statement of the result, for the kernel in the spec: one coherence rule over contexts that may contain cells of type ≡, with (coh-β) and (eqv), and no fibration types (chapter 3, `invertible-cells-by-coherence.md`). It replaces the note of the same name for the kernel with marks, which is kept as `archive/surface-faithfulness-marked-kernel.md`. §§1.1 and 1.2 are carried over from it unchanged. The proof of §3.1 is the one of `reviews/surface-faithfulness-new-kernel-check-2026-12-23.md` §4, with Lemma 3′ of `reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §2 in §3.1.2. Proposition 3 has been read by three threads, and Lemma 3′ by a fourth. Argument level.*

## 0. In short

The surface treats two expressions as the same if they differ by:
- associativity, units, or distribution of a 1-cell whisker over a composite;
- the same laws for invertible cells, for their arrows, and for whiskers of invertible cells by arrows;
- a coherence between such expressions, when its generic ends, and the ends of its pattern, are already the same.

It does this everywhere, also under binders and inside the arguments of every former. **It is always on, with no switch** (§5).

> **Theorem F≡.** Every surface derivation gives a kernel derivation of the same judgment, by inserting cells of type ≡. Any two ways of inserting them are joined by a cell of type ≡, in every dimension. So the surface proves nothing new, and it hides no choice.

**What it is never allowed to do.**
- Identify interchange. That is false from dimension 3 (`surface-conservativity.md` Proposition 4.6).
- Identify interchange with an invertible factor. The self-braiding of a 2-loop would then be the identity, which is false in S², where it is η (`surface-after-coherence-rule.md` §2).
- Identify two reasons for one arrow, or their cancellation cells (`inverses-for-different-reasons.md` Propositions 1–2).
- Make inverse laws strict.

**Why it holds, in one line.** ≈ never uses an inverse. So for ≈ an invertible cell is just an arrow, a coherence that uses an invertible cell is an atom, and everything else is the old statement (P) about finite directed computads (§3.1).

## 1. What is identified

**T** is the kernel: the coherence rule over mixed contexts with (coh-β), the operation (eqv), and the formers of the spec. Opaque definitions are unfolded first, which adds nothing (`rocq/Kernel/Names.v`, `kernel_conservative`).

A coherence is **plain** if it is accepted through a pattern whose context has no entry of type ≡. Otherwise it is **mixed**.

A **word** is built from:
- variables;
- arrows |c| of cells c of type ≡, which count as atoms unless c is itself a word;
- identities, composition and whiskering of arrows, and **unbiased composites over linear pasting contexts**, read as any bracketing of binary composites, which are all equal by (A). A pasting context is *linear* if every composite along dimension d in it has at most one factor above dimension d + 1. So comp3 and vcomp3 are words. The horizontal composite of two 2-cells is not, because identifying it with either layering would be interchange (decided 2026-12-23, S135). In the kernel itself that composite is refused as one 2-cell, by the Gray side condition. The first unbiased composite there that is not linear is that of two 3-cells side by side along an arrow (`rocq/Core/UnbiasedExamples.v`);
- **the same for cells of type ≡**: refl, the composite c · d, and the **mixed whiskers** f ▷ c and c ◁ g of invertible cells by arrows.

The **sort** of an n-cell is the first level of its type that is ≡, or n + 1 if it is an arrow. In a word of sort m, a factor of dimension p has the sort min(m, p + 1). So an arrow can whisker a cell of type ≡, while a cell c of type ≡ must first become |c| to whisker an arrow.

> **Definition.** ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, is a typed congruence for every former, and contains:
> - **(i)** w ≈ w′ for words that are equal by (A) associativity, (U) units, and (D₀) distribution of a 1-cell whisker over a composite, at every cut, for arrows, for cells of type ≡, and for mixed whiskers alike. So (c · d) · e ≈ c · (d · e), refl · c ≈ c, f ▷ refl ≈ refl, and f ▷ (c · d) ≈ (f ▷ c) · (f ▷ d) for a 1-cell f;
> - **(u)** |refl_t| ≈ 1_t;
> - **(i≡)** |·| commutes with words: |c · d| ≈ |c| ; |d|, |f ▷ c| ≈ f ▷ |c|, |c ◁ g| ≈ |c| ◁ g;
> - **(ii)** coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]}, |coh_{Δ, u ≡ v}[σ]| ≈ 1_{u[σ]}, and coh_{Δ, u → v}[σ] ≈ 1_{u[σ]}, for every coherence of T whose ends are words, under two conditions:
>   1. **u ≈ v over Δ**, decided on the generic type, before σ is applied;
>   2. **u₀ ≈ v₀ over Θ**, where (Θ, u₀ ≡ v₀) or (Θ, u₀ → v₀) is the pattern through which the coherence is accepted, so that A[κ] = A₀[ρ]. *This is the restriction that keeps the self-braiding nontrivial.*
> - **(i′)** two pure terms (variables, words and plain coherences) are ≈ if they have the same value in V_∞ (§3.1). *V_∞ is the least theory, with (A), (U), (D₀) and (ii) as its only equations* (`rocq/Core/FreeValue.v`). It is not the larger theory V_∞⁺ of the researchers' follow-up, about which (P) is stated (§3.1.1).
>
> **T_≈** is T with the rule: from t : A and A ≈ B, conclude t : B.

Points on the definition:
1. *Why condition 2.* Take Δ = (x, α : 1ₓ ≡ 1ₓ) and the braiding pattern χ(c, β) at ρ = (α, |α|). The ends of the resulting coherence are ≈ over Δ, so condition 1 alone would make it refl. But (coh-β) joins it to the braiding, whose ends over its own pattern are not ≈. Δ does not contract, so the only place where a coherence can join the cell to refl is over the pattern, and there the ends differ (`reviews/surface-faithfulness-new-kernel-check-2026-12-23.md` §1). With condition 2 the cell stays an atom.
2. *Why condition 1, and why before σ.* After σ the ends of the self-braiding χ(α, |α|) are ≈, so a test after substitution would make it trivial. Contraction is not used either: the interchanger with an invertible factor, (|c| ◁ g) ; (f′ ▷ β) ≡ (f ▷ β) ; (|c| ◁ g′), has ends that are not ≈ over Δ, and it would be trivial after contracting c. AU's identity prescription has the same form, "an identity-valued head with equal generic faces".
3. *(u) is a clause of its own.* |refl_t| is a coherence at t → t, but the generic type of |·| is x → y over (x, y, c), whose ends are not ≈. So (ii) does not give it.
4. *Mixed whiskers are needed.* In the new kernel c · d and f ▷ c are coherences, not composites of arrows. Without them in (i), associativity of composites of invertible cells, and whiskering an invertible cell, would stop being automatic.
5. *The cancellation c · c⁻¹ ≡ refl is not identified.* c⁻¹ is a mixed coherence and not a word, so c · c⁻¹ and refl are different words.
6. *(β) is not a clause.* An instance of (coh-β) joins two coherences, at least one of them mixed, and §3.1 does not identify two mixed coherences. Whether (β) can be added is open (§6, item 2). Without it, nothing is lost against the old surface, which had no derived induction to compute.
7. *Two mixed coherences between the same ends are not identified* when only (i′) would say so. They are joined by a cell, which the elaborator inserts. The old surface did the same for coherences accepted only because of a mark.
8. *Exceptions.* A cone is compared literally, as a context, and an index is put in normal form (§1.1). **Signatures are no longer an exception** (2026-12-30, with the first-or-last rule in the spec).
   - *Why.* The cell that carries an entry σ_e along a morphism h is σ_e⟨h⟩, the former (nat) applied to σ_e (spec `kernel-summary.md` §6). It is not a pasting computed by recursion on the term. ≈ is a congruence for every former, so u ≈ u′ gives u⟨h⟩ ≈ u′⟨h⟩, for (D₀) and (ii) too (`reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §4, point 3).
   - *Nothing forbidden follows.* The pastings of h's cells with one interchanger, at f ◃ (α ∗ β), and with two, at (f ◃ α) ∗ (f ◃ β), are both ≡ to the (nat) cell by determination (`kernel-summary.md` §11). They are not made ≈ to each other, and ≈ never compares a (nat) cell with a pasting.
   - *The comparison inserted at each entry.* A user who proves that a map preserves an entry r writes the pasting of h's cells. The type asks for r⟨h⟩. The two are ≡ by determination, p⟨h⟩ ≡ p ; T(h), and not ≈. So the elaborator inserts this comparison **once for each entry**, as a kernel term. It depends on the entry as written and on h, not on the proof. This is the device of §1.2 for the legs of a limit. It is insertion, as for c · c⁻¹, so it asks nothing of Theorem F≡.
   - The earlier exception, and the re-indexing that the elaborator inserted for it (`drafts/spec-00-surface-signatures.md` §3), served the recursive ν of the old chapter 9. They are withdrawn.
9. *No clause reads a mark.* The kernel has none.
10. *Bracketings of composites of invertible cells inside other types* are identified wherever ≈ is a congruence: in types of terms, arguments of formers, bodies and bound telescopes of binders, and diagrams. In an index they are removed by the normal form (§1.1). In a BREP signature they fall under point 8.

### 1.1 Indexes are put in normal form [carried over unchanged; "marks" in it read as entries of type ≡] [read twice: addendum of `reviews/surface-faithfulness-s3-reading-2026-12-23.md`, and `reviews/surface-faithfulness-1-1-second-reading-2026-12-23.md`, repairs R1–R4 applied]

An index Θ is closed: it is a context by itself, and its boundaries mention only its own variables. So nothing in it can change under a substitution, and it can be normalised once, where it is written. *Index* means the context Θ of a limit, a colimit, a transfor or descent data. BREP's signature Δ, the telescope of a universal clause and FULL's binder can mention parameters. They are not indexes, and this section does not apply to them (see points 2 and 4 above).

For two indexes with the same variables and marks, write **Θ ∼ Θ′** if corresponding boundaries are ≈, with (i′). This is weaker than ≈ of §1, which compares indexes literally.

> **Lemma N.** There is an operation nf on index contexts such that nf Θ is an index context of T with the same variables and marks, each boundary of nf Θ is ≈ to that of Θ, by (i′), and **Θ ∼ Θ′ implies that nf Θ and nf Θ′ are literally equal.**

*Status (2026-12-23).* Lemma N **holds for every ∼-class that has a literal member**, that is, an index of T with the same values (`reviews/sections-of-values-prompt-reading-2026-12-23.md`, F-1).
- *The argument.* Values have computable normal forms, so ∼ and literal typing are decidable. Let nf Θ be the least literal member of the class of Θ in a fixed enumeration, by size and then lexicographically. It depends only on the class. (FIL) holds, since the values fix the atoms.
- *In the everyday case it is computable directly.* When the ends of the types of all heads in the boundaries are words, the lift L of the proof below gives the member, and the elaborator uses L there. Without that condition L can fail (`reviews/lemma-n-fitting-check-2026-12-23.md` §2, `reviews/lemma-n-repair-reading-2026-12-23.md` §2), but a member may still exist.
- **Existence in plain CaTT.** The [question](conjectures/outbox/sections-of-values-in-free-weak-omega-categories.md) has a [negative answer](conjectures/outbox/sections-of-values-analysis.md) in dimension four. Two 3-values force different counts on any literal boundary pair. The [boundary relations](conjectures/outbox/sections-of-values-criterion.md) characterize the classes with literal members and prove existence through dimension three. **For T (argued and read, `reviews/sections-of-values-answer-check-2026-12-23.md` §4, `reviews/sections-of-values-kernel-reading-2026-12-23.md`).** T has no pure 2-head, so every index whose variables have dimension at most 4 has a literal member. In dimension 5 the suspended obstruction fails, using the composite of two 3-cells side by side along an arrow.
- *Search.* Lemma N_J gives a member whenever the faces of Θ meet up to J, that is, they are joined by cells of value 1 (`reviews/lemma-n-repair-reading-2026-12-23.md` §3, and `reviews/lemma-n-repair-reading-reply-2026-12-23.md` for its points (a) and (b)). That member is the starting point of the search.
- **What the user writes by hand.** Nothing for indexes whose variables have dimension at most 4. From dimension 5: if the elaborator finds no literal member, it falls back to insertion. Theorem F≡ elaborates the index by inserting cells of type ≡ into its boundaries, so the index is accepted. It is just not merged with the indexes ∼ to it, and the elaborator inserts the map between the two limits where one is used for the other (corrected 2026-12-30; this replaces a refusal). The inserted cell is the comparison cell, which is the head applied to the cell between its arguments, for example ⊙ applied to α ⇛ α′ in ⊙[α ∗₁ g, ε] against ⊙[α′ ∗₁ g, ε]. (⊙ is the horizontal composite of two 2-cells. That is a CaTT head, but our kernel refuses it by the Gray side condition, `rocq/Core/UnbiasedExamples.v`. In the kernel the first such head is the composite of two 3-cells side by side along an arrow, so the example is to be read one dimension up. That version has not been checked step by step.) Two indexes that are ∼ always get the same nf and the same limit. So no equivalence of limits has to be written.

*Proof.* Go through the variables in order. Let D be the part of nf Θ built so far. Its free algebra V_∞D is that of the same part of Θ, because the boundaries have the same values. Every value of V_∞D of dimension m has a lift to HD, with the same value in V_∞, at a prescribed boundary over the boundary of the value. This uses the lift L of §3.1.1, chosen from the value, and not (P). It is valid in the case of the status note above, where the ends of the types of the heads are words. So one can choose, by recursion on the dimension, one lift L(v) for each value v, with boundary L(source v), L(target v), and L(x) = x at the variables. The next variable τ : w → w′ gets the type L(w) → L(w′). This is well typed, because w and w′ have the same boundary values. The result depends only on the values of the boundaries, and these are the same for Θ and Θ′. The condition in (FIL) holds, since lifts are built from coherences. *Boundaries that are not pure.* An index is any finite context, so a boundary may contain formers applied to index variables, inverses of marked cells, and planar substitutions of multimap entries. Each maximal subterm that is not pure is an atom for V_∞. Its arguments are normalised first, by recursion on the nesting, and a nested index too. Then each ≈-class of such atoms is one variable of D, and marks are restored at the end, as in §3.1. ∎

> **Surface convention.** The surface forms lim_Θ[θ], colim_Θ[θ], transfors and descent data over Θ stand for the kernel forms over nf Θ, with the one table of the elaborator. A construction that builds a new index or signature from Θ, such as the cocone signature of a colimit, a cone or a cylinder shape, is applied to nf Θ, and not normalised afterwards.

- *The diagram θ needs no change.* Its entry at τ has a type that is ≈ to the one required by nf Θ.
- *Limits and legs agree.* Let Θ have a cell τ with source f ◃ (α ∗ β), and let Θ′ have (f ◃ α) ∗ (f ◃ β) there. The user may write either. Both give the same limit and literally the same legs. Before, the limits were identified and the legs over τ were not, and the user had to write the comparison.
- *What the user sees.* The type of the leg over τ is the one computed from L(f ◃ (α ∗ β)). L should be the split form, so that every leg type has one interchanger for each generator. It shows p_f interchanged with α and then with β. 
- *Splitting cells.* The type of a leg over a whiskered composite depends on how the index is written, with one interchanger or with two. §1.2 says who takes care of this. The user does not.
- *Surface form and kernel form are two different expressions.* The surface has its own syntax for the first, and a kernel form is written with an explicit mark that it is one. The surface form over Θ is an abbreviation, and unfolds to the kernel form over nf Θ. A kernel form over an index that is not normal is also an expression of T_≈. It is read as it stands, and compared literally in Θ. §2 is about unfolded expressions, so part 3 there holds without change. An equivalence lim_Θ[θ] ≃ lim_{nf Θ}[θ] is a term of T (`r222-full-kernel.md` §4.8).
- *The table.* Nothing is asked of it except (FIL). The conditions (F1), (F2), (CL), (LF), (LF-χ) and T-1 of spec §5.4 served Theorem G only.
- *For an implementation* L has to be computable. Lemma N does not need that.

### 1.2 Cone entries are typed against the index as it is written [carried over unchanged] [read: addendum 3 of `reviews/surface-faithfulness-s3-reading-2026-12-23.md`, precisions S1–S3 applied]

The kernel index is nf Θ. The user wrote Θ. The two shapes S(Θ) and S(nf Θ) differ by pure cells, and these can be put in once, where the index is declared.

> **Written forms.** For an index Θ as written, let N_Θ be the substitution between the generic shapes S(nf Θ) and S(Θ) that a weak identity Θ ⇝ nf Θ gives (`r222-full-kernel.md` §4.8, step 2). The elaborator chooses it once for each written Θ, **and N_Θ is the identity when nf Θ is Θ**. Then the surface has these defined forms, for an apex W and a diagram θ:
> - Λ^Θ c := Λ_{nf Θ}(N_Θ[c]), for a cone c **over Θ**, so with the entry at τ : w → w′ typed by P(w)[c] and P(w′)[c];
> - ℓ^Θ_τ := the entry at τ of N_Θ⁻¹[ℓ], the leg typed by P(w) and P(w′).
>
> The same for transfors, cocones and descent data.

- *Nothing is hidden.* Λ^Θ and ℓ^Θ are abbreviations of kernel terms, and unfolding shows them. N_Θ depends on Θ only. It does not depend on c, on θ or on how the types of the entries were converted.
- *β and η.* N_Θ⁻¹ is an inverse up to a fixed cell N_Θ⁻¹ ∘ N_Θ ≃ 1, chosen together with N_Θ. So the β and η cells of Λ^Θ and ℓ^Θ are those of the kernel composed with this cell. When Θ is normal they are the kernel's. The cell depends on Θ only, so it makes no loops.
- *Theorem G does not come back.* It would be needed if an inserted cell depended on the type at which an entry arrives, since a type can be reached in two ways. Here the entry is checked against P(w)[c] by ≈, like every argument, and the one cell is added after that. ≈ does not contain any statement about N_Θ. In particular Λ^Θ c and Λ^{Θ′} c′ for two ways of writing one index are not claimed to be ≈.
- *This replaces the restriction* that an entry's type has to be literally P(w)[γ].
- *When a user can still meet the cell.* Only if one proof uses the legs, or the entries of a cone, of one limit in two ways of writing its index. The limits are literally equal, and so are the types of maps into them. The legs ℓ^Θ_τ and ℓ^{Θ′}_τ differ by one pure cell. A named definition of the limit fixes one way of writing.

**Before and after.** Let Θ have x, y, z, f : x → y, g, g′, g″ : y → z, α : g ⇒ g′, β : g′ ⇒ g″, k : f;g ⇒ f;g″ and τ : f ◃ (α ∗ β) ⇛ k. A cone c with apex W has c_f, c_α, c_β, c_k and c_τ. Write I(c_f, –) for the interchanger with c_f.

| | The user writes for the entry at τ | Its type begins at a pasting that contains |
|---|---|---|
| before | split(c_f; α, β) composed with c_τ, whiskered into place | I(c_f, θα) and I(c_f, θβ) |
| after | c_τ | I(c_f, θα ∗ θβ), as the index was written |

If the user writes (f ◃ α) ∗ (f ◃ β) in the index, the entry is typed with two interchangers, again without a cell. Both give the same limit.

**How often it comes up.** The cell needs a 1-cell whisker of a composite of cells of dimension ≥ 2 in a boundary of the index. So it needs an index with a cell of dimension ≥ 3.

| Examples | Indexes | Largest dimension | Boundaries with such a whisker |
|---|---|---|---|
| `checker/vignettes`, every index written out in a limit or a μ (counted by script, 47 limits and 103 μ) | 150 | 2 | 0 |
| `ConeShapesThree`: Unit3, VComp3, Horiz3 (read by hand) | 3 | 4 | 0 |

- The native checker takes diagrams of dimension ≤ 2 only, so its examples could not contain one. The count says that the examples written so far do not need it. It does not say that a larger library would not.
- Horiz3 is a cone over θ : A ∗₀ B ⇛ C for two 3-globes A and B. In two-tier L, A ∗₀ B is written with the whiskers A ▹ g and f ◃ B, and B is a variable. So no whisker acts on a composite. The Horiz3 certificate itself is for CaTT without interchangers, and says nothing about splittings.

## 2. The theorem

> **Theorem F≡ [argued, read twice].** Let Γ ⊢ t : A be derivable in T_≈.
> 1. *(Elaboration.)* There is a derivation Γ° ⊢ t° : A° in T, obtained by inserting cells of type ≡. These are coherences between ≈-equal words, and the actions of formers along such cells.
> 2. *(Coherence.)* Any two elaborations are joined by a cell of type ≡, and every sphere of such cells is filled, in every dimension.
> 3. *(Conservativity.)* If Γ and A are derivable in T, then Γ ⊢ t* : A for some t* in T. If t, t′ : A in T and t ≈ t′, then T has a cell t ≡ t′, and any two such cells that come from ≈-derivations are joined.

An inserted cell is a term of type ≡, not an arrow with a mark. Its action on an atom is the derived induction, which is a single instance of (coh). Part 3 follows from 1 and 2: an expression of T is an elaboration of itself, so Γ and A are joined to Γ° and A° by cells of type ≡, and t° is moved along them by induction. No lid is needed.

## 3. Proof outline

**Words and atoms.** A term is **pure** if it is built from variables, words and plain coherences. A maximal subterm that is not pure is an **atom**:
- variables;
- applications of formers;
- (eqv), and the operations of a fixed arity: (A1), (C1′), (CONN), (wh);
- **every mixed coherence**, except words of invertible cells and those that (ii) makes trivial. So c⁻¹ and χ(c, β) are atoms.

ind, comp, refl, path, path° and the five witnesses are not atoms of their own: ind is an instance of (coh), comp is (coh-β) followed by one coherence, and the others are definitions. The induction runs over ≈-classes of atoms in their order of formation: first the classes in the arguments and in the type of an atom, then the atom (Lemma 1, §3.5).

### 3.1 The pure part

#### 3.1.1 The old statement (P)

Let D be a finite *directed computad*: a context whose types are pure terms and that has no entry of type ≡. Loops, identity boundaries and compound boundaries are allowed. Let HD be its raw terms, and V_∞D the free algebra in which (A), (U), (D₀) and (ii) hold as equations. A *decorated* term is a raw term with a path in V_∞⁺D to a given value.

*Two theories (clarified 2026-12-23).* (P) is quoted from the follow-up, and there V_∞⁺ is the colimit of the theories V_r of "Wide associativity and units by separate composition cuts" §1 (`conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`), with (D₀) added (`whisker-distribution-resolution.md`). V_∞⁺ has further equations: products of two cells of equal dimension along a lower cut k ≥ 1, with iterated identities as units, and padding by identities. For example x ∗₁ 1²_a = x for a 3-cell x with 1-dimensional target a. These equations hold in V_∞⁺ and not in V_∞. Every equation of V_∞ holds in V_∞⁺, so there is a map V_∞D → V_∞⁺D, and terms that are ≈ have one value in both. The proofs below use (P) only through this map:
- *The collapse lemma and Proposition 3, step 1,* need joins between terms that are ≈. Such terms have one value in V_∞⁺, and (P) gives the join.
- *Lemma N* needs, for each value of V_∞, a lift with a prescribed boundary that has the same value **in V_∞**, so that (i′) relates the two. *Repaired 2026-12-23* after `reviews/lemma-n-fitting-check-2026-12-23.md`, **and the repair fails in general** (`reviews/lemma-n-repair-reading-2026-12-23.md`): an end of a head's type may itself be a head with words inside, and then a fitting step is needed inside it. The repair below is right when the ends of the types of all heads are words over Q. The general case is Lemma N_J of §1.1.
  - **Withdrawn: the fitting of an arbitrary representative.** That argument claimed that the equality of the ends lifts to one pasting context. It does not when D has compound attachments. The reading gives two parallel raw cells h[α, g, g₂] and h[α′, g, g₂], with h a head that is no word and α, α′ trivial. They have one value, and no raw cell of value 1 joins them. So a lift chosen freely may not be fittable. The old form of the step, which used (P), has the same gap.
  - **The lift is chosen from the value, not fitted from a representative.** An element of V_∞D is a word, in its normal form for (A), (U), (D₀), over generators of D and over *head atoms* h(v₁, …, vₙ). Here h = coh_{Q,A} is a plain coherence that is not a word operation and not trivial by (ii), and the vᵢ are values. Define L by recursion on this form:
    - L(x) = x at a variable;
    - L(h(v⃗)) = coh_{Q, L_Q(A)}[L(v⃗)], where L_Q normalises the ends of A over the pasting context Q in the same way;
    - L of a word is its normal form over these atoms, with each face fitted at the word level, as below.
  - **Invariant: L(v) has the literal boundary L(source v) → L(target v).** At a head atom, the arguments L(vᵢ) meet literally, by the invariant one level down, so the head is typed in T. Its ends are the ends of A at L(v⃗), which are words over the atoms L(vᵢ). At a word, the factors are atoms with literal boundaries.
  - **Fitting happens only at the word level.** Two words over atoms with one value differ by a chain of single steps of (A), (U) and (D₀). Each step is a coherence over the pasting context of its own generic equation, which is trivial by (ii). It is whiskered by the rest of the word, which is again a word. No step goes inside a head atom, because the arguments of a head atom are already L of their values. So the comparisons have value 1, and the counterexample does not arise. For h[α, g, g₂] and h[α′, g, g₂], both have the lift h[L(1), g, g₂].
  - L is a function of the value, and that is all Lemma N needs. *Status:* argued and read. It holds under the condition above and fails without it. The case the reading names, a σ that sends variables to identities, does not arise: L never substitutes into a chosen lift. It rebuilds the term from the value, and identity arguments of a head atom stay as literal identities.
  - (P) is not used.

So clause (i′) is meant with V_∞. With V_∞⁺ in its place the theorem would also hold, and words would still have one normal form (`drafts/surface-normal-form-converse.md` §9, read in `reviews/surface-normal-form-larger-equality-check-2026-12-23.md`). The surface would then identify a few more pure terms that are not words, such as x ∗₁ 1²_a and x. Nobody writes these in everyday use, and the converse for V_∞ is in Rocq with no assumption. So the smaller theory is kept.

> **(P)** *Conditional on AU, WD and the other inputs of rows 1 and 2 of §4, all on paper and read.* For every finite D, HD → UV_∞⁺D is a weak equivalence. So the decorated terms with a given value form a contractible space, also relative to a fixed boundary, and raw substitutions preserve decorations on the nose.

This is §§1–3.1 of the researchers' follow-up to round 6, unchanged. It is a statement about directed computads only. Nothing in this note asks for a version with cells of type ≡.

#### 3.1.2 From arrows to cells of type ≡

The joins that (P) gives are arrows. A join of two lifts of a value v is a lift of 1_v, so its value is an identity. The following lemma makes such arrows cells of type ≡. *Corrected 2026-12-23* after `reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §§1–3: an earlier Lemma 3 claimed this for every arrow above the top dimension of D, which is false (the directed interchanger of two 2-cells is an arrow of dimension 3 that is not |d|).

> **Lemma 3′ [argued; read: `reviews/lemma-3-prime-check-2026-12-23.md`, holds, its dimension-1 case added]. ** Let D be a finite directed computad and z an arrow of HD whose value in V_∞D is an identity. Then z ≡ |d| for some d of type ≡.

*The value that is used.* (A), (U), (D₀) and (ii) hold in the free strict Gray-enriched category 𝔉(D), so there is a map V_∞D → 𝔉(D), and z has an identity value there too. Only this direction is used, and the lemma holds under the weaker hypothesis that the value in 𝔉(D) is an identity. Three facts, for every computad D, with loops, identity boundaries and compound boundaries (proofs in §1 of the reading):
- **(F1)** The homs of 𝔉(D) are free ω-categories, generated by the words of composable generators of D. Generators are added one at a time by pushouts, and the Gray tensor of free ω-categories is free on products of generators (Ara–Lucas, the folk model structure on strict ω-categories is monoidal).
- **(F2)** In a free ω-category, the count [x] of n-generators in an n-cell x (n ≥ 1) is additive under composition, and x is an identity iff [x] = 0.
- **(F3)** [x ⊗ y] = [x] · [y], with words multiplied by concatenation and natural coefficients. So [x ⊗ y] = 0 iff [x] = 0 or [y] = 0. With loops, different pairs of words can give the same word, but nothing cancels, since all coefficients are positive.

*Proof.* By induction on the term z, a plain coherence coh_{Δ₀, p → q}[σ] over a pasting context. HD has the plain coherences only, so the entries of σ are subterms of z. A directed entry does not have an identity value.
1. *Coherence case of SC:* p ≡ q is accepted over Δ₀ as well. So there is c : p ≡ q, and z ≡ |c[σ]| is a coherence.
2. *Dimension 1.* If z is an arrow between objects, Δ₀ is a chain of arrows f₁, …, fₙ, and the value of z is a word of 1-cells, which is empty iff all its factors are. So all σ(fⱼ) have the value 1ₓ, and σ(fⱼ) ≡ |dⱼ| by induction. Replace every fⱼ by a cell of type ≡. The context contracts to a point, p ≡ q becomes x ≡ x, and step 7 applies. (Step 3's form fails here: f ⊗ 1ₓ = f.)
3. *Composition case, dim z ≥ 2.* Let Δ₀ = ΣΘ₁ ∨ … ∨ ΣΘₙ. The value of z is the total cell of Δ₀ with the values of σ put in. For each choice of a top cell tᵢ in every Θᵢ, it contains the tensor of σ(t₁), …, σ(tₙ), and all these are identities. So there is an i such that σ(t) has an identity value for every top cell t of Θᵢ. A factor Θⱼ that is a point never counts as an identity: its count is one word, possibly empty, and not 0. So dim Θᵢ ≥ 1.
4. By induction σ(t) ≡ |d_t| for these t. Let Δ′ be Δ₀ with the top cells of Θᵢ replaced by cells of type ≡. It contracts, each along its target, to a pasting context Δ″.
5. *p and q have equal values over Δ″.* The total cell of Δ₀ goes to an identity, since in each of its tensors the factor from Θᵢ does. So its source and target, the values of p and q, agree. *This is needed:* the coherence case of SC asks for ⟦p⟧ = ⟦q⟧ as well as fullness, and the two sides of χ are full and parallel.
6. *Both are full.* What p omits from Δ₀ are cells of the target side, and after the contraction each is identified with a cell that p contains.
7. So p ≡ q is a coherence c over Δ′, by the coherence case, and so is coh_{Δ₀, p → q}[|c_t|] ≡ |c|, since both sides have an identity value. Substitute, and move along σ(t) ≡ |d_t|. ∎

*Example.* For χ(α, β) with σ(α) = 1_f, step 2 finds i = 1, and contracting α gives a coherence f ◁ β ≡ f ◁ β, up to units. For χ(α, β) with α and β generators no i exists, as it should be.

*Read:* (F1)–(F3) and step 6 were the weakest steps. The reading proves them for every computad and gives step 6 in full (§§1, 3 there).

#### 3.1.3 The proof

> **Proposition 3.** With (ii) as in §1, Theorem F≡ follows from the old (P) for finite directed computads, Lemma 3′, the induction over atoms, and the rows of §3.2 for the formers.

*Proof.*
1. *Arrows.* Take the atoms of an expression, and write a directed variable t_c for each arrow |c|, with c an atom of type ≡. In the order of formation (Lemma 1) this is a finite directed computad D^→, **with no inverse data**. By (i), (u) and (i≡), ≈ on arrows over the atoms is the old relation over D^→. The old (P) gives lifts, and joins between lifts, for every sphere. A join lifts an identity, so Lemma 3′ makes it a cell of type ≡. Substituting |c| for t_c brings them to T.
2. *Cells of type ≡.* A word w of invertible cells over atoms has the arrow |w|, a word over D^→. For an arrow t, the pairs (c : u ≡ v, d : |c| ≡ t) form a property (Lemma E of chapter 3). So an elaboration of w is an elaboration t of |w| with a point of a contractible type over it. Existence, joins and fillers follow from step 1. No statement about inverses is used.
3. *(ii).* Let u ≈ v over Δ, and u₀ ≈ v₀ over the pattern context Θ, which contracts. By step 1 over Θ there is a cell κ_Θ : u₀ ≡ v₀ with an identity value, and the collapse lemma below joins it to the cell that ≈ makes invisible. The type coh_{Θ, u₀ ≡ v₀} ≡ κ_Θ over Θ is accepted by (coh): Θ contracts, and both ends are full after contraction, because u₀ and v₀ are (coherence case of SC: u₀ ≈ v₀ gives ⟦u₀⟧ = ⟦v₀⟧, since the laws hold in 𝔉). So the coherence is joined to κ_Θ, and through ρ, (coh-β) and induction along the cells that contract Δ, the given coherence is joined to κ_Θ[ρ][σ]. Condition 1 is needed for refl_{u[σ]} to have a type ≈ to that of the coherence. Condition 2 is needed because Δ itself need not contract, so the join can only be built over Θ.
4. *Coherences that are atoms.* The head (Δ, A) is compared literally. Its parameters are the entries of σ, and ≈ is a congruence in them. When they change along cells of type ≡, induction moves the term, and at identities it does nothing, by (coh-β). This is row (a) of §3.2, as for any former. ∎

**Collapse lemma** [as in the old note, with towers replaced]. Let w ≈ w′ over a directed computad P, let σ be a substitution in T with w[σ] = w′[σ] literally, and let κ : w → w′ be a composite of whiskered coherences between ≈-equal words. Then κ[σ] is joined to the identity by a cell of type ≡. *Proof.* Steps 1–2 of the old proof, unchanged: replace the atoms of σ by variables, and note that κ[σ₀] and 1 have the same boundary and the same value. Step 3: (P) relative to that boundary joins them by an arrow with an identity value, and Lemma 3′ makes it a cell of type ≡. The cylinder shape of the old step 3 is no longer needed, because a cell of type ≡ carries its own inverse data (Lemma E). ∎ The collapse lemma is used only for plain coherences, so `CoherenceDim.v` needs no version for contracted entries.

*Other routes.* Before this proof, (P≡) was to be proved by the old rank induction over the theory with ≡ (route K), or by inverse towers (route T). Route T rests on a statement that is false (no term u ≡ v over a directed unfolding), and route K needs a condition on Δ and a coloured operad (check, §§2–3.1). Neither is needed.

### 3.2 Atoms: what each former must supply

| Place of the change | Existence | Loops act trivially | Changed |
|---|---|---|---|
| (a) a parameter | derived induction, one instance of (coh) | comp is (coh-β) followed by one coherence, so at the base the action is joined to the identity by (coh-β) | (CYL-ind) and (B′) are no longer separate |
| (b) the body of a binder | induction in Γ, Δ, then (LIFT), in its form at ≡ | uniqueness half of (LIFT) one level up | (LIFT) at ≡ gives the cell directly |
| (c) BREP's bound telescope | re-indexing, `r222-full-kernel.md` §3.6 | (F2) and (C2′) there | if BREP with a binder and a diagram is derived from limits and initial models, this row follows from the rows for those |
| (d) an index context | does not change (§1.1) | – | – |
| (e) the term u in u⟨h⟩, the former (nat) | a change of u along ≡ is (nat) one level up: u⟨h⟩ ≡ u′⟨h⟩ from u ≡ u′, by (nat) at a type of cells of type ≡ | a loop is already trivial over Γ, Δ, by the collapse lemma, before h acts | new with the first-or-last rule. It replaces the exception for signatures in §1, point 8 |

*Removed:* the paragraph "(CYL-ind) is itself a binder", because induction is a coherence and has no body. Also removed: §3.6 on gap marks.

### 3.3 Types of atoms

Unchanged from §3.3 of the old note (`archive/surface-faithfulness-marked-kernel.md`) for template types and model morphisms. Of the computed types, Cone and Cocone stay. Desc^μ is gone, because descent is now the single rule (effective)⁺ of sheet §7. The transfor shapes Tr_n are no longer kernel types: they are an elaborator algorithm that writes cones (sheet, last section), and a cell of cones is a cone with apex W ⊗ ⟦Dᵏ⟧, compared literally (point 8 of §1). The argument "the index is literal, so P(w) is a template" is unchanged.

### 3.4 Assembly

Steps 1–4 of the old note are unchanged, with Proposition 3 for the pure part. *Step 5 changes:* there are no marks to move, and the side conditions are handled by Lemma 2.

### 3.5 Lemma 1 and Lemma 2

**Lemma 1** (the order of formation is well founded) is unchanged from the old note §3.5.

**Lemma 2** (side conditions survive elaboration), new table:

| Rule | Condition | Why it survives |
|---|---|---|
| (coh), general form | Δ contracts by κ; A[κ] = A₀[ρ] literally; the pattern (Θ, A₀) is accepted | elaboration does not change Δ or the pattern. Inserted cells are pure coherences, so they land in ρ or are coherences in the pattern. SC reads coherences and cells of type ≡ as identities (Lemma V of the kernel note) |
| (coh) at a slot | planar pasting, (SLOT-coh)'s SC | the same |
| (eqv) | the arity, with l and r of type ≡ | l, r are arguments, and are elaborated like others |
| positive contexts | `acc`, `lim`, (PAR) | they read object formers and which objects are fixed. Neither changes |
| BREP | W over Γ alone; Φ = X_i | unchanged |
| FULL | x occurs in c and is the only bound variable | unchanged; FULL itself is open in the kernel note |
| (wh), ex-(G-abs) | g does not occur | unchanged |

*Removed rows:* (FULL-mark), (GLB), (MIX-intro), (tr-lift), (CYL-ind), (FIB-coind), and the construction of the templates j⁺. They go with the marks, labels and fibration types.

## 4. Inputs

| # | Input | Status |
|---|---|---|
| 1 | old (P) for (A), (U), (D₀), finite directed computads, also for e_∞ | argued, read (old note §4 rows 1–2) |
| 2 | Lemma 3′ and Proposition 3 (§3.1) | Proposition 3 argued, read three times (the check's §4; a second thread on §§1, 4; `reviews/surface-faithfulness-rewrite-check-2026-12-23.md`). Lemma 3′ argued by the third reader, read by a fourth (`reviews/lemma-3-prime-check-2026-12-23.md`), dimension-1 case added |
| 3 | collapse lemma | from 1 and Lemma 3′. Rocq: `rocq/Core/Collapse.v` from (P) and Lemma 3′, plain coherences only |
| 4 | change of a parameter | derived induction (kernel note §4, checked); (C1)–(C5) to be derived from it (author of the kernel note) |
| 5 | change of a body | as before, with (LIFT) at ≡ |
| 6 | FULL: moving the premise | open with FULL |
| 7 | change of BREP's bound telescope | as before, or from limits and initial models |
| 8 | change of the diagram on an index | as before |
| 9 | Lemma N | as before, from (P) over D^→ and Lemma 3′ |
| 10 | unfolding opaque definitions | machine-checked |
| 11 | assembly, Lemmas 1 and 2 | as before, Lemma 2 with the new table |
| – | (P≡), (R≡), (K≡), (J), (T), inverse towers, gap marks, certificates, Theorem 4, Claim 3 | **not needed** |

## 5. Everyday strictness stays automatic

The test: does any part of this make the user ask for something that the old surface gave without asking?

| What the user writes | Old surface | Now |
|---|---|---|
| (f ; g) ; h where f ; (g ; h) is expected; 1 ; f for f; whiskers of composites | ≈, automatic | ≈, automatic, by (i) |
| the same for invertible cells: (c · d) · e, refl · c, f ▷ (c · d) | ≈, since they were marked arrows | ≈, automatic, by (i) for cells of type ≡ and mixed whiskers |
| an invertible cell used as an arrow: \|c · d\| where \|c\| ; \|d\| is expected, \|f ▷ c\| where f ▷ \|c\| is expected | ≈ | ≈, by (i≡) |
| \|refl_t\| where 1_t is expected | ≈ (an identity was marked) | ≈, by (u) |
| a coherence between ≈ words, used as a cell, at type ≡ or at an arrow type | ≈ the identity | the same, by (ii), for coherences over mixed contexts too, when the pattern's ends are ≈ as well |
| c · c⁻¹ where refl is expected | inserted by the elaborator | inserted by the elaborator, as a single coherence. It is not ≈. Making it ≈ is excluded (§0) |
| f⁻¹ | box, or a named inverse | \|r(f)⁻¹\|, automatic (spec Q0.3) |
| interchange, also with an invertible factor | an error naming the gap | the same |

Nothing has become opt-in. The one place where the user sees more than before is two lemma reasons for one arrow in one goal. There a cell is inserted automatically and shown on unfolding (`surface-after-coherence-rule.md` §7). Under Option B of Q0.3, where everything is inserted, whether a single gap has a coherence is a decidable instance check of (coh), with no search.

## 6. Open, with owners

| # | Item | Owner |
|---|---|---|
| 1 | Rocq, over the kernel without marks. Done: T_≈ with all clauses of §1, for arrows and cells of type ≡ (\|coh\| ≈ 1 in (ii) is derived from the others on paper), substitution, the collapse lemma (from (P) and Lemma 3′) and Lemma N (from typed lifts), in `rocq/Core/SurfaceTheory.v`, `SortedWords.v`, `SurfaceClauses.v`, `Collapse.v` and `IndexNormal.v`, and, for cells of type ≡ and the mixed whiskers in every dimension, typing of the composites of cells that meet literally, and one normal form for words that are equal by the laws through words typed in T, over variables whose faces are words; and in T_≈, a word is typed when its composites meet up to equality of words, and typed words of one sort with one normal form are ≈ (`SortedSurface.v`, `KernelComposites.v`). And the converse: typed words over the variables of a context of T_≈ that are ≈ have one normal form, without (P) (`SurfaceFaithful.v`, `KernelFaithful.v`, argument in `drafts/surface-normal-form-converse.md`). The equality of V_∞ in clause (i′) is defined there as the least typed congruence with (A), (U), (D₀) and (ii), and the converse holds for it with no further assumption (`FreeValue.v`). Terms that it relates are ≈ by the other clauses, so with the least equality the pairs of clause (i′) are ≈ without it (that the two theories coincide is not checked). (P) is argued for a larger equality, that of the theories V_r, with products of two cells of equal dimension along a lower cut and padding by identities. The converse holds for it as well, with larger values (`drafts/surface-normal-form-converse.md` §9, argued and read, not in Rocq). Left: (P) and Lemma 3′, on which the collapse lemma and Lemma N rest, are on paper | "Verify coherence for homwise Steiner diagrams" |
| 2 | (β) as a strict law: a proof that identifying the two ends of (coh-β) is faithful, or a reason it is not | SID |
| 3 | Deciding (ii) with condition 2 | SID. (NF′) for words with cells of type ≡, mixed whiskers, (u) and (i≡) is done for formal words, `equal_iff` in `rocq/Surface/TwoSorts.v`: two words of one sort are ≈ exactly when their arrows have the same normal form. As kernel terms they are part of item 1 |
| 4 | (C1)–(C5) from the derived induction | author of `invertible-cells-by-coherence.md` |
| 5 | Lemma N and §1.2 for tables and labels as contexts; the BREP-cone condition for signatures as contexts (`drafts/spec-00-surface-signatures.md`) | SID, with the sheet's §6 change |
| 7 | **Done 2026-12-30.** The first-or-last rule is in the spec: row (e) for (nat) in §3.2, the exception for signatures withdrawn, and the comparison inserted once at each entry (§1, point 8). Left: the elaborator's insertion of that comparison, with the checker work of S73 | checker: "Fill in more proof steps automatically" |
| 6 | n-fold composites as words, for both sorts. **Done** (S135): a coherence over a linear pasting context is ≈ its word of binary composites if the word has the type of the coherence in T_≈. So its ends may be any that are ≈ those of the word. The entries must have their source before their target, so a context with c : y ≡ x against the order is not covered. In Rocq: `clause_linear` in `rocq/Core/SurfaceClauses.v`, and `SurfaceLinear.v`, `UnbiasedExamples.v`. That the word always has the unbiased type is argued on paper (`drafts/surface-normal-form-converse.md`, Lemma 3b), and checked in Rocq for the examples. **Left:** Lemma 3b in Rocq | "Verify coherence for homwise Steiner diagrams" |
