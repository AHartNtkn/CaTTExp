# What the surface may identify, and why it adds nothing to the kernel

> *2026-12-23:* for the kernel with one coherence rule for invertible cells (`invertible-cells-by-coherence.md`), the draft replacement is `drafts/surface-faithfulness-new-kernel.md`. Its new obligation is (P≡), reduced there to (P). This note stays in force for the kernel in the spec.

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. Ledger S66, S99, S101. This is the one statement of the result. The proofs are in the notes cited in §4, and `conservativity-reduction.md` is the history of the search for them. All of §§1.1, 1.2 and 3 has been read by another thread. Changed after the first version: an index context is compared literally, and the surface puts it in a normal form first (§1.1), so Theorem G is no longer an input.*

## 0. In short

The surface lets a user treat two expressions as the same if they differ only by associativity, units, distribution of a 1-cell whisker over a composite, or a coherence between such expressions. It does this everywhere, also under binders and inside the arguments of every former.

> **Claimed theorem.** Every surface derivation gives a kernel derivation of the same judgment, by inserting invertible cells. Any two ways to insert them agree up to an invertible cell, in every dimension. So the surface proves nothing new, and it hides no choice.

**Status: argued, not proved.** The parts about words are argued in every dimension and have been read. Computed shapes need no separate theorem any more, because an index is put in normal form when it is written (§1.1). The assembly was missing until this note. It covers the kernel as it stands, gap marks included (§3.6). Every part, and every input of §4, has been read by a thread other than its author. Machine-checked: the unfolding of opaque definitions; the collapse lemma for the kernel without (DES), given (P), for each finite stage of a cylinder; and Lemma N, given (P) for pure indexes, and given typed lifts for other indexes (`rocq/Surface/`).

Interchange is never identified. That would be wrong already in dimension 3 (`surface-conservativity.md`, Proposition 4.6).

## 1. What is identified

**T** is the kernel: the two-tier coherences of L, and the formers of the spec, with its fixed list of marks (S97). There are no opaque definitions in T. They are unfolded first (`design-decisions.md` §19), and that adds nothing (`rocq/Kernel/Names.v`, `kernel_conservative`, machine-checked).

A *word* is built from variables, identities, composition and whiskering.

> **Definition.** ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, contains (i) and (ii), and is a **typed congruence**: F(a) ≈ F(a′) for every former F, when a and a′ are ≈ in every argument, both sides are typed, and their types are ≈. One more clause makes ≈ exact for pure terms: **(i′)** two pure terms over a context are ≈ if they have the same value in V_∞ (§3.1). By (i) and (ii) alone, ≈-related terms have the same value. Whether the converse holds is not known (point H1 of the second addendum to the reading). The proof below uses values only, so it covers (i′), and nothing depends on the answer. So ≈ may be larger on pure terms than the relation given by (i) and (ii). It still does not contain interchange: the list model of the answer on (A) and (U) satisfies every equation of V_∞, and separates E(a, a) from the identity (`archive/reviews/semistrict-surface-answers-2026-12-22.md` §2, "Consistency"). An elaborator may decide less. There are two exceptions. **An index context Θ and its filler table are compared literally**, and (BREP-cone) has the condition of point 2.
> - **(i)** w ≈ w′ for words, each well typed in T, that are equal by
>   - (A) associativity of ∗ₖ, for every k,
>   - (U) units: 1 ∗ₖ x = x = x ∗ₖ 1, and a whiskered identity is an identity,
>   - (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b), for a 1-cell f and k ≥ 1, and its mirror image;
> - **(ii)** coh_{Δ, w→w′}[σ] ≈ 1_{w[σ]}, for every such pair w, w′, that is, words over Δ equal by (i). When w and w′ are equal only because a coherence inside them is itself trivial, for example coh_{w→w′} : ρ → 1 for a unitor ρ, the pair is not covered by (ii). It is covered by (i′), since in V_∞ clause (ii) holds up to the equality of V_∞ itself.
>
> **T_≈** is T with the rule: from t : A and A ≈ B, conclude t : B. T and ≈, T_≈ are defined together.

Four points that the older texts leave open or state differently:
0. *Typed congruence.* The older texts change one argument at a time, on raw expressions. Since the index is literal, the type of every former is now a template in the arguments that change, so the condition on types holds by itself. It is kept in the definition because then every member of a chain is typed.
1. *Congruence is for every former.* It includes the bodies of binders, their bound telescopes, the diagram on an index, and evidence. The relation of `conjectures/outbox/semistrict-surface-heads-r7.md` §3 has rigid formers and is smaller there.
2. *(BREP-cone).* Its argument h is a model morphism of Δ, and the types of h's entries are computed from the words in Δ, like the types of legs. So cone_h and cone_{h′} are identified only when Δ and Δ′ are instances Δ₀[a], Δ₀[a′] of one telescope with a ≈ a′ over Γ, or by a chain of such steps. In Δ₀, every maximal subword over Γ is one parameter, and the types of h's entries are computed with these subwords as parameters (spec §9.3). All other formers over Δ take arguments whose types are substitution instances, and there Δ may change by any ≈.
3. *Marks.* No clause of ≈ reads a mark.
4. *Displayed premises.* Expressions record the premises of the rule that builds them (spec §1.1). This is needed for raw expressions to determine their types.

### 1.1 Indexes are put in normal form [read twice: addendum of `reviews/surface-faithfulness-s3-reading-2026-12-23.md`, and `reviews/surface-faithfulness-1-1-second-reading-2026-12-23.md`, repairs R1–R4 applied]

An index Θ is closed: it is a context by itself, and its boundaries mention only its own variables. So nothing in it can change under a substitution, and it can be normalised once, where it is written. *Index* means the context Θ of a limit, a colimit, a transfor or descent data. BREP's signature Δ, the telescope of a universal clause and FULL's binder can mention parameters. They are not indexes, and this section does not apply to them (see points 2 and 4 above).

For two indexes with the same variables and marks, write **Θ ∼ Θ′** if corresponding boundaries are ≈, with (i′). This is weaker than ≈ of §1, which compares indexes literally.

> **Lemma N.** There is an operation nf on index contexts such that nf Θ is an index context of T with the same variables and marks, each boundary of nf Θ is ≈ to that of Θ, by (i′), and **Θ ∼ Θ′ implies that nf Θ and nf Θ′ are literally equal.**

*Proof.* Go through the variables in order. Let D be the part of nf Θ built so far. Its free algebra V_∞D is that of the same part of Θ, because the boundaries have the same values. By (P) (§3.1), every value of dimension m has a decorated lift to HD with a prescribed boundary over the boundary of the value. So one can choose, by recursion on the dimension, one lift L(v) for each value v, with boundary L(source v), L(target v), and L(x) = x at the variables. The next variable τ : w → w′ gets the type L(w) → L(w′). This is well typed, because w and w′ have the same boundary values. The result depends only on the values of the boundaries, and these are the same for Θ and Θ′. The condition in (FIL) holds, since lifts are built from coherences. *Boundaries that are not pure.* An index is any finite context, so a boundary may contain formers applied to index variables, inverses of marked cells, and planar substitutions of multimap entries. Each maximal subterm that is not pure is an atom for V_∞. Its arguments are normalised first, by recursion on the nesting, and a nested index too. Then each ≈-class of such atoms is one variable of D, and marks are restored at the end, as in §3.1. ∎

> **Surface convention.** The surface forms lim_Θ[θ], colim_Θ[θ], transfors and descent data over Θ stand for the kernel forms over nf Θ, with the one table of the elaborator. A construction that builds a new index or signature from Θ, such as the cocone signature of a colimit, a cone or a cylinder shape, is applied to nf Θ, and not normalised afterwards.

- *The diagram θ needs no change.* Its entry at τ has a type that is ≈ to the one required by nf Θ.
- *Limits and legs agree.* Let Θ have a cell τ with source f ◃ (α ∗ β), and let Θ′ have (f ◃ α) ∗ (f ◃ β) there. The user may write either. Both give the same limit and literally the same legs. Before, the limits were identified and the legs over τ were not, and the user had to write the comparison.
- *What the user sees.* The type of the leg over τ is the one computed from L(f ◃ (α ∗ β)). L should be the split form, so that every leg type has one interchanger for each generator. It shows p_f interchanged with α and then with β. 
- *Splitting cells.* The type of a leg over a whiskered composite depends on how the index is written, with one interchanger or with two. §1.2 says who takes care of this. The user does not.
- *Surface form and kernel form are two different expressions.* The surface has its own syntax for the first, and a kernel form is written with an explicit mark that it is one. The surface form over Θ is an abbreviation, and unfolds to the kernel form over nf Θ. A kernel form over an index that is not normal is also an expression of T_≈. It is read as it stands, and compared literally in Θ. §2 is about unfolded expressions, so part 3 there holds without change. An equivalence lim_Θ[θ] ≃ lim_{nf Θ}[θ] is a term of T (`r222-full-kernel.md` §4.8).
- *The table.* Nothing is asked of it except (FIL). The conditions (F1), (F2), (CL), (LF), (LF-χ) and T-1 of spec §5.4 served Theorem G only.
- *For an implementation* L has to be computable. Lemma N does not need that.

### 1.2 Cone entries are typed against the index as it is written [read: addendum 3 of `reviews/surface-faithfulness-s3-reading-2026-12-23.md`, precisions S1–S3 applied]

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

> **Theorem F [argued, with the exceptions of §6].** Let Γ ⊢ t : A be derivable in T_≈.
> 1. *(Elaboration.)* There is a derivation Γ° ⊢ t° : A° in T. It is obtained by inserting invertible cells: coherences between ≈-equal words, and the actions of formers along such cells.
> 2. *(Coherence.)* Any two elaborations of the same expression are joined by an invertible cylinder of this kind. Every sphere of such cylinders is filled, in every dimension.
> 3. *(Conservativity.)* If Γ and A are derivable in T, then Γ ⊢ t* : A for some t* in T. If t and t′ are terms of type A in T, and t ≈ t′, then T has an invertible cell t ⇒ t′. Any two such cells that come from ≈-derivations are joined.

Part 3 follows from 1 and 2. An expression of T is an elaboration of itself. So Γ and A are joined to Γ° and A° by invertible cylinders, and t° is transported along them (a lid, `mark-schemes.md` §9.6).

*With opaque names.* For a judgment that mentions opaque definitions, the theorem gives a term of the unfolded type. If the interface of each definition records that (CYL-ind) may act on it (spec §1.6), the inserted cells can use the name, and nothing has to be unfolded.

## 3. Proof outline

**Words and atoms.** Call a coherence *pure* if L accepts it without reading a mark. In an expression, a maximal subterm whose head is not a pure coherence is an *atom*. So variables and applications of formers are atoms, and so is a coherence that is accepted only because of a mark. Every expression is a word-like pure term over its atoms.

The proof is an induction over the ≈-classes of atoms, in their order of formation: first the classes in the arguments and in the type of an atom, then the atom. That this order is well founded is Lemma 1 of §3.5.

### 3.1 The pure part, and the collapse lemma

Let D be a finite *pure computad*: a context whose types are pure terms. Loops, identity boundaries and compound boundaries are allowed. Let HD be its raw terms, and V_∞D the free algebra in which (A), (U), (D₀) and (ii) hold as equations. A *decorated* term is a raw term with a path in V_∞D to a given value.

> **(P)** *Conditional on AU, WD and the other inputs of rows 1 and 2 of §4, all on paper and read.* For every finite D, HD → UV_∞D is a weak equivalence. So the decorated terms with a given value form a contractible space, also relative to a fixed boundary, and raw substitutions preserve decorations on the nose.

This is §§1–3.1 of the researchers' follow-up to round 6. It gives elaboration and coherence for pure expressions directly: an elaboration of a word is a decorated lift of its value.

> **Collapse lemma.** Let w ≈ w′ by (A), (U), (D₀) and (ii), over a context P. Let σ be a substitution in T with w[σ] = w′[σ] literally. Let κ : w → w′ be a composite of whiskered coherences between ≈-equal words. Then κ[σ] is joined to the identity.

*Proof [read: `reviews/surface-faithfulness-3-1-check-2026-12-23.md`, correct; its precisions C1, C2 and C4 are written in].*
1. Take the atoms that occur in σ, and those in the types of these atoms, and so on. Replace them by variables, in their order of formation, with the same variable for literally equal atoms. The type of a new variable is the type of the atom with its atoms replaced. Marks are forgotten in G and restored at the end, since no clause of ≈ reads a mark. This gives a finite pure computad G (loops, identity boundaries and compound boundaries are allowed in the follow-up's §1) and a substitution σ₀ : P → G of pure terms, with σ = σ₀ followed by the substitution that puts the atoms back. Literal equality is preserved, so w[σ₀] = w′[σ₀].
2. In V_∞G each coherence in κ[σ₀] is an identity, by (ii), and a whiskered identity is an identity, by (U). So κ[σ₀] and 1_{w[σ₀]} are two raw cells with the same boundary and the same value, both with a constant decoration.
3. Use (P) relative to that boundary, for the shape that consists of all the data of an invertible cylinder: the cell, its inverses and the cells of their evidence. So κ[σ₀] and 1 are joined as cylinders, and not only as cells. Step 4 of the conservativity argument needs this. Put the atoms back. ∎

**So the open sub-case of the collapse lemma is not needed.** The earlier proof factored σ through a most general unifier and needed its target to be a pasting context. That was open in dimension ≥ 2 for collapsed subterms, identity arguments and boundary slots. The proof above uses no unifier, no pasting target and no case distinction. It uses only (P), which the theorem needs anyway. Two remarks:
- *Consistency with the braiding.* The self-braiding ℓ of a scalar is a loop that is not null, and it is not a counterexample. One of its factors is an interchange, whose two sides have different values in V_∞.
- *What it gives.* It gives an invertible cell, and not a single coherence as the earlier proof did. No use of the lemma needs more.

The general question about unifiers has an answer from the researchers, yes in all dimensions (`conjectures/answered/unifiers-of-coherence-words-are-prunings-resolution-2026-12-23.md`, read twice: `reviews/unifiers-prunings-resolution-check-2026-12-23.md` and `reviews/unifiers-are-prunings-check-2026-12-23.md`). It gives a second route to the lemma, with a single coherence in place of an invertible cell.

### 3.2 Atoms: what each former must supply

Let F(a) ≈ F(a′) with a ≈ a′ in every argument. By induction the arguments have elaborations, joined coherently. We need an invertible cylinder F(a°) ⇝ F(a′°), and loops of arguments must act trivially. How this is obtained depends on *where* the argument stands.

| Place of the change | Existence | Loops act trivially |
|---|---|---|
| **(a) A parameter**, a term over the ambient context | (CYL-ind) | (CYL-ind) one level up. A loop κ with Θ : 1 ⇒ κ is a point of the telescope based at (1, 1), and at the base comp gives the identity. This is (B′) |
| **(b) The body of a binder**, over Γ, Δ | (CYL-ind) in the context Γ, Δ, then the lifting rule of the former | see below |
| **(c) The bound telescope** Δ | BREP only: re-indexing, `r222-full-kernel.md` §3.6 | (F2) and (C2′) there |
| **(d) The index context**, with its table | does not change (§1.1) | – |

*(b), loops [new, read: `reviews/surface-faithfulness-s3-reading-2026-12-23.md`].* Let B be a binder with lifting rules, and let κ : c ⇝ c be a loop of bodies that is joined to 1. Restriction along the universal cell of B sends B(κ) to κ and B(1) to 1, up to the β cells. So the restrictions of B(κ) and B(1) are joined. The lifting rule one level up lifts this to a join of B(κ) and B(1). The same works for spheres. This is the uniqueness half of the universal property for cells, in every dimension: (FU) at fixed parameters, `conservativity-reduction.md` §11, row 6. So no separate functoriality of the lifting rule is needed. For FULL, the premise is first moved along the change (`reviews/fu-full-sub-parameters-check-2026-12-22.md`).

*(CYL-ind) is itself a binder,* since it binds its telescope in the type A. At a change of A and of the base d, compare the two terms ind(A; d) and ind(A′; d′) by ind over the same telescope: at the base point the comparison is comp, then d ⇝ d′, then comp⁻¹. The type used for this ind is that of cylinders between the two terms over the change A ⇝ A′. A and A′ have no moving gap mark, since they are types that the rule accepts, so this type has none either. *[New, read.]*

### 3.3 The types of atoms

The atom F(a°) has the type that T's rule computes, say B_F[a°]. The induction also gives an elaboration of the word B_F[a]. They have to agree, coherently.
- *Template types.* If B_F is a fixed pure term with a put in, both are the same substitution instance. Nothing is to be shown.
- *Computed types.* Cone, Tr_n, Cocone, coTr_n and Desc^μ are computed from an index by recursion. The type of a leg over a boundary w is a value P(w)[γ]. The index is literal, so w does not change. P(w) is one fixed pure term over the shape of the index, with the diagram γ and the lower legs put in. **So it is a template as well.** It changes only when γ and the lower legs do.
- *Model morphisms.* By point 2 of §1, two telescopes that are compared in (BREP-cone) are instances of one Δ₀. The computed types are then instances of the same values. The computation must not go into a subword over Γ. If it did, f ◃ (α ∗ β) over Γ would give one interchanger with a unit and (f ◃ α) ∗ (f ◃ β) two, and these are not ≈. So a maximal subword over Γ is a parameter of the template, as point 2 says (repair M1 of the reading).

*Theorem G is not used.* It compares p_κ, the change of a value along a conversion κ : w → w′ of the index, with a word conversion. No p_κ occurs now.

### 3.4 Assembly

1. Choose a representative for each ≈-class of atoms in the derivation, with a cylinder from each member, unique up to join by §3.2. Let D be the computad with one variable for each class. Its types are decorated lifts of the values of the types.
2. Each expression has a value in V_∞D, and ≈-related expressions have the same value. By (P) it has a decorated lift to HD, unique up to contractible choice.
3. Put the elaborated representatives in for the variables. This is well typed by §3.3, and it is the elaboration t°.
4. Two elaborations differ by the choice of lifts, which is contractible by (P), and by the choice of representatives, which is covered by §3.2. The two kinds of change commute coherently. The square of a change of lift against a change of representatives is the action of a pure cell on a cylinder of its atoms. It is filled by (CYL-ind), with the word as the context. Spheres built from such squares are filled by (CYL-ind) one level up, as in row (a) of §3.2.
5. A premise that is a mark is moved by (S-conj). A syntactic side condition holds for the elaborated arguments by Lemma 2 of §3.5. ∎

### 3.5 Three facts that the assembly uses [new, read]

*Read in `reviews/surface-faithfulness-s3-reading-2026-12-23.md`: correct, its two additions are written in. The rows on the index and on (CYL-ind) in Lemma 2 have changed since.*

**Typed steps.** *Why the index is not changed by ≈.* Suppose that ≈ were a congruence in the index too. Take the index Θ = (x, y, z, f : x → y, g, g′, g″ : y → z, α : g ⇒ g′, β : g′ ⇒ g″, k, τ : f ◃ (α ∗ β) ⇛ k), and Θ′ with (f ◃ α) ∗ (f ◃ β) in the type of τ. They are ≈ by (D₀). The leg over τ starts at P(f ◃ (α ∗ β)) for Θ, which contains one interchanger of p_f with α ∗ β. For Θ′ it starts at a value with two interchangers. The two values are joined in T by a splitting comparison, and they are not ≈. So if Θ is replaced by Θ′ in Λ_Θ c, and c is kept, the result is in general not typed, even in T_≈. A chain of one-argument steps would pass through such expressions, and nothing can be said about them. A typed congruence repairs this, but then the legs over τ are not identified. With a literal index and §1.1 there is neither problem. Every member of a chain is typed, and ≈-related expressions have ≈-related types, by induction on ≈.

> **Lemma 1 (order of formation).** Say that a class of atoms depends on the classes that occur in the arguments or in the type of one of its members, and in the types of those, and so on. This relation is well founded.

*Proof.* The set of classes met in this way in an expression, its closed support, depends only on the ≈-class of the expression. The rules (A), (U), (D₀) and (ii) can drop or add an atom only inside a face of a cell that stays, so only within the closed support, and congruence keeps it by the definition. Suppose a class c depends on itself. Then every member of c has a member of c in the closed support of its arguments or its type. That one has a smaller derivation: arguments, and the types in a context, are derived before the atom, and in the list of terms that one former gives, the type of each mentions only earlier ones (for example λ_t mentions t⁻ˡ, and not conversely). Taking members of c with smaller and smaller derivations is impossible. ∎

> **Lemma 2 (side conditions).** If a rule of the kernel applies to arguments in T_≈, it applies to suitable elaborations of them in T.

*Proof, rule by rule.* Elaboration inserts invertible cells and equivalences between objects. It never changes which former stands at the head of an object, and it can be chosen to keep the head of any expression, because conversion is needed only between the parts.

| Rule | Condition | Why it survives |
|---|---|---|
| (coh) | the type is operation-free | only pure coherences are inserted into a pure type |
| | (SC) | inserted coherences are identities in 𝔉(Δ), and use only variables that the face already has |
| (SLOT-coh), (SLOT-coh⊗) | allowed heads, equal images | the same |
| index Θ, (FIL) | boundaries built by coherences, exact keys | the index and its table do not change |
| positive context | `acc`, `lim`, (PAR) | they read the object formers at the head, and which objects are fixed. Neither changes. Points, arrows and boundaries may be any terms |
| | the base part, and its marks | it is the elaborated entry at t_Δ. Marks move by (S-conj) |
| BREP | W is over Γ alone; Φ = X_i | the elaboration of an expression over Γ is over Γ. The head is kept |
| FULL | x occurs in c, and is the only bound variable | c(x) keeps x, and the inserted cells are over Γ, x |
| (FULL-mark) | p is a composite ending in ι | the elaboration is chosen as a composite ending in the same ι. If p is used over another L′, the evidence is moved by (S-conj) |
| G-abs, (GLB), (MIX-intro) | g, or the generic objects, do not occur | they are not in the closed support, so they are not in the elaboration |
| (tr-lift) | complete evidence | conj of complete evidence is complete |
| (CYL-ind) | no moving gap mark in A | the rule is not used at such an A. See §3.6 |
| (FIB-coind) | a member concludes the mark at the cell *as written* | see below |

*Certificates.* In T_≈ a member may be `inst j σ`, whose conclusion is at s_j[σ], where the clause names a cell s′ ≈ s_j[σ]. In T this member may not be moved along the comparison, since an unfinished instance may not stand inside other evidence. So the certificate itself has to be changed. For each template j, with context Θ_j and conclusion "s_j carries Q", add a template j⁺ with context (Θ_j, s″, c), where c : s_j ⇝ s″ is an `inv` cylinder, and with conclusion "s″ carries Q".
- Its recipe takes the cells of j's recipe along c, by lids. The evidence for them is moved by conj, and is complete.
- In a clause "∀ δ : Π", let δ₀ be δ moved back along c, with the cylinder ĉ over c from the instance at δ₀ to that at δ. If j has the member `inst k σ(δ)` there, j⁺ has `inst k⁺ (σ(δ₀), s′, ĉ)`. It does not have j's member at δ₀ moved to δ, because the grammar moves members only along displayed limit comparisons.
- If the conversion changes the base T of Q as well, c is a cylinder of the pair (s, T), and the context of j⁺ has the new base.
- If j has the member `inst k σ` at a clause, j⁺ has the member `inst k⁺ (σ, s′, c′)`. Here s′ is the cell that the clause of s″ names, and c′ is the comparison of s_k[σ] with s′ that c and the conversion give. The conclusion of k⁺ is at a variable, so after the substitution it is at s′ exactly as written.
- A `plain` member is moved by conj.

- *Any two pieces of evidence that the new templates give are joined.* The evidence at s″ is that at s_j moved along c, so the comparison is the old one moved along c, by (S-conj).

So a certificate in T_≈ becomes a certificate in T, in the same stages. A checker that accepts j accepts j⁺. ∎

### 3.6 Gap marks that move [new, read in the same addendum: correct]

(CYL-ind) does not accept a type A in which a gap mark depends on the parameters that move. So row (a) of §3.2 fails for a former with a gap mark among its premises. It is not needed there.

1. *The mark itself moves.* t mix(P|Q) and "□_t is `inv`" are derivable from each other, stably under substitution (Lemma M, `object-mark-certificates.md` §5, checked). □_t is a term in the inputs, the output and t, so its evidence moves by (CYL-ind) along changes of all of them. A mark is a property, so nothing has to be compared.
2. *Which formers read a gap mark.* Rules that conclude a mark add no term. The others are these:

| Former | How its cylinder is obtained, without (CYL-ind) at the mark |
|---|---|
| a leg π_σ at a model σ with a marked multimap, which includes (×-out) through C1′ | the cylinder σ ⇝ σ′ is a model morphism h whose carrier map is an equivalence. A model morphism has a cell for each entry, and nothing for a mark. (BREP-cone) gives h ∘ π_σ ≅ π_σ′ |
| Λ_Δ c, for c in a marked entry of the cone target (A\ᵐC, marked evaluation) | a change of c is lifted by Λ on cells. The mark at the new end comes from 1 |
| a marked entry of Δ whose inputs change | a change of the bound telescope, row (c). The substitution e there has to certify the mark, by 1 |
| FULL with a gap mark as its test | (FULL-lift) for a change of h, and row 6 of §4 for a change of the premise. The new premise comes from 1 |

3. *Loops.* In each row the comparison is a lift, so a null loop goes to a null loop by the lifting rule one level up, as in §3.2 (b), or by the cells of (BREP-cone) in the first row.
4. *Planar substitution along a moving profile.* t ∘ᵢ s is a (SLOT-coh) term whose arguments are multimaps without marks. It moves by (CYL-ind) in the objects and the multimaps. The rule `closure` for marks on it adds no term.

*With ≡ in place of marks* (S101, `kernel-without-marks.md`), a gap mark is an entry of type ≡ and inverse data for □_t. It is an argument like others, (ind) has no side condition, and this section is not needed.

## 4. Inputs

"Read" means that another thread has followed the argument. Unless a row says otherwise, nothing is machine-checked.

| # | Input | Where | Read by | Status |
|---|---|---|---|---|
| 1 | (P) for (A), (U) | `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, and the round-6 follow-up §§1–3.1 | "Verify the repaired inner interchange proof" (`semistrict-surface-heads-r6-response-check`) | argued, read. It rests on five inputs, each read by a thread other than its author (addendum 3 of `reviews/surface-faithfulness-s3-reading-2026-12-23.md`, §§3.1, 3.2, 3.5): AU, the follow-up's relative steps, the raw model structure for the variable rule, left properness, and fullness with Lemma 1.3 of `surface-conservativity.md` |
| 2 | (P) for (D₀): the resolution is contractible | `whisker-distribution-resolution.md`, `reviews/whisker-distribution-resolution-recheck-2026-12-22.md` | "Review the conservativity reduction proof" | argued, read, with a brute-force test of the main theorem in 48 cases |
| 3 | Collapse lemma | §3.1 here | "Check kernel derivations and research answers" (`surface-faithfulness-3-1-check-2026-12-23.md`) | argued, read, precisions applied. **Machine-checked from (P)** in `rocq/Surface/Collapse.v`, for one finite shape at a time. Step 3 asks for the whole invertible cylinder, with its mark, and that is not checked. It uses that a coherence has no argument above its own dimension, which is machine-checked for the kernel without (DES) (`rocq/Surface/CoherenceDim.v`) and argued with (DES) |
| 4 | Change of a parameter: (CYL-ind) and (C1)–(C5) | spec §3.9, `cylinder-induction.md` | "Build comparison cells for closed binders", and others | a rule of T, and derived cells. Read |
| 5 | Change of a body | `closed-binder-changes-under-binder.md` §1, and §3.2 here for loops | "Review the conservativity reduction proof" (`surface-faithfulness-s3-reading-2026-12-23.md`) | argued, read |
| 6 | FULL: moving the premise | `reviews/fu-full-sub-parameters-check-2026-12-22.md` | its author is the reader of the original | argued, read |
| 7 | Change of the bound telescope of BREP | `r222-full-kernel.md` §3.6 | two readers | sketch, read. Its core is Agda-checked at the 1-truncated level |
| 8 | Change of the diagram on an index | `r222-full-kernel.md` §3.5, and the first half of §4.9 | two readers each | sketch and argument, read, fixes applied |
| 9 | Normal form of an index (Lemma N) | §1.1 here, from (P) | "Review the conservativity reduction proof" (addendum) | argued, read twice. **Machine-checked** in `rocq/Surface/Index.v` from the existence of typed lifts. For pure indexes that is (P). The step on boundaries that are not pure is contained in the hypothesis, so it is not checked |
| 10 | Unfolding of opaque definitions | `rocq/Kernel/Names.v` | honesty review | **machine-checked** |
| 11 | Assembly, with Lemmas 1 and 2 | §§3.4–3.5 here | "Review the conservativity reduction proof" (the same reading) | argued, read |
| 12 | Computed types, and gap marks that move | §§3.3, 3.6 here | the same (addendum) | argued, read, repair M1 applied |

**Not inputs, although older tables list them.**
- *Theorem R, and the soundness of (CYL-ind).* Faithfulness is a statement about derivations. (CYL-ind) is a rule of T, so the elaboration may use it whether or not a model is known. Theorem R says that T itself is sound. If (CYL-ind) were withdrawn, then row 4 would be lost. If T were inconsistent, the theorem would hold but say nothing.
- *The most general unifier, Proposition U1, and the normalization route (N1)–(N3).* Replaced by §3.1.
- *Theorem G, with G1, Lemmas U and B, Theorem L, (Unit), (N′), (CL), (LF), (LF-χ) and T-1, and the change of an index (`r222-full-kernel.md` §4.8 and the second half of §4.9).* They compare values over different forms of one index. By §1.1 there is only one form. They would be needed only if the elaborator inserted splitting cells according to the type at which an entry arrives. By §1.2 it does not.
- *(T), (T_R), (E) of the cylinder route.* Descent data go through the cocone (`cylinder-contraction.md` §3).
- *Neutral instances of user-declared schemes, (S-coh₁), Theorem 9, comparison of evidence.* Users no longer declare schemes in the kernel (S97). They come back only with the extension of `declared-marks-extension.md`.
- *Decidability of ≈.* The elaborator needs it. The theorem does not.

## 5. Gaps between the pieces

These are places where one note's conclusion was not quite the next one's hypothesis.

| # | Gap | What became of it |
|---|---|---|
| 1 | *Parameters against binders.* Step 3 of `conservativity-reduction.md` §11 says that the actions of formers are now a rule. (CYL-ind) moves only terms over the ambient context. It does not reach changes in a body, a bound telescope or an index context, although ≈ is a congruence there. The limit was known (`cylinder-induction-derivations-check` F4) but not in the table | closed by rows 5 and 7, and by §1.1 for the index. Row 5 has been read |
| 2 | *Collapse lemma.* It was proved through a pasting target, and the steps that use it need every substitution, in every dimension | closed by §3.1, read |
| 3 | *Loops against spheres.* Theorem G was stated for loops, and coherence in every dimension needs spheres | closed: (Σ_n), by induction on the index dimension. Not needed since §1.1 |
| 4 | *One change against chains.* Theorem G treats one κ and one q, and a derivation can alternate | not needed since §1.1 |
| 5 | *Untyped intermediate steps.* ≈ was defined on raw expressions, so a chain from t to t′ could pass through an expression that is not typed. At a change of an index it does | closed: the index is literal, and the surface normalises it (§1.1, §3.5) |
| 6 | *Side conditions.* The rules have syntactic conditions, and the elaborated arguments contain inserted cells | closed by Lemma 2 (read). Certificates for the fibration marks need an extra template for each template |
| 7 | *Order of formation.* The nesting of formers is not invariant under ≈, because (U) can add an identity on a face, and the face can contain atoms | closed by Lemma 1 (read) |
| 8 | *Filler tables in ≈.* The definition of ≈ is older than the tables | tables are compared literally, and the elaborator has one (§1.1) |
| 9 | *Gap marks.* (CYL-ind) excludes gap marks at positions that move, and congruence does not | closed by §3.6 (read) |
| 11 | *Model morphisms.* The types of their entries are computed from words in Δ, and Theorem G was never stated for them | the condition on (BREP-cone) in §1, point 2. read, with the repair M1 |
| 10 | *Rigid formers.* The relation in r7 has them, and the adopted one does not | point 1 of §1 |

## 6. What is open

| # | Item | If it fails | Owner |
|---|---|---|---|
| 2 | **The definition in the spec.** It should be the one of §1, with the literal index and the normal form | nothing fails, but notes can again use different relations | "Settle what the surface may identify" |
| 3 | **Conditions on the table in spec §5.4,** (F1) to (T-1). Theorem F does not need them, and so not the search in dimension 3. They can go | they are superfluous, not wrong | "Settle what the surface may identify" |
| 4 | **(Unit) for transfors at l ≥ 1.** *The statement as written is false,* and a repair is sketched in `layer-decomposition.md` §3. Not used any more | – | this thread, if Theorem G is needed again |
| 5 | **A computable normal form L** for the elaborator. The proposal is (NF′) of `conservativity-reduction.md` §11, which decides (i) and (ii) but not (i′). It is machine-checked in every dimension that two typed words are equal by (A), (U), (D₀) exactly when they have the same normal form (`rocq/Surface/NormalFormSound.v`, `equal_iff_nf`), and the same with clause (ii), after the coherences marked as trivial (their faces are equal) have been replaced by identities (`TrivialCoherences.v`, `equal_iff_clean`). This is for words over atoms, not yet for raw terms. It is computed by structural recursion, so no termination measure is needed. A block needs whiskers on both sides. Owed: computing the marks for the kernel's coherences, ≈ in the arguments of a coherence, and the connection to raw terms | the elaborator accepts fewer pairs Θ, Θ′ as the same. Nothing unsound | "Settle what the surface may identify" |

*Not open for this theorem:* the general question about unifiers, (S1) at a generic level, and coherence for arbitrary diagrams without a filler convention.

## 7. What depends on marks, and what changes if ≡ replaces them

S101 proposes a type t ≡ u of invertible cells, with a coercion |c| : t → u, in place of the mark `inv` (`kernel-without-marks.md`, being checked).

**Does not depend on marks:** the definition of ≈ in (i), (P) and the collapse lemma, and the normal form of an index. Marks are forgotten in all of these.

**Has to be restated.**

| Part | Now | With ≡ |
|---|---|---|
| Types | ⋆ and t → u | also t ≡ u, and conversion acts on its ends. Transport along conversions of the ends is needed for ≡ too. It comes from (ind) |
| Clause (ii) | coh_{Δ, w→w′}[σ] ≈ 1_{w[σ]} | coh_{Δ, w≡w′}[σ] ≈ refl_{w[σ]}. Then \|coh\| ≈ 1 by congruence, since 1_t is \|refl_t\| |
| Pure terms | coherences that L accepts without marks | terms \|κ\| for a coherence κ : w ≡ w′ take the place of the old invertible coherences. **(P) has to be restated for this signature.** The translation κ ↦ \|κ\| should reduce it to the present one on contexts without ≡-variables. ≡-variables and ind are atoms |
| Inserted cells | marked `inv` | terms of type ≡. The conclusions of Theorem F become terms of type t ≡ u, and read more simply |
| Row 4 | (CYL-ind), with a side condition on gap marks | (ind), with no side condition. **§3.6 is not needed** |
| Premises that are marks | moved by (S-conj) | ordinary data, moved like other arguments |
| Row 6, FULL | the body carries a property mark | the body is a telescope with a proof that it is a property. The premise is data, so moving it is a case of row 4 |
| Certificates | the templates j⁺ of §3.5 | the same, with c of type ≡ |
| Descent data | entries marked `inv`, forgotten by Lemma M | ≡-entries. Lemma M becomes: apply \|·\|. To be restated |
| Labels μ on an index | read by the shape | the same |

So the change would remove an exception and add one statement to prove, the pure theorem for the signature with ≡.
