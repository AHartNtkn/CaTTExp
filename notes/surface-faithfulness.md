# What the surface may identify, and why it adds nothing to the kernel

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. Ledger S66, S99, S101. This is the one statement of the result. The proofs are in the notes cited in §4, and `conservativity-reduction.md` is the history of the search for them. New here, and **unread**: the proof of the collapse lemma (§3.1), the assembly (§3), the definition by typed congruence (§1), and the list of gaps between the pieces (§5).*

## 0. In short

The surface lets a user treat two expressions as the same if they differ only by associativity, units, distribution of a 1-cell whisker over a composite, or a coherence between such expressions. It does this everywhere, also under binders and inside the arguments of every former.

> **Claimed theorem.** Every surface derivation gives a kernel derivation of the same judgment, by inserting invertible cells. Any two ways to insert them agree up to an invertible cell, in every dimension. So the surface proves nothing new, and it hides no choice.

**Status: argued, not proved.** The parts about words are argued in every dimension and have been read. The part about computed shapes is argued and has been read, except for one lemma and one typing check. The assembly was missing until this note. It covers the kernel as it stands, **except for gap marks that move**. The new parts have not been read by another thread, and one typing check is open (§6). Nothing except the unfolding of opaque definitions is machine-checked.

Interchange is never identified. That would be wrong already in dimension 3 (`surface-conservativity.md`, Proposition 4.6).

## 1. What is identified

**T** is the kernel: the two-tier coherences of L, and the formers of the spec, with its fixed list of marks (S97). There are no opaque definitions in T. They are unfolded first (`design-decisions.md` §19), and that adds nothing (`rocq/Kernel/Names.v`, `kernel_conservative`, machine-checked).

A *word* is built from variables, identities, composition and whiskering.

> **Definition.** ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, contains (i) and (ii), and is a **typed congruence**: F(a) ≈ F(a′) for every former F, when a and a′ are ≈ in every argument, both sides are typed, and their types are ≈.
> - **(i)** w ≈ w′ for words, each well typed in T, that are equal by
>   - (A) associativity of ∗ₖ, for every k,
>   - (U) units: 1 ∗ₖ x = x = x ∗ₖ 1, and a whiskered identity is an identity,
>   - (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b), for a 1-cell f and k ≥ 1, and its mirror image;
> - **(ii)** coh_{Δ, w→w′}[σ] ≈ 1_{w[σ]}, for every such pair w, w′.
>
> **T_≈** is T with the rule: from t : A and A ≈ B, conclude t : B. T and ≈, T_≈ are defined together.

Four points that the older texts leave open or state differently:
0. *Typed congruence.* The older texts take ≈ on raw expressions and change one argument at a time. That does not work when an index context changes (§3.5), so all arguments change together, and the types have to be ≈. For every former whose type is a template, the condition on types holds by itself. It is a restriction only for an index Θ and the legs over it. If Θ and Θ′ differ by (D₀) in the boundary of a cell τ, then lim_Θ ≈ lim_Θ′, but the legs over τ are not identified, because their types differ by a comparison that is not in ≈. A user who needs that writes the comparison. Dropping the condition is item 6 of §6.
1. *Congruence is for every former, without exception.* It includes the bodies of binders, their bound telescopes, their index contexts, and evidence. The relation of `conjectures/outbox/semistrict-surface-heads-r7.md` §3 has rigid formers and is smaller. A smaller relation gives fewer derivations, so the theorem here implies conservativity for that one.
2. *Filler tables.* Since S99 the index of a limit or a colimit carries a table Φ of chosen cells. The definition has to say when two tables are identified. **Two tables are ≈ if both are restrictions of one table that meets the conditions (F) below.** Otherwise they are compared literally. The elaborator uses one such table.
3. *Marks.* No clause of ≈ reads a mark.
4. *Displayed premises.* Expressions record the premises of the rule that builds them (spec §1.1). This is needed for raw expressions to determine their types.

**(F), the conditions on the table.** There is one entry for each head (F1). Entries are pure (D1). Each entry has the form (N′), with B-3′. Coherence heads in one ≈-class share their middle part, which is **(CL)** (`matching-of-chosen-cells.md` §2). If a table does not meet (F), the surface does not use ≈ inside the values of that shape (D5). The spec still has the older conditions (LF), (LF-χ) and T-1 in place of (CL). They describe one admissible way to choose.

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

> **(P)** For every D, HD → UV_∞D is a weak equivalence. So the decorated terms with a given value form a contractible space, also relative to a fixed boundary, and raw substitutions preserve decorations on the nose.

This is §§1–3.1 of the researchers' follow-up to round 6. It gives elaboration and coherence for pure expressions directly: an elaboration of a word is a decorated lift of its value.

> **Collapse lemma.** Let w ≈ w′ by (A), (U), (D₀) and (ii), over a context P. Let σ be a substitution in T with w[σ] = w′[σ] literally. Let κ : w → w′ be a composite of whiskered coherences between ≈-equal words. Then κ[σ] is joined to the identity.

*Proof [new, unread].*
1. Replace the atoms in σ by variables, the same variable for literally equal atoms. This gives a finite pure computad G and a substitution σ₀ : P → G of pure terms, with σ = σ₀ followed by the substitution that puts the atoms back. Literal equality is preserved, so w[σ₀] = w′[σ₀].
2. In V_∞G each coherence in κ[σ₀] is an identity, by (ii). So κ[σ₀] and 1_{w[σ₀]} are two raw cells with the same boundary and the same value, both with a constant decoration.
3. By (P), relative to that boundary, they are joined. Put the atoms back. ∎

**So the open sub-case of the collapse lemma is not needed.** The earlier proof factored σ through a most general unifier and needed its target to be a pasting context. That was open in dimension ≥ 2 for collapsed subterms, identity arguments and boundary slots. The proof above uses no unifier, no pasting target and no case distinction. It uses only (P), which the theorem needs anyway. Two remarks:
- *Consistency with the braiding.* The self-braiding ℓ of a scalar is a loop that is not null, and it is not a counterexample. One of its factors is an interchange, whose two sides have different values in V_∞.
- *What it gives.* It gives an invertible cell, and not a single coherence as the earlier proof did. No use of the lemma needs more.

The general question about unifiers (`conjectures/outbox/unifiers-of-coherence-words-are-prunings.md`) is then no longer needed for this project.

### 3.2 Atoms: what each former must supply

Let F(a) ≈ F(a′) with a ≈ a′ in every argument. By induction the arguments have elaborations, joined coherently. We need an invertible cylinder F(a°) ⇝ F(a′°), and loops of arguments must act trivially. How this is obtained depends on *where* the argument stands.

| Place of the change | Existence | Loops act trivially |
|---|---|---|
| **(a) A parameter**, a term over the ambient context | (CYL-ind) | (CYL-ind) one level up. A loop κ with Θ : 1 ⇒ κ is a point of the telescope based at (1, 1), and at the base comp gives the identity. This is (B′) |
| **(b) The body of a binder**, over Γ, Δ | (CYL-ind) in the context Γ, Δ, then the lifting rule of the former | see below |
| **(c) The bound telescope** Δ | BREP only: re-indexing, `r222-full-kernel.md` §3.6 | (F2) and (C2′) there |
| **(d) The index context** of a limit, a colimit or a descent datum, with its table | a weak identity, `r222-full-kernel.md` §§4.8–4.9 | follow-up §5.1 for the index itself, and Theorem G for its computed shape |

*(b), loops [new, unread].* Let B be a binder with lifting rules, and let κ : c ⇝ c be a loop of bodies that is joined to 1. Restriction along the universal cell of B sends B(κ) to κ and B(1) to 1, up to the β cells. So the restrictions of B(κ) and B(1) are joined. The lifting rule one level up lifts this to a join of B(κ) and B(1). The same works for spheres. So no separate functoriality of the lifting rule is needed. For FULL, the premise is first moved along the change (`reviews/fu-full-sub-parameters-check-2026-12-22.md`).

*(CYL-ind) is itself a binder,* since it binds its telescope in the type A. At a change of A and of the base d, compare the two terms ind(A; d) and ind(A′; d′) by ind over the same telescope: at the base point the comparison is comp, then d ⇝ d′, then comp⁻¹. *[New, unread.]*

### 3.3 The types of atoms

The atom F(a°) has the type that T's rule computes, say B_F[a°]. The induction also gives an elaboration of the word B_F[a]. They have to agree, coherently.
- *Template types.* If B_F is a fixed pure term with a put in, both are the same substitution instance. Nothing is to be shown.
- *Computed types.* Cone, Tr_n, Cocone, coTr_n and Desc^μ are computed from an index by recursion. The type of a leg over w is built from a value P(w)[γ]. Two routes lead from P(w)[γ] to P(w′)[γ]: the change p_κ of the index, for κ : w → w′, and a word conversion q of the values. **Theorem G** says that they agree, and that every sphere of such comparisons is filled, for every finite index and every diagram γ (`reviews/desc-cocone-route-check-2026-12-22.md` §4.6).

*Theorem G covers the loops that occur.* Congruence is componentwise. Suppose a chain of ≈-steps changes the index several times, with conversions of the data in between. Its first and last index are related by one chain κ in the index, and its first and last value by one conversion q. So a loop always has the form p_κ[γ] ; q⁻¹, and alternating chains give nothing new. If q also changes atoms inside γ, move γ to chosen representatives of its atoms first. P(w) is a pure term in the data of γ, so this change is a substitution instance and commutes with both routes. After it, γ is a pure diagram.

### 3.4 Assembly

1. Choose a representative for each ≈-class of atoms in the derivation, with a cylinder from each member, unique up to join by §3.2. Let D be the computad with one variable for each class. Its types are decorated lifts of the values of the types.
2. Each expression has a value in V_∞D, and ≈-related expressions have the same value. By (P) it has a decorated lift to HD, unique up to contractible choice.
3. Put the elaborated representatives in for the variables. This is well typed by §3.3, and it is the elaboration t°.
4. Two elaborations differ by the choice of lifts, which is contractible by (P), and by the choice of representatives, which is covered by §3.2. The two kinds of change commute, because the cylinders of atoms are natural in the word around them.
5. A premise that is a mark is moved by (S-conj). A syntactic side condition holds for the elaborated arguments by Lemma 2 of §3.5. ∎

### 3.5 Three facts that the assembly uses [new, unread]

**Typed steps.** *Why ≈ is a typed congruence.* Take the index Θ = (x, y, z, f : x → y, g, g′, g″ : y → z, α : g ⇒ g′, β : g′ ⇒ g″, k, τ : f ◃ (α ∗ β) ⇛ k), and Θ′ with (f ◃ α) ∗ (f ◃ β) in the type of τ. They are ≈ by (D₀). The leg over τ starts at P(f ◃ (α ∗ β)) for Θ, which contains one interchanger of p_f with α ∗ β. For Θ′ it starts at a value with two interchangers. The two values are joined in T by a splitting comparison, and they are not ≈. So if Θ is replaced by Θ′ in Λ_Θ c, and c is kept, the result is in general not typed, even in T_≈. A chain of one-argument steps would pass through such expressions, and nothing can be said about them. With typed congruence every member of a chain is typed, and ≈-related expressions have ≈-related types. Both are immediate by induction on ≈.

> **Lemma 1 (order of formation).** Say that a class of atoms depends on the classes that occur in the arguments or in the type of one of its members, and in the types of those, and so on. This relation is well founded.

*Proof.* The set of classes met in this way in an expression, its closed support, depends only on the ≈-class of the expression. The rules (A), (U), (D₀) and (ii) can drop or add an atom only inside a face of a cell that stays, so only within the closed support, and congruence keeps it by the definition. Suppose a class c depends on itself. Then every member of c has a member of c in the closed support of its arguments or its type. That one has a smaller derivation: arguments, and the types in a context, are derived before the atom, and in the list of terms that one former gives, the type of each mentions only earlier ones (for example λ_t mentions t⁻ˡ, and not conversely). Taking members of c with smaller and smaller derivations is impossible. ∎

> **Lemma 2 (side conditions).** If a rule of the kernel applies to arguments in T_≈, it applies to suitable elaborations of them in T, except where a gap mark moves.

*Proof, rule by rule.* Elaboration inserts invertible cells and equivalences between objects. It never changes which former stands at the head of an object, and it can be chosen to keep the head of any expression, because conversion is needed only between the parts.

| Rule | Condition | Why it survives |
|---|---|---|
| (coh) | the type is operation-free | only pure coherences are inserted into a pure type |
| | (SC) | inserted coherences are identities in 𝔉(Δ), and use only variables that the face already has |
| (SLOT-coh), (SLOT-coh⊗) | allowed heads, equal images | the same |
| index Θ, (FIL) | boundaries built by coherences | weak identities are built from coherences, with coherence inverses (`r222-full-kernel.md` §4.8) |
| | exact keys | the elaborated Θ has more heads, and the one global table has an entry for each |
| positive context | `acc`, `lim`, (PAR) | they read the object formers at the head, and which objects are fixed. Neither changes. Points, arrows and boundaries may be any terms |
| | the base part, and its marks | it is the elaborated entry at t_Δ. Marks move by (S-conj) |
| BREP | W is over Γ alone; Φ = X_i | the elaboration of an expression over Γ is over Γ. The head is kept |
| FULL | x occurs in c, and is the only bound variable | c(x) keeps x, and the inserted cells are over Γ, x |
| (FULL-mark) | p is a composite ending in ι | the elaboration is chosen as a composite ending in the same ι. If p is used over another L′, the evidence is moved by (S-conj) |
| G-abs, (GLB), (MIX-intro) | g, or the generic objects, do not occur | they are not in the closed support, so they are not in the elaboration |
| (tr-lift) | complete evidence | conj of complete evidence is complete |
| (CYL-ind) | no moving gap mark in A | the exception, item 1 of §6 |
| (FIB-coind) | a member concludes the mark at the cell *as written* | see below |

*Certificates.* In T_≈ a member may be `inst j σ`, whose conclusion is at s_j[σ], where the clause names a cell s′ ≈ s_j[σ]. In T this member may not be moved along the comparison, since an unfinished instance may not stand inside other evidence. So the certificate itself has to be changed. For each template j, with context Θ_j and conclusion "s_j carries Q", add a template j⁺ with context (Θ_j, s″, c), where c : s_j ⇝ s″ is an `inv` cylinder, and with conclusion "s″ carries Q".
- Its recipe takes the cells of j's recipe along c, by lids. The evidence for them is moved by conj, and is complete.
- In a clause "∀ δ : Π", δ is moved back along c first.
- If j has the member `inst k σ` at a clause, j⁺ has the member `inst k⁺ (σ, s′, c′)`. Here s′ is the cell that the clause of s″ names, and c′ is the comparison of s_k[σ] with s′ that c and the conversion give. The conclusion of k⁺ is at a variable, so after the substitution it is at s′ exactly as written.
- A `plain` member is moved by conj.

So a certificate in T_≈ becomes a certificate in T, in the same stages. ∎

## 4. Inputs

"Read" means that another thread has followed the argument. Unless a row says otherwise, nothing is machine-checked.

| # | Input | Where | Read by | Status |
|---|---|---|---|---|
| 1 | (P) for (A), (U) | `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, and the round-6 follow-up §§1–3.1 | "Verify the repaired inner interchange proof" (`semistrict-surface-heads-r6-response-check`) | argued, read |
| 2 | (P) for (D₀): the resolution is contractible | `whisker-distribution-resolution.md`, `reviews/whisker-distribution-resolution-recheck-2026-12-22.md` | "Review the conservativity reduction proof" | argued, read, with a brute-force test of the main theorem in 48 cases |
| 3 | Collapse lemma | §3.1 here | nobody | argued, **unread** |
| 4 | Change of a parameter: (CYL-ind) and (C1)–(C5) | spec §3.9, `cylinder-induction.md` | "Build comparison cells for closed binders", and others | a rule of T, and derived cells. Read |
| 5 | Change of a body | `closed-binder-changes-under-binder.md` §1, and §3.2 here for loops | nobody | argued, **unread** |
| 6 | FULL: moving the premise | `reviews/fu-full-sub-parameters-check-2026-12-22.md` | its author is the reader of the original | argued, read |
| 7 | Change of the bound telescope of BREP | `r222-full-kernel.md` §3.6 | two readers | sketch, read. Its core is Agda-checked at the 1-truncated level |
| 8 | Change of an index context | `r222-full-kernel.md` §§4.8–4.9 | one check for BREP, two for DESC | sketch and argument, read, fixes applied |
| 9 | Theorem G | `reviews/desc-cocone-route-check-2026-12-22.md` §4.6, with a table of its own inputs | "Check kernel derivations and research answers" (`theorem-g-check-2026-12-23.md`, `mc.md`) | argued, read. The statement for spheres follows their point M4 |
| 9a | – generic diagrams (G1), Theorem HSS, Lemma U, Lemma B | listed there | listed there | argued, read. For coTr_n, G1 has only the duality argument |
| 9b | – one layer for each moving generator (Theorem L), (N′_S) | `layer-decomposition.md` | "Review the conservativity reduction proof" (`g-loops-all-shapes` §9) | argued, read. Lemma 3 in §2.1 is **unread**. Typing of (Unit) for l ≥ 1 **open** |
| 9c | – matching of chosen cells (CL) | `matching-of-chosen-cells.md` | "Check kernel derivations and research answers" (`mc.md`) | argued, read, fixes applied |
| 9d | – descent data, read through the cocone | `computed-shape-case-split-second-reading` §4, and `desc-cocone-route-check` §§1–3 | each other's authors | argued, read |
| 10 | Unfolding of opaque definitions | `rocq/Kernel/Names.v` | honesty review | **machine-checked** |
| 11 | Assembly, with Lemmas 1 and 2 | §§3.4–3.5 here | nobody | argued, **unread** |

**Not inputs, although older tables list them.**
- *Theorem R, and the soundness of (CYL-ind).* Faithfulness is a statement about derivations. (CYL-ind) is a rule of T, so the elaboration may use it whether or not a model is known. Theorem R says that T itself is sound. If (CYL-ind) were withdrawn, then row 4 would be lost. If T were inconsistent, the theorem would hold but say nothing.
- *The most general unifier, Proposition U1, and the normalization route (N1)–(N3).* Replaced by §3.1 and by Theorem G.
- *(LF), (LF-χ), T-1.* Replaced by (CL).
- *(T), (T_R), (E) of the cylinder route.* Descent data go through the cocone (`cylinder-contraction.md` §3).
- *Neutral instances of user-declared schemes, (S-coh₁), Theorem 9, comparison of evidence.* Users no longer declare schemes in the kernel (S97). They come back only with the extension of `declared-marks-extension.md`.
- *Decidability of ≈.* The elaborator needs it. The theorem does not.

## 5. Gaps between the pieces

These are places where one note's conclusion was not quite the next one's hypothesis.

| # | Gap | What became of it |
|---|---|---|
| 1 | *Parameters against binders.* Step 3 of `conservativity-reduction.md` §11 says that the actions of formers are now a rule. (CYL-ind) moves only terms over the ambient context. It does not reach changes in a body, a bound telescope or an index context, although ≈ is a congruence there. The limit was known (`cylinder-induction-derivations-check` F4) but not in the table | closed by rows 5, 7 and 8. Row 5 needs a reader |
| 2 | *Collapse lemma.* It was proved through a pasting target, and the steps that use it need every substitution, in every dimension | closed by §3.1, if a reader agrees |
| 3 | *Loops against spheres.* Theorem G was stated for loops, and coherence in every dimension needs spheres | closed: (Σ_n), by induction on the index dimension |
| 4 | *One change against chains.* Theorem G treats one κ and one q, and a derivation can alternate | closed in §3.3 |
| 5 | *Untyped intermediate steps.* ≈ was defined on raw expressions, so a chain from t to t′ could pass through an expression that is not typed. At a change of an index it does | closed by the definition: typed congruence (§3.5). The wider relation is item 6 of §6 |
| 6 | *Side conditions.* The rules have syntactic conditions, and the elaborated arguments contain inserted cells | closed by Lemma 2 (unread). Certificates for the fibration marks need an extra template for each template |
| 7 | *Order of formation.* The nesting of formers is not invariant under ≈, because (U) can add an identity on a face, and the face can contain atoms | closed by Lemma 1 (unread) |
| 8 | *Filler tables in ≈.* The definition of ≈ is older than the tables | point 2 of §1. The spec should say it |
| 9 | *Gap marks.* (CYL-ind) excludes gap marks at positions that move, and congruence does not | **open.** §6, item 1 |
| 10 | *Rigid formers.* The relation in r7 has them, and the adopted one does not | point 1 of §1 |

## 6. What is open

| # | Item | If it fails | Owner |
|---|---|---|---|
| 1 | **Gap marks that move,** and planar substitution along a moving profile. If gap marks become notation for one `inv` square (`gap-marks-and-one-judgment.md`, S98, E32 (5)), the exclusion in (CYL-ind) goes, and this is a case of row 4 | the surface compares arguments under a moving gap mark literally. Everything else stands | "Settle the kernel mark judgment" for the change; "Settle what the surface may identify" for the case |
| 2 | **Units.** The typing of the binary whiskerings in (Unit), for Tr_n and coTr_n over cells of Dⁿ of positive dimension | cones and cocones (n = 0) are not affected. Transfors would need another form of the removal step | "Review the conservativity reduction proof" |
| 3 | **The definition in the spec.** The spec has no definition of ≈. It should have the one of §1, with typed congruence and the clause on tables | nothing fails, but notes can again use different relations | "Settle what the surface may identify" |
| 4 | **Readings:** §3.1, §3.2 (b), §§3.4–3.5, and Lemma 3 of `layer-decomposition.md` | if §3.1 fails, the collapse lemma is again open in dimension ≥ 2, for units only, with the pruning question as its route | the coordinator to assign |
| 5 | **(CL) in the spec,** in place of (LF), (LF-χ) and T-1, once the search in dimension 3 agrees | the older conditions stay, with their own argument | "Settle what the surface may identify", and "Review the conservativity reduction proof" for the search |
| 6 | **Legs over ≈-related indexes whose types are not ≈.** Can they be identified too? Their types are joined by the comparisons p_κ, which are coherent by (Σ_n). But then ≈-related expressions no longer have the same value in V_∞, and §3.4 needs (P) for a theory in which the p_κ are identities as well | the user writes p_κ in these places, as in the theorem as stated | this thread |

*Not open for this theorem:* the general question about unifiers, (S1) at a generic level, and coherence for arbitrary diagrams without a filler convention.

## 7. What depends on marks, and what changes if ≡ replaces them

S101 proposes a type t ≡ u of invertible cells, with a coercion |c| : t → u, in place of the mark `inv` (`kernel-without-marks.md`, being checked).

**Does not depend on marks:** the definition of ≈ in (i), (P) and the collapse lemma, Theorem HSS, G1, Lemmas U and B, Theorem L, (CL), and Theorem G on pure diagrams. Marks are forgotten in all of these.

**Has to be restated.**

| Part | Now | With ≡ |
|---|---|---|
| Types | ⋆ and t → u | also t ≡ u, and conversion acts on its ends. Transport along conversions of the ends is needed for ≡ too. It comes from (ind) |
| Clause (ii) | coh_{Δ, w→w′}[σ] ≈ 1_{w[σ]} | coh_{Δ, w≡w′}[σ] ≈ refl_{w[σ]}. Then \|coh\| ≈ 1 by congruence, since 1_t is \|refl_t\| |
| Pure terms | coherences that L accepts without marks | terms \|κ\| for a coherence κ : w ≡ w′ take the place of the old invertible coherences. **(P) has to be restated for this signature.** The translation κ ↦ \|κ\| should reduce it to the present one on contexts without ≡-variables. ≡-variables and ind are atoms |
| Inserted cells | marked `inv` | terms of type ≡. The conclusions of Theorem F become terms of type t ≡ u, and read more simply |
| Row 4 | (CYL-ind), with a side condition on gap marks | (ind), with no side condition. **Item 1 of §6 disappears** |
| Premises that are marks | moved by (S-conj) | ordinary data, moved like other arguments |
| Row 6, FULL | the body carries a property mark | the body is a telescope with a proof that it is a property. The premise is data, so moving it is a case of row 4 |
| Certificates | the templates j⁺ of §3.5 | the same, with c of type ≡ |
| Descent data | entries marked `inv`, forgotten by Lemma M | ≡-entries. Lemma M becomes: apply \|·\|. To be restated |
| Labels μ on an index | read by the shape | the same |

So the change would remove an exception and add one statement to prove, the pure theorem for the signature with ≡.
