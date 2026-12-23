# What the surface may identify, for the kernel with one coherence rule

*2026-12-23, thread "Settle what the surface may identify". Ledger S66, S99, S101, S105. Draft rewrite of `notes/surface-faithfulness.md` for the kernel of `invertible-cells-by-coherence.md`, which has one coherence rule over contexts that may contain invertible cells, (coh-β), (eqv), and no fibration types. When that kernel goes into the spec, this text replaces `surface-faithfulness.md`. Until then, the old note describes the kernel that is in the spec. [argued, unread. §1 and §3.1 are new. The rest is carried over, with each change marked.]*

## 0. In short

The surface treats two expressions as the same if they differ by:
- associativity, units, or distribution of a 1-cell whisker over a composite;
- the same laws for invertible cells and their arrows;
- a coherence between such expressions.

It does this everywhere, also under binders and inside the arguments of every former. **It is always on, with no switch** (§5).

> **Claimed theorem.** Every surface derivation gives a kernel derivation of the same judgment, by inserting cells of type ≡. Any two ways of inserting them are joined by a cell of type ≡, in every dimension. So the surface proves nothing new, and it hides no choice.

**What it is never allowed to do.**
- Identify interchange. That is false from dimension 3 (`surface-conservativity.md` Proposition 4.6).
- Identify interchange with an invertible factor, which is the same counterexample with η (`surface-after-coherence-rule.md` §2).
- Identify two reasons for one arrow, or their cancellation cells (`inverses-for-different-reasons.md` Propositions 1–2).
- Make inverse laws strict.

**Status.** It rests on one new statement, (P≡) of §3.1. §3.1 reduces (P≡) to the old (P) and three lemmas about the raw and strict model structures, at argument level. Every other part is the old note's, with fewer cases.

## 1. What is identified

**T** is the kernel: the coherence rule over mixed contexts with (coh-β), the operation (eqv), and the formers of the spec. Opaque definitions are unfolded first, which adds nothing (`rocq/Kernel/Names.v`).

A **word** is built from:
- variables;
- arrows |c| of cells c of type ≡, which count as atoms unless c is itself a word;
- identities, composition and whiskering of arrows;
- **and the same for cells of type ≡**: refl, the composite c · d, and whiskers f ▷ c, c ◁ g of invertible cells by arrows.

*Changed:* the last item is new. Without it, associativity of composites of invertible cells would stop being automatic, since in the new kernel c · d is a coherence and not a composite of arrows.

> **Definition.** ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, is a typed congruence for every former, and contains:
> - **(i)** w ≈ w′ for words that are equal by (A), (U) and (D₀), at every cut, for arrows and for cells of type ≡ alike;
> - **(i≡)** |·| commutes with words: |c · d| ≈ |c| ; |d|, |refl_t| ≈ 1_t, |f ▷ c| ≈ f ▷ |c|, |c ◁ g| ≈ |c| ◁ g;
> - **(ii)** coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]}, and |coh_{Δ, u ≡ v}[σ]| ≈ 1, for every coherence of T whose ends are words with **u ≈ v over Δ**;
> - **(β)** every instance of (coh-β) is ≈ refl;
> - **(i′)** two pure terms are ≈ if they have the same value in V_∞ (§3.1).
>
> **T_≈** is T with the rule: from t : A and A ≈ B, conclude t : B.

Points on the definition:
1. *Over Δ, not after contraction.* In (ii), u ≈ v is decided over the context Δ of the coherence, with its invertible cells as atoms, and not after contracting them. If it were decided after contraction, the counterexample of `surface-after-coherence-rule.md` §2 would apply.
   - For example, the interchanger with an invertible factor, (|c| ◁ g) ; (f′ ▷ β) ≡ (f ▷ β) ; (|c| ◁ g′), has ends that are not ≈ over Δ. So it is never identified.
   - The cancellation c · c⁻¹ ≡ refl is not identified either. c⁻¹ is a coherence and not a word, so c · c⁻¹ and refl are different words.
2. *(β) is safe.* (coh-β) lives over the contracted context Γ₀, where no invertible variable is left to be made trivial. Its two ends have the same value in V_∞ by the definition of that value (`invertible-cells-by-coherence.md` §2, "The value of a term"). So (β) is an instance of (i′). It is listed so that an elaborator that decides less than (i′) still has it.
3. *(i≡) is what the old surface had.* There, an invertible cell was a marked arrow, and (A), (U), (D₀) acted on it directly. The translation c ↦ |c| sends the new words to the old ones, and (i≡) says that it does so strictly. Nothing is identified that the old surface did not identify (§3.1, step 0).
4. *Exceptions, unchanged.* An index context is compared literally and put in normal form (§1.1 of the old note). (BREP-cone) has its condition on instances. *Changed:* filler tables and labels are to become contexts with entries of type ≡ (the uniform-kernel proposal, unchecked). When they do, the literal comparison of the table goes, and Lemma N is applied to those contexts.
5. *No clause reads a mark.* The kernel has none.

## 2. The theorem

> **Theorem F≡ [argued, conditional on (P≡)].** Let Γ ⊢ t : A be derivable in T_≈.
> 1. *(Elaboration.)* There is a derivation Γ° ⊢ t° : A° in T, obtained by inserting cells of type ≡. These are coherences between ≈-equal words, instances of (coh-β), and the actions of formers along such cells.
> 2. *(Coherence.)* Any two elaborations are joined by a cell of type ≡, and every sphere of such cells is filled, in every dimension.
> 3. *(Conservativity.)* If Γ and A are derivable in T, then Γ ⊢ t* : A for some t* in T. If t, t′ : A in T and t ≈ t′, then T has a cell t ≡ t′, and any two such cells that come from ≈-derivations are joined.

*Simpler than before:* an inserted cell is a term of type ≡, not an arrow with a mark. Its action on an atom is the derived induction, which is a single instance of (coh). Part 3 needs no lid: t° is moved along the cells of Γ ≡ Γ° and A ≡ A° by induction.

## 3. Proof outline

**Words and atoms.** A term is **pure** if it is built from variables and coherences of T, (coh-β) included. A maximal subterm that is not pure is an **atom**:
- variables;
- applications of formers;
- (eqv), and the operations of a fixed arity: (A1), (C1′), (CONN), (wh).

*Changed:* ind, comp, refl, path, path° and the five witnesses are no longer atoms. ind and comp are instances of (coh) and (coh-β), and the others are definitions. The induction runs over ≈-classes of atoms in their order of formation, as before (Lemma 1, §3.5).

### 3.1 The pure part: (P≡)

Let D be a finite **pure computad with ≡**: a context whose entries have types t → u or t ≡ u, with t and u pure. Loops and identity boundaries are allowed. Let H D be the raw pure terms over D, and V_∞D the free algebra in which (i), (i≡), (ii) and (β) hold as equations.

> **(P≡).** For every finite pure computad D with ≡, HD → UV_∞D is a weak equivalence.

So the decorated terms with a given value form a contractible space, also relative to a fixed boundary.

**Reduction to the old (P)** [argued]. Five steps, each in the raw model structure for H (AU §§2, 5–8, restated for the signature with ≡) and in the strict one for V_∞ at once. "Equivalence" means a weak equivalence in both, compatible with HD → UV_∞D.

0. *Translation.* Send each generator c : u ≡ v of D to a generator t_c : u → v together with its inverse data, and each word in invertible cells to the word in the t_c. Composition is preserved on the nose by (i≡). So on words the clauses (i) and (i≡) of V_∞ are the old (A), (U), (D₀) on the t_c, and nothing more.
1. *Contract.* Let c : u ≡ y be an entry of D with y a generator on which u does not depend. Adding the pair (y, c) to D without it is a pushout along the map from a disk into a free invertible cell with a free end. In the raw structure this map is a trivial cofibration, because raw terms have the inverse of c and its cancellations, and induction moves along c. In the strict structure it is one as well: it is the generating trivial cofibration of the folk model structure, Lafont–Métayer–Worytkiewicz ([arXiv:0712.0617](https://arxiv.org/abs/0712.0617)), transferred. Pushouts along trivial cofibrations are weak equivalences. So D and its contraction D₀ have equivalent H and V_∞, and by two-out-of-three (P≡) for D₀ gives it for D.
2. *Unfold the rest into towers.* An entry c : u ≡ v of D₀ that does not contract is replaced by a directed generator t : u → v and the inverse data of (eqv): s, s′, and l : s ; t ≡ 1, r : t ; s′ ≡ 1. The map D₀ → D₁ that sends c to eqv(t; s, s′, l, r) is an equivalence, since the data for a given t is a property (§2.1 of the kernel note). l and r are again cells of type ≡, one dimension up. Iterating gives a computad D_∞ with only directed generators, infinitely many but finitely many in each dimension. D₀ → D_∞ is an equivalence. This is the coinductive form of invertibility: Cheng; Rice, [arXiv:2008.10307](https://arxiv.org/abs/2008.10307); Fujii–Hoshino–Maehara, [arXiv:2406.13240](https://arxiv.org/abs/2406.13240); computads with invertible generators, [arXiv:2606.30254](https://arxiv.org/abs/2606.30254).
3. *Colimit.* D_∞ is the filtered colimit of finite computads Eₙ with directed generators only, the truncations in which the top l and r are kept as directed generators. H and UV_∞ preserve filtered colimits, since the theories are finitary. Filtered colimits of weak equivalences of simplicial algebras are weak equivalences. The old (P) holds for each Eₙ. So it holds for D_∞, which is the e_∞ form that the round-6 follow-up already states (§1 there).
4. *Back.* By steps 1–3 and two-out-of-three, (P≡) holds for D. ∎

**What has to be checked in this reduction.**
- **(R≡)** The raw model structure of AU, restated for the signature with ≡, with the coherence rule over mixed contexts and (coh-β). The strict structure for V_∞ with (i≡) is a transfer of it.
- **(J)** Step 1's map is a trivial cofibration in both. For the strict side, note that V_∞ has (i≡) but **no** strict inverse laws. So an invertible cell in V_∞ is reversible in the folk sense, with its inverse given by a coherence and not by an equation. That is the situation of the folk structure.
- **(T)** Step 2's map is an equivalence in both. This is the one step not covered by a citation as it stands: the cited results are for weak ω-categories, and V_∞ is semistrict. The argument is that (eqv)'s data is a property in both, by the same coherences.
- (coh-β) and (eqv) are covered. (β) and step 0 are equations of V_∞, and (eqv) is used in step 2.

**Collapse lemma** [unchanged]. Its proof uses (P) relative to a boundary and nothing else. With (P≡) it holds as stated, with atoms of type ≡ replaced by variables of type ≡ in step 1.
- *`rocq/Surface/CoherenceDim.v`.* Its hypothesis, that a coherence has no argument above its own dimension, may fail: the new rule has no condition that every entry of Δ is used, so a contracted entry can lie higher. Either the kernel adds that condition, or `Collapse.v` asks the bound only for the entries that survive contraction. To be checked with the owner of `rocq/Surface/` (owner of the check: "Verify coherence for homwise Steiner diagrams").

### 3.2 Atoms: what each former must supply

| Place of the change | Existence | Loops act trivially | Changed |
|---|---|---|---|
| (a) a parameter | derived induction, one instance of (coh) | comp is (coh-β) followed by one coherence, so at the base the action is the identity up to (β) | (CYL-ind) and (B′) are no longer separate |
| (b) the body of a binder | induction in Γ, Δ, then (LIFT), in its form at ≡ | uniqueness half of (LIFT) one level up | (LIFT) at ≡ gives the cell directly |
| (c) BREP's bound telescope | re-indexing, `r222-full-kernel.md` §3.6 | (F2) and (C2′) there | if BREP with a binder and a diagram is derived from limits and initial models, this row follows from the rows for those |
| (d) an index context | does not change (§1.1 of the old note) | – | – |

*Removed:* the paragraph "(CYL-ind) is itself a binder", because induction is a coherence and has no body. Also removed: §3.6 on gap marks.

### 3.3 Types of atoms

Unchanged for template types and model morphisms. Of the computed types, Cone, Cocone and the transfors stay. Desc^μ changes with the labels μ, and Tr_n changes or goes with the fibration types. The argument "the index is literal, so P(w) is a template" is unchanged.

### 3.4 Assembly

Steps 1–4 are unchanged, with (P≡) for (P). *Step 5 changes:* there are no marks to move, and the side conditions are handled by Lemma 2.

### 3.5 Lemma 1 and Lemma 2

**Lemma 1** (the order of formation is well founded) is unchanged.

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
| 1 | old (P) for (A), (U), (D₀), finite directed computads, also for e_∞ | argued, read (old §4 rows 1–2) |
| 2 | (P≡) from 1 by §3.1, with (R≡), (J), (T) | **argued here, unread.** The main obligation |
| 3 | collapse lemma | from 2. Rocq: `Collapse.v` from (P), and `CoherenceDim.v` to be re-checked (§3.1) |
| 4 | change of a parameter | derived induction (kernel note §4, checked); (C1)–(C5) to be derived from it (author of the kernel note) |
| 5 | change of a body | as before, with (LIFT) at ≡ |
| 6 | FULL: moving the premise | open with FULL |
| 7 | change of BREP's bound telescope | as before, or from limits and initial models |
| 8 | change of the diagram on an index | as before |
| 9 | Lemma N | as before, from (P≡) |
| 10 | unfolding opaque definitions | machine-checked |
| 11 | assembly, Lemmas 1 and 2 | as before, Lemma 2 with the new table |
| – | gap marks, certificates, Theorem 4, Claim 3 | **not needed** |

## 5. Everyday strictness stays automatic

The test: does any part of this make the user ask for something that the old surface gave without asking?

| What the user writes | Old surface | This draft |
|---|---|---|
| (f ; g) ; h where f ; (g ; h) is expected; 1 ; f for f; whiskers of composites | ≈, automatic | ≈, automatic, by (i) |
| the same for invertible cells: (c · d) · e, refl · c, f ▷ (c · d) | ≈, since they were marked arrows | ≈, automatic, by (i) for cells of type ≡. **Without this clause it would have been lost** |
| an invertible cell used as an arrow in a composite: \|c · d\| where \|c\| ; \|d\| is expected | ≈ | ≈, by (i≡) |
| a coherence between ≈ words, used as a cell | ≈ the identity | the same, by (ii), for coherences over mixed contexts too |
| c · c⁻¹ where refl is expected | inserted by the elaborator | inserted by the elaborator, now a single coherence. It is not ≈. Making it ≈ is excluded (§1, point 1) |
| f⁻¹ | box, or a named inverse | \|r(f)⁻¹\|, automatic (`drafts/spec-00-surface-inverses.md`) |
| interchange | an error naming the gap | the same |

Nothing has become opt-in. The one place where the user sees more than before is two lemma reasons for one arrow in one goal. There a cell is inserted automatically and shown on unfolding (`surface-after-coherence-rule.md` §7). Under Option B of Q0.3, where everything is inserted, the elaborator's job is easier than before: whether a single gap has a coherence is a decidable instance check of (coh), with no search.

## 6. Open, with owners

| # | Item | Owner |
|---|---|---|
| 1 | (R≡), (J), (T) of §3.1, and a reading of the reduction | SID; reading to be assigned. If it stalls, it goes to the outbox as the general statement (P≡) for all finite computads with ≡ |
| 2 | CoherenceDim under the new rule | "Verify coherence for homwise Steiner diagrams", with the owner of `rocq/Surface/` |
| 3 | (NF′) for words with cells of type ≡ and (i≡), and deciding (ii) | SID. Words in ≡-cells and the \|·\| law add one sort and one rewrite. `equal_iff_nf` should extend unchanged, by step 0 |
| 4 | (C1)–(C5) from the derived induction | author of `invertible-cells-by-coherence.md` |
| 5 | Lemma N and §1.2 for tables and labels as contexts | SID, once the uniform-kernel proposal is checked |
| 6 | Replacing `surface-faithfulness.md` by this text | SID, together with the kernel change in the spec |
