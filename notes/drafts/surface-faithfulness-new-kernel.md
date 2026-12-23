# What the surface may identify, for the kernel with one coherence rule

> **Applied 2026-12-23.** This draft is superseded by `../surface-faithfulness.md`, which uses the proof of `reviews/surface-faithfulness-new-kernel-check-2026-12-23.md` §4 in place of §3.1 here, repairs clause (ii), and drops (β). Routes K and T below are not needed.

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

**Status.** It rests on one new statement, (P≡) of §3.1. §3.1 proves it by the old rank induction, with no inverse towers. It needs AU's raw model structure for the signature with ≡, and a profilewise equivalence that contraction and (coh-β) reduce to the old one. Argument level. Every other part is the old note's, with fewer cases.

## 1. What is identified

**T** is the kernel: the coherence rule over mixed contexts with (coh-β), the operation (eqv), and the formers of the spec. Opaque definitions are unfolded first, which adds nothing (`rocq/Kernel/Names.v`).

A **word** is built from:
- variables;
- arrows |c| of cells c of type ≡, which count as atoms unless c is itself a word;
- identities, composition and whiskering of arrows;
- **and the same for cells of type ≡**: refl, the composite c · d, and whiskers f ▷ c, c ◁ g of invertible cells by arrows.

*Changed:* the last item is new. Without it, associativity of composites of invertible cells would stop being automatic, since in the new kernel c · d is a coherence and not a composite of arrows.

> **Definition.** ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, is a typed congruence for every former, and contains:
> - **(i)** w ≈ w′ for words that are equal by (A), (U) and (D₀), at every cut, for arrows and for cells of type ≡ alike. For cells of type ≡ this makes (c · d) · e ≈ c · (d · e) and refl · c ≈ c, **everywhere ≈ is a congruence** (see point 6 for the exceptions);
> - **(u)** |refl_t| ≈ 1_t. *This is a clause of its own.* It does not follow from (ii): |refl_t| is a coherence at t → t, but the generic type of |·| is x → y over (x, y, c), whose ends are not ≈ (point 2 of the check, `reviews/surface-after-coherence-rule-check-2026-12-23.md`);
> - **(i≡)** |·| commutes with words: |c · d| ≈ |c| ; |d|, |f ▷ c| ≈ f ▷ |c|, |c ◁ g| ≈ |c| ◁ g;
> - **(ii)** coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]}, and |coh_{Δ, u ≡ v}[σ]| ≈ 1, for every coherence of T whose ends are words with **u ≈ v over Δ**. Whether a coherence is trivial is decided on its generic type, over Δ, **before σ is applied**. After σ the ends of the self-braiding χ(α, |α|) are ≈, so a test after substitution would make it trivial (§2 of `surface-after-coherence-rule.md`). AU's identity prescription has the same form: "an identity-valued head with equal generic faces";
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
6. *Bracketings of composites of invertible cells inside other types* (point 3 of the check).
   - **Where they are identified.** In types of terms, in arguments of formers, in bodies and bound telescopes of binders, and in diagrams: everywhere ≈ is a congruence. (c · d) · e and c · (d · e) are then the same, and the user sees nothing.
   - **In an index of a limit, colimit, transfor or descent data.** The index is compared literally, but it is put in normal form where it is written (Lemma N). Two indexes that differ only in this bracketing have literally the same normal form, so again the user sees nothing.
   - **In a BREP signature, at an entry whose type contains such a composite of earlier entries of the same signature.** Here they are **not** identified, under point 2 of the old note, which this draft keeps. Example:

         Δ  = (X : ⋆, f, g, h, k : X → X, c₁ : f ≡ g, c₂ : g ≡ h, c₃ : h ≡ k, n : f ≡ k, m : (c₁ · c₂) · c₃ ≡ n)
         Δ′ = the same with m : c₁ · (c₂ · c₃) ≡ n

     These are the signature of an object with four endomorphisms and three invertible cells whose composite is a chosen n. The free models, and the cone formers cone_h, over Δ and Δ′ are different terms. T has an equivalence between the two free models, the re-indexing of `r222-full-kernel.md` §3.6 along the coherence (c₁ · c₂) · c₃ ≡ c₁ · (c₂ · c₃). The elaborator does not insert it. A user who writes a model of Δ where a model of Δ′ is expected gets an error that names the entry m and the two bracketings, and writes the re-indexing.
   - *Whether this exception is needed for (A) and (U).* The reason for point 2 of the old note is (D₀): f ◃ (α ∗ β) gives one interchanger and (f ◃ α) ∗ (f ◃ β) two, in the computed types of h's components. Reassociation and units do not change the number of interchangers, since the computed types are defined by recursion on words and the target's composition is associative and unital under ≈. So the exception can be narrowed. [argued 2026-12-23, unread]
     - *Claim.* cone_h ≈ cone_{h′} also when Δ and Δ′ differ by steps (A) and (U) inside words of bound entries, for arrows and for cells of type ≡. The restriction stays for steps that use (D₀) or (ii).
     - *Why (A) holds.* The type of h's component at an entry m with a word w in its type is P(w)[h]. P is defined by recursion on w. At a composite it is P(x · y) = P(x) ⊙ P(y), where ⊙ is the pasting of the two components with whiskers by h's lower components. ⊙ is built from composition and whiskering, so it is associative under ≈. So P((c₁ · c₂) · c₃) ≈ P(c₁ · (c₂ · c₃)).
     - *Why (U) holds.* At a unit, P(1) is an interchanger of a lower component with an identity. Its generic ends are ≈, so it is ≈ 1 by (ii), decided generically.
     - *Why (D₀) does not.* At a whisker, P(f ◃ x) contains the interchanger of p_f with P(x). For x = α ∗ β this is one interchanger, and for (f ◃ α) ∗ (f ◃ β) it is two. These are joined by a naturality cell and are not ≈.
     - *Why (ii) does not.* A step by (ii) replaces a coherence by an identity. P of a coherence is a computed comparison, and no clause says that it is ≈ 1. I do not claim it.
     - *Effect.* The example above is then identified, and the user sees nothing. A signature that differs by whisker distribution of bound entries still gets the error and the re-indexing.

     For the spec, the exception in Q0.3 would read: "cone_h and cone_{h′} are identified when the signatures are instances of one telescope with ≈ parameters, **or differ by (A) and (U) inside bound words**, or by a chain of such steps." Owner: SID, after a reading.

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

**Proof plan: the old rank induction, no towers (route K)** [argued; revised 2026-12-23 after a literature search. It replaces a first plan by inverse towers, which is kept below as route T.]

The proof of (P) in the round-6 follow-up (§1 there) is an induction on the rank r of the laws, V_{r−1} → V_r, for a **fixed** D.
- It is stated for any finite raw pure computad "with its actual attaching terms".
- It lifts each generator at its prescribed boundary, without asking what kind of generator it is.

So an entry c : u ≡ v of D that does not contract needs no special treatment. It is a generator with an attachment like any other. What changes is the theory, not D. The induction needs the AU inputs for the theory with ≡:

- **(R≡)** The raw model structure of AU §§2, 5–8, for the signature with the sort ≡ and the coherences over mixed contexts.
  - It must give what AU gives: all raw algebras fibrant, left properness, and the recursive test for essential surjectivity.
  - This is AU's construction for a larger set of sorts and operations. Checked against AU in §3.1.1: it goes through with the restriction (S1) and the changes (S2)–(S4).
- **(K≡)** The profilewise equivalence K(L) → O(L) of AU §§3–4, for profiles with entries of type ≡. Here contraction does the work. Let Δ be a profile. By the rule, it contracts to a pasting context Δ₀ by κ. Take the square

      K(Δ)  →  O(Δ)
       ↓κ       ↓κ
      K(Δ₀) →  O(Δ₀)

  - *Left map.* Raw operations over Δ are moved to Δ₀ by the derived induction, so K(Δ) → K(Δ₀) passes the raw test for essential surjectivity.
  - *Right map.* The same holds in O, since the mixed coherences are operations of V_∞ as well. A cell of type ≡ in V_∞ is invertible coinductively, because its inverse and its cancellations are coherences, which are again of type ≡. So the raw test passes.
  - *Commutation.* The square commutes **on the nose in O, because of (β)**, and up to the cell (coh-β) in K. Without (coh-β), the restriction along κ of a mixed coherence need not be the pattern coherence, and the square would not close. This is the role of (coh-β) in the proof.
  - *Conclusion.* The bottom map is the old profilewise equivalence at a pasting profile. So the top map is an equivalence, by two-out-of-three.
- **The new laws in the rank presentation.** (i) for words in cells of type ≡, (i≡), (ii) and (β) are root equations of a given output dimension, as AU's laws are. So they enter the rank induction in the same way.

With these, the induction of §1.2 of the follow-up runs unchanged. It gives (P≡) for every finite D, also with entries of type ≡ that do not contract.

*A caution from the literature.* The strict side must use the **raw** test, not the folk model structure.
- Hadzihasanovic, Loubaton, Ozornova and Rovelli show that the coherent walking ω-equivalence of strict ω-categories is not contractible in the folk structure of Lafont–Métayer–Worytkiewicz ([arXiv:2404.14509](https://arxiv.org/abs/2404.14509)).
- Henry and Loubaton separate coinductive from inductive invertibility in strict ω-categories ([arXiv:2301.11424](https://arxiv.org/abs/2301.11424)).

(P) compares in the raw homotopy theory, where invertibility is coinductive. So what this step needs is that the inverse and cancellations of a cell of type ≡ are again of type ≡, and that holds by construction. The first plan cited the folk structure for this step. That was the wrong structure, and route K does not need it.

*Other sources read.*
- Chanavat and Hadzihasanovic, *Equivalences in diagrammatic sets* ([arXiv:2410.00123](https://arxiv.org/abs/2410.00123)): coinductive equivalences are closed under two-out-of-three, and the division lemma.
- Ozornova and Rovelli, *What is an equivalence in a higher category?* ([arXiv:2303.00567](https://arxiv.org/abs/2303.00567)): a survey of the notions.
- Rice, *Coinductive invertibility in higher categories* ([arXiv:2008.10307](https://arxiv.org/abs/2008.10307)).

None of them states (K≡). The reduction above is in-house.

#### 3.1.1 (R≡) against AU, section by section

*2026-12-23. Read against the AU part of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, at each place where it uses the list of sorts, the arities or the strict target. [argued, unread]*

**Result.** The construction goes through with three changes and one restriction, and nothing else in it reads the sorts.
- *Restriction (S1).* The site of arities contains only arities that **contract to an ordinary finite globular set**.
- *Change (S2).* On such an arity, the strict target is F(P) := F(P₀).
- *Change (S3).* The rank operads are two-coloured, and |·| is absorbed as a coercion. (i≡) and (u) live here.
- *Change (S4).* The identity prescription for heads of type ≡ gives refl, decided on generic faces.

| AU | What it uses | With ≡ |
|---|---|---|
| §1, the theories V_r | composition at each cut, the actions of arrows at cut 0, identities, the identity prescription | add, at each cut, the same laws for cells of type ≡ (clause (i) for them), and the laws (i≡) and (u) for \|·\|. The identity prescription for a head of type u ≡ v with equal generic faces gives refl, and its arrow gives 1 by (u) (S4). Each law is imposed at its output rank, as AU's are. "Imposing rank r affects no lower equality" still holds, since the new laws are root equations of a fixed rank |
| §2, arities and the arity comparison H(P) → W(P) → F(P) | finite globular sets with variable faces; the cartesian arity map F → T to the free strict monad; lifting on trees | **(S1), (S2).** An arity is now a two-coloured finite globular set, with cells of type ≡ allowed only over cells of type ≡ or of type → in their boundary sort as the grammar says. Restrict to those that contract (Brunerie steps) to a one-coloured P₀. Every head arity does, by the rule of chapter 3, and so do the chart arities of §4, since a slot is a disc with free boundary. Put F(P) := F(P₀). This is forced by Lemma V: 𝔉(P₀) has no invertible cells but identities, so the strict value of a cell of type ≡ is an identity there. Then H(P) → H(P₀) is a raw equivalence by the derived induction, W(P) → W(P₀) likewise, and AU's comparison at P₀ gives the one at P by two-out-of-three. AU's warning, "one cannot apply this assertion to the given computad", stays: D itself may have entries of type ≡ that do not contract, and is never an arity |
| §3, the rank operad | "a sort is a pair of parallel d-cells"; the cut operads O_d (strings), O_i (lists with gaps), O_0 (actions); coproduct over the constants C; free generators | **(S3).** A sort is a pair of parallel d-cells and a colour, → or ≡, as the grammar allows. In each cut operad a list may mix colours. **Its output colour is ≡ exactly when all its slots are ≡**, and a slot of type ≡ in a list of colour → stands for its arrow. Gaps are lower cells, and a lower cell of type ≡ in a gap stands for its arrow. This presentation *is* (i≡): \|·\| commutes with every list, because it was never a separate operation. The constants C now contain refl_a besides 1_a, and (u) makes the coercion of refl_a equal to 1_a. "Its algebras are exactly the rank extensions" is checked as in AU, by evaluating lists, now with the coercion |
| §4, resolving one cut at a time | charts subdivide the **gaps**, never the slots; the initial chart; the Boardman–Vogt resolution; amalgamation over C | unchanged. The colour of a list depends only on its slots, so a subdivision of gaps keeps it, and the initial chart is still initial. In the amalgamation, the shared constants are 1_a and refl_a. The reduction "evaluate a common constant at its parent" applies to both, and the coercion of refl_a is reduced to 1_a by (u). The overlap check is the one in AU, with one more constant |
| §5, the action on spaces | Kan-valued presheaves X(P, b) on the site; globe spaces G_s per sort; the cylinders M_J | the same, over the site of (S1) and with the coloured sorts. Nothing uses which sort |
| §6, strict evaluation | Berger–Moerdijk for coloured operads; free symmetric actions; cofibrant units | unchanged. Berger–Moerdijk is for any set of colours |
| §7, higher dimensions and return | factorization of globe maps per dimension; matching fibrations; the raw-site zigzag | unchanged, one globe space for each coloured sort |
| §8, inputs | the raw model structure, left properness, the cartesian arity map | the raw model structure is AU's for the larger signature. Its proof uses the globe test, which is per sort. The cartesian arity map is used only at P₀, by (S2) |

**What this does not show.** (S1) is used at one place that deserves a second look: AU §5 forms pullbacks of diagrams along formal substitutions, and these must stay in the restricted site. A pullback of an arity that contracts, along a substitution between such arities, is again one of them. Contraction steps can be done after the substitution, since the free end y of a step is a variable of the arity and substitutions between arities send variables to variables. I have checked this for chart arities only.

**So (R≡) holds at argument level**, given AU, with (S1)–(S4). The proof of (P≡) in §3.1 is then route K with (K≡). (K≡) is itself the case of (S2) at operation spaces.

**Route T (inverse towers), kept as a second route.**
1. Replace each entry of type ≡ that does not contract by a directed generator with the inverse data of (eqv).
2. Iterate.
3. Take the colimit of the finite directed pieces, so that the old (P) applies.

Its step "c ↦ eqv(t; …) is an equivalence in V_∞" has no citation that covers it as it stands. It is not needed if route K holds.

**Collapse lemma** [unchanged]. Its proof uses (P) relative to a boundary and nothing else. With (P≡) it holds as stated, with atoms of type ≡ replaced by variables of type ≡ in step 1.
- *The bound on dimensions (settled 2026-12-23).* The old hypothesis, that a coherence has no argument above its own dimension, fails under the new rule. `Collapse.v` no longer uses it, and `CoherenceDim.v` is removed (`reviews/surface-after-coherence-rule-check-2026-12-23.md` §2). For the new rule, the pure types have to include ≡-types, and a coherence is pure when Δ, A, Θ, A₀ and ρ are.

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
| 2 | (P≡) by the old rank induction (§3.1, route K), with (R≡) and (K≡) | **argued here, unread.** The main obligation. (K≡) reduces to the old profilewise equivalence by contraction and (coh-β) |
| 3 | collapse lemma | from 2. Rocq: `Collapse.v` from (P), with no bound on dimensions (§3.1) |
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
| 1 | (R≡) against AU, (K≡) of §3.1, and a reading of route K | SID. “Find unbiased rules for the kernel” is reading the draft. Outbox only if both route K and route T stall |
| 2 | `Collapse.v` for the new coherence rule: pure types with ≡, and the wider meaning of a pure coherence | "Verify coherence for homwise Steiner diagrams", once the Rocq kernel has the new rule |
| 3 | (NF′) for words with cells of type ≡ and (i≡), and deciding (ii) | SID. Words in ≡-cells and the \|·\| law add one sort and one rewrite. `equal_iff_nf` should extend unchanged, by step 0 |
| 4 | (C1)–(C5) from the derived induction | author of `invertible-cells-by-coherence.md` |
| 5 | Lemma N and §1.2 for tables and labels as contexts | SID, once the uniform-kernel proposal is checked |
| 6 | Replacing `surface-faithfulness.md` by this text | SID, together with the kernel change in the spec |
