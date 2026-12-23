# Chapter 0. Principles

These are the constraints every later chapter satisfies. They are design commitments, not theorems, so they have no proof status; each one names where it was decided.

## 0.1 What the system is about

The system is a type theory in the style of CaTT (Finster–Mimram). It is not built to capture a chosen model or a chosen class of models. Models are a tool for justifying rules: a rule is explained by reading it in a model and checked by proving it sound there. Soundness is needed, and it is not enough: whether a rule belongs in the kernel at all is judged by §0.7. Among the versions of a rule that belongs, the kernel takes the most general one by the ordering of §0.4.

**One system, not a family of model classes.** Every development is checked by the same rules. No declaration, switch or setting lets a development choose the class of models it is about. Every assumption is a context variable. That a cell is invertible, or an object a groupoid, is assumed by further variables: the data of chapter 3, §3.2. **Files carry no meaning**: what a judgment means depends only on its context and its terms, never on the file it is written in. A file is only a container for declarations: nothing that affects what a statement means or whether it checks (hypotheses, laws, defaults, scoping of assumptions) is attached to it, so splitting, merging or reordering files never changes a judgment, and neither the kernel nor the surface has per-file settings or defaults (ledger S31, S32).

**The reference model.** The model the later chapters use to explain and check rules is **the ω-category of ω-categories with lax transformations**. That object is not an ω-category: it is an *oriented category*, a category enriched in ω-categories for the lax Gray tensor (Gepner–Heine, arXiv 2510.10504; strictly, Ara–Maltsiniotis's ∞-Cat_lax, arXiv 1607.00668, Ex. C.18). Write 𝒦 for it. Its homs Fun^lax(B, C) are ordinary ω-categories, so its composition is Gray only across objects, and that is the shape of the kernel L (chapter 2). The kernel's rules also have other models (strict Gray-enriched categories, every oriented (∞,ω)-category), but L is chosen to match 𝒦, not to widen the model class beyond it (§0.4). Read in 𝒦:

- A term of type ⋆ is an object of 𝒦, that is, an ω-category.
- A term of type `a → b` between objects is a 1-cell of 𝒦, a functor. A term between 1-cells is a lax transformation, and so on up.
- Inside one hom 𝒦(a, b), cells compose as in an ω-category. Composition **across** objects, 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c), is Gray: it has a directed interchanger and no horizontal composite.

Every model, 𝒦 included, stays **external**: a model is what the judgments are interpreted in, not a term inside the theory. Internal quantifiers in Lawvere's style (a rule that binds an object variable and has a universal property witnessed by cells) are allowed where the rules below support them.

*Source:* `notes/pseudo-vs-gray.md` §0, §2.1–2.2; `notes/conventions.md` §4; ledger S32 (no mechanism for choosing a class of models).

## 0.2 No universes

There is no type of types, no type of small ω-categories, and no term that classifies the judgments of a class. ⋆ is a sort, not a universe: nothing has type "the collection of objects".

What this excludes:
- any object or term that classifies objects, families of objects or presented structures. "The ω-category of ω-categories" is never an object of the theory, and its structure appears only through rules about 𝒦 (limits, free objects, the closed structure);
- any rule that reflects a class of judgments into a term ranging over them, including ⋆ itself or Γ ⊢ C : ⋆.

What it does not exclude:
- **Binding formers in Lawvere's style** (§0.1). A rule may bind an object variable in a premise and form an object or a cell from it. Examples are an end ∫_X F(X, X) or a System F-style ∀X. T(X).
- Such a rule must state its universal property as the existence of cells (§0.3), and it must not make ⋆ into a term.
- **One judgment about fixed terms may become an object.** For a cell t : a → b, the fibre at t of the mono Hom_{Core(Y)}(a, b) → Hom_Y(a, b) is an object with a point exactly when t is invertible (chapter 6, §§6.8–6.9). It is one statement about fixed terms, not an object that classifies statements, so it is not a universe.
- A binder of this kind ranges over the sort ⋆, as a context variable does. It needs no type of objects, so it is not a universe.
- The kernel has one such rule for objects, the first and the last structure of a signature (chapter 9, §9.3). A signature binds the objects, operations and cells that it declares. The full sub-object on given objects is an initial model, the full image, with one rule, (img), that says what its objects are, and a rule (cells) says that a map is an equivalence if it is one on cells of every dimension (chapter 6, §6.8). The groupoid core is not a former: it is a limit term with derived rules (chapter 6, §6.9). Initial models are first structures. Limits and coinductive objects are last structures. The clause (nat) of the rule says that every term over a variable structure is natural, so an initial model μΔ is also the limit of the carriers of all structures of Δ, as in System F's ∀X. T(X) with naturality. The rule is sound in 𝒦 for its class of signatures. A last structure needs in each entry exactly one source that contains the carrier, and that source linear. Without this condition it need not exist.

**What this costs** (`notes/universe-cost.md`, ledger S64). Every construction a universe is used for in ordinary mathematics has a replacement from initial models, limits and descent (chapter 9). Descent is now two operation symbols (§9.2), and the replacements that used the earlier rules are open until they are derived again (ledger S108). The exception is recursion whose step is not strictly positive and whose fibres grow without bound (T_{n+1} = T_n\T_n), which is large elimination. Its uniqueness is derivable, and its existence is independent of the kernel, like replacement (`notes/full-subobjects.md` §5–§6). Statements about families (the Yoneda lemma, the hom functor, full faithfulness of Yoneda) have fibrational forms, over the finite definition of a fibration as an algebra on the lax comma (kernel sheet §7; ledger S108). Small classifiers, such as the groupoid of finite sets ∐_n BΣ_n, are ordinary objects built by existing rules. They classify: for any set F, BAut(F) classifies families over a groupoid whose fibres are merely isomorphic to F, so FinGrpd classifies finite-set families (sketch, `notes/universe-classifiers.md` §1). For an n-type F with n ≥ 1, the same holds once a univalent family of fibre F is built, and the finite join construction builds one modulo two open lemmas (`notes/universe-classifiers-higher.md` §1). What is lost is treating a large collection as an object: Set, Grp, Cat_n, presheaf categories P(C), the Yoneda embedding as a map C → P(C), and a subobject classifier.

*Source:* project standard 5; `notes/pseudo-vs-gray.md` §4.7 records why universes are off the plan.

## 0.3 Universal properties are witnessed by cells

The kernel has **no definitional equality** beyond syntactic identity of terms after substitution, as in CaTT. In particular:
- no β or η rules for any type former or term former. There is no exception. The induction rule of ≡ has its computation as a cell (chapter 3, §3.2);
- no computation rules for limits, free objects, internal homs or tensors;
- a law of the strict theory used to decide a side condition (chapter 2) never becomes a definitional equality. That theory is a decision device for a combinatorial test on pasting contexts, not a model, and its laws only make certain cells derivable.

Every universal property is stated as the existence of cells: a structure map, a comparison cell, and a witness that the comparison is invertible where invertibility is meant. In the kernel, an equation is proved by exhibiting a cell, never by a conversion check.

**This is a property of the kernel only.** Whether the surface has definitional strictness is open (Q0.3). The two live options over two-tier L are strictness that is **always on** (conversion along ≈, never opt-in), and automatic insertion of associators, unitors and other accepted coherences as kernel terms (§0.5). Opt-in strictness is not an option. The record of what was said, with dates and the kernel in place, is in `notes/stated-preferences.md`.

Rule classes follow the style of the published CaTT variants. The list below gives the precedent of each class in the present kernel. A precedent is a source of ideas. It does not justify a rule, and a rule need not be identical to a published one (§0.7):
- context formation, type formation, substitution, and the `coh` rule with a side condition computed on its own pasting context (Finster–Mimram). The context may also contain invertible cells, which are contracted first, as in Brunerie's rule for weak ω-groupoids (chapter 3, §3.2);
- operation symbols h[σ] over an arity context, including operation symbols over contexts generated by a context function such as Cone(Γ) (CaTT_lim, Mikhail arXiv 2412.13310, which also has the horns Horn_n(Γ); here the fillers over horns are terms, chapter 1, §1.6), with constants as the case of empty arity (chapter 1, §1.6);
- the type t ≡ u of invertible cells, whose elements come from the coherence rule and from (eqv), for an arrow with an inverse (chapter 3, §3.2). Its elements are cells, and t⁻ˡ, t⁻ʳ of ICaTT are derived terms;
- inductive judgments in the style of `⊢ps` (for example positivity), about syntax only. There is no judgment that a cell is invertible;
- rules that bind variables, in Lawvere's style (§0.2), of which there is one: the first or last structure of a signature, with the naturality of terms over it (chapter 9, §9.3; limits in chapter 6, initial models, and diagrams as inputs of a multimap are its cases). (ind), induction on an invertible cell, is derived from the coherence rule (chapter 3, §3.3), and the full image is an initial model, and its rule (img), like (cells), binds nothing (chapter 6, §6.8).

One kernel construct is not yet in one of these classes, and it is an open finding rather than an accepted class: chapter 8's multimap judgment, with the operation (prod), whose cases n = 0 and n = 2 are A1 and C1′ (its universal multimaps, rows and cut rules are the rule of chapter 9, §9.3 read in it, and the shape-pair row is derived, chapter 8 §8.0; ledger S40). DESC is a family of operation symbols over a computed shape, like the limit rules (S41(b)), and lax functors are substitutions into a computed context with dcoh_S derived (S43). §1.6 lists every operation symbol.

*Source:* project standard 5; `notes/archive/design-decisions.md` §1.1 (laws of T are never definitional); ledger S6, S19 (surface conveniences).

## 0.4 Lax by default, the most general version first

Where a construction has lax, pseudo and strict versions, the kernel takes the **most general** one that the reference model 𝒦 satisfies. It recovers the others by marking (chapter 3). Concretely:
- the core is the lax core L (chapter 2): interchange **across objects** is a directed cell, and inside an object's hom it is an equation, exactly as in the reference model 𝒦 = ∞-Cat_lax, whose homs Fun^lax(B, C) are ordinary ω-categories;
- pseudo transformations and groupoids are data on top of L (`inv`, `ps`, `grpd_k`, `trunc n` of chapter 3), never separate kernels (see below for how far each goes).

**The generality ordering chooses between versions of one construction, within the reference model.** It is not a reason to add a construction (§0.7). L ⊂ P (plain CaTT with pseudo transformations) is an ordering by derivability: every L derivation collapses to a P derivation (chapter 2, §2.6). "More general" means fewer derivable cells and more models. Generality is measured among theories whose intended model is 𝒦. A theory that is more general only because it adds models that are not 𝒦 is not preferred for that reason.

**How far these data go back down the ordering.** *From L to P:* all the way. P has exactly the models of L in which every mixed cell is invertible (Theorem 3.5.1), and syntactically CaTT translates into L with every positive-dimensional variable assumed `ps`, given SSC, a coherence theorem for ordinary CaTT (Theorem 3.5.2; ledger E5).

**Where the kernel is not the most general.** Directed interchange inside objects too ("uniform L", with its device F_V and the object marks `iord`, `split_F`, `ord`) is strictly more general by derivability. It is a studied alternative, not the kernel. Its extra models have objects that are not ω-categories, so they are outside 𝒦, and it derives nothing true in 𝒦 that L does not. L is uniform L with every object `ord` (`notes/archive/kernel-uniform-vs-two-tier.md` Proposition 1; `notes/archive/uniform-l-alternative.md`).

Specialisation happens only for a concrete, recorded reason. The exceptions are the one above, and one at directed interchange: dropping the interchanger altogether (ω-sesquicategories) would lose the naturality cells that every lax transformation of 𝒦 has.

*Source:* project standard 4; `notes/pseudo-vs-gray.md` §2.5, §3; `notes/design-decisions.md` §17; `notes/archive/kernel-uniform-vs-two-tier.md` (uniform L does not match the intended model, so two-tier L is the kernel).

## 0.5 The kernel and the surface are kept apart

The **kernel** is an explicit, decidable system. It has:
- no defaults (every hypothesis of invertibility, every bracketing is written out). A cone is written out as a context, with every filler and bracketing in it (§5.4.2);
- no implicit arguments, no notation, no overloading, no computation rules;
- a checker that decides every judgment. That checker is the system's trusted base (below).

The **surface** is the language a person writes.
- It may infer elements of Inv, by the lemmas of chapter 3, §3.3, choose default bracketings or layerings, and offer notation and implicit arguments.
- Whether it has definitional strictness is open (Q0.3). The section below describes **automatic coherence insertion**, one of the two live options, as built in `checker/`. Where a term's type matches the expected type only up to associativity, units or another difference that disappears in the free strict category (equal *strict images*), the elaborator inserts the missing cells as kernel terms. Each inserted cell is one coherence that the kernel's side condition accepts, or a whiskered composite of such coherences (`notes/surface-conservativity.md` §5.5).
  - It **always** discharges single associativity and unit steps, in every row. It discharges every conversion inside a pasting context, and every conversion whose steps fit in pasting arities. It also inserts directed cells (interchangers, naturality cells) in the direction the side condition accepts.
  - It **reports an error** where no kernel cell exists: the reverse of an interchanger, or a context like the round-4 counterexample. It can also fail on non-local conversions over L or P, where a kernel cell exists but no algorithm for finding it is known (open).
  - Each insertion is decidable: one side-condition check per inserted coherence. The output grows linearly in the number of conversion steps.
  - Because its output is kernel syntax, the kernel checker checks it like any other term. Insertion needs no conservativity theorem; a proof that it always returns well-typed terms of the requested type says that it never fails where it should succeed, and is a confidence tool (below).
- Definitional strictness (Q0.3, option A): whether a definitional equality is safe is a theorem, not a choice.
  - *Interchange* can never be strictified over L: already on ΣD¹ ∨ ΣD¹ in dimension 3 (`notes/surface-conservativity.md` Proposition 4.6, Agda).
  - *Associators and unitors* (the binary ≈_{A,U}) are conservative over L in every finite context and degree (R1.222 of `notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md`, resting on a researcher proof checked at construction level). They fail only over the studied uniform cores (V and V + R in degree 5, every split setting and partial Gray quotient in degree 6; Agda `Surface/SemistrictCounterexampleA.agda`), which are not the kernel.
  - Insertion has none of these restrictions. It inserts the cell rather than declaring it an identity.
- It cannot change what is derivable, because nothing it produces is accepted until the kernel checker has checked it (below).

**Trust comes from the kernel checker (the de Bruijn criterion).** Every accepted judgment is accepted by one small checker that decides the kernel's rules on the kernel term it is given (`notes/trust-policy.md`, ledger S62).
- *The trusted base is the checker,* with the programs its rules call: the one that computes the types of the cells of a model morphism and of a cell of cones, by moving each entry along the earlier ones (chapter 9, §9.3). No checker covers the whole kernel yet. The table in `kernel-summary.md` §10 says which rules have an implementation. Soundness and completeness are proved for the core (ledger S3) and for the formers in the Rocq table. No optimisation that rests on a further theorem is built in. A derived rule is not implemented: it is a term that a producer writes and the checker checks. The derivable rules that the kernel still has, and what removes each, are listed in `notes/kernel-shortcuts.md`.
- *Everything that writes kernel terms is an untrusted producer,* in the sense of proof-carrying code: the elaborator, the coherence inserter, mark inference, tactics, the relative-coherence generator, and the cone and cylinder generators where their output is a term the checker reads. Their output is checked by the kernel checker before anything depends on it. A bug in a producer can only produce a rejected term.
- *Formal proofs about producers are a confidence tool, not the trust base.* A proof that a producer returns well-typed terms, or that a surface feature is conservative, finds bugs and documents the algorithm. It is not required before the producer is used, and the producer's output is checked whether or not such a proof exists.
- *Sharing is part of the kernel's input, not a definitional equality.* The checker reads terms as hash-consed tables: each node is a variable or an operation symbol applied to earlier nodes, and a named definition is a named node. A node denotes its unfolded tree, judgments are about unfolded terms, and identity of terms is syntactic identity of the unfolded trees, decided on node ids without unfolding (§0.3 is unchanged: there is no conversion rule). Each node is typed once (`notes/dag-certificates.md`, `Dag.Sound`). So re-checking never expands a tree; the cost that made unshared re-checking slow (the Horiz3 answer: 2.6·10¹¹ tree nodes, 0.74M distinct) does not arise.
- *Certificates for existential judgments.* Where the checker would search (reachability in the side condition), a producer may attach a witness that the checker verifies step by step. Universal parts (rejections) are decided by the checker itself.
- *What the surface still owes is fidelity of statements:* the elaborated context, its hypotheses of invertibility and the type must be what the user meant. The surface shows the elaborated statement, inferred hypotheses included.

This spec fixes the kernel. Each chapter lists its surface questions, with options, a practical comparison and the decision taken (evidence and provenance: `notes/surface-decisions.md`). No surface decision changes what is derivable.

*Source:* `notes/trust-policy.md` (the checker re-checks producer output, with sharing; proofs about producers are confidence, not trust; ledger S62); `notes/surface-conservativity.md` §4.4, §5 (which strictifications would be conservative); `notes/surface-decisions.md` §11 (kernel and surface kept apart; Q0.3 open; ledger S6, S19).

## 0.6 Decidability of checking

Every kernel judgment is decidable. Where a property of interest is undecidable (homotopicality of polygraphs, chapter 4), the kernel does not check it: it reads the construct in a way that does not need it. The test `⊢hpol` (chapter 4, §4.4), which recognises some homotopical bases, is not part of the kernel or of its checker.

Decidability is not the same as efficiency. Several side conditions are decidable but expensive (chapter 2, §2.6). Efficiency is an implementation question and never changes the rules.

*Source:* `notes/design-decisions.md` §0, §2.7; for uniform L, `notes/archive/design-decisions.md` §1.5, §1.7.

## 0.7 When a rule belongs in the kernel

The kernel is a small set of ideas that explains everything else. It is not a place to put whatever makes the next proof go through. A rule is judged by four principles.

1. **Getting stuck is not a fact about the mathematics.** When something cannot be said, or a proof does not go through, suspect the definition first. "No finite list of rules can say it" is never a reason to make something primitive. It is a sign that the notion was defined in the wrong way. If no better definition is known, the behaviour we want is recorded as an open question, and the kernel stays without it.
2. **The burden of proof is on the addition.** "It cannot be derived" means only that the rule is a new assumption. An assumption has to earn its place by giving a result that we want, and the result is named. A model in which the rule fails shows that it is not derivable, and says nothing in its favour. Neither does strength that only decides something about a nonstandard model.
3. **Soundness is not enough.** A pile of true special cases can pass every soundness check and still be a bad design. So every review of a rule also asks: should this rule exist, and is it a special case of a better one? Two rules that exist for the same reason are one rule that has not been found yet.
4. **Question the choice that made the rule necessary.** An addition is not judged only against the kernel as it stands. If it is needed because of an earlier choice, that choice is examined first. A rule that exists only so that another rule can mention it, or so that an earlier rule can be repaired, is the usual sign.

The form that a rule should have is CaTT's: a context, a decidable condition, and a term or a cell over it, with no computation. A rule of another form needs a very good reason. A published rule is a source of ideas. Being published is no such reason, and differing from the literature is no fault.

**How it went wrong: the fibration types.** Being a cocartesian fibration was defined by lifting conditions at every level of homs. No finite list of data says that, so five fibration types were made primitive. Each step after that was sound, and each was needed only because of the one before:
- the types had no introduction rule, so a rule for finite certificates was added, with stages and projections;
- induction on invertible cells did not move their elements, so (ind) got an extra clause for them;
- transport along lax cells did not follow from the definition, so it became a further set of rules.

Every review asked whether the next rule was sound. None asked whether the definition was right. The question to ask at the first step was: what does a fibration do, and can that be said by finitely many cells? Transport is what it does, so transport should be the definition, not the repair. How to say it finitely is an open question (ledger S105, item (e)), and until it is answered the kernel does without the five types.

**How it was put right: the invertible cells.** The rules for them had been collected one at a time: reflexivity, induction with its comparison cell, cells from inverse data, and a list of five witnesses that grew whenever a rule made a new kind of invertible cell. Each was sound. Asked for the one idea behind them, the answer was CaTT's own coherence rule, over contexts that may contain invertible cells: such a cell is contracted, and CaTT's condition is asked of what is left. Induction and the witnesses then follow. One operation stands beside the rule, that a cell with an inverse is invertible. It cannot be derived, but that is not why it is there. It is there because a user who has proved an equivalence should be able to use it wherever an invertible cell is asked for (`notes/invertible-cells-by-coherence.md`).

*Source:* this section was written by Claude on 2026-12-23, as an account of its own mistakes in judging additions to the kernel, when Anthony asked what had gone wrong. The items under review by this standard are listed in `notes/ad-hoc-primitives.md`.

## 0.8 Open surface questions

**Q0.1. Which composition order does the user write?** The kernel uses diagrammatic order (`f ; g`, first f).
- *Option A: diagrammatic only.* Matches the kernel, Mikhail's rules and the Gray tensor's execution order, so the factor order in a Gray cell reads left to right. Users coming from classical category theory reverse every composite in their head.
- *Option B: classical only* (`g ∘ f`). Familiar, but every Gray cell's factor order is then read right to left, and the lax/oplax naming hazard of `conventions.md` §3.2 becomes a daily hazard.
- *Option C: both, with distinct symbols.* Cheap to support (it is pure notation) but doubles what a reader must recognise.
- *Worked example.* The lax naturality cell of α : F ⇒ G at f : x → y is `α_x ; Gf ⇛ Ff ; α_y` in A and `Gf ∘ α_x ⇛ α_y ∘ Ff` in B.
- **Decision: Option A, diagrammatic only.** General principle behind it: the surface is aligned with the kernel as far as possible, no convention is chosen because it is historically common, and the user is never asked to do translation work in their head that the system does not need. Consequence: functor application is written in the kernel's order too (`x ; F`, §6.6), not as classical `F(x)` sugar.

**Q0.2. Are objects written as types or as terms?** The kernel has objects as terms of sort ⋆ and elements of C as 1-cells ⊤ → C (chapter 6).
- *Option A: as in the kernel* (`x : ⊤ → C`). Nothing to elaborate; every element is visibly a functor, so lax naturality at elements is visible.
- *Option B: elements as variables of type C* (`x : C`), elaborated to `⊤ → C`. Reads like ordinary mathematics; the elaborator must insert ⊤ and whiskerings everywhere, and error messages must translate back.
- **Decision: Option A, as in the kernel** (`x : ⊤ → C`, `f : x ⇒ y`, `x ; F`), by the Q0.1 principle. Abbreviations such as `El(C) := ⊤ → C` are left to users. This requires the surface to support user-defined abbreviations (named definitions; the kernel's input has them already, as named nodes of its shared term tables, §0.5, so they need no unfolding and add no definitional equality).

**Q0.3. How is coherence bureaucracy handled for the user?**
- *Option A: strictness always on.* The surface converts along ≈ (associators, units, whisker distribution, and coherences between strictly equal words), everywhere and without a switch. It needs conservativity of the whole two-tier kernel under ≈, which is open (ledger S66, `notes/conservativity-reduction.md` §9). The pure part is known: R1.222 for associators and units in every finite context, and the wide A,U answer. Strict interchange across objects is excluded (`notes/surface-conservativity.md` Proposition 4.6). *(Corrected 2026-12-22: this option used to read "strictness switches", each opt-in. Opt-in is not an option: see the decision line below.)*
  - **The relation ≈** (from `notes/surface-faithfulness.md` §1, typed since PR 2570). ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, contains the clauses below, and is a **typed congruence**: F(a) ≈ F(a′) for every former F, when a and a′ are ≈ in every argument, both sides are typed, and their types are ≈.
    - A *word* is built from variables, arrows |c| of cells c of type ≡ (atoms unless c is itself a word), identities, composition and whiskering of arrows, and the same for cells of type ≡: refl, c · d, and the **mixed whiskers** f ▷ c, c ◁ g of invertible cells by arrows. A coherence is *plain* if its pattern context has no entry of type ≡, and *mixed* otherwise.
    - (i) w ≈ w′ for words, each well typed in T, that are equal by (A) associativity of ∗ₖ, for every k; (U) units, 1 ∗ₖ x = x = x ∗ₖ 1, and a whiskered identity is an identity; and (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b), for a 1-cell f and k ≥ 1, and its mirror image. This holds for arrows, for cells of type ≡ and for mixed whiskers alike, so (c · d) · e ≈ c · (d · e), refl · c ≈ c and f ▷ (c · d) ≈ (f ▷ c) · (f ▷ d).
    - (u) |refl_t| ≈ 1_t. (i≡) |c · d| ≈ |c| ; |d|, |f ▷ c| ≈ f ▷ |c|, |c ◁ g| ≈ |c| ◁ g.
    - (ii) coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]}, |coh_{Δ, u ≡ v}[σ]| ≈ 1, and coh_{Δ, u → v}[σ] ≈ 1_{u[σ]}, for a coherence whose ends are words, when (1) u ≈ v over Δ, decided on the generic type before σ is applied, and (2) u₀ ≈ v₀ over Θ, for the pattern (Θ, A₀) through which it is accepted. Condition 2 keeps the self-braiding χ(α, |α|) over (x, α : 1ₓ ≡ 1ₓ) from becoming refl: its ends are ≈ over Δ, but not over its pattern.
    - T_≈ is T with the rule "from t : A and A ≈ B, conclude t : B". ≈ and T_≈ are defined together. T has no opaque definitions; they are unfolded first, which adds nothing (`rocq/Kernel/Names.v`, `kernel_conservative`).
    - Congruence holds for **every** former, including bodies of binders, their telescopes, and index contexts. Expressions record the premises of their rules (§1.1).
    - (i′) Two pure terms (variables, words and plain coherences) over a context are ≈ if they have the same value in V_∞. (i) and (ii) give only such pairs. Whether they give all of them is open (point H1), and the proof uses values only. Mixed coherences other than words and those of (ii) are atoms, compared by their heads literally and by congruence in their arguments. (coh-β) is not a clause of ≈.
    - **Exceptions.** A cone is compared **literally**, as a context. The cells [σ] ; h ≡ [τ] and [σ′] ; h′ ≡ [τ′] of two signatures (chapter 9, §9.3) are identified when the signatures are instances Δ₀[a], Δ₀[a′] of one telescope with a ≈ a′, **or differ in the types of entries only by steps (A), (U), and (ii) at coherences that do not use (D₀)**, or by a chain of such steps. Only a step (D₀), or (ii) at a coherence whose ends differ by (D₀), keeps them apart: the cell that moves a term along h is the pasting of its arguments' cells at a composite (chapter 9, §9.3), so f ◃ (α ∗ β) gives one interchanger with h_f and (f ◃ α) ∗ (f ◃ β) two, while reassociating and units only rebracket a pasting of h's cells (`surface-faithfulness.md` §1, point 8; `notes/reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §4). **Where this exception applies, the elaborator inserts the re-indexing itself**: for signatures that differ in an entry by such a step, it puts in the comparison c : ∀Δ.Φ → ∀Δ′.Φ′ of `notes/r222-full-kernel.md` §3.6, with the matching substitution of conjugation type on models and morphisms, built from the one coherence between the two forms of the entry. It is shown on unfolding as re-indexing at that entry, and the user writes nothing. It is not part of ≈. Any two such insertions are joined by a cell, since c is determined up to a contractible choice (§3.6 there, *Coherence*), and the elaborator inserts that cell where two meet, as for two reasons of one arrow.
    - **Indexes in normal form** (`surface-faithfulness.md` §1.1, Lemma N, read twice). An index is closed: there are no index variables, since there are no universes. So the surface puts each written index Θ in a normal form nf Θ once, where it is written. Lemma N says that nf Θ = nf Θ′ whenever Θ ∼ Θ′, i.e. their boundaries are ≈ one by one.
      - The surface forms lim_Θ[θ], colim_Θ[θ] and transfors over Θ stand for the kernel forms over nf Θ.
      - A construction that builds an index or signature from Θ is applied to nf Θ.
      - Signatures and the telescopes of universal clauses are **not** indexes, and are not normalised.
      - Lemma N needs a decision procedure for equality of values, item 5 of §6 there.
    - **Normal form of a word, (NF′)** (`conservativity-reduction.md` §11, corrected 2026-12-23). An n-cell that is not an identity is a sequence, composed along dimension n − 1, of blocks. A block is an atom with a 1-cell word on each side, or a cell N with (j+1)-cells θ and θ′ on its two sides, θ ∗ⱼ N ∗ⱼ θ′, where j ≥ 1 and one side may be absent. 1-cell whiskers stand at atoms only, higher whiskers are not distributed, and units are removed. Words over atoms that are equal by (A), (U) and (D₀) have literally the same normal form, in every dimension (machine-checked, `rocq/Surface/NormalForm.v`, `nf_equal`). Conversely, typed words over atoms with the same normal form are equal, so it decides (i) for words over atoms (machine-checked for a typed globular signature, `rocq/Surface/NormalFormSound.v`, `equal_iff_nf`). For clause (ii), the coherences marked as trivial (their faces are equal) are replaced by identities before the normal form is taken, and the result decides (i) and (ii) for words over atoms (machine-checked for a typed globular signature, `rocq/Surface/TrivialCoherences.v`, `equal_iff_clean`). How to compute the marks for the kernel's coherences, the connection to raw terms, and ≈ in the arguments of a coherence, are not yet checked. (i′) is not decided by it.
    - **Written forms** (§1.2 there). Cone entries are typed against the index as written: Λ^Θ c := Λ_{nf Θ}(N_Θ[c]), and the leg ℓ^Θ_τ is the entry at τ of N_Θ⁻¹[ℓ], with N_Θ fixed once per written Θ, and the identity when Θ is normal. The elaborator inserts splitting cells **only** through N_Θ, where the entry's type is the one for the boundary that the user wrote, and these cells are visible on unfolding. With this, the theorem needs nothing of the fillers that the elaborator writes into a cone.
    - **Inverses: what `f⁻¹` means** (elaborator behaviour; `notes/surface-after-coherence-rule.md` §§1, 2, 7). A *reason* for an arrow f is an element (c, d) of Inv(f): a cell c with d : |c| ≡ f. **`f⁻¹` is always |c⁻¹| for a reason c that can be seen in the term.** c⁻¹ is the coherence over (x, y, c) at y ≡ x (chapter 3). Nothing is hidden.
      - *Which reason.* The elaborator computes r(f) by recursion on the derivation of f:
        - at |c|, r gives c;
        - at a composite or whisker, r combines the reasons of the parts, e.g. r(|c| ; |d|) = c · d;
        - at a former F, r gives F's action on r(t), which induction gives as a coherence;
        - at a comparison cell of a former, r gives the cell itself, which has type ≡;
        - at an atom, r gives the reason that the derivation supplied: an entry of the context, or the term a lemma gives.

        r commutes with substitution on the nose.
      - *Priority.* A reason in the syntax of f comes first. A lemma's reason is used only where the user names the lemma, or where f has no reason in its syntax.
      - *Lemma hypotheses.* A hypothesis e : Inv(t) of a lemma is filled with r(t) when t has a reason in its syntax. The lemma's t⁻¹ is then literally |r(t)⁻¹|, and no cell appears.
      - *Where two reasons meet*, the elaborator inserts the joining cell, which is shown on unfolding. Examples: (h ; k)⁻¹ against k⁻¹ ; h⁻¹, or one arrow proved invertible by two lemmas with both inverses in one goal.
        - If both reasons come from syntax, the cell is **one coherence**.
        - Otherwise it is built from the two d's by Lemma E of chapter 3.
        - It is unique up to a contractible choice, so no choice is hidden. In a goal with two such inverses they print as f⁻¹[L₁] and f⁻¹[L₂].
      - *Two named reasons for one f in scope.* A plain `f⁻¹` is **rejected as ambiguous**, with a message that names both.
      - *Never identified.* Two reasons are never identified, and neither are their cancellation cells. Either would join every loop α : 1_x ≡ 1_x to refl (`notes/inverses-for-different-reasons.md` Propositions 1–2). Two inverses |c₁⁻¹|, |c₂⁻¹| of one arrow are not identified either; that question is open and not needed.
      - *Contraction does not decide ≈.* Chapter 3 contracts invertible cells to decide whether a type has a coherence, not which terms are equal. Otherwise interchange with an invertible factor would become strict. The self-braiding of a 2-loop would then be ≈ the identity, which is false in S², where it is η (`notes/surface-after-coherence-rule.md` §2). Inverse laws c · c⁻¹ ≡ refl are coherences that the elaborator inserts, and they are not ≈.
    - **Status of the faithfulness claim** (T_≈ adds no theorems to T, for this ≈): **argued, read by two threads**, stated once in `notes/surface-faithfulness.md`. The proof treats every mixed coherence as an atom and an invertible cell as an arrow, and then needs only the old statement (P) for finite directed computads, with one lemma that turns arrows with an identity value into cells of type ≡ (Lemma 3′, §3.1 there, read). The former restriction on whisker distribution in an index is lifted by the normal form. Higher whisker distribution (D_j) is argued separately (`notes/higher-whisker-distribution.md`) and is **not** part of ≈.
- *Option B: automatic insertion.* The elaborator inserts associators, unitors and other accepted coherences as kernel terms (§0.5). It has no definitional strictness and needs no conservativity theorem.
- *Worked example.* Take functors F₁ : C → D, F₂ : D → E, F₃ : E → F. A lemma proved about (F₁ ; F₂) ; F₃ is used where F₁ ; (F₂ ; F₃) is expected. Under B the elaborator inserts the associator. Under A the two composites are the same term. Asking for the reverse of an interchanger gives an error report naming the gap under either option.
- **Open.** No decision has been taken. The record of what was said, with dates and the kernel in place, is in `notes/stated-preferences.md`. Both options are compared on evidence over two-tier L in `notes/conservativity-reduction.md` §9.
- *Open (S73(a)):* specifying the inserter and formalizing its correctness. Complete insertion in arbitrary contexts over L is computable, by proof enumeration with a total recursive, non-elementary bound (coherence-insertion answer Q1). A practical inserter is the local constructive one.
