# Chapter 0. Principles

These are the constraints every later chapter satisfies. They are design commitments, not theorems, so they have no proof status; each one names where it was decided.

## 0.1 What the system is about

The system is a type theory in the style of CaTT (Finster–Mimram). It is not built to capture a chosen model or a chosen class of models. Models are a tool for justifying rules: a rule is explained by reading it in a model and checked by proving it sound there. Among candidate rules, the kernel takes the most general one by the ordering of §0.4.

**One system, not a family of model classes.** Every development is checked by the same rules. No declaration, switch or setting lets a development choose the class of models it is about. Every assumption is a context variable or a mark on one, such as the object marks `iord` and `ord` of chapter 3, §3.6. **Files carry no meaning**: what a judgment means depends only on its context and its terms, never on the file it is written in. A file is only a container for declarations: nothing that affects what a statement means or whether it checks (marks, laws, defaults, scoping of assumptions) is attached to it, so splitting, merging or reordering files never changes a judgment, and neither the kernel nor the surface has per-file settings or defaults (ledger S31, S32).

**The reference model.** The model the later chapters use to explain and check rules is **the ω-category of ω-categories with lax transformations**. That object is not an ω-category: it is an *oriented category*, a category enriched in ω-categories for the lax Gray tensor (Gepner–Heine, arXiv 2510.10504; strictly, Ara–Maltsiniotis's ∞-Cat_lax, arXiv 1607.00668, Ex. C.18). Write 𝒦 for it. It is a reference, not a target: the kernel's rules also have models that are not of this kind (chapter 2, §2.3: objects whose own compositions interchange directedly). Read in 𝒦:

- A term of type ⋆ is an object of 𝒦, that is, an ω-category.
- A term of type `a → b` between objects is a 1-cell of 𝒦, a functor. A term between 1-cells is a lax transformation, and so on up.
- Inside one hom 𝒦(a, b), cells compose as in an ω-category. Composition **across** objects, 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c), is Gray: it has a directed interchanger and no horizontal composite.

Every model, 𝒦 included, stays **external**: a model is what the judgments are interpreted in, not a term inside the theory. Internal quantifiers in Lawvere's style (a rule that binds an object variable and has a universal property witnessed by cells) are allowed where the rules below support them.

*Source:* `notes/pseudo-vs-gray.md` §0, §2.1–2.2; `notes/conventions.md` §4; Anthony, spec walkthrough 2026-11-24 (no mechanism for choosing a class of models; ledger S32).

## 0.2 No universes

There is no type of types, no type of small ω-categories, and no rule that turns a judgment into a term. ⋆ is a sort, not a universe: nothing has type "the collection of objects".

What this excludes:
- any object or term that classifies objects, families of objects or presented structures. "The ω-category of ω-categories" is never an object of the theory, and its structure appears only through rules about 𝒦 (limits, free objects, the closed structure);
- any rule that reflects a judgment into a term, including ⋆ itself or Γ ⊢ C : ⋆.

What it does not exclude:
- **Binding formers in Lawvere's style** (§0.1). A rule may bind an object variable in a premise and form an object or a cell from it. Examples are an end ∫_X F(X, X) or a System F-style ∀X. T(X).
- Such a rule must state its universal property as the existence of cells (§0.3), and it must not make ⋆ or a judgment into a term.
- A binder of this kind ranges over the sort ⋆, as a context variable does. It needs no type of objects, so it is not a universe.
- The kernel has one such former: BREP (chapter 9, §9.3), representability with a bound context. Its object ∀Δ.Φ has as maps in the Φ-shaped cones that are definable over a bound model of a positive context Δ. With Δ empty it is the limit rule of chapter 6. With Φ = X it is the initial model μΔ, read impredicatively as ∀Δ. X with naturality, and INIT's formers are derived from it. It is sound in 𝒦 for its class of contexts. The dual, final models of copositive contexts, is unsound in general and is not a rule.

**What this costs** (`notes/universe-cost.md`, ledger S64). Every construction a universe is used for in ordinary mathematics has a replacement from BREP/INIT and DESC (chapter 9), except recursion whose step uses the previous fibre contravariantly (T_{n+1} = T_n\T_n), which is large elimination. Statements about families (the Yoneda lemma, the hom functor, full faithfulness of Yoneda) have fibrational forms. Small classifiers, such as the groupoid of finite sets ∐_n BΣ_n, are ordinary objects built by existing rules. What is lost is treating a large collection as an object: Set, Grp, Cat_n, presheaf categories P(C), the Yoneda embedding as a map C → P(C), and a subobject classifier.

*Source:* project standard 5; `notes/pseudo-vs-gray.md` §4.7 records why universes are off the plan.

## 0.3 Universal properties are witnessed by cells

The kernel has **no definitional equality** beyond syntactic identity of terms after substitution, as in CaTT. In particular:
- no β or η rules for any type former or term former;
- no computation rules for limits, free objects, internal homs or tensors;
- a law of the strict theory used to decide a side condition (chapter 2) never becomes a definitional equality. That theory is a decision device for a combinatorial test on pasting contexts, not a model, and its laws only make certain cells derivable.

Every universal property is stated as the existence of cells: a structure map, a comparison cell, and a witness that the comparison is invertible where invertibility is meant. In the kernel, an equation is proved by exhibiting a cell, never by a conversion check.

**This is a property of the kernel only.** The adopted surface has no definitional strictness either. It supplies associators, unitors and other accepted coherences automatically, as kernel terms (§0.5).

Rule classes are those of the published CaTT variants, each with its precedent:
- context formation, type formation, substitution, and the `coh` rule with a side condition computed on its own pasting context (Finster–Mimram);
- operation heads h[σ] over an arity context, including heads over contexts generated by a context function such as Cone(Γ) or Horn_n(Γ) (CaTT_lim, Mikhail arXiv 2412.13310), with constants as the case of empty arity (chapter 1, §1.6);
- destructors of a marked cell without equations (ICaTT's, without β/η; chapter 3, §3.3);
- inductive judgments in the style of `⊢ps` (for example `inv`, `ps`, positivity);
- binding formers in Lawvere's style (§0.2): one, BREP, whose two pure instances are the limit rules (empty bound part, chapter 6) and initial models (chapter 9, §9.3).

One kernel construct is not yet in one of these classes, and it is an open finding rather than an accepted class: chapter 8's multimap judgment with its cut rules (ledger S40). DESC is a family of heads over a computed shape, like the limit rules (S41(b)), and lax functors are substitutions into a computed context with dcoh_S derived (S43). §1.6 lists every head.

*Source:* project standard 5; `notes/design-decisions.md` §1.1 (laws of T are never definitional); ledger S6, S19 (surface conveniences).

## 0.4 Lax by default, the most general version first

Where a construction has lax, pseudo and strict versions, the kernel takes the **most general** one. It recovers the others by marking (chapter 3). Concretely:
- the core is the uniform lax core L (chapter 2): interchange is directed at every level, not only across objects;
- the side condition computes in the **least** admissible theory V, so every derivable judgment holds in every admissible theory's models (chapter 2, §2.3);
- pseudo transformations, ordinary ω-categories and groupoids are marks on top of L (`inv`, `ps`, `iord`, `split`, `ord`, `grpd_k`, `trunc n`), never separate kernels (see below for how far each goes).

**The generality ordering is the design criterion.** From most to least general, is uniform L ⊂ two-tier L ⊂ P (plain CaTT with pseudo transformations). It is an ordering by derivability. Every uniform-L derivation projects to a two-tier derivation, and every two-tier derivation collapses to a P derivation (chapter 2, §2.6). "More general" means fewer derivable cells and more models.

**How far marks go back down the ordering.**
- *From two-tier L to P:* by marks. P has exactly the models of two-tier L in which every mixed cell is invertible (Theorem 3.5.1), and syntactically CaTT translates into two-tier L with every positive-dimensional variable marked `ps`, given SSC (Theorem 3.5.2; ledger E5).
- *From uniform L to two-tier L:* by marks, with `ord` read as "the inner letters into this object are trivial".
  - The rule (COH-ord) accepts a head all of whose objects are `ord` on the two-tier side condition. With every object marked `ord`, uniform L then derives exactly two-tier L: the same terms, types and marks (chapter 3, §3.6; ledger S16(b)).
  - The mark has to act through the side condition. A mark that only makes inner letters invertible does **not** give two-tier coherences, even with the split laws added. The loop H and 1_w, and the outer W-strip, share a Gray image and stay unconnected after every inner letter is inverted (ledger E13).
  - Heads that mix `ord` and non-`ord` objects are decided in the mixed quotient by a sound sub-procedure (chapter 2, §2.3). The exact test is ledger E15(a).

Specialisation happens only for a concrete, recorded reason. The one recorded stop is at directed interchange: dropping the interchanger altogether (ω-sesquicategories) would lose the naturality cells that every lax transformation of 𝒦 has.

*Source:* project standard 4; `notes/pseudo-vs-gray.md` §2.5, §7; `notes/design-decisions.md` §1.7.

## 0.5 The kernel and the surface are kept apart

The **kernel** is an explicit, decidable system. It has:
- no defaults (every mark, every bracketing is written out);
- no implicit arguments, no notation, no overloading, no computation rules;
- a checker that decides every judgment. That checker is the system's trusted base (below).

The **surface** is the language a person writes.
- It may infer marks, choose default bracketings or layerings, and offer notation and implicit arguments.
- It has **no definitional strictness**. Strictness was only ever meant as a convenience, and the convenience comes instead from **automatic coherence insertion**. Where a term's type matches the expected type only up to associativity, units or other equal strict images, the elaborator inserts the missing cells as kernel terms. Each inserted cell is one coherence head that the kernel's side condition accepts, or a whiskered composite of such heads (`notes/surface-conservativity.md` §5.5).
  - It **always** discharges single associativity and unit steps, in every row. It discharges every conversion inside a pasting context, and every conversion whose steps fit in pasting arities. It also inserts directed cells (interchangers, naturality cells) in the direction the side condition accepts.
  - It **reports an error** where no kernel cell exists: the reverse of an interchanger, or a context like the round-4 counterexample. It can also fail on non-local conversions over two-tier L or P, where a kernel cell exists but no algorithm for finding it is known (open).
  - Each insertion is decidable: one side-condition check per inserted head. The output grows linearly in the number of conversion steps.
  - Because its output is kernel syntax, the kernel checker checks it like any other term. Insertion needs no conservativity theorem; a proof that it always returns well-typed terms of the requested type says that it never fails where it should succeed, and is a confidence tool (below).
- Why not definitional strictness: whether a definitional equality is safe is a theorem, not a choice.
  - *Interchange* can never be strictified over L: already on ΣD¹ ∨ ΣD¹ in dimension 3 (`notes/surface-conservativity.md` Proposition 4.6, Agda).
  - *Associators and unitors* (the binary ≈_{A,U}) would be conservative at objects that are all `ord` (Proposition 5.1 there, resting on a researcher proof that has been checked at construction level only).
  - They are **not** conservative at other objects. They fail over V and V + R in degree 5, and over every split setting and every partial Gray quotient in degree 6 or more, even with units alone (`notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md`, verified; Agda `Surface/SemistrictCounterexampleA.agda`). The reason is that an inner square with an invertible input need not be invertible.
  - Insertion has none of these restrictions. It inserts the cell rather than declaring it an identity.
- It cannot change what is derivable, because nothing it produces is accepted until the kernel checker has checked it (below).

**Trust comes from the kernel checker (the de Bruijn criterion).** Every accepted judgment is accepted by one small checker that decides the kernel's rules on the kernel term it is given (`notes/trust-policy.md`, ledger S62).
- *The trusted base is the checker.* Its soundness and completeness for the kernel's rules are proved in Agda (ledger S3). A checker optimisation that changes what is computed but not what is accepted (for example the fast path `⊢hpol`, chapter 4, §4.4) is part of the trusted base and is enabled only with a formalized correctness proof.
- *Everything that writes kernel terms is an untrusted producer:* the elaborator, the coherence inserter, mark inference, tactics, the relative-coherence generator, the cone and cylinder generators. Their output is checked by the kernel checker before anything depends on it. A bug in a producer can only produce a rejected term.
- *Formal proofs about producers are a confidence tool, not the trust base.* A proof that a producer returns well-typed terms, or that a surface feature is conservative, finds bugs and documents the algorithm. It is not required before the producer is used, and the producer's output is checked whether or not such a proof exists.
- *Sharing is part of the kernel's input, not a definitional equality.* The checker reads terms as hash-consed tables: each node is a variable or a head applied to earlier nodes, and a named definition is a named node. A node denotes its unfolded tree, judgments are about unfolded terms, and identity of terms is syntactic identity of the unfolded trees, decided on node ids without unfolding (§0.3 is unchanged: there is no conversion rule). Each node is typed once (`notes/dag-certificates.md`, `Dag.Sound`). So re-checking never expands a tree; the cost that made unshared re-checking slow (the Horiz3 answer: 2.6·10¹¹ tree nodes, 0.74M distinct) does not arise.
- *Certificates for existential judgments.* Where the checker would search (reachability in the side condition, invertibility by evidence, chapter 3, §3.7), a producer may attach a witness that the checker verifies step by step. Universal parts (the forced lift, rejections) are decided by the checker itself.
- *What the surface still owes is fidelity of statements:* the elaborated context, marks and type must be what the user meant. The surface shows the elaborated statement, inferred marks included.

This spec fixes the kernel and leaves every surface choice open. Each chapter lists its open surface questions, with options and a practical comparison.

*Source:* Anthony, in this project's chat (2026-11-21): keeping the kernel and surface apart is essential. Anthony, spec walkthrough (2026-11-22): strictness is endorsed only as an opt-in convenience of the user-facing language, never the core; (ledger S6, S19). The "two of three" he mentioned then is the theorem that strictifying all three loses information, not a choice. Anthony, 2026-12-14: prefers automatic insertion to strictness switches. Anthony, 2026-12-16 (external review, point 2, judged right): the kernel re-checks producer output, with sharing; formalized proofs of producers are confidence, not trust (`notes/trust-policy.md`, ledger S62). Which strictifications would be conservative: `notes/surface-conservativity.md` §4.4, §5.

## 0.6 Decidability of checking

Every kernel judgment is decidable. Where a property of interest is undecidable (homotopicality of polygraphs, chapter 4), the kernel does not check it: it reads the construct in a way that does not need it. A decidable sufficient test that only speeds checking up (`⊢hpol`, chapter 4, §4.4) is not a kernel rule: a kernel without it derives the same judgments. It is an optimisation inside the kernel checker, so it is part of the trusted base and each of its base rules is enabled only with a formalized proof that it is correct (§0.5).

Decidability is not the same as efficiency. Several side conditions are decidable but expensive (chapter 2, §2.6). Efficiency is an implementation question and never changes the rules.

*Source:* `notes/design-decisions.md` §0, §1.5, §1.7, §2.7.

## 0.7 Open surface questions

**Q0.1. Which composition order does the user write?** The kernel uses diagrammatic order (`f ; g`, first f).
- *Option A: diagrammatic only.* Matches the kernel, Mikhail's rules and the Gray tensor's execution order, so the factor order in a Gray cell reads left to right. Users coming from classical category theory reverse every composite in their head.
- *Option B: classical only* (`g ∘ f`). Familiar, but every Gray cell's factor order is then read right to left, and the lax/oplax naming hazard of `conventions.md` §3.2 becomes a daily hazard.
- *Option C: both, with distinct symbols.* Cheap to support (it is pure notation) but doubles what a reader must recognise.
- *Worked example.* The lax naturality cell of α : F ⇒ G at f : x → y is `α_x ; Gf ⇛ Ff ; α_y` in A and `Gf ∘ α_x ⇛ α_y ∘ Ff` in B.
- **Decided (Anthony, 2026-11-22): Option A, diagrammatic only.** General principle behind it: the surface is aligned with the kernel as far as possible, no convention is chosen because it is historically common, and the user is never asked to do translation work in their head that the system does not need. Consequence: functor application is written in the kernel's order too (`x ; F`, §6.6), not as classical `F(x)` sugar.

**Q0.2. Are objects written as types or as terms?** The kernel has objects as terms of sort ⋆ and elements of C as 1-cells ⊤ → C (chapter 6).
- *Option A: as in the kernel* (`x : ⊤ → C`). Nothing to elaborate; every element is visibly a functor, so lax naturality at elements is visible.
- *Option B: elements as variables of type C* (`x : C`), elaborated to `⊤ → C`. Reads like ordinary mathematics; the elaborator must insert ⊤ and whiskerings everywhere, and error messages must translate back.
- **Decided (Anthony, 2026-11-22): Option A, as in the kernel** (`x : ⊤ → C`, `f : x ⇒ y`, `x ; F`), by the Q0.1 principle. Abbreviations such as `El(C) := ⊤ → C` are left to users. This requires the surface to support user-defined abbreviations (named definitions; the kernel's input has them already, as named nodes of its shared term tables, §0.5, so they need no unfolding and add no definitional equality).

**Q0.3. How is coherence bureaucracy handled for the user?** (Added 2026-12-14, ledger S19, `notes/surface-conservativity.md` §5.)
- **Answered (Anthony, 2026-12-14): automatic coherence insertion, no definitional strictness.** Anthony was offered two designs. One was a set of strictness switches, each allowed exactly where its conservativity theorem holds. The other was an elaborator that inserts associators and unitors as kernel terms everywhere. He chose the elaborator, as an "auto" feature.
- *What the switches would have allowed (theorems, not choices):*
  - strict associators and units only where every object is `ord`;
  - strict 1-cell composition everywhere unknown;
  - strict interchange never over L.
- *Worked example.* Take functors F₁ : C → D, F₂ : D → E, F₃ : E → F and H : F → 𝒦, with 𝒦 a lax object (not `ord`).
  - A lemma proved about (F₁ ; F₂) ; F₃ is used where F₁ ; (F₂ ; F₃) is expected. The elaborator inserts the associator head, accepted in every row.
  - The same works for (F₂ ; F₃) ; H against F₂ ; (F₃ ; H). A strictness switch would have to be refused here, because 𝒦 is not `ord`.
  - Asking for the reverse of an interchanger, or for the round-4 counterexample's cell, gives an error report naming the gap.
- *Reach of the `ord` case.* ≈_{A,U} is conservative over 𝔉 in every finite context and degree (R1.222, semistrict r4 answer §2). A context whose objects are all `ord` is a two-tier context (`notes/kernel-uniform-vs-two-tier.md` Proposition 1), so the first switch above covers every such development. Under an `ord`-by-default surface (Q3.3 Option E) that means every development that does not write `^lax`. Contexts mixing `ord` and lax objects are not covered (they need E15(a)). This records a fact. It does not change the answer above.
- *Still open (S19):* specifying the inserter and formalizing its correctness, and whether a complete algorithm exists in arbitrary contexts over two-tier L and P.
