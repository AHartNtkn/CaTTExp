# Review of PR 4638: is the surface strict? (S87, spec §10.2)

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read with the correction of PR 4639. The checker runs are on main at `3fa22de29`.

**Verdict: the decision stands, but part of its argument does not.** A strict surface over an unchanged kernel is sound by Theorem F≡, and I found no case where it accepts more than the kernel. Three reasons given for it should be corrected (D-1 to D-3). None of them reverses the choice, because the reason that is left is enough: the user sees one bracketing, and the kernel term holds the same kind of cells either way.

## 1. The comparison table

**The first row is right, but for another reason (D-1).** §10.2 says that Pb(p, f ; (g ; q)) and Pb(p, (f ; g) ; q) are one object because the elaborator puts the index in normal form (Lemma N). Lemma N is about the index Θ, a closed context that mentions only its own variables (`surface-faithfulness.md` §1.1). Here Θ is the cospan in both cases. What is rebracketed is an arrow of the diagram θ, and §1.1 says that θ "needs no change".
- What makes the two one object is that ≈ is a congruence for every former. That holds in every dimension, so "through dimension 4" is not a limit for this example.
- The elaborated term then contains the map e between the two kernel objects, as F≡ (1) says ("the actions of formers along such cells"). It is not "over nf Θ".
- A normal form of θ, computed once where the object is written, would not do instead. θ has parameters, and normal forms are not stable under substitution. A lemma stated at Pb(p, f ; q) and used at f := f₁ ; f₂ gives Pb(p, (f₁ ; f₂) ; q), which is not normal. The checker shows this: the instance is accepted at that object and refused at Pb(p, f₁ ; (f₂ ; q)).

So the plan for S73, "putting nf Θ into the checker", does not close vignette 215 by itself. What is needed is to insert e, or to normalise again after every substitution. e can be written today: `liftS` with the two legs and the rebracketed cell, one inserted coherence. The checker accepts it, and x ; e.

**The third row is not a difference between the options (D-2).** The table says that twice((f ; g) ; h) ≡ twice(f ; (g ; h)) needs a cell under insertion, and is `refl` under strictness.
- In the checker's strict mode `refl` is accepted, and the report says "1 coherence head inserted". So the strict surface is implemented here by insertion.
- Without that mode `refl` is refused. That is because the older inserter does not try a congruence at this place. An inserter that uses the cells of `surface-producers.md` §6 at every mismatch accepts `refl` too.
- What does differ is what the user sees: one object or two, and goals with or without the cells.

**"What it needs" and "costs nothing" (D-3).** The row lists Lemma N and the normal form for strictness, and "the same inserter" for insertion. The text below it says that strictness "costs nothing that insertion does not already pay". Both can't hold. Strictness also pays for Lemma N, for the rule about legs in §1.2, and for the comparison of types up to ≈. These costs look small, but they should be named.

**Two things that the table leaves out.**
- *Legs.* If one proof uses the legs of one limit in two writings of its index, the two legs differ by a cell that the user can meet (§1.2). So "nothing is shown" has an exception. It needs an index with a cell of dimension 3 or more.
- *Neither first-row entry is built.* The checker refuses x at the rebracketed object in both modes (vignette 215, LIMIT). Strictness is also a switch in the checker, `-- kcheck: surface`, which is off by default and on in 3 vignettes. The spec says "with no switch" (D-4).

## 2. Does re-checking with sharing fit the objection of 2026-11-22?

**It answers half of it.** Anthony's words have two parts: that a conservative extension can be shown to be conservative once and for all, and that forcing everything through the kernel would be slow and use much memory.
- *Cost.* Sharing answers this if the elaborated terms stay small. The PR gives no measurement for a strict surface. A first one: vignettes 214 and 215, 91 items whose point is inserted cells, take 0.18 s together. That is good evidence for small files, and no evidence for large ones.
- *Trust by a theorem.* The PR keeps re-checking for another reason: it catches faults of the elaborator, which F≡ does not cover. That is a good reason. But "nothing extra is checked" compares strictness with insertion, while the objection compares checking with not checking.
- "Trusting the theorem without the check would also be sound" is too strong. F≡ is argued and read, its pure part rests on inputs that are argued on paper, and Rocq has the word fragment. Say "if F≡ holds, and for a correct elaborator".

`stated-preferences.md` should record this as the project's choice on evidence, and not as an answer to the whole objection. Its words "settled by evidence, not by these words" for Q0.3 already do that. The S62 row should say the same.

## 3. Dimension 5

**The fallback is sound.** A derivation in T_≈ compares indexes literally, apart from the normal form. So F≡ (1) applies to an index without a literal member, and gives a kernel index with comparison cells in its boundaries.

**It is what insertion does.** Under insertion the same index has the same mismatch in its boundary, and the same cell has to go in. Two such indexes give two objects and a map in both options. So dimension 5 is not a cost of strictness. It is where strictness stops giving more than insertion.

**Two points to settle in the text (D-5).**
- *Which indexes fall back must not depend on how they are written.* Having a literal member is a property of the ≈-class, so on paper all indexes of a class fall back or none does. The elaborator, however, starts its search from a member that Lemma N_J makes from the index as written. If it gives up after a bound, one index of a class can be normalised and an equivalent one not. The bound has to be on something that depends only on the class, such as its values, or the search has to follow the criterion to its end.
- *The map between the two limits* is given for a change from Θ to nf Θ. Here there is no nf Θ. Its existence should be argued from F≡ (2), which joins the two elaborations by cells of type ≡.

## 4. Does the kernel stay free of new equalities?

**Yes.** The PR changes no rule and no code of the kernel. Every conversion becomes a cell of type ≡ or the action of a former along one, and the checker checks the term. In the runs above each accepted conversion reports the coherence that it inserted. (coh-β) stays a cell, and ≈ has no clause for it.

One duty remains with the surface, and `trust-policy.md` §4.4 names it: the elaborated *statement* must be the one that the user meant. With one displayed object for several kernel objects this matters more, so a way to show the elaborated statement is needed.

## Findings

All are for "Settle what the surface may identify", as row S190.

| ID | What to change |
|---|---|
| D-1 | §10.2, `surface-producers.md` §6 and S73: the pullback example rests on congruence, with e in the kernel term, and not on Lemma N. Build e, not only nf Θ |
| D-2 | The `refl` row: not a difference between the options |
| D-3 | "Costs nothing": name what strictness needs in addition. State the condition on "sound without the check", and complete the S62 row |
| D-4 | The checker's strict mode is opt-in, against the spec: make it the default, or say that the pragma is there until the surface is built |
| D-5 | Dimension 5: a search whose result depends only on the class, and the map between two limits without nf Θ |
