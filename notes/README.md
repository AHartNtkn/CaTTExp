# Notes: what is live, and where to find it

The notes in this folder are **live**: the spec, a proof we rely on, the checker, the Rocq port or an open ledger row still needs them. Everything else is in [`archive/`](archive/README.md), with one line saying what replaced it or why we don't use it. The current rules themselves are in [`../spec/`](../spec/README.md).

Section numbers of the kernel sheet are the present ones in the chapters and in the notes. In `reviews/`, `archive/`, `conjectures/` and `closed-issues.md` they are those of the day the text was written. Since 2026-12-23, multimaps are §5 (they were §8), Core, (img) and (cells) are §8 (they were in §6), the data `grpd_k`, `ps` and `mix` and (prod) are in §6 (they were in §4 and §8), and opaque definitions are in §10 (they were §5).

Names of rules: since 2026-12-28 the sheet has one contraction rule (con) with (con-β). Its cases are called (ind) at (≡), (unit) at (lift) and (nat) at (mor). Notes written before use (coh′) and (coh-β) for the general coherence rule over a set C of contracted cells, which is derived now (sheet §11). "The two cases of SC" are now named instances of one condition, exactly one cell (sheet §2).

## Start here

- [open-issues.md](open-issues.md): the ledger of open items, each with its owner. Closed rows move to [closed-issues.md](closed-issues.md).
- [conventions.md](conventions.md): composition order, Gray tensor, lax and oplax. This file wins over any other note.
- [stated-preferences.md](stated-preferences.md): Anthony's exact words on the design, with dates, conditions and the design in place; which decisions stand, which lapsed, and what rests on them (P1–P14 are in its §3).
- [spec-status.md](spec-status.md): for each chapter of the spec, what is proved, machine-checked, read or open, and where the arguments are.
- [spec-chapter-9-details.md](spec-chapter-9-details.md): the proofs, conditions and counterexamples behind chapter 9 of the spec, h-levels to lax functors.
- [surface-options.md](surface-options.md): the options that were compared for each question about the surface language; the answers are in `spec/10-surface.md`.
- [kernel-design-history.md](kernel-design-history.md): two cases from which the principles of `spec/00-principles.md` §0.7 were learned.
- [design-decisions.md](design-decisions.md): the main design choices and the evidence for each.
- [walkthrough-progress.md](walkthrough-progress.md): how far the spec walkthrough has got, with the questions raised.

## Fibrations and descent: one path

Read in this order. The first five are the present rules and what follows from them. The rest are earlier forms and steps, kept because `spec/`, `kernel-soundness.md` or a proof cites them.

1. [fibrations-by-lifts.md](fibrations-by-lifts.md): **Fib(X)** in the form before "ℓ is cocartesian" (now `fib-by-a-cocartesian-arrow.md`, equivalent): α, o, a lift ℓ : pr → α with c, and Inv(P) of the whole map of objects; maps of fibrations ("ℓ ▹ h is a lift"); the three tests, base change, composites (S113; read).
2. [fibrations-from-cells.md](fibrations-from-cells.md): with (lift) at cells of cones, which has the corrected definition at sources N ×_P X: 1_X, commas, free fibrations, base changes and cocone families are fibrations; **Yoneda** (S113, S114; read).
3. [fib-two-forms-agree.md](fib-two-forms-agree.md): Fib(X) by lifts agrees with the older form by an algebra, so the proofs written for that form carry over (S113; read).
4. [descent-is-effectivity.md](descent-is-effectivity.md): **the reference for descent.** One rule, (effective) for cocartesian families at ≡ and at →. (universal) follows from last structures (§§1–2), (DESC-maps) follows (§4), and the cartesian sign follows (§5) (S115, S109; read).
- [descent-two-sides-judged.md](descent-two-sides-judged.md): whether (effective) should be stated for both sides of ⊗, by standard 14: yes, and with it the extended carrier X.N; both are on the sheet
5. [descent-one-rule.md](descent-one-rule.md): the sheet text: (effective) with the plain pushout P(h) and two clauses at both types. That the arrows e → h(e) are lifts is derived (§2; read).
6. [descent-and-what-it-gives.md](descent-and-what-it-gives.md): what descent gives: encode–decode, homs of glued objects, ΩS¹ ≃ ℤ, disjoint and stable coproducts, sets, effective quotients, universality, (COLL′) (E28, S108; checked except §5).
7. [yoneda-kan-and-quotients.md](yoneda-kan-and-quotients.md): Yoneda in its first form, left Kan extension along any f, and quotients (§§2–3 checked).
8. [directed-classifier.md](directed-classifier.md): from a family of ω-categories, the object whose homs are the functors between the fibres, and what it classifies, against the present rules (E28; checked).
9. [equivalences-without-directed-descent.md](equivalences-without-directed-descent.md): full faithfulness and maps of fibrations tested on objects, and which wanted rows still need directed descent (S115, S109; read).

- [iterated-spans-and-morita.md](iterated-spans-and-morita.md): iterated spans Span_n(C) and higher Morita categories Mor_n(S) by iterating Theorem C through Theorem F, with homs Span_{n−1}(C/x×y) and Mor_{n−1}(BMod); duals at the first level (S125, D32, D33; unread).
- [inert-maps-and-directed-attachments.md](inert-maps-and-directed-attachments.md): inert (discrete Conduché) maps by two Inv entries; the homs of any object with arrows attached; **directed attachments add no invertible cells** (in the kernel for every numeral dimension); generation; what chapters 2, 8, 9, 10 of arXiv:2612.47110 give us (S196, S197; unread).
- [objects-from-homs.md](objects-from-homs.md): a sub-object with chosen arrows, or with any monic family of homs, is derived (Theorems A, A′, A_k); relations, spans for every (∞,1)-category with pullbacks, bimodules; the realisation of a Segal family of groupoids has the right homs (Theorem B); homs that are ω-categories are open (S125 D; read).
- [segal-families-by-modules.md](segal-families-by-modules.md): a Segal family X of ω-categories with a groupoid of objects gives an object with homs X₁(x, y) (Theorem C), by the Yoneda lemma for its modules and Theorem A; X is its nerve (Theorem D); the nerve is fully faithful, so the object is the realisation, and stabilisation holds on maps (§4a); no realisation is used; three points on the Gray coend of objects-from-homs.md §4.5. Read twice, except §4a.

- [truncated-families-glue.md](truncated-families-glue.md): (DESC-tr) is derived (Theorem 4), and gluing preserves truncation, over every base at ≡ and over the cylinder (S108; unread).

- [shape-form-metatheory.md](shape-form-metatheory.md): Theorem S and the Theorem R, T5 and canonicity rows for (pairs), the shape form of arrows into a limit; they apply once the sheet adopts it (read).

*Earlier forms and steps, kept for their citations.* Each opens with a line that names what replaced it.
- [universality-from-last-structures.md](universality-from-last-structures.md): (universal) at ≡ from last structures with an entry N ×_P X. It is row 1 of `descent-is-effectivity.md` §0 (S115; read).
- [universal-from-descent.md](universal-from-descent.md): (universal) at → from (DESC) and (DESC-maps) by one encode–decode; Lemma 2 step 1 is the proof of (lax-sq), S113 (read).
- [second-variance-from-the-first.md](second-variance-from-the-first.md): the cartesian sign through a classifier for contravariant families. Replaced by `descent-is-effectivity.md` §5 (read).
- [descent-comparison-form.md](descent-comparison-form.md): descent as (universal) and (effective) at →, with (DESC-maps) proved in §3. Its §1a terms are cited by the sheet (S109; checked).
- [descent-forms-translation.md](descent-forms-translation.md): the forms with (DESC), (DESC-maps) and with (universal), (effective) translate into each other, so soundness, Theorem R and canonicity carry over (S109; §§1, 3 read).
- [fib-by-a-cocartesian-arrow.md](fib-by-a-cocartesian-arrow.md): the definition of a family in `conjectures/answered/descent-by-lifting-2026-12-23.md` compared with Fib(X): the same notion, and a shorter form of both, in which the last entry says that ℓ is cocartesian and maps of fibrations need no base data (read; **on the sheet**, §7; contexts checked in Rocq).
- [fibrations-by-lifts-sheet-text.md](fibrations-by-lifts-sheet-text.md): every place that used ρ, min, i, a or u of a fibration, with the replacement text; Lemma N.
- [fib-as-adjunction.md](fib-as-adjunction.md): the counterexamples to the earlier forms of Fib(X), and u from ℓ and c.
- [descent-from-algebras.md](descent-from-algebras.md): transport and descent from algebras on the lax comma, the older Fib(X) with Inv(α·ρ); (tr-lift), (tr-comp), DJ-* (S108).
- [cocart-as-comma-algebras.md](cocart-as-comma-algebras.md): cocartesian fibrations as the algebras of the lax comma, with the literature (Gepner–Heine, Loubaton); the lax adjunction at ω.
- [descent-finite-colimits.md](descent-finite-colimits.md): descent over every finite colimit from the rule at the two shapes; Lemma E (an equivalence over the base is a map of fibrations) and Lemma S.
- [alpha-lift-cocartesian.md](alpha-lift-cocartesian.md): N3, the α-lift is cocartesian at every level, for the older Fib(X). With lifts it is the entry j.
- [collage-equivalence-new-kernel.md](collage-equivalence-new-kernel.md): N2, (COLL′), and (Ends) in §6.
- [universality-carry-over.md](universality-carry-over.md): what of the universality kernel K survived the change of fibrations, through inputs N1–N3.
- [universality-new-kernel.md](universality-new-kernel.md): (U1), (C2) and (U) from the two descent operations, and which wanted results need which. (C2) is now Corollary 3 of `descent-is-effectivity.md`.
- [connections-from-descent.md](connections-from-descent.md): why descent does not seem to give the connections of ⟦D¹⟧. Replaced by (lift) at cells (S113).

## The kernel and its core rules

- [two-tier-redecisions.md](two-tier-redecisions.md): the decisions that changed when two-tier L became the kernel.
- [pseudo-vs-gray.md](pseudo-vs-gray.md): the Gray-style coherence rule, its soundness theorems, and how it handles the main constructions.
- [lax-sc-completeness.md](lax-sc-completeness.md): the lax side condition accepts everything the weak model has.
- [strict-equals-weak-steiner.md](strict-equals-weak-steiner.md): **why the coherence rule may be tested in a strict object**: strict and weak free objects agree on finite loop-free Steiner complexes, Gray tensors of shapes are strict, and the layer posets for relative coherence, all with proofs, because two published proofs we cited use false lemmas ([read](reviews/strict-equals-weak-steiner-reading-2026-12-30.md)).
- [pasting-shapes-from-moduli-paper.md](pasting-shapes-from-moduli-paper.md): what the pasting chapters of arXiv:2612.47110 give our system, and why the coherence rule keeps its class of shapes.
- [one-lifting-rule.md](one-lifting-rule.md): one lifting schema with a row per former, in place of about twelve universal-property rules; why Mimram's contractible types do not transfer.
- [eq-pt-derivation.md](eq-pt-derivation.md): (EQ-pt) is derived from the other rules, for every W (checked twice); it is no longer a kernel rule.
- [`connection-marks.md`](connection-marks.md): the marks mix(I \| I) of min and max derived, with (GLB-Σ) on both sides (S90(o); unchecked).
- [`primitive-rules.md`](primitive-rules.md): every rule still primitive in the kernel, each with a derivation, a model, or "unknown"; (GLB) on the left and (A1) derived (E32; unchecked).
- `g-abs-uses.md`: every use of (G-abs), and what can replace it: a lemma on monic maps to a groupoid, or one mark rule (unchecked).
- [`without-fibration-types.md`](without-fibration-types.md): which derived rules survive the removal of the fibration types, which are open, and a model that shows which need a test at points (E28; unchecked).
- [`core-and-points-operations.md`](core-and-points-operations.md): two finite operations, (susp) and (eq), that give back the core as a groupoid, (EQ-pt), (INV-pt) and most of (T-hom-pt) without fibrations (E28; proposals, unchecked).
- [`pushout-homs-operation.md`](pushout-homs-operation.md): the operation (coll) for homs of a pushout along a cosieve, and why (susp), (J-hom) and (arr-loc) are not rules (unchecked).
- [`groupoid-on-the-left.md`](groupoid-on-the-left.md): K ⊗ W ≃ K × W for a groupoid K on the left, from the groupoid datum, conj and (C1′) alone ([read](reviews/groupoid-on-the-left-check-2026-12-23.md)).
- [`gen-from-cells.md`](gen-from-cells.md): (gen) holds at every cellular object, with no descent; not derived for a variable or a limit; no countermodel (unchecked).
- [`wanted-rows-derivations.md`](wanted-rows-derivations.md): the remaining wanted results, each with a derivation or a named obstruction: recursion on ℕ, adjoints from universal arrows, n-categories by homs, finite sets, BAut(F), the (∞,k)-core (E28, unchecked).
- [`recursive-families-and-sequential-colimits.md`](recursive-families-and-sequential-colimits.md): families by recursion over any inductive index, rose trees, and sequential colimits with their families and homs (S108, read).
- [`standard-results-written-out.md`](standard-results-written-out.md): adjunctions as equivalences of commas, uniqueness, composition, mates, limits in an object, induction, homs of a localisation, functors into groupoids as colimits of representables (S106′, read).
- [`smallest-type-theory-comparison.md`](smallest-type-theory-comparison.md): the researchers' answer on the smallest kernel, compared with ours role by role; what we can take from it (S112, S115; §§3.1, 3.2 unread).
- [`monads-and-fractions.md`](monads-and-fractions.md): a coherent monad as its Kleisli object, algebras, monadicity, and homs of a localisation by fractions (E28, checked).
- [`wanted-rows-by-the-single-rule.md`](wanted-rows-by-the-single-rule.md): every wanted result that uses descent, checked against the one rule that is left; none needs more (S115, read).
- [`one-comparison-principle.md`](one-comparison-principle.md): the comparison rules with and without (cells), "a map is an equivalence if it is one on cells of every dimension". (cells) can replace (gen), and (full) becomes a theorem from it and (img) (S109, unchecked).
- [`wanted-results-additions.md`](wanted-results-additions.md): rows proposed for `wanted-results.md`: adjunctions, monads, lax colimits, small families, localisations, each with an answer, and the corrected statements with proofs (S106; checked).
- [`derive-connections.md`](derive-connections.md): the marks of min and max derived without (CONN) and without (GLB) (E32; unchecked).
- `g-abs-one-type-fibres.md`: a model where (G-abs) fails for a family of 1-types over ℕ and the other rules hold (unchecked).
- [eq-pt-derivability.md](eq-pt-derivability.md): can (EQ-pt) be derived? Answered yes by `eq-pt-derivation.md`. Earlier: Checked: it is equivalent to the lifting condition (CF-1) for the map in question, and a counterexample reproduces itself on an explicit limit.
- [collage-rule.md](collage-rule.md): objects over an arrow are their fibres and crossing arrows (COLL), and what (EQ-pt) gives; both are lemmas of the kernel. Also the groupoid core's rules without SUB (§8), and dependent products along fibrations (EXP, §6).
- [inner-gap-without-globes.md](inner-gap-without-globes.md): cells in a `grpd_k` object are invertible at every slot, by induction through homs and without the family of all globes (unchecked).
- [former-certificates.md](former-certificates.md): certificates that conclude `cocart` and `cart` (base change, groupoids, commas, equivalences), and closure of `dist` and `cc` (§8, unchecked).
- [property-certificates.md](property-certificates.md): how a scheme is certified as a property, with the certificate for `cocart`.
- [parametricity-axiom.md](parametricity-axiom.md): Lord's parametricity axiom compared with the kernel, and a candidate induction rule for scheme instances.
- [pasting-moduli-gray-products.md](pasting-moduli-gray-products.md): "The Moduli of Pasting Diagrams" (arXiv:2612.47110), its part on suspension, duality and Gray products, compared with the kernel: no rule to add (S191).
- [cayley-and-contraction.md](cayley-and-contraction.md): Aberlé's *Coherence from Cayley* compared with the kernel: composition of maps and its laws follow from (con) at (mor), and the question whether all equations of (coh) follow, which the next notes answer (S162; §§2.2, 2.3 and 4 read, §2.1 machine-checked).
- [associativity-from-connection.md](associativity-from-connection.md): every equation t ≡ u of (coh) follows from its operation case, identities and unit laws, with the other rules (§4h, by hand, read; §7: associativity of substitution for maps with one input is checked; §8: for several inputs, by hand, read); before that, the reductions to a pasting law and to one hom of the walking arrow (S162).
- [which-rule-carries-associativity.md](which-rule-carries-associativity.md): neither the equations of (coh) nor the clause that lifts are no data has to be assumed; the text of (coh) should stay for its uniformity (S162; §3 read).
- [s-forall-nat-draft.md](s-forall-nat-draft.md): draft of the naturality rule for scheme instances, and the decision to state it as (CYL-ind).
- [surface-faithfulness.md](surface-faithfulness.md): **what the surface may identify, and why it adds nothing to the kernel**: the one statement, its proof outline, all inputs with reader and status, and what is open (S66).
- [cylinder-contraction.md](cylinder-contraction.md): the cylinder over any finite index is contracted inside the kernel, for (G) at Desc^μ (S66; argued, checked except §3.1).
- [coh1-and-clock.md](coh1-and-clock.md): (S-coh₁) and `clock` derived from certificates and (CYL-ind) (E32; argued, unchecked).
- [dj-from-transport.md](dj-from-transport.md): directed J at every level from (tr-lift) and (tr-cc), without coinduction on homs (S95, S58; checked, with Lemma N).
- [sheet-as-one-design.md](sheet-as-one-design.md): the sheet read as one design: three kinds of rule, what is a case of what, and the excuse for each exception
- [morphisms-by-contraction.md](morphisms-by-contraction.md): (nat) in the form of the coherence rule, so that the type of a morphism needs no program (argued, read)
- [naturality-independence.md](naturality-independence.md): does (nat) follow from the other rules? Not for unknown terms (a model), yes instance by instance (sketch), and one line of it is enough. §§1, 2 read
- [naturality-from-bodies.md](naturality-from-bodies.md): every term with a visible body is natural, proved by a translation into relations; what would be lost if (nat) were a derived scheme. Read; its last point, B-7, is settled
- [three-simplifications.md](three-simplifications.md): from an outside report: a coherence for every type with exactly one cell in 𝔉(Δ), one contraction rule beside (coh) over ⊢ct, and (prod) at no factors and at two, on the sheet since 2026-12-28 as the current choice; what it costs in Rocq and in the checker (S149; read)
- [one-contraction-rule.md](one-contraction-rule.md): can (coh′) at cells of type ≡, (nat) and (unit) be one rule? A form beside (coh) over ⊢ct is on the sheet (S149). The pure form was not adopted, because it is path induction and not a coherence rule; with two false closures and examples (§§3 and 4 read)
- [signature-places.md](signature-places.md): one condition for signatures and (nat): first entries end in a carrier, last entries start from one; no displayed base; the groupoid core without an exception, from descent. Read: [§§2, 3](reviews/signature-places-check-2026-12-23.md); [§1 against every signature in use](reviews/signature-places-uses-check-2026-12-23.md); [sources that are tensors, and the displayed type in (arrow)](reviews/tensor-sources-and-arrow-display-check-2026-12-23.md)
- [extension-by-comma.md](extension-by-comma.md): the extended carrier X.N as a lax pullback N ↓ X along any map, with no condition that N → P is a fibration; function objects along exponentiable functors as full images (S126; §§1, 2 read and on the sheet; §3 read, given Theorem 7 of literature-rows-written-out.md)
- [groupoids-without-directed-descent.md](groupoids-without-directed-descent.md): pushouts of groupoids, ℕ, effective quotients and BAut(F) are groupoids by descent at ≡, without the core; the recount of the wanted results that need descent at →. Read
- [k-core-by-classifier.md](k-core-by-classifier.md): the (∞,k)-core for k ≥ 2 from Core, (cells), (img) and the classifier of a family, so that no last signature needs the `grpd_k` clause for k ≥ 2 (read); and why the form over a base cannot stand in a last signature (§4.1)
- [tensor-as-lift.md](tensor-as-lift.md): (tensor) is the disk case of (lift) for several disks, so it need not be a rule of its own (§2 read)
- [tensor-of-first-structures.md](tensor-of-first-structures.md): the tensor of two first structures given by cells is one, with an entry for each pair of entries; BN ⊗ BN is the directed torus (S191; read, holds: `reviews/gray-localisations-and-tensors-reading-2026-12-30.md`)
- [three-researcher-notes-judged.md](three-researcher-notes-judged.md): three researcher notes against the present rules: the table of places for signatures, the free arrow in place of (shape) and (tensor), and a family as a chosen cocartesian arrow over every arrow (all read, all on the sheet)
- [smaller-premises.md](smaller-premises.md): a researcher's note derives several rules from fewer instances; which of that belongs on the sheet, and which is a tool for proofs (judgment, correctness being checked)
- [cells-and-ghost-disks.md](cells-and-ghost-disks.md): (cells) does not follow from the other rules, by a model with marked cells (§2.7, read); weaker models; the last clause of (effective) and (universal) follow from each other (S109)
- [cells-of-structures.md](cells-of-structures.md): the lax square (S113): a model without it, and (lift) and (unit) at arrows into a limit as the repair, now in the spec. Design review: [reviews/cells-of-structures-design-check-2026-12-23.md](reviews/cells-of-structures-design-check-2026-12-23.md)
- [invertible-cells-by-coherence.md](invertible-cells-by-coherence.md): one coherence rule over contexts with invertible cells, in place of refl, ind, comp, path and the witnesses; first pass over the rest of the kernel (S105; argued, unchecked; examples run by `tools/contractible-contexts/`).
- [pointwise-kan-extension.md](pointwise-kan-extension.md): the pointwise formula for Kan extensions into an object, for every target: a marked colimit, which is a last structure; and that a family representable at each object is representable (S114, read once, waits on S113).
- [wanted-results.md](wanted-results.md): **the results we want to prove, each with the rules its proof uses, the proof and its reader; and the same table by rule** (S106).
- [wanted-results-literature.md](wanted-results-literature.md): **a second list of wanted results, from textbooks, papers and libraries**, written before reading the kernel: 183 rows with sources, and the closest universe-free forms (S125).
- [wanted-results-literature-compared.md](wanted-results-literature-compared.md): each of those rows against the kernel, and the rows that use something that was given up (S125, unread).
- [literature-rows-written-out.md](literature-rows-written-out.md): the free ω-equivalence as a first structure with finitely many entries, lax functors out of any category, a category from its sets of arrows, Quillen's Theorems A and B (S125, unread).
- [joined-cells-and-orientals.md](joined-cells-and-orientals.md): any two parallel cells of the free ω-equivalence are merely joined; the orientals as one family over Δ, and one classifier of normalised lax functors for targets of every dimension (S125, unread)
- [remaining-literature-rows.md](remaining-literature-rows.md): the literature rows that were unknown and unowned: adjoint functor theorem, normalisation, composition of lax functors, finality, Karoubi envelope, centres, and what stops the others (S125; §§1 and 5 [read](reviews/remaining-literature-rows-check-1-and-5-2026-12-23.md), and so is [the rest](reviews/remaining-literature-rows-check-2026-12-23.md))
- [stable-dold-kan.md](stable-dold-kan.md): simplicial objects of a stable category are its filtered objects, for all dimensions at once (S125, [read](reviews/stable-dold-kan-check-2026-12-23.md))
- [sketched-rows-written-out.md](sketched-rows-written-out.md): proofs for rows of the literature list that were sketches: ends and modules, Kan extension, reflections and factorisations, stable categories, t-structures, the long exact sequence, duals, mates, weighted limits and monads in a 2-category, coherence for monoidal categories, M-types, structures up to isomorphism (S125; §§1 to 19 are read, [first](reviews/sketched-rows-check-2026-12-23.md), [second](reviews/sketched-rows-check-2-2026-12-23.md), [third](reviews/sketched-rows-13-15-check-2026-12-23.md), [fourth](reviews/sketched-rows-16-17-check-2026-12-23.md) and [fifth](reviews/sketched-rows-check-3-2026-12-23.md) reading)
- [truth-values-without-a-universe.md](truth-values-without-a-universe.md): when 0 ≢ 1 in the Cauchy reals, and families of propositions over first structures, without a universe: a reading of the researcher's answer, the same question for categories with colimits, and what a countermodel must avoid (S125-R; read)
- [taylor-coalgebras-and-truth-values.md](taylor-coalgebras-and-truth-values.md): Paul Taylor's well-founded coalgebras applied to 0 ≢ 1 in the reals: what is missing is a greatest extensional well-founded coalgebra, and his axiom does not give it (S125-R; unread)
- [strictification-without-a-universe.md](strictification-without-a-universe.md): one given bicategory is presented by a strict 2-category, and one given tricategory by a Gray-category, with a direct proof (C6, C17; S125; read)
- [what-the-rows-rest-on.md](what-the-rows-rest-on.md): for each of the 163 derived rows the rules and shared lemmas its proof uses, the lemmas and assumptions by number of rows, and what the Rocq and checker threads should encode first (S125, read; computed by `tools/row_dependencies.py`).
- [last-literature-rows.md](last-literature-rows.md): the homs of the free adjunction, the enriched Yoneda lemma, the Karoubi envelope for every n, and associativity of the join (S125, read)
- [opposites-and-stabilisation.md](opposites-and-stabilisation.md): the object with the cells of dimension k reversed, and the unique delooping of a k-tuply monoidal n-category for k ≥ n + 2 (S125, unread)
- [rules-from-wanted-results.md](rules-from-wanted-results.md): **the smallest rule set chosen from the wanted results, and every item of the sheet that it does not have**: derivable, unneeded, or needed for a named result (S109; unchecked).
- [what-could-still-go.md](what-could-still-go.md): an audit of the sheet after the changes of 2026-12-23: (A1) is a case of (shape), the core needs no nested sources, one groupoid datum, and descent as two comparisons (S109; unchecked).
- [img-is-independent.md](img-is-independent.md): (img) does not follow from the other rules: in the ω-categories where idempotents split all of them hold, and a full image gains the retracts of its objects (S109; unread).
- [localisation-of-families.md](localisation-of-families.md): localising a family at arrows not indexed by a groupoid (Proposition B′, K2′) holds with the present rules, through (C2)⁻ and so descent at → (S115; read, corrections L-1 and L-2 made).
- [groupoid-on-the-right.md](groupoid-on-the-right.md): **a groupoid on the right commutes with everything**: D¹ ⊗ U ≃ D¹ × U, and cells into a groupoid are constant in every slot, derived from gluing, (gen), (img) and (C1′), with no test at points (S106; checked).
- [product-comparison.md](product-comparison.md): **(C1′), that a product is a tensor with its mixed cells inverted, is independent of the other rules**, but the case A × D¹, which natural transformations use, is a theorem; what is lost without the rule (S106, S109; checked).
- [wanted-rows-second-batch.md](wanted-rows-second-batch.md): **one-object categories BM, coverings, the connected–truncated factorisation, opposite categories as objects**, Freudenthal and πₙ(Sⁿ) ≃ ℤ, derived (S106; checked).
- [blakers-massey-and-pi4.md](blakers-massey-and-pi4.md): **Blakers–Massey for any stable factorisation, π₄(S³) ≃ ℤ/2, and stabilisation for groupoids,** from descent at ≡ and first structures, without a universe; the rows of S125 that stay unknown (read).
- [filtered-colimits-finality-lax-adjoints.md](filtered-colimits-finality-lax-adjoints.md): filtered colimits commute with finite limits, finality for lax and marked colimits, adjoints of lax transformations, recognition of n-fold loop objects; what is left of S125 item H (read: [first check](reviews/filtered-colimits-finality-lax-adjoints-check-2026-12-23.md), [second check](reviews/k-theory-additivity-and-repairs-check-2026-12-23.md), [third check](reviews/mates-as-an-equivalence-check-2026-12-23.md), [fourth check](reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md)).
- [k-theory-additivity.md](k-theory-additivity.md): additivity and localisation in K-theory of stable and Waldhausen categories, with Span(C) as an object and Span as a functor (S125; read, last [here](reviews/waldhausen-additivity-check-2026-12-23.md)).
- [fibrewise-tensor.md](fibrewise-tensor.md): the family with fibres U_s ⊗ V_s′ for two families over bases whose homs are groupoids, and the pullback of a tensor along one factor; closes N-1 of Theorem 14 (S125, [read](reviews/fibrewise-tensor-check-2026-12-23.md)).
- [gray-tensor-is-rigid.md](gray-tensor-is-rigid.md): the Gray tensor on the category of small ω-categories has no natural endomorphism but the identity, so its coherent monoidal structure exists and is unique, without a pentagon to check (S139; checked).
- [gray-tensor-and-localisations.md](gray-tensor-and-localisations.md): Campion's Theorem 3.14 on localisations that keep the Gray tensor is false as stated; a counterexample, the right condition, and a proof of his Corollary 3.15, which is what our notes use (S191; read, holds: `reviews/gray-localisations-and-tensors-reading-2026-12-30.md`)
- [objects-from-their-squares.md](objects-from-their-squares.md): the squares functor is fully faithful, with its image (double categories with companions) and its universal property; the nerve is fully faithful, so L_X of segal-families-by-modules.md is the Gray coend (S125, row D34, read).
- [opetopic-structures-are-algebras.md](opetopic-structures-are-algebras.md): in spaces, a fibrant opetopic structure over a polynomial monad is an algebra of it, and category-like ones are Segal spaces; what is left for the kernel (S125, row H3, read).
- [tannaka-reconstruction.md](tannaka-reconstruction.md): an abelian category with an exact faithful functor to finite dimensional spaces is the category of comodules of a coalgebra, and the monoidal form (S125, row E22, read).
- [en-algebras-and-additivity.md](en-algebras-and-additivity.md): E_n-algebras by nested Segal conditions, additivity, and their equivalence with pointed (∞,n)-categories with one cell below n (S125, rows E14 and E15, read; the comparison with little cubes is open).
- [opetopic-types-in-the-kernel.md](opetopic-types-in-the-kernel.md): a category-like opetopic type with truncated homs gives a Segal family, by a recursion down the slices (S125, row H3, read).
- [free-operads-and-slices.md](free-operads-and-slices.md): free operads as sub-objects of categories of algebras; operads on X₀ over M are the algebras of the slice M/X₀, with no truncation; opetopic types from categories (S125, row H3, read).
- [opetopic-tower-of-a-category.md](opetopic-tower-of-a-category.md): all levels of the opetopic type of a category as one object over ℕ, by pulling its nerve back along a map from finite trees to Δ; operads as Segal families over trees (S125, row H3, read).
- [opetopic-types-without-truncation.md](opetopic-types-without-truncation.md): category-like opetopic types are Segal families, with no truncation; Whitehead's theorem for groupoids given by a list of cells; how Whitehead and Postnikov convergence relate (S125, row H3, read).
- [whitehead-and-cells.md](whitehead-and-cells.md): Whitehead's theorem without truncation does not follow from the rules with (cubes) as assumption 10 (ω-categories in the topos of parametrised spectra), and it and (cells) are independent of each other. Read. Since S137 assumption 10 is (fill), which gives both.
- [ad-hoc-primitives.md](ad-hoc-primitives.md): what is in the kernel because "no finite list can say it", because a list grew, or because another rule had to mention it, with what happens to each (S105).
- [full-by-image.md](full-by-image.md): full sub-objects as full images of a family of objects, an initial model with one operation of fixed arity, in place of FULL (S105; proposal, unchecked).
- [ind-without-marks.md](ind-without-marks.md): the induction rule for the cell type t ≡ u, for every form of its type, and which basic rules it needs (S101; argued, checked once).
- [cylinder-induction.md](cylinder-induction.md): (CYL-ind), its coherences (C1)–(C5) in every dimension, opaque definitions, the comparison of evidence, and the rules it makes derivable.
- [closed-binder-changes-under-binder.md](closed-binder-changes-under-binder.md): comparison cells for changes under a binder: body changes are (CYL-ind) over Γ, Δ followed by LIFT; changes of the bound telescope need a re-indexing rule.
- [chosen-cells.md](chosen-cells.md): every cell a rule chooses, and what relates it to other cells with the same boundary. Adding a rule adds a row.
- [contraction-without-display.md](contraction-without-display.md): the contraction of a context is found without search, from the highest dimension down, and its substitution is always typed (S105; argued, uniqueness proved in Rocq).
- [comparing-translations.md](comparing-translations.md): two maps of the kernel's terms that preserve typing agree up to ≡, when they agree at each head over the diagonal: one coherence of the general form for each head. For D applied twice (S116 (e)) and the images of S129. Argument level.
- [coherence-without-display.md](coherence-without-display.md): prepared text for coherences written as in CaTT, with contraction to a pasting context as a judgment (S105).
- [comparison-triangles.md](comparison-triangles.md): why two chosen comparisons need a triangle, and the repair.
- [conservativity-reduction.md](conservativity-reduction.md): surface conservativity for the kernel reduced to one coherence statement (GC). The check found (GC) and the word case false as stated; the repaired form (GC\*) is open. Restricting the relation to ≈ᵣ does not avoid it (check of 2026-12-22).
- [reviews/kernel-smuggling-review-2026-12-22.md](reviews/kernel-smuggling-review-2026-12-22.md): what got into the kernel without being needed or without being said, worst first, and what should stay (S92–S100).
- [lost-results-triage.md](lost-results-triage.md): the results lost with the fibration types, sorted, checked in [reviews/lost-results-triage-check-2026-12-23.md](reviews/lost-results-triage-check-2026-12-23.md); [lost-results-still-wanted.md](lost-results-still-wanted.md) proves again the ones first sorted as not wanted (S108).
- [primitive-audit.md](primitive-audit.md): which primitives a standard definition could replace; new formers are checked against its §4.
- [vestigial-review.md](vestigial-review.md): which design elements follow from the aims.
- [no-go-reexamined.md](no-go-reexamined.md): what the "cannot be removed" results really show, and × as ⊗ plus marks.
- [catt-aesthetic-audit.md](catt-aesthetic-audit.md): the kernel against CaTT's style, and closed binders (S79).
- [icatt-and-rice-rules.md](icatt-and-rice-rules.md): the rules of ICaTT and of Rice's strict theories, transcribed.
- [icatt-rec-admissibility.md](icatt-rec-admissibility.md): ICaTT's recursor is admissible without β/η.
- [desc-univ-from-rules.md](desc-univ-from-rules.md): Is (DESC-univ) derivable? C2 over ⟦D¹⟧ from the kernel's rules.
- [coll-ambient-homs.md](coll-ambient-homs.md): The fibred homs of a double comma, for the ambient (COLL): superseded by Lemma C.
- [full-image-and-core-draft.md](full-image-and-core-draft.md): Full sub-objects by the full image: draft of the sheet section and the chapter text.
- [higher-from-lemma-u.md](higher-from-lemma-u.md): (higher) from the first-or-last rule.
- [pointwise-structures.md](pointwise-structures.md): Pointwise structures on cotensors, and uniqueness at every level.

## Marks and invertibility

- [kernel-without-marks.md](kernel-without-marks.md): a type of invertible cells in place of every mark on cells, compared with evidence only and with a walking equivalence (S101; key lemmas in Rocq, the rest unchecked).
- [canonicity-without-marks.md](canonicity-without-marks.md): the gluing rows for that kernel: t ≡ u as paths, one row for (path) at every witness, (ind), the fibration types, and canonicity at closed c : a ≡ b (S101; argued, checked).
- [canonicity-one-coherence-rule.md](canonicity-one-coherence-rule.md): what the one coherence rule for invertible cells does to canonicity and to Lemma P. The rule needs a comparison cell (coh-β); ind is then one instance (S105; argued, unchecked; run by `tools/contractible-contexts/canonical.py`).
- [canonicity-without-marks-assembled.md](canonicity-without-marks-assembled.md): the canonicity theorem for that kernel with every input and its status (S104; not proved, Lemma P is open).
- [canonicity-new-kernel-assembled.md](canonicity-new-kernel-assembled.md): canonicity for the new kernel. §0 states the theorem with every input and its reading. It is read in full at argument level (S107).
- [structure-writings-agree.md](structure-writings-agree.md): two writings of one structure as index and arguments are joined by a canonical ≡, derived from (nat) and (unit) (S79; argued).
- [canonicity-algorithm.md](canonicity-algorithm.md): canonicity as an algorithm. It sorts the proof's steps into constructive and non-constructive, and gives an evaluator for coherences, ℕ, limits and function objects that returns a numeral and a kernel cell (S107; §2 read, with repairs B1–B5; the clauses are in `reviews/canonicity-algorithm-check-2026-12-23.md` §2). §8 is the program for closed points, `kcheck --canon`.
- [kernel-without-marks-rules.md](kernel-without-marks-rules.md): the draft of the spec change, now made: what each current rule becomes, fibration structures, (SLOT-coh), conservativity in both directions, and the surface (S101; unchecked).
- [gaps-and-invertible-cells.md](gaps-and-invertible-cells.md): the square □_t from primitive formers only, and moving an invertible cell from one gap to another by (path) and (ind) (S101; argued, unchecked).
- [kernel-sheet-without-marks.md](kernel-sheet-without-marks.md): the kernel sheet with and without marks, compared in size, and the points of the design that the sheet had to settle (S101).
- [marks-to-equiv.md](marks-to-equiv.md): the translation from the kernel with marks as it stands to the kernel with ≡: three theorems, and the open case of nested binders (S101; argued, checked once).
- [inverses-for-different-reasons.md](inverses-for-different-reasons.md): whether two inverses of one cell, found for different reasons, may be identified: a collapse if the reasons are, and a conservativity sketch if they are only hidden (S101, S66; unchecked).
- [kernel-without-marks-soundness.md](kernel-without-marks-soundness.md): soundness in both models and the gluing rows for that kernel, witness by witness (S101; unchecked).
- [kernel-without-marks-full-and-cores.md](kernel-without-marks-full-and-cores.md): FULL, Inv(Y), Map^cc and the cores in that kernel (S101, S93; unchecked).
- [invertibility-markings.md](invertibility-markings.md): the mark rules, their soundness, and pseudo as L plus marks.
- [marks-soundness.md](marks-soundness.md): soundness of the mark judgment in the weak model.
- [declared-marks-extension.md](declared-marks-extension.md): the rules for marks that a user declares, taken out of the kernel, with their soundness statement (S97).
- [fixed-marks-kernel.md](fixed-marks-kernel.md): the kernel with a fixed list of marks and one coinduction rule for fibrations, and user-declared marks as an extension (S97).
- [mark-schemes.md](mark-schemes.md): marks as coinductive schemes, and what is special about invertibility.
- [marking-alternatives.md](marking-alternatives.md): why invertibility is a judgment plus evidence, and why it has no finite certificates.
- [object-marks.md](object-marks.md): marks on objects (`grpd_k`, `trunc n`) and their closure rules.
- [uniform-marks.md](uniform-marks.md): which derived constructions need marks (§6), and the rule (OBJ-seg) (§9.5).
- [full-subobjects.md](full-subobjects.md): FULL-inv is not a marked limit; what (REC-core) needs.
- [full-any-mark.md](full-any-mark.md): FULL generalised to any mark.
- [detection-rules.md](detection-rules.md): what (GLB), (tr-cc) and (FIB-tr) assume, whether they are derivable, and whether the spec states what was proved (E32; argument level, unchecked).
- [globe-tests.md](globe-tests.md): testing invertibility on globes, as rules (GLB) and (GRPD-intro-rel).
- [groupoid-core.md](groupoid-core.md): the groupoid core by comprehension on cells (SUB).
- [grpd-datum.md](grpd-datum.md): `grpd_k` and `linv_p` as data over SUB's cores.
- [grpd-locality.md](grpd-locality.md): `grpd_k` as locality, and what that cannot remove.
- [trunc-definable.md](trunc-definable.md): `trunc n` defined by a filler datum.
- [object-mark-certificates.md](object-mark-certificates.md): property certificates for `grpd_k`, `linv_p`, `trunc n` and `mix` (S91; argument level, checked).
- [certificates-give-properties.md](certificates-give-properties.md): Certificates give properties: the general argument, for every mark on the fixed list.
- [components-test.md](components-test.md): Invertible components: a cell over any parameter is `inv` when its components are, for bounded targets.
- [displayed-fillers.md](displayed-fillers.md): Displayed fillers: kernel rules that choose nothing (S99).
- [gap-marks-and-one-judgment.md](gap-marks-and-one-judgment.md): E32 (5) and (7): gap marks as one `inv` square, and one `inv` judgment with evidence.
- [grpd-items-under-equiv.md](grpd-items-under-equiv.md): Three object-data items, restated for the kernel without marks (S101).
- [grpd-k-cotensor.md](grpd-k-cotensor.md): `grpd_k` as its cotensor datum, at every k (kernels K_A and K_B).
- [invertible-coherence-test-cases.md](invertible-coherence-test-cases.md): Test cases for a coherence rule over contexts with ≡-cells.
- [k-test-closure.md](k-test-closure.md): Closure of the k-test under pseudo colimits, from the (k − 1)-core.
- [object-marks-as-data.md](object-marks-as-data.md): Object marks out of the kernel: data only, no judgment.
- [s92-projection-rule.md](s92-projection-rule.md): S92: projections of evidence do not compute.
- [scheme-declarations.md](scheme-declarations.md): Which schemes may be declared.

## Coherence, naturality and contexts

- [relative-coherence.md](relative-coherence.md): relative coherence (RC), and what it gives for Gray contexts and naturality.
- [rc-generator.md](rc-generator.md): the program that produces RC terms.
- [dag-certificates.md](dag-certificates.md): certificates with sharing for very large terms.
- [parametricity.md](parametricity.md): naturality of every term in its variables.
- [specified-cones.md](specified-cones.md): specified cones, cocones and transfor shapes.
- [homotopy-polygraphs.md](homotopy-polygraphs.md): which polygraphs present the same strict and weak category.
- [hpol-obligations.md](hpol-obligations.md): what must be proved before the ⊢hpol fast path accepts anything.
- [layer-decomposition.md](layer-decomposition.md): One whiskered layer for each moving generator, in every index dimension.
- [lemma-l-all-dimensions.md](lemma-l-all-dimensions.md): Lemma (L) at every globe dimension: C2 for every second factor.
- [planar-order-of-gamma0.md](planar-order-of-gamma0.md): The order of Γ₀ for planar patterns.

## Limits, free objects and representability

- [limits-representables.md](limits-representables.md): the limit, colimit and representable rules and their sources.
- [limits-metatheory.md](limits-metatheory.md): limits over L, their metatheory, and the finite fibration test.
- [limits-free-soundness.md](limits-free-soundness.md): soundness of limits and free objects.
- [free-objects.md](free-objects.md): free ω-categories as objects.
- [free-objects-proofs.md](free-objects-proofs.md): the proofs behind the free-object rules.
- [binder-representability.md](binder-representability.md): BREP, the one universal-construction rule.
- [unified-engine.md](unified-engine.md): the shared principles behind marks and object formers; the open cocone case S37(e′).
- [brep-type-preservation.md](brep-type-preservation.md): type preservation of the translation of INIT into BREP.
- [brep-uni-y.md](brep-uni-y.md): the uniqueness cell uni_y built from BREP.
- [brep-compound-faces.md](brep-compound-faces.md): BREP at generators with compound faces.
- [opaque-definitions.md](opaque-definitions.md): opaque definitions without postulates.

## Closed structure (chapter 8)

- [closed-structure.md](closed-structure.md): the Gray biclosed rules and their source (F.7.4), and dualities.
- [internal-hom.md](internal-hom.md): lax and pseudo homs, and the Gray tensor of contexts.
- [one-sort-closed-structure.md](one-sort-closed-structure.md): why chapter 8 has one sort.
- [chapter8-brep.md](chapter8-brep.md): chapter 8 read as BREP over the multimap judgment.
- [residuals-unary.md](residuals-unary.md): the residuals as single-input rules.
- [slot-coherence.md](slot-coherence.md): (SLOT-coh), the coherence of planar substitution.
- [one-pasting-rule.md](one-pasting-rule.md): one coherence rule for maps with several inputs: planar trees as pasting contexts, with the ordinary rule as the case of one input.
- [hr-without-a-rule.md](hr-without-a-rule.md): S96. Can the span translation build its (HR) cells without (SLOT-coh⊗)? Yes at the smallest case; in general this is Claim H.
- [residual-beta-gap.md](residual-beta-gap.md): the two gaps of the right residual's β, and the proposed primitive (CEN) that derives both.

## Ordinary mathematics (chapter 9)

- [ordinary-math.md](ordinary-math.md): h-levels, dependent elimination, presentations, object-indexed colimits, lax functors.
- [universe-free-principles.md](universe-free-principles.md): DESC and INIT, and what they derive without universes.
- [descent-vs-init.md](descent-vs-init.md): what each of the two rules gives that the other doesn't.
- [desc-by-construction.md](desc-by-construction.md): descent data by construction, which closes the hole at lax index cells.
- [desc-marked-higher-cells.md](desc-marked-higher-cells.md): DESC over marked index cells of dimension ≥ 2.
- [dj-over-l.md](dj-over-l.md): cocartesian fibrations and DJ over L.
- [collapse-lemma.md](collapse-lemma.md): Lemma 9.0 without marks on identity summands.
- [higher-inductive.md](higher-inductive.md): higher and directed inductive objects from INIT.
- [coinductive.md](coinductive.md): which coinductive objects are derivable.
- [marked-init.md](marked-init.md): INIT with lax model morphisms.
- [t-init-inv-operations.md](t-init-inv-operations.md): (T-init) fails with several `inv` operations above sets.
- [u-coprod-and-set-grpd-terms.md](u-coprod-and-set-grpd-terms.md): universality of coproducts, and `grpd_1` for ℕ and ⊤ ⊔ ⊤, as terms (E32).
- [truncation-of-initial-models.md](truncation-of-initial-models.md): truncation of initial models, derived.
- [nat-is-a-set-by-recursion.md](nat-is-a-set-by-recursion.md): ℕ is a set, from recursion and two families; every step is a checked term (vignette 184). Also lists of a set (vignette 185), lists of a 1-truncated object (vignettes 195 to 197, 200 and 201), and the argument for other initial models.
- [truncations-as-first-structures.md](truncations-as-first-structures.md): ‖A‖ₙ for n ≤ 1 is `trunc n`, from its own entries; every step is a checked term (vignettes 186 and 187). Limits at n = 1 for products, and for one more arrow, 2-cell or equation in a diagram, too (vignettes 188, 190 to 194 and 198), and from `trunc 0` to `trunc 1` (vignette 199).
- [t-init-terms-plan.md](t-init-terms-plan.md): building the term trinit in the native checker, step by step, with owners.
- [eqv-checker.md](eqv-checker.md): the ≡ layer in the native checker (rebuild item 1): contraction, (coh′) with (coh-β), (eqv), planar cells by the input word, and what is left.
- [checker-use1-higher-levels.md](checker-use1-higher-levels.md): use₁ above level 1 in the native checker (rebuild item 2): level 2 as built through the cell after I (reviewed, PR 3973), one construction for every level as built (the cube), and what inner gaps need.
- [checker-grpd-k.md](checker-grpd-k.md): the datum of grpd_k for every k ≥ 2 in the native checker, at the cone of k-cells, and use_k derived from it by (nat) (S94, vignette 212); unread.
- [checker-psn-higher-y.md](checker-psn-higher-y.md): the inverse of y ⊗ t in higher dimensions in the native checker (S94), as built for y of dimension 3 and for composites t, and what is left; unread.
- [checker-lim-mu-retirement.md](checker-lim-mu-retirement.md): a plan for retiring the old `Lim{…}`/`Mu{…}` formers in the native checker (rebuild item 4): each becomes notation for the sheet's last and first structures, (lift→) and (unit→); unread.
- [truncation-from-homs.md](truncation-from-homs.md): whether truncation follows from the homs at points.
- [truncation-from-homs-by-cubes.md](truncation-from-homs-by-cubes.md): a shorter proof of (T-hom-pt), from cubes and limits; its main step is a checked term at n = 1, over any base and for all levels of a family (vignettes 202, 203, 205 to 207 and 213). The rest is argued, unread.
- [rule-replacements.md](rule-replacements.md): (INV-pt) from a clause of (FULL-mark) (in the spec), and (T-hom-pt) as a lemma (checked).
- `k-core-closure.md`: closure of the k-test under pseudo pushouts without SUB's tail (S64(c⁗)(ix)); proved for k = 1 only, its word quotient fails (`reviews/k-core-closure-check-2026-12-22.md`); k = 2 is proved by gluing marked commas, and closure at k is reduced to the (k − 1)-core (`reviews/k-core-closure-k2-check-and-rel-2026-12-22.md`)
- `k-core-theorem.md`: the k-core T_k(Y) as a term, for every k ≥ 2: monic, `grpd_k`, with its lifting rule. One induction with (EQ-pt), without SUB (S90; argument level, checked, fixes applied)
- `k-core-inputs.md`: the fibration lemmas under the k-core theorem: commas of two maps, cells over their ends, limits, composites, FULL and ℕ\(–) on fibrations, colimits of preserving maps in Fib(A), iterates over T (S90; argument level, checked, fixes applied)
- `k-core-by-homs.md`: the k-core term's lifting rule and density of globes, one question given closure and monicity (S64(c⁗)(ix); checked, with corrections, in `reviews/k-core-density-check-2026-12-22.md` and `reviews/density-infinity-one-check-2026-12-22.md`)
- `low-cores-higher-cuts.md`: every p-low core has a finite term with its lifting rule (sketch, S64(c⁗)(ix))
- [kan-extensions-with-a-universe.md](kan-extensions-with-a-universe.md): right Kan extension of families in the present kernel, and with a universe: exchange of variance, weighted colimits, the free cocompletion, presentable objects and the adjoint functor theorem, and which closure properties of a universe they use (S139; [read](reviews/kan-extensions-with-a-universe-check-2026-12-27.md), except Theorem 9).
- [universe-as-last-family.md](universe-as-last-family.md): our design of a universe, as the last object with a small family, where "small" is read off an expression (S139; attacked once, holds after small repairs).
- [universe-as-last-family-canonicity.md](universe-as-last-family-canonicity.md): soundness in open contexts and canonicity for that design (S139; read, holds with four repairs: `reviews/universe-as-last-family-canonicity-check-2026-12-27.md`).
- [families-as-maps-to-the-sort.md](families-as-maps-to-the-sort.md): a family over B read as a map from B to ⋆; then descent is a case of first structures and the universe a case of last ones (S139; read).
- [duality-over-the-sort.md](duality-over-the-sort.md): the total dual D with carriers over ⋆. Not closed as the sheet stands; closed when every place over ⋆ takes a family of any variance (S153 (b); argued, unread).
- [structures-over-the-sort.md](structures-over-the-sort.md): first structures over ⋆, a generalization in which a universe is an example like ℕ and descent is a case (S139; rules and strength read, hold).
- [fixed-families-by-their-form.md](fixed-families-by-their-form.md): a simpler check on the value of an operation over ⋆, with no evidence at a generic point (S139; read, holds).
- [structures-over-the-sort-sheet-text.md](structures-over-the-sort-sheet-text.md): that design as one paragraph of the sheet (S139; draft, read).
- [structures-over-a-base.md](structures-over-a-base.md): those rules unified. A base is an object or ⋆, and descent is (lift) into ⋆ (S139; read, on the sheet).
- [structures-over-the-sort-canonicity.md](structures-over-the-sort-canonicity.md): soundness in open contexts and canonicity for first structures over ⋆ (S139; read, holds: `reviews/structures-over-the-sort-canonicity-check-2026-12-27.md`, whose §5 derives the base as a list).
- [rules-typed-at-every-signature.md](rules-typed-at-every-signature.md): every rule is well typed at every signature, with several sources and with carriers over ⋆ (S153 (d); theorem and proof read, hold: `reviews/rules-typed-check-2026-12-28.md`). Seven sentences on the sheet come from it. §4.6, cells of a cone in ⋆ (`reviews/morphisms-over-a-base-reading-2026-12-28.md`), is read too: `reviews/cells-of-a-cone-in-the-sort-check-2026-12-28.md`.
- [directed-cells-over-the-sort.md](directed-cells-over-the-sort.md): transport along a cell of any dimension, why a directed cell of dimension ≥ 2 over ⋆ is written as an arrow with a disk as further input, and the inconsistency without that (S155; read, holds: `reviews/directed-cells-check-2026-12-28.md`).
- [first-structures-restrict-over-groupoids.md](first-structures-restrict-over-groupoids.md): over a groupoid, a first structure over ⋆ restricts to the first structure on each fibre, proved from the rules (S139; read, holds).
- [universe-as-hypothesis.md](universe-as-hypothesis.md): a closed family over a groupoid as a context, so that a universe can be assumed without a new rule (S139; unread).
- [universe-by-small-places.md](universe-by-small-places.md): a universe rule as a condition on (form): if every fixed place holds a small object, the result is small, with a unique code. No finite list, no entry "closed under formation"; equivalent to the researchers' unique classification (S139, unread).
- [universe-cost.md](universe-cost.md): what "no universes" costs.
- [universe-classifiers.md](universe-classifiers.md): small classifiers, maps of fibrations and density without universes.
- [universe-classifiers-higher.md](universe-classifiers-higher.md): higher classifiers and colimits of fibrations.

## Soundness and models

- [kernel-duality.md](kernel-duality.md): the total duality D on the whole kernel, extended to chapters 1–9 except descent (S64(b′)).
- [structures-duality-d.md](structures-duality-d.md): the duality D on the rows of `Core/Structures.v`, a plan for Rocq; the lift cell, (unit) and (nat) need (nat) along ≡.
- [s129-dd-reading.md](s129-dd-reading.md): plan for the (D, D) reading of what the dual index holds, with kept-head comparisons, for the D-images of S129.
- [t5-rows-for-new-rules.md](t5-rows-for-new-rules.md): the rows of T5 (kernel-soundness §62) for the clause at k-cells of cones, the ℓ-form Fib(X), and (universal) and (effective) in the gluing.
- [arrows-into-limits-as-shapes.md](arrows-into-limits-as-shapes.md): the clause for arrows into a limit is equivalent to Inv of ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧; proofs both ways, the restrictions come out by themselves, and a comparison of the two forms.
- [tensor-rule-independence.md](tensor-rule-independence.md): models in which (tensor) fails from a given dimension on and every other rule holds (cells as families over an acyclic space); (tensor), (prod) and (cells) do not reduce to fewer; the wanted result behind each rule.
- [tensor-pairs-from-the-square.md](tensor-pairs-from-the-square.md): the lax square gives the homs of a lax arrow object, but not (D¹, D²); every gluing route at j = 2 is circular, and a model ⊠ₙ is conjectured to separate each (D¹, Dⁿ) from the lower cases.
- [contraction-nat-metatheory.md](contraction-nat-metatheory.md): soundness, Theorem R, T5 and canonicity rows for (nat) in the contraction form, applying once the sheet adopts it.
- [frames-are-derived.md](frames-are-derived.md): each term of (nat) and (unit) whose displayed type uses extra parameters has a term of the same type from the rules without them (argument level, read; carriers in Rocq). Not shown for whole derivations.
- [contraction-unit-metatheory.md](contraction-unit-metatheory.md): soundness, Theorem R, T5 and canonicity rows for (unit), (unit-β) in the contraction form: the space of morphisms is contractible, so no condition on C (S117; argued).
- [s122-s123-metatheory.md](s122-s123-metatheory.md): soundness, Theorem R and canonicity rows for the changed §6: (arrow) reduced to the closed list (Dʲ, D¹), the one condition on signatures, carriers over an object, Core (argued).
- [proposition-d-by-induction.md](proposition-d-by-induction.md): Proposition D (use_k in every gap) reduced, by induction on k with Lemmas F and G, to the datum on the left and then to a relative base case; superseded by the proof by cubes in groupoid-on-the-right §9.
- [kernel-soundness.md](kernel-soundness.md): soundness of the whole kernel, and conservativity by gluing (E11, C5⁺).
- [desc-cell-match.md](desc-cell-match.md): the kernel's cells of Fib(S) and Desc^μ are the ones the descent theorems are about (S59(a), E11).
- [inv-certificates-uses.md](inv-certificates-uses.md): which derivations rest on a cyclic certificate for `inv` (none in the kernel), and the condition that would exclude them (S95).
- [naturality-along-directed-cells.md](naturality-along-directed-cells.md): (nat) along a directed cell between morphisms is derived when all cells above some finite dimension are invertible, open without a bound; X ⊗ A is no counterexample (S111; argument level, read).
- [decidability-new-kernel.md](decidability-new-kernel.md): decidability of checking and uniqueness of types for the kernel as of 2026-12-23, rule by rule, with six display repairs P1–P6 (S110; argument level, unchecked).
- [`descent-four-variances.md`](descent-four-variances.md): the four variances of fibration are a sign and a side of ⊗. The kernel has both signs on its side; the mirror side is one question, not derived. Proposes (effective) and the source X.N for both sides (S125 G; read once).
- [`cubes-in-place-of-disks.md`](cubes-in-place-of-disks.md): the assumption about equivalences stated with cubes, (cubes), in place of disks. It is equivalent to (cells), has no side of ⊗, and gives (cells) and (img) at both sides, so Lemma G is not needed (S131; on the sheet, unread).
- [`descent-in-any-gap.md`](descent-in-any-gap.md): gluing along a cell in any gap, L ⊗ D¹ ⊗ R. Sound, derived for cellular R, missing only for variable R (the mirror); no finite datum for R ≠ ⊤.
- [localisation-from-descent.md](localisation-from-descent.md): (LOC-fib)'s four conclusions, derived from descent along cartesian fibrations and transport on the lax comma (E32; argument level, checked).
- [why-primitive.md](why-primitive.md): for each rule and clause of the kernel, a model that separates it, the open attempt to derive it, or that nobody has tried (E34; new results unchecked).
- [uniform-kernel-from-literature.md](uniform-kernel-from-literature.md): what the published type theories do for each kind of kernel rule, and four proposals: signatures and cones as contexts without labels, FULL as an instance of BREP, certificates by corecursion, one form for all formers (E34; unchecked).
- [brep-without-higher-cells.md](brep-without-higher-cells.md): cones as contexts for every limit in the spec, (higher) derived from uniqueness for maps and one statement about shapes, and which uses need `acc` (none found) (E34; unchecked).
- [signatures-reduced.md](signatures-reduced.md): BREP at a general cone target, and all labels on signature entries but `inv` on cells, are derivable; sources built with colimits and ⊗ unfold, and nested signatures flatten (E34; unchecked).
- [fibration-types-along-equiv.md](fibration-types-along-equiv.md): certificates that move Cocart, Dist, DistPres and CC along ≡, in place of (ind) at a fibration type (E34; unchecked).
- [generic-model-labels.md](generic-model-labels.md): (BREP-label) is derived, not a rule: the generic model's invertible cells at labels come from the witnesses `lift` and `data` (E33; checked).
- [kernel-shortcuts.md](kernel-shortcuts.md): the rules, judgments and evidence forms that the rest of the kernel already gives: which were removed, and what removes the others (E32).
- [kernel-coverage.md](kernel-coverage.md): for every kernel rule, where its soundness, Theorem R case and canonicity row are proved, who has read them, and the gaps (E11, E31).
- [rule-conditions.toml](rule-conditions.toml): for every kernel rule, the conditions of its soundness proof, each with the words of the rule that state it. Checked by `tools/check_rule_conditions.py`.
- [derived-rules.toml](derived-rules.toml): for every derived rule, the rules and derived rules that its proof uses, each with the words of the proof, and the same for proposed removals (E32). `tools/check_derived_rules.py` finds circles and uses of removed rules.
- [derived-rules-without-marks.md](derived-rules-without-marks.md): what happens to the derived rules when marks leave the kernel (S101): no removed rule comes back; (LOC-fib), (EQ-pt), (INV-pt) and the templates for constructed fibrations restated; (CEN) loses its last use.
- [semantics-gaps.md](semantics-gaps.md): what is not yet known about the models.
- [models-comparison-extensions.md](models-comparison-extensions.md): the strict-substitution model of L that the soundness proofs use (Theorem L).
- [strict-omega-soundness.md](strict-omega-soundness.md): CaTT is sound in every strict ω-category.
- [canonicity-descent-and-image.md](canonicity-descent-and-image.md): Canonicity with descent, the full image, (img), (gen) and the core as a limit.
- [cells-and-fib-soundness.md](cells-and-fib-soundness.md): Soundness of (lift) and (unit) at cells, and of Fib(X) in the ℓ-form.
- [coh-beta-span-translation.md](coh-beta-span-translation.md): The span translation of the general coherence rule and of (coh-β).
- [cyl-ind-row-slot-heads.md](cyl-ind-row-slot-heads.md): The Theorem R row for (CYL-ind) at motives with (SLOT-coh) heads.
- [descent-single-rule-soundness.md](descent-single-rule-soundness.md): Soundness, Theorem R and canonicity for descent as one rule.
- [eq-pt-independence.md](eq-pt-independence.md): Is (EQ-pt) independent of the other rules? Where a countermodel cannot be, and where the rule is admissible.
- [free-case-undirected.md](free-case-undirected.md): The free case of (Syn-Pair) clause 1 without directed cells.
- [kernel-combination-attack.md](kernel-combination-attack.md): Attacking the new kernel as a whole.
- [matching-of-chosen-cells.md](matching-of-chosen-cells.md): Proposition C without a whiskering convention.
- [probe-fragment.md](probe-fragment.md): The probe fragment 𝒞 for Lemma P_𝒞: definition, closure, and the site.
- [syn-pair-algebraic-gluing.md](syn-pair-algebraic-gluing.md): (Syn-Pair) clause 1 by algebraic gluing: a route with no Pair target for Gl.
- [theorem-r-proof.md](theorem-r-proof.md): Theorem R: every term is strictly natural in diagram models.
- [diagram-models.md](diagram-models.md): the diagram models 𝒱^{(J)} of Theorem R, built and proved functorial with the product law (H2(b)); the corrected model category 𝓜_or (E11; read, holds).
- [multimap-presentation.md](multimap-presentation.md): the same presentation for lists of inputs and cells in every gap, on a site of planar trees, with strict substitution and diagram shapes (S153 (a); read, holds), and the gluing over the syntax (§7; read, holds).
- [accessible-with-limits.md](accessible-with-limits.md): an accessible ∞-category with small limits has an initial object and is presentable, for first structures (E11; unread).

## The surface

- [surface-decisions.md](surface-decisions.md): every surface question, settled, with its evidence.
- [surface-conservativity.md](surface-conservativity.md): which strictifications are safe over the kernel.
- [strict-surface-two-tier.md](strict-surface-two-tier.md): what the surface may identify over two-tier L.
- [whisker-distribution-resolution.md](whisker-distribution-resolution.md): the operad resolution that makes whisker distribution (D₀) strict, with the proof that it is contractible (S65).
- [wide-au-surface.md](wide-au-surface.md): the per-cut proof route for wide associators and units.
- [r222-full-kernel.md](r222-full-kernel.md): conservativity under heads and binders.
- [raw-homotopy-variable-form.md](raw-homotopy-variable-form.md): the homotopy theory those proofs use, for variable-form L.
- [raw-inner-interchange-gray.md](raw-inner-interchange-gray.md): raw-parallel inner interchange is conservative over L.
- [drawn-two-cells.md](drawn-two-cells.md): 2-cells drawn as string diagrams: the one layout that a picture stands for, which layouts have cells between them, and why one cannot rewrite in a box and forget the heights; with what arXiv 2612.47110, introduction and Parts II and III, suggests for us (unread).
- [surface-producers.md](surface-producers.md): the surface's producers in the native checker.
- [directed-rewriting.md](directed-rewriting.md): directed rewriting and the goal display.
- [higher-whisker-distribution.md](higher-whisker-distribution.md): Pure conservativity for higher whisker distribution (D_j).
- [surface-after-coherence-rule.md](surface-after-coherence-rule.md): The surface after the coherence rule for invertible cells.
- [surface-decision-procedure.md](surface-decision-procedure.md): Deciding ≈, and turning a ≈-step into the cell the elaborator inserts.

## Formalization and checkers

- [kernel-checker.md](kernel-checker.md): the native checker, with findings from using it.
- [trust-policy.md](trust-policy.md): trust comes from the kernel checker.
- [rocq-evidence-substitution.md](rocq-evidence-substitution.md): evidence under substitution in the Rocq kernel.
- [g-abs-rocq.md](g-abs-rocq.md): (G-abs) in Rocq: the former side.
- [rocq-kernel-against-sheet.md](rocq-kernel-against-sheet.md): The Rocq kernel against the kernel summary sheet.

## Subfolders

- [`conjectures/`](conjectures/README.md): problem statements, researcher answers that we rely on, and the outbox of prompts ready to send.
- `reviews/`: the checks that contain a proof or a counterexample that a live note cites and does not contain. All other finished checks are in `archive/reviews/`.
- [`archive/`](archive/README.md): what we don't use, in the same folder layout.

## Recording a decision

Anthony, 2026-12-22: "The actual context of what systems were in place when acclaimed past decisions were made needs to be noted, because when those context changes, the decision is meaningless."

1. A recorded decision carries its source: the exact quote or the evidence, the date, any condition, and the design in place (the kernel, and the results that shaped the options). Attribute a decision to a person only with a quote. A question, a remark or agreement to a proposal is recorded as what it was.
2. A decision **lapses** when the design in place changes in a way that shaped its options, or when its condition is not met. The thread that makes the change looks for such decisions in the same PR, marks them open in `open-issues.md` with an owner, and lists what rests on them.
3. Evidence settles a lapsed decision. The person is not asked to choose again.
4. A decision that cites another decision as its ground lapses with it, unless it has grounds of its own.

The record is [stated-preferences.md](stated-preferences.md).

## When a note is archived

A note stays here while at least one of these still needs its content:

1. a rule, theorem or explanation in `spec/`;
2. a proof we rely on, in a note, in Agda or in Rocq;
3. the Agda or native checker, or the tools in `tools/`;
4. an open row of `open-issues.md`.

A counterexample or failed route that explains why a current rule has its form counts under 1. Age does not matter, and neither does a word like "superseded" in the text. When none of the four holds any more, the thread that notices it archives the note in the same PR:

1. `git mv notes/<path> notes/archive/<path>`, keeping the file name. Nothing is deleted. If only part of a note is dead, move that part to `notes/archive/<name>` and leave its heading with a one-line pointer.
2. Add a line to `archive/README.md` that says what replaced it or why it is not used, and take its line out of this file.
3. Run `python3 tools/check_note_links.py --fix`, which rewrites the mentions of the moved file, then fix by hand whatever it still reports.

**Reviews and prompts.** A review is a record once its fixes are applied. Copy any proof or counterexample that is found only there into the note it checks, and archive the review in the same PR. The ledger may link to the archive. An answered prompt, and the correction and check files that come with an answer, go to the archive when the answer is filed. The answer stays only while a live note relies on its theorem.

**Agda.** The formalization is in Rocq (`rocq/`). The Agda development is archived in `archive/agda/` (2026-12-23), and the notes that only describe its encoding are in `notes/archive/`.

Text cites an Agda module by its name (such as `CaTTExp.Binder.Brep`) or by its path under `archive/agda/src/`.

If an archived note is needed again, move it back the same way. A new note gets a line in this file in the PR that adds it. `python3 tools/check_links.py` checks the links, and has to report 0 before a merge. `python3 tools/check_note_links.py` checks the mentions of notes by name, and both indexes.
