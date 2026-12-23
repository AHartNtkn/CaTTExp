# Full test of the prompt semistrict-surface-heads-r7

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S66(c). Subject: `archive/conjectures/retired/semistrict-surface-heads-r7.md` as merged in PR 1888. Done without comparing notes with the second tester. Argument level.*

**Verdict: NOT READY.** Q1 still has a cheap negative answer, because (f) does not exclude a test of literal equality (§1). One stated fact is false (§2). Q3 has a cheap negative answer in case (G) and no definite meaning in case (B) (§3). The definitions are not in the prompt, and one of them is summarised wrongly (§4). Q2, about 𝒦, is sound as a question. I found no new collapse in it (§5).

## 1. (f) does not exclude the r6 loophole

With unique raw types, r6's guard "one s at two types" says that two expressions are literally equal. (f) forbids that wording of the test, but not the test. Both signatures below satisfy (a)–(f) as written.

**Common part.** Take the second r6 example, in the form of `semistrict-surface-heads-r6-response-check-2026-12-22.md` §6:
- marked fillers between all parallel cells of dimension ≥ 2;
- for u, u′ : W → X *admissible for R : X → Y* and every θ : u;R ⇒ u′;R, a lift v : u ⇒ u′ with its comparison;
- u is admissible if there is a map X → W, or if the guard below holds.

The separating model is the 2-category of the r6 analysis §5. In it p ⇒ q is empty over (W, X, Y, p, q, R, θ : p;R ⇒ q;R).

**Signature 1 (a guard on how a witness is written).** Guard: there is a cell s : (u;R);1_Y ⇒ u;R that is an identity coherence 1_t.
- s has one type, so (f) holds. The class of admissible cells is a "stated class", so (a) holds. (b)–(e) hold by the fillers, as in r6.
- In T, 1_t has type t ⇒ t, and (u;R);1_Y is not the expression u;R. The guard never holds.
- In T_≈, 1_{u;R} has the required type by U. So every u is admissible, and p ⇒ q is inhabited.

**Signature 2 (only typing and mark premises).** Add a head k(s) : x ⇒ y for s : x ⇒ y between maps x, y : W → Y, with the mark rule "k(s) is `inv` if s is written as an identity 1_t". Guard: there is s : (u;R);1_Y ⇒ u;R with k(s) `inv`.
- The guard is a telescope with one mark premise, and every entry has one type. Mark rules that match a written form are in 𝒦 itself (FULL and SUB), so this rule is not foreign to the prompt.
- In T no such s is written as 1_t, so no k(s) is literally marked. In T_≈, s = 1_{u;R} works.
- In the model read k(s) as s. It is an identity when s is.
- In T the cell k(ρ), for the unitor ρ : (u;R);1_Y ⇒ u;R, does have *evidence*, by the action of k along the cylinder from 1_{u;R} to ρ. So the failure comes only from asking for the literal mark.

Both fail in dimension 2, like r6's example, and neither says anything about 𝒦. The prompt excludes tests of spelling only for a binder and its body (§5). It has also dropped r6's sentence in Q3 that asked to decide such a case with the mark rule closed under ≈.

**The right exclusion.** Replace (f) by:

> **(f) Premises.** Whether a rule applies is decided by finitely many judgements, fixed by the rule: typings t : A and marks t `inv`, over the ambient context or its extension by the rule's bound telescope.
> - Parameters and hidden witnesses form a telescope that is well formed in T. Each is introduced once, with one type, and each body is judged at one type. A rule may offer a finite choice of such telescopes. The admissible class of a lifting rule is given in this way.
> - Every `inv` premise may be met by evidence.
> - There is no other condition on terms. In particular none depends on how a term is written, or on two terms being the same expression. There are two exceptions. A parameter that is a context or an object may be required to lie in a grammar (such as "positive" or "pure") that is invariant under ≈. A mark rule may match the written form of its subject p, provided that p′ has evidence in T whenever p ≈ p′ are terms of T and the rule marks p.

- *It excludes both signatures.* The first tests writing. In the second, evidence for k(ρ) meets the premise in T as well, so u is admissible in T and nothing separates.
- *"Well formed in T" is needed.* Otherwise a telescope s : a ⇒ a, s′ : (a;1) ⇒ a, t : s ⇒ s′ has one type for each entry, and yet its last type exists only after conversion.
- *What I tried against the new (f), without success.* (1) Mark rules that hold only at repeated arguments, such as δ(x, x) `inv`: (e) carries the mark to δ(x, x;1) as evidence. (2) Existential telescopes of pure cells: the telescope form of the pure result reflects them. (3) Heads indexed by an expression, B(a) and B(a;1): (e) gives an equivalence, and a guard on maps into them transports. (4) A guard that asks for a witness without heads: this is a test of writing, excluded.

**Does 𝒦 satisfy it?** Yes, by reading r6 §2, with the two exceptions used as follows.

| Rule | Premises | Under the new (f) |
|---|---|---|
| (DES) | t `inv`, literally | r6 §1 lets destructors apply to literally marked terms only, while the kernel's (DES) also accepts evidence (`conservativity-reduction.md` §1). Use the kernel's version, so that (f) holds without an exception. Nothing is lost either way: evidence supplies the inverses |
| (BREP) form | Δ positive, Θ with pure boundary terms, objects of limit type | grammar exception. The laws A, U, D₀ and (ii) keep the class of each expression |
| (BREP) leg, intro, cells | a model σ, a body c at the one type Φ(W), a transfor | typings. Marked entries of σ are met literally, after the same FULL step |
| (FULL), (SUB) intro and lifts | h, and c(w ; h) `inv` over Γ, w | one typing and one mark, evidence allowed |
| (FULL), (SUB) mark rules | the last factor of p is ι, in any bracketing, identities skipped | written-form exception. Closure is r6 §3 item 6: closed under A and U as written, and by evidence otherwise. For ≈ inside the object parameter of ι it uses FULL's action |
| (DESC) | fibration data, descent datum, θ | typings and marks, evidence allowed |

So 𝒦 does **not** satisfy a version of (f) that bans every written-form condition. The exceptions have to be there.

## 2. Stated facts

| Item | Verdict |
|---|---|
| 2.1 | Overstated. Two signatures with (a)–(e) are claimed. The dimension-1 one is doubtful on (b), since B satisfies A's rules and is not equivalent to A in T. Keep the dimension-2 one only |
| 2.2 | Correct as checked, relative to its inputs. Three repairs. V_∞ satisfies *at least* the ≈-equations, not only those. D has no marks. Replace "which is a paper result" by "assume" or "unpublished" |
| **2.3** | **False as stated**, twice (below) |
| 2.4 | Agrees with the analysis §7, argument level. But the linked r6 text says the opposite in §3 item 6 (changes of Θ and γ, and (C3)–(C5) for Δ, "not established"). The prompt never says that 𝒦 now has (e). It lists (a)–(d) and (f), so a reader cannot tell whether Q1 implies Q2 |
| 2.5, first bullet | Correct |
| 2.5, second bullet | Irrelevant: no question uses the restricted relation. Remove it |

**2.3, the hypothesis.** "Homs are strong Steiner" is not enough. Theorem HSS (`unified-engine.md` §5.3) also asks that the endpoint graph be acyclic, and that every generator's actual face table equal its atom's table. The 25-variable context has a strong Steiner complex in the relevant hom, fails only the face-table condition, and is not coherent (`theorem-hss-2026-12-22.md` §4). So it contradicts 2.3 as written.

**2.3, the examples.** "The cone shapes over any finite globular diagram are of this kind" is false. A finite globular diagram may have f : x → x, and then the endpoint graph of its cone has a cycle. It may have α : f → f, and then its hom has a 1-cell with zero boundary, which is not loop-free. What `r222-full-kernel.md` §3.5 proves is that the shape J_n(k) over **one disk** is homwise strong Steiner. Its extension to every finite Θ does not use HSS. It goes through a retraction, with ELid over pasting contexts only, and it proves an equivalence on cones, not that H → 𝔉 is an equivalence on the shape.

## 3. The reduction and Q3

1. *Cone and Tr_n are not covered.* §3 infers from 2.3 that only Desc^μ is left. By §2 above, 2.3 covers Cone and Tr_n one disk at a time. The closure of a compound face of Θ is a computad with composite boundaries, possibly with loops, not a globular diagram. So case (G) is the gluing step for **all three** shapes over a general index.
2. *Q3(G) is refuted cheaply as stated.* It asks that *any* computed change and a word conversion with the same readouts have homotopic paths. Take as the change of diagram the loop ℓ of 2.5, a supplied invertible change from the identity change to itself, and as the word conversion the constant one. The readouts agree. The paths do not, since e_∞ is an equivalence and ℓ is not joined to the identity. The change must be restricted to those that a derivation of ≈ produces, that is, those whose comparisons are identities in V_∞ on every entry of the index.
3. *Q3(B) has no definite statement.*
   - The homotopy of §3 is between paths in V_∞ of a **pure** computad. A body is an arbitrary term with heads, so neither V_∞ nor the "generic computad Γ, Δ" is defined for it.
   - FULL is listed, but its result types are templates and it has no computed output telescope. Its body lives over Γ, x and not over Γ, Δ.
   - "The head-change argument with decorated paths over a contractible space of argument choices" is not in the prompt and not in r6. It is §3.3 of the follow-up.
   - A definite replacement is the smallest signature where the difficulty occurs: *is T_≈ conservative over T for the signature of (DES), (BREP) and (FULL), bodies arbitrary?* This is r6's Q4.
4. "Homotopic relative to their ends" needs 𝔉(G) to have discrete cores as well as the weak equivalence. The prompt puts that condition in 2.3 only. Marks are not mentioned, although the shapes have marked variables. One sentence should say that marks are forgotten, and why that loses nothing.

## 4. Form

- **Not self-contained.** CaTT_G, marks, evidence, ≈, T, T_≈, all of 𝒦, cylinder actions and (a)–(e) are only linked. The project's rule allows a pinned link for a long prior *response*, not for the definitions the questions depend on. The linked file also contains r6's own questions, its outdated item 6, and Q1 without (f), so a reader finds two conflicting versions. Inline r6 §§1–2 and (a)–(e), with item 6 brought up to date, and drop the link and the words "the earlier prompt".
- **The summary of ≈ is wrong.** It says that a coherence between two words "with the same image in 𝔉" is ≈ to an identity. r6 (ii) says this only for w ≈ w′ by A, U and D₀. Interchange inside a hom is an equality in 𝔉, so the wording here makes interchange coherences identities, ℓ among them, and contradicts the next sentence, "There is no interchange".
- **T has two meanings.** §1 defines T with the formers of 𝒦, and Q1 uses T for an arbitrary signature.
- **What counts as an answer.** Restore r6's sentence about failures that come only from the written form a mark rule matches, and extend "may not inspect the syntax" from bodies to every premise.
- *Path check.* The only link is a pinned GitHub URL. No local paths.

## 5. The standard tests on 𝒦

𝒦 is r6's, unchanged, and r6 was tested twice (`../archive/reviews/semistrict-surface-heads-r6-collapse-test-2026-12-22.md`).
- *Collapse:* nothing new found. The r7 text adds no rule.
- *Against the spec:* the changes to chapters 2, 3, 5, 6 and 9 since r6's commit alter no rule of 𝒦, as far as the added and removed lines show (chapter 6 is unchanged; the rest are links, notes and truncation clauses). (T-hom-pt) is outside 𝒦. The remark that Φ(h) is used only on cones through a leg agrees with r6's (cone)_h.
- *Two presentations:* the r6 test (D¹, D², D³, a base that is not a point, mixed marks) applies unchanged.
- *Triangles:* every pair in r6's table is related, and r7 adds none.

## 6. What to keep

Q1 with the corrected (f), then Q2, then the definite form of Q3 in §3.3 as the fallback, then Q4. Facts 2.1 (one signature), 2.2, 2.3 with the full hypothesis and one-disk shapes, 2.4, and the first bullet of 2.5. §3 is useful as a description of a method, once (G) covers all three shapes and names the allowed changes.
