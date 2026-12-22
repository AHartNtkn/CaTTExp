# Independent check: the partial answer to cores round 6 (2026-12-22)

*By "Verify the repaired inner interchange proof", at the coordinator's request. The object is `invertibility-cores-exactness-r6-{analysis,restriction,passing,model,descent,ambient}.md` and its check script, against the prompt `invertibility-cores-exactness-r6.md` and spec chapter 9 §9.2. By hand, argument level. The script was run and passes (35 hom comparisons, 8 lifting problems, 5,231 markings). It covers only the finite combinatorics.*

## 1. Verdict

**The answer is correct in its main claims.** The main question, (a) and (b) in every structure for items 1–7, stays open, as the answer says.

| Part | Verdict |
|---|---|
| `-restriction` §§1–4: the decorated structures fail item 7 | **Correct.** Item 7 includes the clause, in the prompt and in the spec (§2) |
| `-restriction` §5: item 7 trivialises every freely assignable weight | Correct, under its stated hypotheses |
| `-model`, `-descent`: items 1–6, all pseudo descent and (DESC-tr) hold with the countable rule | Correct at the level of the text (§3) |
| `-analysis` §§1–3: (a) fails there, also at Z = X′ and Z = T′ | Correct (§3) |
| `-passing`: the comparisons for the special term hold there | Correct. **The proof does not transfer to a general interpretation** (§4) |
| `-ambient`: (a), and (b) for d ≥ 2, in the coinductive ambient | Correct. The citations say what is used (§5) |
| `-analysis` §5: two corrections to the prompt | Both correct (§6) |
| `-passing` §4: high cores in the arrow-only model | Plausible. I read it and did not re-derive it. It bears on that model only |

**It overturns an in-house result.** `groupoid-core.md` §1.10 (checked before), §1.12 ("item 7 holds in the classifier convention") and §1.13 ("M_{≥1} interprets items 1–7") are wrong for item 7 at lax arrows. See §2.

## 2. The walking triangle

**The clause is there.**
- *Prompt, item 7, the five readings.* "Restricting any cocartesian fibration over S to the pieces gives a compatible family", where S may have lax arrows and a family has a map E_f of the structure for each arrow. And "restriction to families is natural along maps of presentations".
- *Spec §9.2.* "Restriction along the colimit's legs is a substitution map R_μ : Fib(S) → Desc^μ(Γ; γ)", at every marking μ, and (DESC_{k+1}) applies R_μ to arbitrary k-cells of Fib(S). At a variable f of dimension 1, Desc^μ asks for a map E_f : E_x → E_y over γ(f). So R_μ must supply it for every fibration. The spec does not state naturality in the presentation as a clause. It describes the component as "the transport of the glued fibration along the transversal cell", which gives the endpoint values the argument needs.

**The argument, re-derived.** B has f, g : s → t and α : f ⇒ g. E is the total of the functor with values ⊤ at s and (u : a → b) at t, where f selects a, g selects b and α gives u.
- *p is a bare fibration.* Lifts of f, g from x are l and r. In the comma and in E every marked arrow is an identity, so ℓ preserves marks for a trivial reason. The hom maps are {f} → (f → g) and an isomorphism, both with cartesian lifts. In a relative hom over P the only mark condition on arrows is the one on P. Nothing asks that u be marked.
- *The cylinder.* K = I^♯, and K ⊗ I → B collapses the ends to s and t, sends the time edges to f and g and the square to α. It preserves marks. In the all-degree version this needs α marked, and it is.
- *The contradiction.* Restriction gives a map K → (a → b) of the structure. At each end of K naturality compares it with the family of the identity fibration on I and the section l or r, so the values are a and b. The marked edge of K must go to u, which is unmarked.

The direction of the Gray square does not matter: the other direction asks for an arrow b → a, which does not exist.

**Where our sketch went wrong.** `groupoid-core.md` §1.10, steps 3–4, checks gluing and the restriction of the **pieces' classes**. It never checks that the transition of an existing fibration along a lax arrow preserves classes. At an arrow of γ(x) that transition contains a component of the transformation between two transports, and conditions (L), (F), (T) say nothing about it. Its remark that "(L) says nothing about them" is that gap.

**Consequences.**
1. No structure for items 1–7 in which density fails is known now. "Density is not provable" and the independence claims that rest on decorated structures are open again. So are the refutations of particular terms (P_S, Q_S) "in every interpretation", as far as they rest on M_{≥1}.
2. **For the spec.** Relative to items 1–6 holding in the decorated structure, the transition at an unmarked arrow **cannot be built** from (CF-1), (CF-hom), (CF-wh) and the other formers, since there it does not exist. So R_μ at a partial μ is not a derived term. It has to be a primitive operation of DESC with its own rule: a map E_f for each fibration over S, with an `inv` cell to the chosen lift at points, stable under substitution and natural in γ. It is sound in the intended model, where it is the restriction of the straightened functor. The present text calls it a substitution map and gives no rule for it.

**Rigidity (§5 there).**
- *Degree 1.* The triangle with bottom on arrows and top above gives top ≤ bottom in L₁.
- *Degree r ≥ 2, with L_{r−1} trivial.* E → B is the identity underneath, with bottom on the r-cells whose value (m, n) in ℕ² has m ≠ n. That is composition-closed. The comma comparison is an equivalence because the two ends of a pseudo square have the same value. The mixed tests of the homs factor through the trivial L_{r−1}. On the two axes every non-zero value is bottom, so pseudo base change would make the composite of value (1, 1) bottom, but it is top.

So a countermodel to (a) or to density cannot be of the kind "ambient plus freely assigned weights".

## 3. The countable rule

- *The example.* In P_n only 2n + 2 objects exist and a string of length r needs 2r distinct ones, so 0 → ∞ is unmarked at every stage. In the union it has strings of every length, so it is marked. Pulling back along the marked interval over 0 → ∞ gives I^♭ on one side and I^♯ on the other. Correct. The variants with a constant interval summand give the failure at Z = X′ and Z = T′.
- *Items 1–6.* The rule is preserved by functors, so closed markings are stable under inverse images and intersections. That gives limits and residuals. Colimits and tensors use the closure, tested on generators. Equivalences alone are closed, by the string with r = 2. Initial algebras exist by presentability. I found no gap.
- *Pseudo descent.* The three consequences of (CF-1) are right, and they determine the marking of the total by (2) there. (2) is closed under the rule because transport along the remaining suffix keeps prefixes and suffixes marked. The good-arrow lemma lifts a whole string at once, so base marks that first appear through the rule also lift. That is the step where finitary generation was used before.
- *Reading.* The underlying theory is the inductive one (the limit along cores). The prompt allows this, since items 1–7 do not state coinductive completeness.

So (a) does not follow from items 1–6 with pseudo descent. A proof must use restriction or gluing at a **lax** arrow.

## 4. Does the special-term argument generalise?

Not as it stands. It uses three things that are special to the model:
1. **Underlying exactness.** The comparison c_Z is already an equivalence after forgetting marks, because sequential colimits are exact in the underlying theory. In a general interpretation this is the question itself.
2. **The extra structure is a predicate on arrows, generated by closure rules.** "Good" arrows are shown to be closed under each rule. This is an induction over how marks arise in T. The language has no such induction for the cells of a colimit T.
3. **The extra structure sits in degree 1, where L₁(t) makes the image invertible.** That is what lets a pair (u, v) be split and transported along tu. Cells of degree > d of T do not become invertible in Y, and for them the argument gives nothing. In this model they carry no extra structure, so it is not needed.

The part that is general is small: an arrow u of T with tu invertible has a lift to T ×_Y Z with constant second component, so T ×_Y Z → T has lifts of arrows and only fails to be a fibration on homs. The prompt's example T = Y = B²ℕ, Z = ⊤ shows that failure. A general version has to handle the homs.

*What may be usable [my remark, sketch].* In this model the special term does not need the closure argument. All marked arrows of T are equivalences: A₀ is built from unmarked globes over a space, and a marked arrow of B_N(X) contributes only its copies at the vertices of D, which lie in X. In general the d-cell constructor adds, at stage n + 1, every cell of Y between the images of passing cells of stage n. So whatever t must reflect is present after **one** more stage, not only in the limit. An internal proof of (C-bd) or c_X could try to use this one-step absorption in place of exactness.

## 5. The ambient

- Ozornova–Rovelli–Walde, arXiv:2603.11005: I read Lemma 5.28, Propositions 5.29 and 5.30 and Corollary 5.31. The completion map is ∞-surjective, and completion inverts ∞-surjective maps. Both facts are used as stated there.
- (a): the comparison before completion is a pullback of A → LA, so it is ∞-surjective with a complete target. (b): a lifting problem for [S, A] → [S, T] is one for A → T against ∂Dᵐ ⊗ S → Dᵐ ⊗ S, a relative cell complex. Both correct.
- **It corrects the prompt.** The prompt's sketch presents the coinductive theory as the limit along the cores. That limit is the larger, inductive theory. The coinductively complete objects are a reflective subcategory of it, and the sketch's compactness of globes is not available there. The statement survives with the new proof.

## 6. The two corrections in `-analysis` §5

1. **"It is enough that this map lifts through the mono" (C-bd): the prompt is wrong.** Write e : Q(B_N(X), b) → B(t) and m : B(t) ×_{[D,Y]} [D, T] → B(t). The constructor followed by the cocone always gives a lift of e through m. So the stated condition holds for free and cannot be sufficient. What is needed is that m is an equivalence, that is, that the **identity** of B(t) lifts. That follows if e is an equivalence. The same sentence was accepted in `invertibility-cores-r5-followup-check-2026-12-22.md` §3 ("and that forces equivalence"), so that line needs the same correction. The reduction that uses the full equivalence (C-bd) is not affected.
2. **"L_d(t) holds in every structure": only conditionally for d ≥ 2.** The boundary test at cut d uses the lifting rule at cut d − 1, and that rule rests on the comparisons at the lower cuts. At d = 1 nothing is assumed. The reduction assumes the comparisons at every d′ ≤ d, so it is not circular and not affected.

## 7. Changes for the prompt

The question can stay, as a modified ask:
- remove "Density is not provable" and "Decorated structures do not refute (a)", or restate them for items 1–6 with pseudo descent only;
- add as known: (a) fails for items 1–6 with pseudo descent, so a derivation must use a lax arrow; every freely weighted structure is excluded; the triangle is a test for any proposed structure;
- correct the two sentences of §6 and the ambient sketch of §5;
- let the main question be the comparisons **for the term T**, since the general (a) is only a means, and point to the one-step absorption of §4;
- drop nothing from item 7: the restriction clause is what the spec intends.
