# Independent check of the closed-binder response

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger S79. Object: `conjectures/outbox/closed-binder-stored-outputs-{analysis,translation}.md` (filed 2026-12-22 as `conjectures/answered/closed-binder-stored-outputs-{analysis,translation}-2026-12-22.md`) and the check script, against the prompt of the same name. The reviewer had rewritten that prompt (PR 1281). Argument level, plus one randomized test of the factorization lemma. No Agda.*

**Verdict: pass, for the signature in the prompt.** All three claims hold:
1. (Position) without declarations has presupposition under two closed endpoint tests. With declarations, an exact list of equations characterises the good indices.
2. (Stored) with (U) fails without declarations.
3. For (Position) there is a strict translation that commutes with substitution, with no comparisons, in all dimensions.

Two readings need stating (§5), and three extensions are needed before the result applies to the kernel (§6).

## 1. (Stored) with (U) fails

Correct. In P = (A, Z, f : U₂ → A), take weight U₂ and body f ; x over S = (X, x : A → X).
- The only stored closure of ∀S.X is U₂, so (U) holds. The middle object of β's output is U₂.
- The generated projection has the data (S, X) only. Its open index needs just A, and nothing in its telescope is reusable. So the extra prefix rule leaves its prefix at (A), and its source is U₁.
- Nothing at the application rejects it, and the output composes Λ into U₂ with a projection out of U₁.

This is a counterexample to the inheritance step that the prompt marked as unproved.

## 2. Default instances

Correct. The two tests are: the body ends literally at W → X_j, and the η input ends literally at W → B, with B the default ∀.
- The argument rests on one fact. Every generated occurrence takes a sublist of the stored data and the shortest prefix supporting it. So generating ∀Δ.X_j inside π, inside Λ or directly gives the same closed term, since shortening twice is shortening once. This is where (Position) differs from (Stored).
- The β recursion then works on written terms: L_i and R_i agree below dimension i, and the connectors at cut i are the β cells on the faces, which are copied from the tag's type. η, the cone rule and the laws reduce to the same invariant.
- Each arrow of the cone rule's two model blocks is typed in its own block, so (b) of Q1 is covered. (a) does not arise, because nothing is mixed. (c) is covered because entries of Δ are parameter arguments and are substituted, never relabelled.

## 3. The examples in §3 and the exactness proof in §4

- *The examples.* Both are correct. An η input ending at U₂ breaks (Position) if only open shapes are checked. Declaring only the middle object of the composite to be U₂ passes the erasure test and gives an ill-formed output.
- *Sufficiency.* Correct. Reading each written tree from the leaves, the argument equations give a substitution into the arity, and the arrow equations form the type. Substituting actual arguments needs no presupposition.
- *Necessity.* Correct for heads whose formal arity is well formed: apply the head to its own formal context. The response states this proviso. So "weakest" means weakest among conditions that also ask for a well-formed arity.
- *Termination.* The rank decreases for every generated request. The one increase, a projection placed inside η's new body, adds at most 2 and is covered by the costs.
- *What it is.* The equations are a type check of the computed output, written as equalities between stored records. The prompt said such a check is not an answer by itself. It is acceptable here because §2 gives real conditions when there are no declarations, and the translation satisfies the equations by construction.

## 4. The factorization lemma

Correct. The points asked about:
- **Termination.** Each solving step removes one flexible variable, and decomposing an equation is finite.
- **Bound variables and occurs check.** For p = t with p flexible, the witness value of p has no bound variable and equals that of t. Substitution cannot remove a bound variable of t, and a finite term does not properly contain itself. So both failures are impossible.
- **Dependency check.** Suppose t contains q and the declaration of q depends on p. Then the value of p reaches that of q through arguments, and the value of q reaches that of p through a face, which is a cycle. The accessibility argument excludes cycles. It uses only that a label's result type is built from earlier labels, which holds because generated requests decrease in rank.
- **Naturality when objects are identified.** Every decision reads the pattern, never the values filling the holes. Values that agree by accident are not shared. The set of maximal subtrees without bound variables is stable, since substitution cannot create or remove a bound variable in written syntax.
- **Demanded marks.** Correct as long as no variable is marked. A demanded position then has a former at its root, and that former persists under substitution. Its undemanded arguments are cut as usual.

**Test.** `tools/closed_binder_factorization.py` is a separate implementation. It allows up to three sorts and three arrows, bodies of dimension 1 and 2, nested heads with dependent types, a hidden parameter, and inverses that demand a mark. Two runs (seeds 2 and 3) give:

| | seed 2 | seed 3 |
|---|---|---|
| random typed data, all factored and re-typed | 6,000 | 6,000 |
| random substitutions, all giving the same P and D* | 6,040 | 6,078 |
| of these, substitutions identifying objects | 2,260 | 2,283 |
| solving steps, none meeting a cycle or a bound variable | 136,528 | 139,748 |
| data containing an inverse | 2,405 | 2,421 |
| of these, ill-marked if demands are ignored (control) | 115 | 126 |

It does not test the construction of the operations or the declarations.

## 5. The translation

Correct. Points checked:
- **Declarations over P.** Each generated binder at depth 0 has its index over P. The slots of the enclosing head occur only in ordinary arguments. So it can be declared, and the computed output is the intended one.
- **Exemplars.** A declaration must be a complete occurrence. The model B_i := ∀T.X_i with arrows Λ(x) or Λ(π_gen ; x) is typed, because no arrow of a telescope depends on another. The morphism exemplar uses unitors. Neither uses β or the cone rule, so there is no circularity.
- **Faces.** The β on a face of d, instantiated at s, has the same written end as the copy of that face in the higher β. This is the step that failed under (Reclose), and it holds because the operation commutes with substitution literally.
- **Substitution into bodies.** A bound variable of an outer binder is ambient for an inner one. So naturality of the inner operation gives C(c[σ]) = (C c)[C σ].

**Readings to state.**
1. The translation chooses parameter contexts P that are not prefixes of the ambient context, with arbitrary terms as parameter arguments. The prompt allows this ("applied to arguments ρ : Γ → P").
2. The prompt also says that if a nested occurrence mentions E_k, then E_k is one of its parameter arguments. In the translation E_k may occur only inside a compound parameter argument. The literal reading is not stable under substitution anyway, so it cannot have been a requirement.

**Relation to earlier results.** The comparisons J_k and the failure in K1 are not contradicted. They concern closures chosen over prefixes. With generic parameters no two different closures ever meet.

## 6. Before using it in the kernel

1. **Marked variables.** The response assumes variables carry no mark, and the kernel allows variables declared `inv`. Its treatment of demands is then not natural: a marked variable has no former to retain, while its substitution instance does. *Proposed repair (sketch):* cut at a demanded ambient position too, with a parameter declared `inv`. When an equation identifies a marked parameter with a term, pass the demand on to that term's parameters by the mark rule. Decisions still read only the pattern.
2. **Other formers.** The prompt's signature is the map-into-a-sort form of BREP. FULL, SUB, INIT-style binders, general diagram indices and marked bound variables are outside it. The lemma should extend wherever the typing conditions on the data are equations between first-order terms.
3. **The kernel's encoding.** `LiftB` closes over prefixes and looks terms up. The result asks for positional outputs and generic parameters instead, so the encoding has to change before it can be used.

## 7. Open items

Proposed to "Build comparison cells for closed binders" (owner of S79):
- the marked-variable repair, item 1 of §6;
- the extension to FULL, SUB and the general BREP, item 2;
- Agda: the counterexample of §1 against (U), then positional outputs and the factorization for the map-level signature, item 3;
- a decision on whether closed binders now replace the open formers, with the cost of generic parameters compared.
