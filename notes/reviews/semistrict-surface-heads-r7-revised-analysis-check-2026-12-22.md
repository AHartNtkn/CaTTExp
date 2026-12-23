# Check of the answer to the revised r7

2026-12-22. Reviewed: `conjectures/answered/semistrict-surface-heads-r7-revised-analysis-2026-12-22.md`, with its `.ktt` and `.py` files, against the request `archive/conjectures/retired/semistrict-surface-heads-r7.md`. The reviewer did not write either.

**Verdict: correct, at argument level.** Q1 is false in dimension 1 for the relation ≈ of the revised request. The defect is in the surface relation. Nothing here suggests an inconsistency in the kernel.

**The example in one paragraph.** A user declaration has a parameter a : u ⇒ u and a conclusion that contains a but does not contain u. The surface supplies the right unitor f ; 1 ⇒ f for a, because f ; 1 ≈ f. The conclusion is then a type that the kernel accepts, and the kernel cannot inhabit it, because there the unitor is not a cell u ⇒ u for any u.

## 1. The declarations are legal

- **H** has no clauses. Two pieces of evidence have no projections to compare, so it is a property scheme under §1.2's definition. It has no universal clause, so (S-intro) and (S-coh′) apply to it.
- **O** has a context as its arity, and variables of a context may carry marks. A substitution into a marked variable includes evidence. So O may take evidence as an argument, and §1.2 says that this evidence is part of the term. The body is ⊤ and O exports no mark.
- **P** has one universal clause. The request puts no restriction on its term s, so s may contain O, FULL introductions and FULL-mark evidence. The result scheme `inv` is a property, so P is one too, and its instances are not rigid.

## 2. The goal, and the surface derivation

- **The goal is a kernel type.** Z(a, e) is formed for a between any parallel u′, u. Its parts F_a, J, G, p and j need only a and e.
- **The match is literal.** I substituted (x, y, f, a₀; e₀) into the clause and compared the parts:
  - F_a becomes Full(⊤; y. a₀ H).
  - The premise evidence of ⟨x⟩ is e₀, weakened, so the body of G becomes 1 at ⟨x⟩ with evidence e₀.
  - The intro evidence of p, and the FULL-mark evidence b, are the same trees as in the goal.
  - The five terms and the evidence given to O agree. u occurs only in the type of a, so it does not appear.
- **One conversion is used.** It retypes a₀ from f ; 1 ⇒ f to f ⇒ f. No congruence inside O or inside an instance is used, so rigidity does not block it.

## 3. The separation

The interpretation sends O[…; e] to the empty initial model if e has the label b, and otherwise to a terminal object K. P becomes the empty property. I checked these steps.

- **Exclusion holds.** Evidence labelled r sits at a cell whose faces are v ; 1 and v. The first strictly contains the second, so they are never the same raw term. So no raw instance of the clause has label b, and each one asks only that the map !_K : K → ⊤ is invertible, which it is.
- **Stability holds in the form needed.** The labels are not stable under every substitution: a marked variable of type u′ ⇒ u can be replaced by the unitor. That is harmless, because the only rules that substitute into an H-marked variable are (op) at O, whose type is ⋆, and the instance rule at P, where Exclusion applies. The points and entries bound by the formers of §2 are never H-marked. Under those substitutions the label r is fixed, since the coherence head is fixed. The label b is fixed because its test asks for the bound point x of the FULL, and a substituted term cannot contain x.
- **Interpreting O by its evidence is allowed.** No rule of T relates O at two pieces of evidence for one cell. Uniqueness for a property scheme joins projections, and H has none. T identifies only identical terms, evidence included.
- **Conjugation** gives label n. An instance at conjugated evidence transports its parameters back and uses a raw instance, so Exclusion applies there.
- **(FULL-mark)** is read at the generic body and not at the point, so skipped identities in p do not matter. At H and at P* the empty intro is available in any case.
- **(INV-pt)** goes through. α still does not mention the bound point, that point has no H-mark, and neither replacement object is the empty limit, which has its own case in the rule.
- **(op), BREP, SUB, descent, T-init and the planar rules** are replayed with translated premises. O cannot occur in a coherence's pasting data. The replacement objects are closed, so they satisfy every side condition on bound variables.

At x = y = ⊤ and f = 1 the goal becomes ⊤ → ∅, which item 10 excludes.

**Scope of the separation.** It relies on §1.2's rule that evidence is part of the term. Spec §3.9 lets projections of a property scheme ignore the evidence. In a kernel that ignored property evidence in the arguments of O as well, this proof would not apply, and the example would need another one.

**The two files.** `kcheck` accepts the `.ktt` file (27 items, 0 failures). It uses `inv` in place of H and does not contain P or the interpretation, so it checks the typing of the parts and no more. The script passes (882 substitutions, 745 binder tests). It is a bounded test of Exclusion and Stability on a toy syntax, not a proof.

## 4. Does the request exclude it?

No. The nearest sentence is in §5: a rigid application whose arguments are typed only by conversion must be replaced by one typed in T. It describes a step that a proof would need. It is not a rule of T_≈, and an instance of P is not rigid.

## 5. What makes it work

**The essential feature is that the result hides the type at which a parameter was used**, together with an opaque definition in the result. FULL does the hiding here: Full(⊤; y. a H) contains a and not its faces. If terms showed those faces, the clause would give O at a₀ : f ⇒ f and the goal would ask for O at a₀ : f ; 1 ⇒ f. O is rigid, so these would differ and the derivation would stop. This shows that the derivation fails, not that Q1 then holds.

**The universal clause is not essential.** Replace P by a second opaque definition, declared in one block with O:

  q : ⊤ → Z(a, hyp_a) over Π = (i, k, u : i → k, a : (u ⇒ u)^H), with body 1_⊤.

In T_≈, q[x, y, f, a₀; e₀] inhabits the same goal. In T the same interpretation separates them, with q sent to a point of K: by Exclusion every raw application of q has label n. This variant is simpler, since it needs no scheme P and no inverse evidence. The body is checked with O unfolded, as spec §1.4 allows. The request does not state that convention, so for the request as written the researchers' version is the safer one. `tools/researcher-checks/r7-revised-2026-12-22/two-opaque.ktt` checks the typing, with `inv` in place of H: the goal's object is formed at the unitor, q applies at 1_f, and q is refused at the unitor.

So restricting universal clauses to pure terms, which the answer mentions, would not repair Q1. The variant also refutes obligation O2 of `kernel-soundness.md` §42.1.

## 6. Suggested repair

| Repair | Blocks the answer's example | Blocks the variant |
|---|---|---|
| Pure terms only in universal clauses | yes | no |
| Substitutions into rigid formers must be typed in T | no: the instance of P is not rigid | yes |
| The same, for instances of universal clauses too | yes | yes |
| Rigid arguments are compared together with the types they are used at | yes | yes |

I recommend the last. Two applications of a rigid former would be ≈ only if their arguments are identical *with every subterm's type displayed*, under binders and in evidence. It keeps all declarations and still lets the user apply a lemma at a converted type. The cost is that the surface refuses such a result where the other type is expected, and the user has to write the comparison cell. It follows the reason already given for rigidity: O has no action, so nothing relates its values at two different typings. Whether Q1 holds after this repair is open.
