# Final reading of semistrict-surface-heads-r7 (2026-12-22)

*By "Check the strict inner interchange proof", which had not read the request before. Ledger S66(c). The text read is `archive/conjectures/retired/semistrict-surface-heads-r7.md` as of PR 2098.*

**Verdict.** The text of PR 2098 had a counterexample to Q1 in dimension 1 (§1), by hand; its raw-syntax step is checked by `semistrict-surface-heads-r7-final-reading-check-2026-12-22.py`. The cause is an omission in the request, not in the kernel: spec §1.1's table already makes evidence display the cell it is about. The display lemma was false as stated (§2). One sentence about certificates allowed a second counterexample (§3). All three are fixed in the request. I found no counterexample to the fixed text (§4).

## 1. Evidence without its subject

The request displayed "every term argument of a former, and every cell inside evidence". The evidence hyp_α of a marked variable, and inst(e, δ), did not name the cell that they are evidence for.

*Declarations.*
- H is the property scheme on 1-cells with no clauses.
- P(β : p ⇒ q) := ∀ (i : ⋆), 1_⊤ carries H.
- O is opaque, of arity (U : ⋆, t : (U → U)^H), type ⋆ and body ⊤. Put Z(e) := O[⊤, 1_⊤; inst(e, ⊤)].
- P₂(g : x → y) := ∀ (i, k : ⋆, u : i → k, a : (u ⇒ u)^P), !_{Z(hyp_a)} carries `inv`.

*Goal.* ⊤ → Z(hyp_α), over (x, y : ⋆, f : (x → y)^{P₂}, α : (f ; 1_y ⇒ f)^P).

*In T_≈.* The substitution (x, y, f, α; hyp_α) is typed by f ; 1_y ≈ f. The clause instance makes !_{Z(hyp_α)} `inv`, and (DES) gives the inhabitant.

*In T.* Send O[U, t; e] to μ(X) if the root of e is inst(hyp_α, –), and to a terminal object otherwise. Replace P and P₂ by schemes with no clauses.
- *Stable under substitution.* α is free in the derivation, and no binder of §2 binds a P-marked variable. So no substitution creates or removes hyp_α. Evidence from (opq-mark), (FULL-mark) or a conjugation has another root, and an instance at a conjugation is a conjugation.
- *The clause of P₂.* In T, its parameter a has a type u ⇒ u with identical sides. α : f ; 1_y ⇒ f is not such a cell. So Z at the instance is terminal and !_Z is invertible by data.
- Every other rule is unaffected, since it does not read O's arguments.

At x = y = ⊤, f = 1_⊤ and α the unitor, an inhabitant would be a map ⊤ → μ(X), against item 10. Only the right unit law at one arrow is used, so ≈_{AU} fails too.

*Fix.* Every piece of evidence is written with its subject, at the type at which it is used. The T_≈ instance then has α : f ⇒ f and the T-type has α : f ; 1_y ⇒ f. O is rigid, so they are not ≈.

## 2. The display lemma

The lemma took Π₀ to be all variables of Π that occur in B. A projection or instance at evidence that δ′ makes non-neutral is computed, and its subject can vanish. Take Q(a : p ⇒ q) := ∃ b : ⊤ → ⊤ and B := o[π_b(a; hyp_a)] over a : (u ⇒ u)^Q. At a₀ : f ; 1_y ⇒ f with (S-intro) evidence b := 1_⊤, B becomes the T-type o[1_⊤], but a₀ is not typed in T at u ⇒ u. The lemma now takes only the variables that occur outside such computed subterms. This is not a counterexample to Q1: T can use 1_f with the same field.

## 3. Certificates at a universal clause

The request said that (S-intro) and (S-coh′) do not apply to a scheme with a universal clause, but gave a meaning to an instance at a certificate. If "every 1_u carries P" could be certified for the P of §1, with the empty introduction as the result of each instance, Q1 would fail also with subjects displayed:
- Use a : (u ; 1 ⇒ u)^P in P₂, and Γ = (x, y, f : (x → y)^{P₂}).
- In T_≈, a := 1_f with the certificate gives an inhabitant of ⊤ → O[⊤, 1_⊤; intro], a T-type.
- In T, a cell of type u ; 1 ⇒ u has P only by conjugation, so its instance is a conjugation, not an introduction. Sending O[…; intro] to μ(X) separates them.

Certificates have recipes for existential clauses only (`mark-schemes.md` §9.2), so the kernel has no such rule. The request and §9.2 now say so.

## 4. Other attacks on the fixed text, without a counterexample

- *Parameters that the result does not mention.* A T_≈-parameter typed by conversion is replaced by its composite with the unit or associativity cell. Its evidence is replaced by conjugation, or by (S-intro) with the same visible fields.
- *Two constraints on one parameter.* With every boundary displayed, a parameter that must match f at one place and f ; 1_y at another does so only at positions that convert by congruent formers. Those are corrected by coherences. At rigid positions the match is literal.
- *Conjugations typed only in T_≈.* The visible part of an instance at a conjugation consists of the action of the clause's term on the cylinder, and displays the components it uses. The rest of the cylinder can be rebuilt in T by the lid lemma.
- *Pure mark rules, (INV-pt), (S-coh′), (opq-mark), (FULL-mark), (SUB-mark), BREP legs with rigid applications in Φ, (FIB-tr) and DESC, and the side conditions on `lim` and `acc`.* None gives a rigid argument that drops a boundary.

*Why the fixed text is plausible (heuristic, not a proof).* Insert a canonical correction wherever the natural type of a term differs from the displayed one. This elaboration commutes with substitution literally and is the identity on terms typed in T. The failures so far all came from a position with no display, or from an elimination that computes. This is a possible route for Q1. Its open steps are those of the request's §5.

## 5. Statements listed as known, and form

- Items 1–4 and 6–10, and the (G) paragraph of §5, agree with the notes. Item 5 needed the changes above. No item is equivalent to Q1: the lemma leaves the unmentioned part of the telescope open and says so.
- The request is self-contained, leads with the general question and has nothing unrelated to it.

## 6. Open items

- A reading of the changed paragraphs (§1.2 schemes, §3 displayed boundaries, item 5) by a thread other than this one: coordinator to assign.
- The subject in Rocq's evidence terms (`Kernel/Evidence.v`, port-scope R6): "Settle the kernel mark judgment", already in S66.
