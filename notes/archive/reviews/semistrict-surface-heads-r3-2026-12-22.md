# Independent check of the heads-r3 response

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger S66(c). Object: `conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md`, since filed as `conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md` and its script, against the prompt `semistrict-surface-heads-r3.md` on main. Argument level. The script was re-run and exits 0. I wrote no script and no Agda.*

**Verdict.**
- **The counterexample is correct for Q1 as worded.** It depends on a gap in the prompt: the prompt never says what the result type of a binder may be. For binders whose result type is a fixed type expression in the parameters and the body, Q1 stays open.
- **The positive criterion (§6) is correct, with one missing condition** (side conditions of the binding rules, §4 below). Its condition 3 is close to conservativity itself, so it is a reformulation to prove things with, not a test that settles the kernel.

## 1. Is the binder H allowed?

| Prompt text | What it says |
|---|---|
| §1, operation heads | h has "a type A_h over" its arity, and h[σ] : A_h[σ] |
| §1, binders | "takes, besides its free parameters, a body". Nothing about the result type |
| (C1) | the action has "the cylinder type from h[ι⁰] to h[ι¹]" |

- H's result type is r₀ ⇒ r_{π(s)(0)}, where π(s) is found by reading the syntax of the body s and testing whether an argument is literally the bound variable. It is not a type over the parameters and a generic body.
- The binder paragraph does not forbid this, and the response says so openly. So this is a valid counterexample to the text, and the text was loose.
- It is not a binder in the sense the question intended. On a generic body, H has no result type, so there is no generic action to ask for. (C1)–(C5) then only constrain H on raw bodies, one pair at a time.
- The failure shows up as follows. The raw loop u_i ; P_{i,j} ; u_j⁻ˡ, with the transport inserted, is fixed by π. The surface loop u_i ; u_j⁻ˡ, without it, is swapped. So the family distinguishes a surface body from its raw repair. A type expression that uses the body only by instantiating it cannot make this distinction by itself; it could only do so through its other heads.

**The gap matters for the kernel.** Its binders do compute result types from a body. Cone(Γ; c) is "computed, not checked: it is a function of Γ" (spec §6.1), by recursion through the boundary terms of Γ (§5.4.2), and Desc^μ(Γ; γ) is too (§9.2). These functions are not type expressions with a metavariable. So the repaired question should not simply restrict to type expressions and stop there. It needs a second clause for computed types (§5 below).

## 2. (C1)–(C5) and strict substitution

They hold. Points checked:
- **B.** The action P_{s,t}(v) = (u_s(a)⁻ˡ ; v) ; u_t(b) needs the index s of a raw body as a closed term. By §3 of the response every raw loop at a fresh point is weakened from the point, so the index is unique and ambient substitution does not change it. Families of constants indexed by bodies were already used in round 2, which the prompt cites as valid.
- **(C2′), (C3), (C4) for B.** The three bit equations are right. For (C4), Θ contains an `inv` 2-cell v ⇒ v′, so |v| = |v′| holds at every admissible valuation. The heads are chosen on generic diagrams and then substituted, so the equations h̃[C][τ] = h̃[C[τ]] are literal.
- **u_t, E, inverses and lines.** The action squares have equal bits. The leg of the square for u_t is the action of B at a fixed body, as (C1) demands.
- **H.** Any two raw bodies select r₀. So its boundary is the given cylinder on r₀, and the 3-dimensional filler gives (C1). There is no condition for the converted body, because the prompt asks for T-terms over T-data.
- **Z, E, D.** Their actions are uniform terms with the body as an argument. They are vacuous in fact, since no raw body exists.
- **(C5) and closure.** From dimension 3 up there is a marked filler on every parallel pair, with literal faces. It fills every remaining boundary, and its own action is the filler one dimension higher.
- **Contractibility (Q2).** Correct. Over a, b, v the raw arrows B(a;s) → B(b;t) all have bit |v|, by the potential that is 0 on the tree at a and |v| on the tree at b. So any two actions are joined on the generic context, and fillers do the rest.

## 3. The raw invariants

All three hold. I re-derived the induction.
1. *Loops at a fresh point.* The arrow formers are variables, u_t, E, inverses, line operations, and identities (an accepted coherence between objects lives over the point). A variable of the ambient context cannot end in the tree at x, and E needs the impossible premise. The remaining edges are tree edges. So a raw loop crosses the edge u_i(x) equally often in both directions, and its permutation is trivial.
2. *Faces of 2-terms.* The cases are variables (admissibility), truth-table heads (by declaration, at the induced valuation), H (its two faces are literally equal by 1), D (no premise), coherences, operations and the two inverse laws. Fillers of dimension ≥ 3 create no 2-terms.
3. *No premise for Z.* Give ambient arrows bit 0 and l bit 1. The valuation is admissible because there is no 2-variable over l. Then l ⇒ 1_z contradicts 2.

The induction is well-founded: 1 and 3 are applied only to the strictly smaller body derivation. The map π also respects ≈, since no equation identifies a non-variable object with a variable. So the surface derivation is legitimate. A closed raw object would need a smaller closed object or a premise for Z, so ⋆ is uninhabited in T in the empty context. **The least failing dimension is 0**, for both relations, since only 1_y ≈ 1_y ; 1_y is used.

## 4. The positive criterion

The proof of return is correct. Points checked:
- **Boundary correction.** At step k the faces below k are already exact, so the actual and requested k-faces are literally parallel and condition 3 applies. Composing at cut k with comparisons labelled 1 changes no label, by the wide unit laws. It leaves the lower faces alone. At k = 0 the comparisons are arrows between objects of equal label.
- **Pure heads.** The replacement of a head whose faces were typed by conversion uses fullness on pasting contexts (`lax-sc-completeness.md`, Theorem 1). The representatives also satisfy the variable condition, because the variables of a term are determined by its image (Lemma 4.2 there). The response does not mention this.
- **Binders.** Condition 2 gives a raw bound telescope with the right labels, and the body is translated over that telescope at the prescribed raw type.

**Missing condition.** A binding rule may have side conditions other than typing, such as an `inv` premise on a body or parameter, positivity of a signature, or a restriction on the shape of Γ. The translated raw data must still satisfy them. Condition 2 covers only declared marks. Add: *2′. The side conditions of each rule depend only on labels, or are preserved by the translation.*

**How strong condition 3 is.** Take labels to be classes of ≈.
- Suppose p and q are raw, literally parallel and p ≈ q. Then p → q ≈ p → p, which is inhabited. So conservativity implies that p → q is inhabited in T.
- Conversely, condition 3 implies conservativity, given 1, 2 and 2′.

So for these labels the criterion says that conservativity is equivalent to the existence of raw comparisons between equal raw terms, up to the mark and label of the comparison. That is a real simplification, since typing by conversion disappears from the problem. But condition 3 still has to be proved. Between p and q the equality may pass through expressions with no raw type, and an action of each head handles one step at a time.

**For the kernel.**
- Condition 2 is a concrete check, and it is not automatic. For the cone shape, P(coh_{Q,B}[γ]) = Π(Q, B)[Cone(γ)], where Π is a chosen filler. The cones over (f ; g) ; k and f ; (g ; k) therefore use different fillers. They have equal labels only if the labels identify these fillers.
- Coarser labels are allowed, and condition 3 then asks for raw comparisons between the two fillers. Relative coherence on join contexts is the natural source.

## 5. Consequences

1. Conjecture 4.1″ of `r222-full-kernel.md` is false if binders may compute their result type arbitrarily. It should state the class of binders.
2. Suggested hypothesis for a revised question: *the result type and the bound telescope of a binder are either type expressions in its parameters and a generic body, used only by instantiation, or functions of the body that respect the following relation.* The relation is the least congruence, stable under substitution, that contains ≈ and identifies the action comparison of a head at ≈-related arguments with the identity.
   - H violates the second clause. The bodies u_i ; P_{i,j} ; u_j⁻ˡ and u_i ; u_j⁻ˡ are related, because P_{i,j} is the action comparison at i ≈ j, and H gives them the types r₀ ⇒ r₀ and r₀ ⇒ r₁.
   - Asking only that the function respects ≈ is not enough, since H does.
   - Whether this hypothesis suffices is not known. It does not assume condition 3.
3. The criterion gives an in-house route for the kernel: define labels, check condition 2 for Cone, Tr and Desc^μ, then attempt condition 3.

## 6. Open items

All are for "Settle what the surface may identify" (owner of S66(c)), proposed:
- Q1 for binders as in §5 item 2.
- Condition 2 for Cone(Γ; c), Tr_n(Γ; c) and Desc^μ(Γ; γ), and side conditions (2′) for the kernel's rules.
- Condition 3 for the kernel's heads.
- Agda for the raw invariants of §3, if the counterexample is to be cited beyond argument level.
