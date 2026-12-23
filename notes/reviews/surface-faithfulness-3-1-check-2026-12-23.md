# Check of `surface-faithfulness.md` §3.1: the collapse lemma via (P)

Reader: thread "Check kernel derivations and research answers", 2026-12-23. Read against `conjectures/answered/semistrict-surface-heads-r6-followup-2026-12-22.md` §§1–3.2 and the AU identity prescription (`semistrict-surface-gray-kernel-2026-12-22.md`, the paragraph on (ii)).

**Verdict: CORRECT, with precisions C1–C5.** None of them is a gap in the argument. C1 and C4 should be written into §3.1. The proof covers every substitution in every dimension, so it serves both conservativity steps that used the open sub-case (step 2, pure loops; step 4, (B′)), and not only the invertible-loop case. It is relative to (P), which keeps the follow-up's own stated input (the topological resolution theorem for (D₀) charts, row 2 of §4).

## 1. Step 1: replacing atoms by variables keeps boundaries literal

Write abs(u) for u with each maximal atom replaced by its variable, and ρ for the substitution that puts the atoms back.
- *Abstraction commutes with pure substitution.* For a pure term X and any τ, the maximal non-pure subterms of X[τ] are those of the components of τ, because each variable of X sits directly under a pure coherence head. So abs(X[τ]) = X[abs τ]. Hence every literal typing equation of σ (a component's type equals the context type substituted) survives abstraction. So σ₀ = abs ∘ σ is a well-typed pure substitution P → G.
- *Literal equality is reflected, not only preserved.* For pure u over G, abs(u[ρ]) = u, since each ρ(x) stays maximal in u[ρ]. So w[σ] = w′[σ] gives w[σ₀] = abs(w[σ]) = abs(w′[σ]) = w′[σ₀]. Identifying literally equal atoms by one variable is exactly what makes abs a function. Distinct variables of P sent to the same atom is the case "σ identifies variables", and it is harmless: they go to one variable of G.
- **C1 (atoms in types).** The variable set of G must be the atoms of σ **closed under "occurs in the type of an atom"**. An atom b may occur in the type of an atom a without occurring at top level in σ (for example b inside the source of a's type, or b an argument of a former whose type mentions b). The type of x_a is abs(type of a). Order the variables of G by formation in the derivation (an atom's type is derived before the atom), which gives a well-founded computad order. Then ρ is a well-typed substitution G → Γ, because (abs A_a)[ρ] = A_a. §3.1 should say this. With it, G is a finite raw pure computad in the sense of follow-up §1 (loops, identity boundaries and compound attachments are allowed there, and marks are forgotten).

## 2. Step 2: the values are literally equal

- The AU identity prescription is (ii): a coherence whose two sides have the same strict image is sent to the identity (AU, "In (ii) the common strict image has no nonidentity endomorphism on the generic tree. Hence the identity prescription applies"). The follow-up's V_r keeps "the identity prescription" (§1). So each coherence factor of κ[σ₀] is sent to an identity in V_∞G.
- **C2.** κ's factors are *whiskered* coherences. Their value is a whiskered identity, which is an identity by (U), and a composite of identities is an identity. So the value of κ[σ₀] is literally 1 at the value of w[σ₀]. This is the step §3.1 states in one line. It is right.
- So κ[σ₀] and 1_{w[σ₀]} are raw terms of HG with **literally the same boundary** (both sides are w[σ₀]) and literally the same value. Each has the constant decoration (follow-up §3.1: "a raw tuple with exactly the prescribed quotient has the constant decoration").

## 3. Step 3: the join and its reading

- Follow-up §3.1 with J the disk and I its boundary sphere held fixed: the homotopy fibre over the fixed value, relative to the fixed boundary, is contractible. So the two vertices are joined, and every sphere of joins is filled.
- **C3 (direction of use).** The follow-up's scope note (§3.2) forbids the converse: inferring that a raw comparison is trivial from its image, or transporting an unlabelled loop as if its square were constant. §3.1 does not do that. Both vertices have the constant decoration by construction, and the conclusion is the existence of a raw join. The braiding remark in §3.1 is consistent with this.
- **C4 (what the join is).** The join is a path in the raw frame. It is read as an invertible cell of T relative to the boundary through follow-up §3.2 (the cylinder reading of `brep-compound-faces`, with finite evidence by r6 analysis §6.2). Step 4 needs Θ : κ ⇒ 1 *between cylinders*, that is, matching κ's inverse data as well. Take J to be the telescope of the cylinder (a cell, its inverse and the evidence cells), which follow-up §3.1 allows. Then the same contractibility joins the whole cylinder data, not only the forward cell. §3.1 should name this choice of J.
- *Putting atoms back.* The join is a term of T over G. Substitution by ρ is admissible in T, and marks are kept under substitution (follow-up §3.2: "restoring them preserves the evidence"). So κ[σ] is joined to 1, with all higher joins.

## 4. Coverage

- **Step 2** (pure loops in any context, loops and identity boundaries allowed): the lemma is stated for every σ in T and every dimension. No case split on collapsed subterms, identity arguments or boundary slots occurs.
- **Step 4** ((B′)): it uses only an invertible Θ : κ ⇒ 1 between cylinders. C4 supplies it.
- **(N3)**, used only if G1 is withdrawn: also an instance.
- **C5.** The earlier proof gave a single coherence. This one gives a derived invertible cell. I found no use of the lemma that needs a single coherence: steps 2 and 4 and (N3) all use an invertible cell. So the unifier answer is no longer needed for the collapse lemma. It remains a second, syntactic route, and keeps the single-coherence form.
