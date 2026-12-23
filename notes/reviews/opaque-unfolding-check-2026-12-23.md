# Check: unfolding opaque definitions in the present kernel (`opaque-definitions.md` §4.5)

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request. The author is "Review the conservativity reduction proof" (PR 3174). The questions: does the cell ϑ always exist, do the transports pile up over nested definitions, and is the theorem stated for the kernel as on the sheet? Level: paper argument.*

## Verdict

- **The cell ϑ_c always exists for maps.** For cells of higher dimension it did not have a well-formed type, because of a gap in the program of the sheet's §6, not of this note (P1). With the repair of P1 it exists in every dimension.
- **The transport is needed in one more place** (P2).
- **It does not pile up** if all opaque definitions are unfolded in one pass (§2). Unfolded one at a time, the moves are nested, though still finite.
- **The theorem is not yet stated for the kernel on the sheet.** §4.1 has marks and the clause (opq-mark), which the sheet does not have. Statement in §3.
- **Conservativity for judgments without opaque heads holds.** ✓

## 1. The cell ϑ

**Existence.** For a map c over Γ, Δ, both nat_c(h) and the program's cell P(c) have the type c[σ] ; T(h) ≡ S(h) ; c[τ]. At h = 1_σ both are the unit cell: the first by (nat-β), the second because h_d is 1 there and each step of the pasting is a coherence, by (coh-β). The determination lemma then gives ϑ_c. It asks only that the second candidate is a term over the signature of h, and P(c) is one. So the argument does not depend on whether P(c) contains nat in turn. ✓ One can choose ϑ_c so that at 1_σ it is the comparison of the two unit cells (correct it by its value there). The case of (unit) needs this.

**P1 (a gap in the program, `spec/kernel-summary.md` §6).** (nat) is stated for maps c : (S₁, …, Sₙ ▸ T). The program ends with "in every other case it is nat_u(h)", and u can be a cell a → b: an opaque cell, a β cell [σ]_e, or a cell whiskered by S(h). For cells, nat_u is the *derived* term of ch. 9 §9.3. Its ends are moved along nat_a(h) and nat_b(h). The type of a morphism needs them moved along h_a and h_b. If a is a composite, h_a is the pasting, and this is a different term. So the type of the morphism is not well formed, unless ϑ_a and ϑ_b are used **inside the trusted program**, which would then have to contain the determination lemma.

*Repair.* State (nat) and (nat-β) for a multimap or a cell c between multimaps, with the type that the program gives:
```
(nat)     c : (S₁, …, Sₙ ▸ T)          nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ]
          c : a → b or a ≡ b, between such    nat_c(h) : mv(c[σ] ▹ T(h); h_a, h_b) ≡ S(h) ◃ c[τ]
```
This is the clause for an entry r, read at any cell. It is sound and adds no strength, since the derived term moved along ϑ_a and ϑ_b has this type. h stays a morphism, and never a cell between morphisms, so F1 of `kernel-combination-attack.md` does not come back. The program recurses on the length of Δ, then the dimension of u, then its size. My earlier statement that maps are enough (`sheet-section-6-draft-check-2026-12-23.md` §2) is right about strength. It overlooked that the program needs the term for cells with exactly this type.

**With P1,** ϑ_c exists for cells too, by the same lemma applied at the loop shape. In the unfolding, the ends of c may themselves change: for c : a → b, the program over 𝕊 + o moves along h_a computed with nat at opaque heads, and the program over 𝕊 along the pasting of the unfolded a. So the move for c uses the ϑ of all lower ends. mv has an argument for each of them, and the dimension is finite. ✓

**P2 (sources and targets).** §4.5 moves the cells h_r at the entries r, and says that ‖–‖ = |–| unless an opaque head is in the boundary of a cell entry. An opaque head can also be in a term *inside* a covariant expression. *Example:* d : X → T with T := ∀(a : W → X, b : W → X, r : a ; o[s] ≡ b), for s : X → X an earlier entry. T(h) is the lift of the cone moved along h, so it contains h_{a ; o[s]}, and it is a different map after unfolding. The type σ_d ; T(h) ≡ … then changes at an *operation* entry. One needs ϑ_T : T(h)⁺ ≡ T(h), which is the action of Λ on the ϑ of the terms in T, by (coh′). It exists by recursion on T. So the move has to be made at every entry and at the type of nat_c, along ϑ_S and ϑ_T too, and the condition in Theorem′ is "no opaque head whose arguments mention an entry occurs in the signature, or in c".

**Substitution.** Fact 1 needs ‖t[γ]‖ = ‖t‖[‖γ‖] as expressions. "ϑ is natural in substitution" would only give it up to ≡. It does hold literally, for this reason: the program treats terms over Γ as closed and never looks inside them, and a substitution in Γ changes only such terms. So ϑ is built from the form of c over the entries, which the substitution does not touch. A signature's entries are bound, and nothing is substituted for them inside the former. ✓ The note should say this.

**The proof of Theorem′.** The sentence "every type is invariant along ≡ by transport" is not enough by itself, because the kernel compares types literally. What makes the induction work is where the moves are put: ‖–‖ commutes with every head, moves the components of a morphism into the 𝕊-form where a rule takes a morphism, and moves them back where a rule gives one ((lift), (unit)). Then ‖t‖ : ‖A‖ literally. At (unit) one needs that the moved identity morphism is the identity morphism, up to ≡. That is the choice of ϑ at 1_σ above. ✓

## 2. Nested definitions

Let o₁, …, o_n be a telescope, with bodies that use earlier ones.
- *One at a time, last first.* The unfolding of o_n puts in terms ϑ that contain o₁, …, o_{n−1} and morphisms. The unfolding of o_{n−1} then moves inside these. The result is finite, but the moves are nested n deep, and their size can grow by a factor at each step.
- *All at once.* Define ‖o_i[σ]‖ := ‖b_i‖[‖σ‖] by recursion on i, with ‖–‖ into 𝕊. At each occurrence of a morphism, compare the program over 𝕊 + o₁ + … + o_n with the program over 𝕊 on the fully unfolded term, once. ϑ is a term of 𝕊 and contains no opaque head. **So there is one move for each entry of each morphism, whatever n is.** ✓

The two results are joined by a cell: mv(mv(x; ϑ); ϑ′) ≡ mv(x; ϑ · ϑ′) is a coherence, and any two choices of ϑ are ≡ by the lemma. The theorem should be proved for the whole telescope at once. The spec (ch. 1 §1.6) unfolds a telescope together already.

A client is checked against the interface, so no move is ever computed in ordinary checking. Moves are only needed for tests such as `--unfold-opaque` and for the canonicity evaluator. The latter unfolds first, and never evaluates a cell, so they do not affect numerals.

**A consequence for blocks (P3).** Inside a block the definitions are transparent, and at its end the interface has to unfold to the type at which the body was checked (§3.2 of the note, and ch. 1 §1.6: |Δ_o| ⊢ b_o : |B_o|). If B_o contains a morphism of a signature that mentions an earlier opaque o₁, then ‖B_o‖ and the transparent type differ by a move. The comparison fails and the block is refused, although the definitions are right. This is safe, since it only refuses. The elaborator can put in the move, or the body can be written against the opaque o₁. The admission premise should be ‖Δ_o‖ ⊢ b_o : ‖B_o‖.

## 3. The statement for the kernel on the sheet

> **Theorem (opaque definitions add no power).** Let 𝕊 be the kernel of the sheet, with its operation symbols, and 𝕊⁺ its extension by a telescope of opaque definitions, each with a body admitted as above. The only rule for them is (op). There is a translation ‖–‖ from 𝕊⁺ to 𝕊, commuting with substitution, such that
> 1. if J is derivable in 𝕊⁺, for J one of Γ ⊢, Γ ⊢ A, Γ ⊢ t : A, Δ ⊢ σ : Γ, with multimaps and cells of type ≡ included, then ‖J‖ is derivable in 𝕊;
> 2. ‖–‖ is the identity on expressions without opaque heads. So a judgment without opaque heads is derivable in 𝕊⁺ exactly when it is in 𝕊;
> 3. ‖–‖ replaces each head by its body, and moves the components of a morphism along the cells ϑ. It is plain unfolding where no opaque head with an argument over the entries occurs in a signature or in the c of (nat);
> 4. every model of 𝕊 is a model of 𝕊⁺, with ‖–‖ for the interpretation.

*What to drop from §4.1 and §4.3 for this statement:* marks, M_o, (opq-mark), and the rows about mark clauses. Data such as invertibility are further definitions in the telescope. The Agda theorem is about the older system and covers neither the program of §6 nor the moves. The note should say so.

**P4 (constants in coherences).** The sheet's §2 allows "closed constants" in the context and type of a coherence, while the definition of a pattern in §4 says "variables and coherences". An opaque constant without parameters is a closed constant, and after unfolding it is no longer one. So with the reading of §2 the case (coh) is not stable by the plain argument. Ledger S76(b) found that such constants never occur in a derivable coherence type, for the older rule. The simplest repair is to delete "and closed constants" in §2, which makes it agree with §4.

## 4. Owners

| Item | Owner |
|---|---|
| P1 and P4 on the sheet, and in ch. 1 and ch. 9 | "Rewrite the kernel summary sheet" |
| P1 in Rocq, when cell entries are added | "Prove SUB's binder laws" |
| P2, P3, §2 and the statement of §3 in `opaque-definitions.md` | "Review the conservativity reduction proof" |
