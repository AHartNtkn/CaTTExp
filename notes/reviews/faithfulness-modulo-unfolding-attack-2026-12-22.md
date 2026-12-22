# Attack on "faithfulness modulo unfolding" and (S-∀-nat) (2026-12-22)

*Reading of `conservativity-reduction.md` §9 ("Design after the fourth answer"), by the thread that checked the third r7 answer. By hand, nothing machine-checked. Ledger S66(c).*

**Findings.**
1. Unfolding does remove the BREP example of `semistrict-surface-heads-r7-display-analysis-check-2026-12-22.md` §5: the type becomes λ ⇛ λ.
2. (S-∀-nat) as written is **unsound** if the clause context Π has an entry marked with a proof-relevant scheme (§1). The fix is to ask for a comparison of the two pieces of evidence.
3. As written it also has only one level, and it is not a lift in (FULL-lift)'s pattern (§2).
4. Its soundness needs a changed meaning of universal clauses. The interpretation behind Theorem 9.5 does not validate it (§3).
5. I found no counterexample in the fixed kernel without opaque definitions and without neutral proof-relevant instances (§4). This is a search, not a proof.
6. The remark in §9 that no kernel rule has the shape of the fourth answer was wrong, since BREP has it. PR 2151 has corrected it.

## 1. Marked entries of Π need compared evidence

The rule asks for "a cylinder δ ⇝ δ′ in Π (with evidence for its marked entries)". Read literally, a marked entry needs evidence at each end and an `inv` cell between the subjects. That is not enough.
- Let Q(a : p ⇒ q) := ∃ Z : ⋆, R(f : x → y) := ∃ Z′ : ⋆, and P(f : x → y) := ∀ (i, j : ⋆, p, q : i → j, a : (p ⇒ q)^Q), f carries R.
- Over f : (x → y)^P take δ and δ′ with the same cells, and evidence for Q by (S-intro) with Z := ⊤ and Z := 0 = μ(X). The cylinder on cells is the reflexivity cylinder.
- The rule gives a map Z′(inst(e, δ)) → Z′(inst(e, δ′)).
- Interpret the P-structure of f as the one that returns the Z of its argument. This is a legitimate structure, also if clauses are read as functors, because Z is part of the data of δ. The map would then be ⊤ → 0.

*Fix.* A cylinder on an entry a : A^Q consists of ã and a cylinder of Q-evidence over ã: a comparison of every projection, instances included. It is automatic for a property scheme. Round 1 of the table meets the corrected premise when the two (S-coh′) choices are joined by coherences, which its Q allows.

## 2. One level is not enough, and there is nothing to lift against

(FULL-lift) and (tr-lift) say that a restriction is an equivalence, so all higher data come from lifts. An instance has no such restriction, because a clause context with object variables is not represented by an object. So "given as a lift" does not define the rule.

The rule must then supply (C1)–(C5) itself, in every dimension:
- *(C4) is needed.* Take parallel cylinders C, C″ with C ≈ C″. Congruence makes the type N[C] ⇒ N[C″] inhabited in T_≈ by an identity. The one-level rule gives no term of it in T. I have no proof that there is none.
- *(C2′) and (C3) do not follow.* Composing every N[C] with one fixed automorphism still satisfies the one-level rule. This is a comparison chosen separately from its laws, which is the kind of defect that round 5 found in FULL's η.

A form that would do is a finite block per dimension, like (CF-hom): the action on k-cylinders relative to a given action on their boundary, with uniqueness one level up.

## 3. Soundness changes what a universal clause means

"A universal clause is a section over the ∞-category of substitutions" is a choice, not the current semantics. In `mark-schemes.md` Theorem 9.5, the ∀-component φ is applied to one Π-instance at a time, and nothing relates its values at equivalent instances. A φ that is not natural refutes (S-∀-nat).

With the rule, the ∀-component has to be natural along invertible cylinders. To redo: the tower semantics, Theorem 9.5, and the Agda towers (`Schemes/Tower.agda`, `Schemes/EvidenceProj.agda`). No existing evidence breaks, since user schemes with a universal clause have no introduction rule. For property schemes such as `ps` and `grpd_k`, naturality is automatic.

## 4. The fixed kernel without rigid heads

The BREP example needs a head that treats R[1_B] with exported evidence differently from every generic argument. What could play that part:

| Candidate | Result |
|---|---|
| Destructors, FULL, SUB lifts reading `inv` or property evidence | two pieces of evidence give joined results, so no separation |
| Projections of a proof-relevant existential mark | neutral only at a variable; otherwise computed |
| (S-coh′) choices at two presentations of one coherence | the chosen cells are coherences with the same image, so they are joined |
| Rules that read a written form: (FULL-mark), (SUB-mark), and (INV-pt) at W = ⊤ | premises accept evidence, so conjugation by the coherence covers other presentations |
| Side conditions on which variables occur | A, U, D₀ and (ii) keep the variables, counted with those of the types |
| Object-mark data, truncation fillers, CF and FIB-tr data | contractible, or half-adjoint with derived comparisons |
| A pure coherence loop left when two words become literally equal under a substitution | trivial for A, U and D₀ loops by r7 item 1; the self-braiding of item 4 is an interchange, which ≈ does not contain |
| The same loop through a former's action | trivial if the action's reflexivity cells match e; this is (B′), which is open |

So the likeliest place for a remaining counterexample is (B′): specialize a BREP body at a point where a conversion becomes literal, and ask whether the action of the inserted coherence is the identity there. The formers for which (FU) is open in r7 Q2(iii) were not examined.

## 5. The collapse lemma (added after PR 2151)

PR 2151 corrects the remark in finding 6 and adds a *collapse lemma* to §9: if w ≈ w′ by A, U and D₀ and w[σ] = w′[σ] literally, then κ[σ] is joined to the identity. It covers the pure row of §4. **It holds for one coherence κ = coh_{Δ, w → w′}[τ], and loops in the substituted terms do no harm** (argued). The proof should be changed:
- Unify w and w′ as raw terms over the pasting context Δ, *before* looking at τ and σ. Every literal equality w[τσ] = w′[τσ] factors through the most general unifier m : Δ → Δ′.
- If Δ′ is a pasting context, then κ[m] is a coherence between two equal words over Δ′. One coherence of T joins it to the identity, and substitution carries that cell to κ[σ]. The terms put in place of the variables of Δ′ play no part, loops included. This answers the note's second "to check".
- The note says that the collapsed variables go to identities 1_t. In general they go to closed *trees* of identities: 1 ; f and f ; 1 collapse at f := 1, but (1 ; 1) ; f and f ; (1 ; 1) at f := 1 ; 1. The argument is unaffected.
- *Why Δ′ is a pasting context, for 1-cells and A, U.* A letter of the linear word can only be matched with a subterm that covers the same non-identity letters, so with itself or with a tree of identities. Deleting such letters leaves a linear word. `tools/researcher-checks/collapse-2026-12-22/unify_words.py` confirms this for all pairs of words with up to 3 letters and 5 leaves (29,023 pairs, 1,785 unify).

*Still to do.*
- The same statement about Δ′ in dimension 2 and above, D₀ included. There a collapsed 2-cell also identifies its two faces, and one must exclude that a single face of an uncollapsed cell becomes an identity, since that would turn Δ′ into a context with a loop.
- Conversions made of several coherences, with formers between them. A composite can return to the same term without each step collapsing. That case is item 2 of r7 for pure terms, and (B′) for formers, not this lemma.
