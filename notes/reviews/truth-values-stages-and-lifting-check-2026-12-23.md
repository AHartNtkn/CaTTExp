# Check of the stages and lifting answers on truth values (S125-R)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. By hand, argument level. Read from commit dbd7129f: `conjectures/answered/truth-values-from-initial-algebras-stages-2026-12-23.md` (here "Stages") and `conjectures/answered/truth-values-from-initial-algebras-lifting-2026-12-23.md` (here "Lifting"). Both answer part of the prompt `conjectures/answered/truth-values-from-initial-algebras-prompt-2026-12-23.md`. The signature check is against `spec/kernel-summary.md` §6 (*Signatures*, *Carriers over an object*). The places to press were initiality inside the induction (Stages §§1, 2), both directions of the theorem (Lifting §1), and whether the indexed presentation is a first signature.*

## 0. Verdict

- **Stages §§1 and 2 hold.** Both uses of initiality are sound: the restriction to a lower set is initial, and so is the pullback to a parameter object. The induction uses the initial model on the strict predecessors without circularity (§1 below).
- **Stages §§3 and 4 hold** once (∗) is read as the full truth calculation on Σ, with ⊥ false (T-1). §5 is a sketch and its argument is right.
- **The Lifting theorem holds in both directions.** "Congruence" has to be read infinitarily (I-1). §§2 to 4 hold, and §2's converse for (B) needs T-1 too.
- **The indexed presentation is a first signature of the sheet.** One entry has to be rewritten: the order as "a subsingleton sort over pairs" is the form the sheet refuses. Written the way N is written for the reals, it passes (S-1, §3 below).
- **Write-ins:** T-1, I-1, S-1, B-1, D-1 and K-1, below. None of them changes a result.

## 1. Stages: initiality inside the induction

**Every element is a head (§1, first detail).** Let S be the image of the sum of the head domains, evaluated at the initial model A. Every operation, applied to S, lands in S by its own summand. S, with the order pulled back, satisfies every rule: the order fibres are pulled back, and equality in S is equality in A, so rule 3 and the least upper bound rule restrict. The initial map A → S, followed by the inclusion, is the identity. This holds.

**The lower set (§1, second detail).** Let L ⊆ I be downward closed and M a model of the signature restricted to L. Put Ext(M)ᵢ := Π_{p : i ∈ L} Mᵢ, ordered pointwise. Each operation at i is defined once a proof p is given. Its inputs sit at j ≺ i, so j ∈ L by downward closure, and the input can be evaluated there. I checked every rule pointwise:
- the preservation equations;
- the least upper bound rule: the premise ∀n e(sₙ) ≤ y gives ∀n e(sₙ(p′)) ≤ y(p) at each p;
- rule 3: (P(k) ⇒ g = 1) gives (P(k) ⇒ g(p) = 1) at each p;
- antisymmetry, by function extensionality.

Res(Ext M) ≅ M, because Π over an inhabited proposition is evaluation. Homomorphisms N → Ext M correspond to homomorphisms Res N → M by currying. The square at an index i ∉ L is checked under the hypothesis p : i ∈ L, so L does not need to be decidable. So Res is left adjoint to a right inverse, and Res A is initial. This holds.

**Parameters.** Π_S takes models in 𝓔/S to models, pointwise. The operations commute with it because their arities are fixed objects: (Π_S M)^ℕ ≅ Π_S (M^ℕ), and the premise of rule 3 commutes because P(k) ⇒ ∀s φ(s) is ∀s (P(k) ⇒ φ(s)). So the pullback of A to S is initial. This is what lets the induction work in the slice over the subobject {i | ∀j ≺ i Φ(j)}, with i as a variable. It holds.

**The model at stage i (§2).** The index object L_i = {k | k ≺ i or k = i} is downward closed, by transitivity. It is the sum ↓i + {i}, because k ≺ i and k = i together give i ≺ i. On ↓i the model keeps A itself. At i it puts Q_i, the quotient of 1 + 1 + K + Σ_{j≺i} X_j + Σ_{j≺i} X_j^ℕ by equivalence of the listed predicates, ordered by implication. I checked each entry:
- *e_ji.* It is monotone because truth is upward closed: x ≤ y and x = 1 give y = 1 by antisymmetry.
- *Preservation equations.* Each uses only the induction hypothesis at j or k ≺ i, about A:
  - e(0_j) needs T_j(0_j) false;
  - e(c_j(k)) needs T_j(c_j(k)) ⇔ P(k);
  - e_ki e_jk = e_ji needs truth reflection at k;
  - e_ki J_jk = J_ji needs the join clause at k.
- *The join rules and rule 3* hold by ∃-introduction, ∃-elimination and the implication order.

No predicate in this construction is defined in terms of the model being built. The T_j are equality to 1_j in A at strict predecessors, about which the induction hypothesis speaks. **So it is not circular.**

The unique map h : A|_{L_i} → (A|_{↓i} + Q_i) restricts on ↓i to an endomorphism of A|_{↓i}, which is initial, so h is the identity there. Then h_i(e z) = [T_j z], h_i(J s) = [∃n T_j sₙ], h_i(c k) = [P k] and h_i(0) = [false] give the forward implications. The reverse ones follow from preservation of 1, the upper bound rule and rule 3. This holds.

**Order reflection.** The strengthened statement is: for x ∈ X_i, l with l = i or i ≺ l, and y ∈ X_l, (T_i x ⇒ T_l y) ⇒ e_il x ≤ y. It is a proposition, so the cover by heads can be eliminated into it. The cases:
- the constants use e_il(0) = 0 and e_il(1) = 1;
- names use rule 3 at l and e_il c_i = c_l;
- e_ji z uses the hypothesis at j with the same l, since j ≺ l by transitivity, and e_il e_ji = e_jl;
- J_ji s uses it for each n, then the least upper bound rule at l and e_il J_ji = J_jl.

The tuple of upper bound proofs exists because ∀n (e sₙ ≤ y) is a proposition and the order fibres are subsingletons. No choice is used. Then l = i gives the order test, and the e's are order embeddings. This holds.

## 2. Stages §§3 to 5, and the Lifting note

**Stages §3.** Each Xᵢ → Uᵢ is an isomorphism, since order embeddings are monic. Under (B), the join on U is defined on each summand by J_{i∞}, and it lands in U because i has a strict upper stage. Two summands give the same answer by extensionality in X∞ and the truth calculation, and the map descends. The induction on Σ goes through. (B) ⇒ (∗) holds.

- **B-1.** The sufficient condition for (B), that every jointly covering increasing I-family of subobjects of ℕ has a member equal to ℕ, is **refuted** for I = ℕ by the note's own example: the finite initial segments. It has content only for other indices. The note should say that the condition is false for I = ℕ, which is a stronger claim than "it cannot be invoked from directedness". (B) itself, for the ℕ-stages, is untouched by this.

**Stages §4.** In test 1, ⇐: r(J s) is a countable join on X₀ because e is an order embedding, and 0 ≠ 1 in X₀. In test 1, ⇒: with K = Σ and P(x) iff x = ⊤, c₀ is an order embedding, by Known 4. It is onto, because X₀ has only constants and names as heads and c₀(⊥) = 0. The least a with z ≤ e(a) is unique, so it exists by eliminating the cover. Test 2 then follows. **This holds, given T-1.**

- **T-1, needed.** "(∗)" is not defined in either note, nor in the prompt. The proofs need it to be the full truth calculation on Σ: x ↦ (x = ⊤) solves the clauses for ⊥, ⊤ and ⋁. In particular it includes ⊥ ≠ ⊤.
  - If (∗) is only "⋁ s = ⊤ ⇒ ∃n sₙ = ⊤", then a degenerate Σ satisfies it trivially.
  - In that reading, test 2's ⇒ fails: an isomorphism e for any seed gives ⊥ ≠ ⊤ in Σ.
  - The converse in Lifting §2 needs ⊥ ≠ ⊤ in the same way: the constant 0_i needs a name x with P(x) ⇔ false.
  - **Repair:** define (∗) and (∗∗) in each note, with ⊥ ≠ ⊤ in (∗). Stages §3 proves this stronger form anyway, since T(0_∞) is false.

The closing claim of §4 holds: in a slice where ⊥ = ⊤ in Σ, no e_ji has a left adjoint. The forward argument uses only J_ji, the order embedding and 0 ≠ 1 in X_j.

**Stages §5.** The decorated algebra is built from pairs, so a tuple of inputs carries its tuple of decorations, and no lift is needed. Equations hold in the second component by logical compatibility and extensionality at the output level. Only ⊤, ⊥, names and countable disjunction are used. There is no conjunction, and that is right, because the stages have no meets. As a sketch this is correct.

**Lifting §1, from the condition.** The composite W^{B_i} → W → W/R is constant on the kernel pair of q^{B_i}, which is "R at every b". It descends along the regular epi of condition 3. The predicate T descends because condition 2 makes it R-saturated. Each clause and each equation is a proposition, checked on the lifted tuples. For a nested term, a lifted assignment yields the lifted tuple of every subterm explicitly, so no further lift is needed. This holds.

- **I-1.** For an infinite arity, condition 1 has to say: ∀b R(f b, g b) ⇒ R(op f, op g). That is exactly what the descent uses. A reading with finitely many changed arguments at a time is weaker and does not suffice.

**Lifting §1, to the condition.** With K = V and P = U, evaluation is a homomorphism, so its kernel pair is an infinitary congruence that contains the instantiated equations. T is U∘ev by induction on trees. The leaf map is a section, so every Σᵢ W^{Bᵢ} → Σᵢ V^{Bᵢ} is split. This holds. As the note says, the theorem moves the difficulty and does not remove it.

**Lifting §2.** E is the largest relation allowed by condition 2, and it is a congruence by logical compatibility. In an extensional V the equations need no lift, because the truth of each side is computed from U∘ρ. The cover form is exact: two refinements give nodes with the same truth, because a surjection preserves and reflects ∃ and ∀ under reindexing. The converse uses identity covers. **The (B) converse holds, given T-1.** It proves by induction that every element of X∞ equals a name. For a join, the names representing the children are unique by Known 4, so the sequence of names exists without choice.

**Lifting §3.** The equational presentation gives the least upper bound rule: take t constant at the bound, then J s ≤ J(const y) ≤ y. ¬R(⊥,⊤) against ⊥ ≠ ⊤ holds in both directions. So does the (∗) version, given T-1.

**Lifting §4** is a conditional transfer, as stated, and it holds. The injectivity half for infinite tuples is a choice principle for paths, correctly left as an obligation.

## 3. The indexed presentation against the sheet

Each entry against §6:
- **X : ⋆ over I.** I is an object over Γ, and carriers over an object are allowed in a first signature.
- **0, 1 : (I ▸ X) over 1_I and c : (I, K ▸ X) over π₁.** These are first.
- **e : (≺ ×_I X ▸ X), over (j, i, x) ↦ i.** The source is the extension X.N with N = ≺ and n its first projection, over P = I. It is the strict pullback because I is a set. The entry is first.
- **J : (S_J ▸ X).** The source S_J is a ∀Δ′ with a leg W → ≺, an entry (W, ℕ ▸ X) and cells (W, ℕ ▸ I) fixing the index. Δ′ is last, and X stands only in a target. The entry ends in X, so it is first.
- **The preservation equations** are cells ≡ of type (S ▸ X), over the fixed objects of chains of two or three indices. They are first.
- **S-1, the order.** "A subsingleton sort over pairs" means a carrier over X ×_I X. The sheet refuses that, because a carrier may lie only over an object over Γ. This is the same refusal as "over ℚ₊ × R × R" in the reals (`reviews/sketched-rows-reals-and-bisimulation-check-2026-12-23.md` §1). Write it as N is written there:
  - **Le : ⋆ over I**, with src, tgt : (Le ▸ X) over p.
  - **joining**, a cell ≡ between the two projections from Le ×_{X ×_I X} Le to Le.
  - **reflexivity** (X ▸ Le), **transitivity** (Le ×_X Le ▸ Le), **monotonicity of e** (≺ ×_I Le ▸ Le) and the **upper bounds** (S_J, ℕ ▸ Le), each with cells for src and tgt.
  - **antisymmetry**, a cell ≡ of type (Le ×_{X×X} Le ▸ X).

  The pullbacks in these sources are ∀Δ′ whose cells are of type (W ▸ X), with carriers in targets only. All of these entries are first.
- **The least upper bound rule.** Its source is a ∀Δ′ made of s, y and t : (W, ℕ ▸ Le), with cells t ; src ≡ e(s) and t ; tgt ≡ y. Those cells use the outer operation e, which the sheet allows: "the cells are cell entries between any terms", as for lim in the reals. It ends in Le, so it is first.
- **Rule 3.** "P(k) ⇒ c_i(k) = 1_i" is a cell of type (I, P ▸ X), so it is first. The premise of the second part is a ∀Δ′ with a cell y ; π ≡ 1 of type (W.P ▸ X), where W.P is the extension along P ↪ K, and K is a set. This is a last entry with X in its target, as the note says: the product is over the fixed fibre P(k). It ends in Le, so it is first.
- **Truth reflection and extensionality** are left out, as the note says. They would put a cell of X in a source, and that is not first.

So, **with S-1, the presentation is a first signature.** It is finite.

- **K-1, for use in the kernel.** The notes argue in a pretopos. In the kernel the first structure is not a set a priori. As for the reals, Core(X) and Core(Le) form a sub-structure, because the sources restricted to cores are groupoids. Then the relation x ≤ y ∧ y ≤ x is a reflexive mere relation that implies x ≡ y, so X is a set (HoTT book, Theorem 7.2.2). After that the set-level argument applies. The note should say this if S125-R is to use it in the kernel.

- **D-1.** Stages refers to "1–3 of the question" and "hypothesis 3", and both notes use "(∗)" and "(∗∗)". None of these labels is in the current prompt. Define them in each note (see T-1).

- **P-1, for the prompt.** The prompt builds domains from "the sorts, objects of the slice and maps of earlier sorts by finite limits". The least upper bound rule and rule 3 take finite limits along operation terms, such as e ∘ s and 1_i. So does the presentation of Σ with an order sort. The prompt should say that the maps in these finite limits may be any terms in the earlier operations. That is the reading both answers use.

## 4. Open items

None is new. Both notes leave the existence questions of S125-R open, as they say: (B) for the ℕ-stages, the lifting condition from the axioms, and noncollapse of Σ. Owner "List wanted results from the literature".
