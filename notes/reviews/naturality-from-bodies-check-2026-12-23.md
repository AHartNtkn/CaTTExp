# Check of `naturality-from-bodies.md`: (nat) for terms with a visible body

*2026-12-23, by "Ask researchers for the smallest kernel", at the coordinator's request. Rules as on `spec/kernel-summary.md`. Argument level. 0 and 1 are the two ends of the translation, R its middle.*

## Verdict

**The theorem stands, with repairs B-1 to B-6, and one point left to check, B-7.** The method is right, and no clause is false in its conclusion. Two of the arguments given do not prove what they are used for (coherences with several inputs, and lifts at (effective) for →). Both have another proof, below. The first is also simpler than the one in the note and removes its only non-elementary input.

**The claim on exports is too strong as it is often quoted, and too weak as a reason.** The note says that it *knows* no finite number of exports that is enough. It does not prove that there is none, and in a large case **one export is enough** (§5). So this is not the reason for the rule. The rule should still stay, for the reasons in §6.

## 1. Coherences with several inputs (§6 item 1)

**The gap.** The note joins a coherence over a tree T to one over a chain, and cites `one-pasting-rule.md` §3. That proposition takes the trees *without cells* as given; it only removes directed cells. For the rest the note cites (lift) and (unit) of ⊗. But take f : X → X′ and g : Y → Y′ in two different inputs of m : (X′, Y′ ▸ Z). The coherence "f first ≡ g first" becomes, after ⊗, a cell (f ⊗ 1) ; (1 ⊗ g) ≡ (1 ⊗ g) ; (f ⊗ 1). This is not a coherence over a chain: the two sides are composites of different maps through different objects.

**B-1: a direct proof.** No chain, no ⊗, and no RC are needed, because the cells k are of type ≡. Let t = coh_{T,A}[θ], of any dimension, T a planar tree with any number of inputs, and fix one end i. Go through the vertices of T from the inputs to the output.
- *Stage j.* The first j vertices carry the R-data, the others the i-data. On each edge between the two parts stands a map π. Absorb each such π into the vertex that it leaves. This gives a substitution θ^j, and t[θ^j].
- *Moving π through a vertex v* changes the diagram θ_{v,R} ; π into π⃗ ; θ_{v,i}. They are two diagrams of the same shape Θ_v, joined by the cells k at v. This is a telescope of cells of type ≡ whose ends are, for generic data, variables: k_f gives f′ ≡ …, then k_α, transposed, gives α′ ≡ (a composite of the cells before). So it can be contracted by (coh′), and t[θ] at the one is joined to t at the other. All cells of Θ_v, directed or not, are moved at once.
- *Absorbing π in the other vertex of its edge* is a coherence over T with one more vertex on that edge: both sides have the same value.

The paste of these cells is k_i. For a coherence between coherences the boundary has been moved by the same steps one dimension lower, so the types agree. Two orders of the vertices, or a coherence nested in another one, give joined results: the moves at two different vertices commute, by contracting both telescopes. ∎

With one input this proves the first case too. So the sentence "it uses one result that is not elementary, RC" can go, and in §5.2 of the note RC leaves the trusted base of the derived scheme. *RC is needed when the k are directed.* That is a different statement.

## 2. The joining cell, and the depth (§6 item 2)

**It holds.** Determination is used at depth ≤ d only. Three things have to be said.

**B-2: which signature.** The two cells to be joined are (x⟨h⟩)_R and x_R⟨h_R⟩. They depend on h₀, h₁ and h_R together. So Determination is applied to the *total* signature: Δ′ at both ends, Δ′_R, and the comparisons. A morphism of it is the triple. Its places and ends have the depth of those of Δ′.

**B-3: the translation does not raise depth.** P(d) translates its own output, x⟨h⟩, so one needs that this output has depth ≤ d. By induction with P(d): the signature of (∀Δ′)_R has as ends the u_R, the k of the u, and the universal cells of the objects L_i. The first two have the depth of u by induction. The L_i, and the U_i for first structures, come from outside and count as variables. The inverses of the graph maps are lifts into the objects T_R. ∎

*The entries of the generic morphism* need the same care. §2 of the note says that h_e goes to itself. Its translation has a type that contains (x⟨h⟩)_R, with x over the entries before e. Here x⟨h⟩ is defined by recursion on the entries, so (x⟨h⟩)_R exists, but k₁ at τ_e can not be h_e as it stands. Choose k₁(τ_e) to be the cell that makes the square for h_e commute. It exists, uniquely, because (τ_e, h_e) can be contracted. Its value at 0 may be a loop, which step 4 divides out. ✓

**B-4: identity relations.** The clause "anything over Γ goes to itself" does not commute literally with substitution for a *bound* variable. For y a variable bound in C, C_R[u_R] for a u over Γ is the general formula at unit cells, and (C[u])_R is C[u] itself. (coh′) and (unit) use this at their centres. What is needed is:

> **Lemma (identity relation).** Let every variable of t have as its relation the identity, with π_i = 1 and unit k_i. Then T_R → T is invertible for every object T, covariant or not, and t_R is joined to t, with k_i the unit.

*Proof.* By the same recursion. Coherences: a coherence at unit cells. Last structures: a structure of Δ′_R on W is the entries e_R together with pairs (q_i, κ_i), and each pair is contractible by (unit), so this is a structure of Δ′. First structures: U with its diagonal over U × U is a structure of Δ′_R, and the lift out of it is the unique one. The operation symbols: properties. ∎

Substitution in Γ is still literal, so the consequence "(nat) can be eliminated" is as stated.

## 3. The graph property for first structures (§6 item 4)

The note says: the sources and targets are covariant, so both sides are first structures of the same signature. For the operations that is right. For a cell entry r : u → v of Δ′ it is not enough. On the left stands r_R : u_R → v_R and on the right r : u → v, and one needs u_R ≡ u **on a carrier W_R whose maps to the U_i are not invertible.** For last structures k₀ gives this, since there the *targets* are graphs. For first structures the target is W_R.

**B-5.** Let ρ be a structure on R with morphisms g_i : ρ → ρ_i, and let u be a term over the signature. Then T_R ≃ T(ρ) and u_R ≡ u[ρ].

*Proof.* For fixed ρ the pairs (ρ₀, g₀, ρ₁, g₁) are the structures of a signature over ρ, and both sides are terms over it. At g_i = 1 they agree, by the identity lemma. So they are joined by Determination, at the depth of u, which is below that of μΔ′. For T_R ≃ T(ρ) the same recursion as in the note. ∎

Now a structure of Δ′_R over the U_i is, entry by entry, a structure ρ of Δ′[σ] with two morphisms to the U_i. For the first one the morphisms are given uniquely by (lift) and (unit). So the first structures agree. The argument takes all carriers of Δ′ at once, and nested places are the recursion for T. So several carriers and nested places make no difference. ✓

## 4. Descent (§6 item 3), and the other symbols

**(effective), middle part** ✓: S and G_∼(h) are colimits and pullbacks, which go to the same constructions.

**The maps G_∼(h_R) → G_∼(h_i) preserve lifts.**
- *At ≡* ✓, from (DESC-maps): a map out of the pushout G_≡ is given by its restrictions, these are maps of fibrations, and the map of fibrations that (DESC-maps) glues from them has the same restrictions.
- *At → (DESC-maps) alone is not enough,* since not every map over S that preserves lifts at the two ends preserves them along c. **Example.** A := ⊤, so S = I, E₀ = E₁ := ⊤, and F over I with fibres ⊤ and I and transport the point 0. Send the lift of c to the lift 0 → 0 followed by the arrow 0 → 1 of the fibre. This is a map G_→(1) → F over I, a map of fibrations over each end, and it sends a lift to an arrow that is not one.

**B-6.** One has to use how the map is made. It is the map of pushouts, so on the cylinder piece it sends (x, i, e) to (π x, i, π e). The lifts along c are the pairs (c, e) with e fixed, by (glue-tr), so they go to lifts. In the notation of `descent-single-rule-soundness.md` §2, steps 1 to 4, the map is Φ(π, π, σ) after base change along S_R → S_i, and Φ preserves all lifts. That is the argument to cite.

**B-7: is there a circle?** *(Settled: no. `naturality-from-bodies-descent-circle-2026-12-23.md`, which also repairs a gap in B-3.)* The clauses use derived terms: (DESC-maps), (glue-tr), (universal), and that Φ preserves lifts. Their proofs in the notes are written with the sheet's rules, (nat) included, and some use (effective) (`descent-is-effectivity.md` §4). The clause for (effective) may not rest on an instance of (nat) whose elimination needs the clause for (effective).
- *What is enough:* in those proofs (nat) is applied only to signatures in which (effective) stands at data over the context, and not at a carrier. A term over the context goes to itself, so no clause for (effective) is called.
- This is so for (universal), which does not use (effective), and it is what one expects for the others, where the signatures are limits and pushouts over fixed fibrations and only the apex varies.
- I have not gone through the proofs of (DESC-maps) at → and of Φ line by line for it. If some step fails, the theorem still holds for terms in which (effective) is applied only to data over Γ.

**Others.**
- *Core* ✓, and it is simpler than in the table. Core(Y)_R is W with ι_R, k_R, k′_R and maps q_i. The q_i are given by (lift), since W has the entries k, k′. The comparisons for k are properties, as k is an inverse. So "a groupoid over Y_i factors", which rests on (core-grpd) and so on (effective), is not used.
- *X.N* has changed since the note (S126). The source is now N ↓ X for any N → P. It goes to N_R ↓ W over P_R, a last structure like any other, and no fibration is needed.
- *(prod), (img), (cells), Fib(X), (eqv), (arrow), (unit), (coh′)* ✓. For (prod) use that ⟦D¹⟧ is constant, so (⊗P/⟦D¹⟧)_R = ⊗P_R/⟦D¹⟧. For (unit), a morphism to the last structure of Δ′_R includes its comparisons with the q_i, so the triple is what the rule contracts.

## 5. Opaque terms: are finitely many exports enough?

**What the question is.** If the body itself may be exported, one export is enough: o(X) ≡ t(X). So the question is about exports whose *types* depend only on the arity Δ_o and the type B_o, so that a new body of the same type leaves every use valid.

> **Proposition.** Let o be opaque with arity Δ_o and type B_o = (S⃗ ▸ T), or a type of cells of this kind. Suppose the sources S⃗ do not mention Δ_o, T is covariant, and Δ_o is a first signature or a last one. Let ι be its initial structure: μΔ_o in the first case, ∅ in the second. Then **one export is enough:**
> ```
> e :   o(τ)  ≡  o(ι)⟨!_τ⟩            for a generic structure τ of Δ_o,   !_τ : ι → τ
> ```
> Here ⟨!_τ⟩ is the action of T, or of the type of cells, which is a visible term.

*Proof.*
- *It can be exported.* Before the body is hidden, e is (nat) for o along !_τ, which the theorem gives.
- *It is enough.* o(ι) is a term over the empty context. So v(τ) := o(ι)⟨!_τ⟩ is built from visible formers and a constant, and the constant goes to itself in every translation. Put o_R := v_R, with comparisons those of v_R moved along e at the two ends. The translation of e is then: e_R := refl, and its comparisons hold by the choice of those of o_R. So e and o both have a translation, made of v_R and e. It contains no new symbol, so it can be translated again, as often as one likes. This gives §4 of the note with o in the ends of entries. ∎
- *∅ is initial for a last signature:* each entry starts from the carrier with fixed objects beside it, and such a source sends ∅ to ∅. So ∅ has exactly one structure, and one morphism to each other structure.

*Dually,* if T does not mention Δ_o, the sources are covariant, and there is a terminal structure, one export o(τ) ≡ !_τ ; o(terminal) is enough. For Δ_o = (X : ⋆) the terminal structure is ⊤.

*In words.* The infinite list that §5.1 of the note expects, o_R, then (o_R)_R, and so on, says that a family is coherently natural. A coherently natural family of points is determined by one value, at the initial object. That is Yoneda, and it turns the list into one line. It covers every opaque **element, constant and cell with fixed sources**, for instance an element built from the operations of a structure.

**Example.** Δ_o = (X, z : ⊤ → X, s : X → X), and o : ⊤ → X with hidden body z ; s ; s. The export is o(X, z, s) ≡ n ; rec, with n := o(ℕ, 0, suc) a constant ⊤ → ℕ. The body stays hidden, except for the value on ℕ, whose type does not depend on the body.

**What stays open.** Source and target both vary: an operation o : (X, X ▸ X) made from the operations of X, or a map X → T(X). There is no single structure at which its value decides the rest, since the source is a new generic element of X in every dimension. I have neither a finite list nor a proof that there is none. A proof would need, for each n, a model in which o has naturality data up to level n which do not extend. The model of `naturality-independence.md` §1 is the case n = 0 only. So "no finite number is enough" is **not established**, in the note or here.

## 6. Does the reason for the rule survive?

**Yes, but it should be given differently.**

| Reason | After this check |
|---|---|
| Opaque terms: no finite number of exports is enough | not proved. False for fixed sources, open for varying ones |
| Opaque terms: *without the rule, each opaque definition needs exports, and for most operations none are known that are enough* | stands |
| Nothing in the types of (lift) and (unit) has to be computed by a program that reads bodies | stands, and does not depend on opaque terms. It is the strongest reason. RC leaves that program (B-1), the translation of all other formers stays |
| Strength for visible terms | none, given B-7 |

By standard 14, "it can't be derived" is not a reason to add a rule, and "no finite list can say it" is not one either. The reason that remains is of another kind: with the rule, the type of a morphism is a short expression, the same for all terms. So the sentence proposed for the sheet is right as it stands: it speaks of stating signatures without looking into terms, and does not claim an impossibility.

## 7. Items

| Item | Owner |
|---|---|
| B-1 to B-6 | written into the note with this review |
| B-7: the instances of (nat) in the proofs of (DESC-maps) at → and of "Φ preserves lifts" | "Find what was smuggled into the kernel" |
| Finitely many exports for operations whose source and target both vary: a list or a proof that there is none. *Low priority, no rule or result waits for it* | "Ask researchers for the smallest kernel" |
| The sentence of §5.3 of the note on the sheet | "Make the kernel uniform in CaTT style", after B-7 |
