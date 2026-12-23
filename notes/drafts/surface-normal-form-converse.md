# Words that are ≈ have one normal form: a proof plan

Status: a plan, not a proof, and not read by anyone else. Nothing here is machine-checked. It concerns the part of `surface-faithfulness.md` §6 item 1 that is left.

**Claim.** Let v and w be typed words of one sort over a context Γ whose variables have words as faces. If v ≈ w in T_≈, then v and w have the same normal form. Clause (i′) is a parameter in the Rocq files (`same_value`), so there it needs the hypothesis that terms with the same value in V_∞ have the same value below.

The converse, that one normal form gives ≈, is `read_equal` in `rocq/Core/SortedSurface.v`.

**Idea.** Give every raw term a value that no clause of ≈ changes, and that is the normal form on words. The value may identify more than ≈ does on terms that are not words. So it can be much smaller than V_∞, and neither (P) nor a decision procedure for ≈ is used.

1. *Values.* The atoms are the variables of Γ, and one atom fill(l, r) for each pair of parallel values l ≠ r. The values are the normal forms of `rocq/Surface/NormalForm.v` over these atoms, and fill(l, l) is the identity of l. A value is kept with its whole boundary.
2. *Evaluation.* A term is evaluated in an environment, which gives values to the variables, and at a boundary, which comes from its type. So a substitution is an environment, and t[s] in ρ has the value of t in the environment s[ρ]. No substitution into normal forms is needed.
3. *Formers.* A term with a former that is not the coherence rule has the value fill(l, r) at the boundary (l, r). The rows of the table are not looked at. A term of a base type or of a declared type has one fixed value.
4. *Coherences.* Take a coherence over D from l to r with arguments s, at → or ≡. Evaluate l and r in the environment of the variables of D.
   - If they agree, the value is the identity of the value of l at s. This contains clause (ii).
   - If they differ, and D has the shape of a binary composite or of |·|, and the composite of the arguments has the boundary (l, r) at s, the value is that composite. For |·| it is the argument.
   - Otherwise it is fill(l, r) at s.
5. *A value with the wrong boundary* is replaced by the fill of the boundary asked for. Then every environment is well formed, also one from an untyped substitution.

**What has to be proved.**
- (a) (A), (U) and (D₀) hold for values with their boundaries. All but the right unit law need only dimensions (`cmp_assoc`, `cmp_distribute_left`, `cmp_left_small` in `NormalForm.v`). The right unit law needs that an identity has its own source and target as boundary.
- (b) The two ends of each standard composite have different values over its own context, so step 4 reads it as a composite.
- (c) Related terms that are both typed have one value, by induction on the levels of T_≈ and on steps. This uses that the type of a typed term has the boundary of its value. A step inside D or inside the ends of a coherence changes neither test in step 4, because both use only values.
- (d) For clause (i), a word that is a single variable is the delicate case: its boundary is not written in it, so typing on both sides is used.

**One gap in the Rocq statement of the clauses.** `clause_word` and `clause_sorted` in `SurfaceClauses.v` do not ask that G is a context. Step 5 needs that the type of a variable mentions only earlier variables. The premise `ctx_in G = true` in both clauses would be enough. The note asks for a context there anyway.
