# Words that are ≈ have one normal form

Status: argued in full on paper and read once (`reviews/surface-normal-form-converse-check-2026-12-23.md`), and proved in Rocq over the kernel's table with definitions, with (V) below proved for the least equality with (A), (U), (D₀) and (ii) (`kernel_surface_words`, `free_respects` and `kernel_words_free` in `rocq/Core/KernelFaithful.v`; §8 says where the two differ). With `kernel_read_equal` it says that comparing normal forms decides ≈ between typed words of one sort, in a context in which the ends of each variable are, up to ≈, typed words over the variables (`kernel_words_iff`; `rocq/Core/KernelWordsExample.v` meets all its hypotheses for x and c, d : x ≡ x). The theorem below, from ≈ to normal forms, needs neither condition. So a refusal by comparing normal forms is then right as well.

> **Theorem.** Let Γ be a context of T_≈, and v, w words over Γ (`word` in `Core/SortedWords.v`). If v ≈ w in T_≈, then v and w have the same normal form.

The setting is that of `rocq/Core/SurfaceTheory.v` and `SurfaceClauses.v`: steps, chains of typed expressions, and the levels Q₀ = ∅, Q_{n+1} = the clauses with typing and ≈ over Q_n. The table is any table in which a row of the coherence rule, first form (`plain`) or second form (`via`), at the index (D, A, …) has arity D and result A, and has the premise that A is a type over D. The other rows are arbitrary, except that every row's result is a type over its arity, which is a context. `Core/Typing.v` has this as a premise of every row (`given`). And (coh-β), `via_name true`, is one of them.

**Two assumptions.**
- *(G)* In the clauses for words, `clause_word` and `clause_sorted`, G is a context of T_≈ at the level below. The note asks for this.
- *(V)* `same_value` in clause (i′) is a parameter. The theorem needs that related terms have the same value in §2, in every environment that fits G. For V_∞ it holds by freeness. V_∞D is the free algebra on D for the coherence operations with (A), (U), (D₀) and (ii) as equations. The values of §2 are an algebra for these operations, since c(D, A, –) is a function of the values of the arguments. It satisfies (A), (U) and (D₀) by Lemma 3(c), since a composite operation has the value x ∗_k y. It satisfies (ii) by induction on the derivation of the condition: once u = v in V_∞, the values of u and v agree in every fitting environment, so in the generic one, and case 1 applies. So an environment that fits D gives a map of algebras from V_∞D.

**Idea.** Every raw term gets a value that no clause changes, and a word gets its normal form. The value may identify terms that are not ≈, as long as they are not both words. So the values can be much simpler than V_∞, and (P) is not used.

## 1. Values

Sets X_n of *n-values*, with sources and targets, by recursion on n. A *sphere* p of dimension n is a parallel pair (l, r) in X_{n−1}. For n = 0 there is one sphere, written ∗. For n = 1 every pair is parallel. The atoms of dimension n are
- x_i^p for each number i and each sphere p of dimension n;
- fill(p) for each sphere p = (l, r) of dimension n ≥ 1 with l ≠ r, and one point pt for n = 0.

Their faces are l and r. This is a signature in the sense of `Surface/NormalFormSound.v`: the faces are typed, have the right dimension, and are globular. X_n is the set of normal forms of typed formal words of dimension n over it. By `faces_of_typed`, `equal_face` and `globular` the source and target are defined on X_n, and by `equal_iff_nf` so are the identity id_l and the composite v ∗_k w. The composite is defined when v and w meet along dimension k and one of them has dimension k + 1. The laws (A), (U) and (D₀) hold in X (`nf_equal`). Equality in X is decidable, since normal forms are finite syntax.

∂v is the sphere of v. Put F(∗) = pt, F(l, l) = id_l, and F(l, r) = fill(l, r) for l ≠ r. So ∂F(p) = p. For a value v and a sphere p of the same dimension, v|p is v if ∂v = p, and F(p) otherwise.

## 2. Evaluation

An *environment* σ is a list of values. A term is evaluated in an environment and at a sphere, and the result has that sphere as boundary. A type is evaluated to a sphere:
- ⟦⋆⟧σ = ⟦declared type⟧σ = ∗, and ⟦u → v⟧σ = ⟦u ≡ v⟧σ = (⟦u⟧σ q, ⟦v⟧σ q), where q is the value of the type of u and v that is written in the arrow;
- ⟦x_i⟧σ p = σ_i|p;
- a former that is not `plain`, at any arguments, has the value F(p);
- a coherence term has the value c(D, A, τ)|p. This is for coh_{D,A}[s] in CaTT's rule and for the former `plain` at the index (D, A, …). Here τ = ⟦s⟧^D σ is the environment with τ_i = ⟦s_i⟧σ (⟦D_i⟧τ_{<i}), where D_i is the type of the i-th entry of D.

For the last line, the *generic environment* γ of D has γ_i = x_i^p with p = ⟦D_i⟧γ_{<i}. For A = u → v or u ≡ v:

1. If ⟦A⟧γ = (l, l) for some l, then c(D, A, τ) = F(⟦A⟧τ).
2. Otherwise, let D have the *shape* of a disk with top entry of the dimension of A, that is, the list of the dimensions of its entries is that of a disk. If the last value of τ has the boundary ⟦A⟧τ, then c(D, A, τ) is that value.
3. Otherwise, let D have the shape of a linear pasting context, for example of two disks of dimensions a and b glued along k, with min(a, b) = k + 1 and with A of dimension max(a, b). If the composite of the values of τ at the top cells is defined and has the boundary ⟦A⟧τ, then c(D, A, τ) is that composite.
4. Otherwise c(D, A, τ) = F(⟦A⟧τ).

*The shapes are read off the list of dimensions.* A disk has the list 0, 0, 1, 1, …, a−1, a−1, a. The glued disks have the same list followed by k, k+1, k+1, …, b−1, b. The first descent gives a and k, and the length gives b.

*Linear pasting contexts* (S135, added after the reading of this draft; the proof is in Rocq, `Core/PastingTree.v`, `Core/SurfaceLinear.v`). In general every descent of the list ends a top cell and gives the dimension k along which the next one is glued. Cutting at the lowest k first gives a tree of binary composites, and D is linear if in every one of them a factor has dimension k + 1. So case 2 is the tree with one leaf, and the glued disks are the tree with two.

The recursion is on the raw syntax: the value of a term is a function of environments and spheres, built from the functions of its parts, including those of D and A. No clause of the definition looks at typing or at the table.

An environment σ *fits* a context G if it has its length and ∂σ_i = ⟦G_i⟧σ_{<i} for all i. By construction γ fits D, and ⟦s⟧^D σ fits D for every s of the right length.

## 3. Terms at home

A value is always defined, but it means something only at the right sphere. N_σ(t, p), "t is *at home* at p", and H_σ(A), "A is at home", are defined by recursion on syntax:
- H_σ holds for ⋆ and declared types. H_σ(u → v over B), and the same for ≡, is H_σ(B), N_σ(u, ⟦B⟧σ) and N_σ(v, ⟦B⟧σ).
- N_σ(x_i, p): ∂σ_i = p.
- N_σ(t, p) for a coherence term t at (D, A) with arguments s, and the same for a `via` former at the index (D, A, …): with τ = ⟦s⟧^D σ,
  - each s_i is at home at ⟦D_i⟧τ_{<i}, and ⟦A⟧τ = p, with A = u → v or u ≡ v;
  - for every environment τ′ that fits D, each D_i is at home in τ′_{<i}, and A in τ′.
- N_σ(t, p) always holds for the other formers.

**Lemma 1 (one home).** If t is a variable, a coherence term or a `via` former, and N_σ(t, p) and N_σ(t, q), then p = q. *Proof.* p = ∂σ_i, or p = ⟦A⟧τ, and these do not depend on p. ∎

**Lemma 2 (substitution).** Let G be a context whose types mention only earlier variables, s a substitution of its length, and σ′ = ⟦s⟧^G σ.
(a) If N_σ′(t, p), then ⟦t[s]⟧σ p = ⟦t⟧σ′ p. If H_σ′(A), then ⟦A[s]⟧σ = ⟦A⟧σ′.
(b) If t is a coherence term at home at some sphere of σ′, then ⟦t[s]⟧σ p = ⟦t⟧σ′ p for every p.
(c) If also each s_i is at home at ⟦G_i⟧σ′_{<i}, then t[s] is at home at p in (a), and A[s] is at home.

*Proof.* By induction on syntax. For x_i, N gives p = ∂σ′_i = ⟦G_i⟧σ′_{<i}, so ⟦s_i⟧σ p = σ′_i by the definition of σ′. For a coherence term at (D, A) with arguments a, substitution changes only a. By induction on the entries of D, both sides give the same τ: the entry a_i is at home at ⟦D_i⟧τ_{<i}, so (a) applies to it there. Hence c(D, A, τ) is the same, which gives (a) and (b). For another former both sides are F(p). The clause for types follows from the one for terms. (c) is the same induction. The part of N about all τ′ does not see the arguments. ∎

## 4. Words are evaluated to composites

A cell is a pair c = (A, t). Say that c is at home in σ if H_σ(A) and N_σ(t, ⟦A⟧σ), and then let ⟦c⟧σ = ⟦t⟧σ(⟦A⟧σ), a value with boundary ⟦A⟧σ.

**Lemma 3 (generic composites).** Let D be the glued disks of dimensions a and b along k, with min(a, b) = k + 1, let A be the type of the generic composite of any sort (`glued_type`), and let τ fit D. Write x and y for the values of the top entries.
(a) ⟦A⟧τ = ∂(x ∗_k y).
(b) The two ends of A have different values in the generic environment.
(c) So c(D, A, τ) = x ∗_k y.

*Proof.* τ fits D and the types of D are made of variables. So the entries of τ are the iterated faces of x and y, and x and y meet along k.
Now induct on a + b. If a = b = k + 1, then the ends of A are the variables for the source of x and the target of y. That gives (a), and (b) holds because these are atoms with different indices. Otherwise one dimension is larger, say b > a. Then b − 1 ≥ k + 1. The ends of A are the generic composites of dimensions a and b − 1 at the entries for x and for the source of y, and for x and the target of y. The substitutions between them are made of variables of D, whose values fit. By induction (c), the ends have the values x ∗_k s(y) and x ∗_k t(y), which are the source and target of x ∗_k y. Their common type has the value of the boundary of these by induction (a). This is (a).
For (b), take τ = γ. Then x, s(y) and t(y) are atoms of dimension ≥ 1 with three different indices. A composite of values that are not identities is not an identity, and exactly the atoms of its factors occur in its normal form, since the operations of `NormalForm.v` that make it only insert and copy whiskers around nonempty sequences. (In Rocq this is a lemma of its own: a composite of values that are not identities is not an identity, and its atoms are those of the two factors.) So x ∗_k s(y) contains s(y) and not t(y), and x ∗_k t(y) does not.
(c): by (b), case 1 does not apply. D has the shape of case 3 and not of case 2, and by (a) the boundary is right. ∎

**Lemma 4 (operations on cells).** Let a word c be one of the following, with its term at home at some sphere in σ, where σ fits a context G whose types are at home, and c is a word over G. Then c is at home, and
(a) ⟦join k d e⟧σ = ⟦d⟧σ ∗_k ⟦e⟧σ, with d and e at home;
(b) ⟦unit d⟧σ = id_{⟦d⟧σ}, for 1_d and for refl_d, with d at home;
(c) ⟦|d|⟧σ = ⟦d⟧σ, for d of type ≡, with d at home.

*Proof.* First, if the term of a word is at home at p, then the word is at home and p is the value of its type. (†) For a variable x_i, the word has the type G_i, σ fits G, and G_i is at home. For any other word the term is a coherence term at some (D, A) with arguments s, and the type is A[s]. By Lemma 1, p = ⟦A⟧τ, and by Lemma 2(a, c) this is ⟦A[s]⟧σ and A[s] is at home.
(a) The arguments of join k d e are the tower of d (its iterated faces and its term) and the part of the tower of e from the target of dimension k on. All are at home, at spheres made from earlier entries of τ. For d, by induction on the levels of its type, these entries are the values of its faces in σ. So the type of d is at home, and so is d. The term of e is at home at some sphere q. By (†), e is at home and q is the value of its type. So the entries of τ for e are the values of the faces of e, and the k-source of e has the value of the k-target of d. Now Lemma 3(c) applies.
(b) 1_d and refl_d are coherence terms over a disk with both ends the last variable. So case 1 applies, and the value is F(⟦d⟧σ, ⟦d⟧σ). As in (a), d is at home.
(c) |d| is the coherence term over the disk whose top entry has type ≡, at the arrow between the two entries below it. These are different atoms in the generic environment, so case 2 applies, and the boundary is right. ∎

*For the laws.* The term of join k d e does not record the k-source that is written in the type of e. This does not matter. The term of e is an argument, so it is at home at a sphere whose k-source is the k-target of d. It is a variable or a coherence term, so by Lemma 1 it has only one home. So let the value of a factor be the value of its term at its home. It does not depend on the type that a law writes for the factor, and the same factor has the same value on both sides.

**Lemma 5 (clause (i), (u), (i≡)).** Let c and d be joined by `word_eq` over G, through words whose terms are at home in every environment that fits G, and let the types of G be at home in these. Then ⟦c⟧σ = ⟦d⟧σ for every σ that fits G.

*Proof.* By induction on the derivation. By Lemma 4 the value of a word is computed from the values of its factors, which are at home when the word is. This gives the congruence rules, since a value determines its boundary.
For the laws, both sides are at home, so all composites below are defined.
- Associativity and distribution are those of X. The dimensions are right: in an associativity all cuts are at one k, and a distribution has 0 < k and a factor of dimension 1, so the other two have dimension ≥ 2.
- Unit laws: the face of c of dimension k has as value the k-source or k-target of ⟦c⟧σ, since the boundary of ⟦c⟧σ is the value of its type. So the laws are id_{s_k v} ∗_k v = v and v ∗_k id_{t_k v} = v.
- A composite with an identity of dimension at least that of the other factor is the identity of the composite, in X by `whisker_left` and `whisker_right`.
- (u) and (i≡) hold because |·| does not change the value, by Lemma 4(c), and refl and 1 have the same value, by Lemma 4(b). ∎

For `clause_word`, about arrows only (`Core/Words.v`), the generic composites and units are those of a sort above all dimensions, and the laws are among those above.

**Lemma 3a (unbiased composites, S135).** Let D be a linear pasting context, w its word of binary composites, and A a type of w over D in T_≈. Then coh_{D,A} at the variables of D has the value of w in every environment that fits D.

*Proof.* By Lemma 3 the value of w is the composite at the top cells. So case 3 applies, once the two ends of A differ in the generic environment (case 1 fails). Weigh a value by the sum of the positions in D of its generic atoms of one dimension d. Claim: for every subtree with value v of dimension n, the source of v has a smaller weight than its target for d = n − 1. For a top cell the two ends are variables, the source before the target. For v = x ∗_{n−1} y the common face lies between. For a composite along a lower dimension, only the factor of dimension n has different ends, and the other factor is the same in both. The weight of a composite is the sum of the weights, so the same number is added on both sides. Here a 1-cell that is copied onto several atoms has weight 0 for d ≥ 2. ∎

So the clause coh_{D,A}[s] ≈ w[s] relates only terms with one value, and the theorem holds with it (`linear_value`, `clauses_sound`).

**Lemma 3b (the condition holds for unbiased boundaries).** Let D be a linear pasting context of dimension n ≥ 1, and let A be its unbiased boundary: the ends are the unbiased composites of ∂⁻D and ∂⁺D (variables if these are disks), and the same for the ends of those. Then w is typed in T_≈, and has the type A there. *On paper only, not in Rocq. Read 2026-12-23, holds with precisions P-1 to P-3 (`../reviews/lemma-3b-unbiased-boundaries-check-2026-12-23.md`). The Rocq clause has the typing of w as a premise, and `UnbiasedExamples.v` checks it for its examples.*

*Proof.* By induction on n. Cut D at the lowest dimension k. The source of a composite x ∗_k y is the source of x if n = k + 1, and otherwise x⁻ ∗_k y⁻, where ⁻ replaces an n-cell by its source and leaves a cell of lower dimension. Going down the tree, the source of w is a word of binary composites over ∂⁻D that has each top cell of ∂⁻D once, in order. ∂⁻D is again linear: the cuts along n − 1 disappear, and at the other cuts a factor of dimension k + 1 stays one. So by (A) this source is ≈ the word w⁻ of ∂⁻D, and by induction w⁻ has the type of the unbiased composite of ∂⁻D and is ≈ to it, by the clause. The same holds for the target, and for the faces along which two factors meet, so w is typed. Its type is then ≈ A end by end, and conversion gives the claim. ∎

## 5. No clause changes the value

For a level n, consider:
- **(T_n)** If G is a context of T_≈ over Q_n, σ fits G, and t : A over G in T_≈ over Q_n, then H_σ(A) and N_σ(t, ⟦A⟧σ). If A is a type over G, then H_σ(A).
- **(S_n)** Let t and u be related by one step over Q_n, and σ any environment. If N_σ(t, p) and N_σ(u, p), then ⟦t⟧σ p = ⟦u⟧σ p. If A and B are related by one step and H_σ(A) and H_σ(B), then ⟦A⟧σ = ⟦B⟧σ.

By (S_n) and (T_n), if t ≈ u at A over G at the level n, then ⟦t⟧σ and ⟦u⟧σ agree at ⟦A⟧σ, for every σ that fits G. **(≈_n)** Indeed each member of the chain has the type A, so it is at home at ⟦A⟧σ.

The order of proof is S₀, T₀, S₁, T₁, ….

**(S_n) from (T_{n−1}) and (S_{n−1}).** By induction on the step.
- *Variables:* t = u.
- *Types:* the parts of A and B are at home, first the types below and then, at their common sphere, the ends.
- *Coherence terms, CaTT's rule and `plain`,* with (D, A, s) and (E, B, r) related part by part. The index of `plain` is data, and a step of data relates its parts D and A. Both are at home at p. Let τ and τ′ be the environments of the arguments. By induction on i, τ_{<i} = τ′_{<i}: this environment fits both D_{<i} and E_{<i}, so D_i and E_i are at home in it, and by induction on the step they have the same value q. (An environment that fits an initial part can be extended to one that fits the whole, by the generic values. So the clause about all τ′ in N applies.) Then s_i and r_i are both at home at q, so τ_i = τ′_i. The same argument gives the same generic environment for D and E. The types A and B then have the same value in it and in τ. A step keeps the dimension of every type, so D and E have one shape, and A and B one dimension. So the cases 1–4 are decided alike and give the same value.
- *Other formers, with `via`:* both values are F(p). Being at home is not needed here.
- *A clause, in either direction.* Q₀ is empty. For n ≥ 1:

*Clause (i), for words of both sorts.* t = c[s] and u = d[s], with c and d joined over G by `word_eq` through words typed over Q_{n−1}. By (G) and (T_{n−1}), the types of G and all words in the chain are at home in every environment that fits G. Let σ′ = ⟦s⟧^G σ, and let v = ⟦c⟧σ′ = ⟦d⟧σ′ by Lemma 5.
  - *c and d are both variables,* x_i and x_j. By Lemma 5 in the generic environment of G, x_i^p = x_j^q for some p and q, so i = j. Then t = u.
  - *One of them, say d, is not a variable.* Its term is a coherence term at some (D, A), at home in σ′ at the value of its type, ∂v. By Lemma 2 for the arguments, d[s] has in σ the same environment τ as d in σ′. Since d[s] is at home at p, p = ⟦A⟧τ = ∂v. So ⟦d[s]⟧σ p = ⟦d⟧σ′ p = v. If c is not a variable, the same holds for c. If c = x_i, then ⟦c[s]⟧σ p = ⟦s_i⟧σ(∂σ′_i) = σ′_i = v, since ∂σ′_i = ∂v = p. ∎(i)

*Clause (i′).* The same argument, with (V) in place of Lemma 5: a pure term is a variable or a coherence term.

*Clause (ii), the three forms of the Rocq files*, for CaTT's rule, `plain` and `via`. t is a coherence term or a `via` former at (D, l → r) or (D, l ≡ r) with arguments s, u is the identity 1_l[s] or refl_l[s], and l ≈ r at A over D at the level n − 1. The term t is typed over D in T at the identity substitution, so D is a context of T and hence of T_≈. t is at home at p, so p = (⟦l⟧τ q, ⟦r⟧τ q), where τ = ⟦s⟧^D σ fits D and q = ⟦A⟧τ. By (≈_{n−1}), p = (l′, l′) for some l′.
  - *The value of t is id_{l′}.* For `via` it is F(p). For the other two, (≈_{n−1}) in the generic environment of D shows that case 1 applies, so the value is F(⟦l → r⟧τ)|p = F(p).
  - *The value of u is id_{l′}.* u is a coherence term over a disk with both ends the last variable, so case 1 applies, also after s. Its value is F(q′)|p for some q′. This is F(p) whether or not q′ = p.

*The form |coh_{Δ, l ≡ r}[s]| ≈ 1_{l[s]} of the note.* It is no clause in the Rocq files, since it follows from the others. Directly: t is a coherence term over the disk of |·|. Its last argument is coh_{Δ, l ≡ r}[s], at home since t is, and its value is id_{l′} by the argument above. The generic ends of the disk of |·| differ, so case 1 does not apply. The boundary (l′, l′) is right, so case 2 gives id_{l′}, which is the value of u.

The `via` form of the clause has a further condition, on the pattern. It is not used. ∎(S_n)

**(T_n) from (S_n).** By induction on the derivation.
- *A context:* its types are at home in every fitting environment. By induction, since σ_{<i} fits G_{<i}.
- *Types:* directly from the parts. A declared type is at home by definition.
- *x_i : G_i.* ∂σ_i = ⟦G_i⟧σ because σ fits G, and G_i is at home because G is a context.
- *coh_{D,A}[s] : A[s],* and the same for a row of the coherence rule. The premises say that D is a context and A a type over it. By induction they are at home in every environment that fits D. Let τ = ⟦s⟧^D σ. By induction on i, s_i : D_i[s] is at home at ⟦D_i[s]⟧σ, and this is ⟦D_i⟧τ_{<i} by Lemma 2(a). So the term is at home at ⟦A⟧τ, which is ⟦A[s]⟧σ by Lemma 2(a), and A[s] is at home by Lemma 2(c).
- *Another former f[s] : R[s],* with R the result of the row. The term is at home everywhere. R is a type over the arity E, which is a context, so by induction R is at home in every environment that fits E. The arguments are at home as above, so R[s] is at home by Lemma 2(c).
- *Conversion from A to B along one step.* By induction t is at home at ⟦A⟧σ and A is at home. B is a type, so it is at home. By (S_n), ⟦A⟧σ = ⟦B⟧σ. ∎

## 6. The theorem

A derivation of v ≈ w uses finitely many levels (`approx_compact`). So it is at some level n, at a type A over Γ. Take σ = γ, the generic environment of Γ. By (T_n), v and w are at home at ⟦A⟧γ, and by (≈_n) they have the same value there. By (†) this is the value of the cells v and w. By Lemma 4 and induction on words, the value of a word is computed from the atoms x_i^{p_i} by ∗, identities, and nothing for |·|, that is, as the normal form of the erased word, with x_i^{p_i} for the leaf i. This renaming of leaves keeps dimensions and is injective, and the normal form uses only the dimensions of the leaves. So the erased words v and w have the same normal form. ∎

The faces of the variables of Γ need not be words. The other direction, `read_equal`, asks for that.

## 7. Points for a reader

1. *Case 1 before cases 2 and 3.* A composite x ∗ y of loops has equal ends in many environments. Its generic ends differ, so it is not read as an identity. The test must be on the generic environment, as in condition 1 of clause (ii).
2. *Cases 2 and 3 test the boundary in τ, not generically.* So a coherence that is no composite may get the value of one in some environments. For c : x ≡ x the inverse c⁻¹ gets the value of c. This does no harm: only the invariance of the value is used, and c⁻¹ is not a word.
3. *Where typing on both sides is used:* in clause (i) with a variable on one side, where p = ∂v comes from the other side.
4. *(G).* Without this premise the types of G need not be at home, and Lemma 5 has nothing to start from.
5. *Condition 2 of clause (ii) is not used.* So the theorem also holds for the larger relation without it. That relation is not faithful for another reason: it makes the self-braiding trivial. This is no contradiction, because the self-braiding is not a word.

## 8. The Rocq proof

| File in `rocq/` | Contents |
|---|---|
| `Surface/Values.v`, `Surface/RenameAtoms.v` | §1: normal forms with a written-out boundary, identities, composites and the laws; renaming atoms |
| `Core/SurfaceValue.v` | §2, §3: evaluation, being at home, Lemmas 1 and 2 |
| `Core/SurfaceSound.v` | §5: (S_n) and (T_n) for any clauses that keep the value |
| `Core/SurfaceComposites.v` | Lemma 3 |
| `Core/SurfaceWords.v`, `Core/SurfaceArrows.v` | Lemmas 4 and 5, for words of both sorts and for the clause about words of arrows |
| `Core/FreeValue.v` | (V), for the equality of V_∞ |
| `Core/SurfaceFaithful.v`, `Core/KernelFaithful.v` | §5, the clauses; §6, for any table with the rows of the coherence rule, and for the kernel's |

Differences from the text above:
1. *Atoms carry their dimension, not their sphere.* A cell keeps its boundary beside its top value, so nothing is lost: two fillers of different spheres are different cells. Values are compared only as cells.
2. *No typing of formal words.* A cell is `good` when each value has the dimension of its place and the faces of an identity are right. This is enough for the laws.
3. *Lemma 5 does not assume that the factors of a law are words.* The top arguments of a word are variables or terms of the coherence rule (`wordy`), and that is what gives each factor one home.
4. *The theorem* is for words of `Surface/TwoSorts.v` over the variables of Γ whose composites have dimensions ≥ 1, each typed in T_≈ at the type that is written.
5. *(V)* is the hypothesis `respects_values`. It also asks that the context is one of T, since `clause_value` does not say so. It is proved in `rocq/Core/FreeValue.v` for the equality of V_∞, defined as the least typed congruence on the terms of CaTT over a computad that has (A), (U), (D₀) and (ii). The proof is shorter than the one by freeness above: terms that are equal in V_∞ are ≈ in T_≈ without clause (i′), and §5 applies to that theory. The larger theory for which (P) is argued is in §9.

## 9. The larger equality of the pure part

Status: argued and read (`../reviews/surface-normal-form-larger-equality-check-2026-12-23.md`; its precisions Q-1 to Q-5 are applied). Not in Rocq, and not needed: clause (i′) means the least theory (`surface-faithfulness.md` §3.1.1). This section shows that the larger one is also safe for words. In this section V_∞ is the larger theory, called V_∞⁺ there.

**Which equality (P) is about.** (P) comes from the follow-up to round 6, which works with the theories V_r of "Wide associativity and units by separate composition cuts", §1 (`conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`), with (D₀) added (`whisker-distribution-resolution.md`). Besides (A), (U), (D₀) and (ii), V_r has
- *products at equal dimension:* for 0 < k < r − 1 and two r-cells x and y that meet along k, the coherence x ∗_k y, whose ends are the products of the ends of x and y, is associative. Its units are the iterated identities on k-cells, and 1_a ∗_k 1_b = 1_{a ∗_k b};
- *padding:* if x has a lower dimension than y, then x ∗_k y is the product of 1ⁿ_x and y, with 1ⁿ_x the iterated identity of the dimension of y;
- *heads of one type:* a coherence over the arity of a product, at the same type up to the equality below, is that product.

These are not steps of ≈ without clause (i′). For example, let x be a 3-cell, and let 1²_a be the iterated identity of dimension 3 on its 1-dimensional target a. Then the coherence x ∗₁ 1²_a is x in V_3. It is no word of §1 of `surface-faithfulness.md`, since both factors have dimension 3, and (ii) does not apply to it. That (P) also holds for the least equality of `FreeValue.v` does not follow: a value in the least theory has a lift with the same value in V_∞, and perhaps not in the least theory.

**The values of §1 do not satisfy these equations.** In the example the coherence has the value F(∂x), by case 4, and not the value of x. So the values have to be enlarged.

> **Proposition.** There are values X′ for which §§2–6 hold, and which satisfy all equations of V_r with (D₀), for every r. So (V) holds for the equality of V_∞ of the follow-up, and with it in clause (i′), words that are ≈ have one normal form.

*The values.* X′_0 is as in §1. Let r ≥ 1, d = r − 1, and let X′ be defined through dimension d. The elements of X′_r are the reduced trees:
- 1_a, for a in X′_d;
- f·α·g, for an atom α of dimension r as in §1, and composites f, g of arrows that meet it, possibly empty. For r = 1 there are no f and g;
- T[N₁, …, N_m] with m ≥ 2, the N_j composable along d, none of them an identity or of the form T;
- L_k[a₀, N₁, a₁, …, N_m, a_m] for 0 < k < d and m ≥ 1, with a_j in X′_d and all entries composable along k. No N_j is an identity or of the form L_k. If m = 1, then a₀ and a₁ are not both units, that is, iterated identities on k-cells.

The faces are computed entry by entry in X′_d. For L_k, the entry a_j stands for 1_{a_j}, and is its own source and target.

*The operations.* Along d: concatenate, splice entries of the form T, leave out identities. Along k with 0 < k < d: read a cell of the form L_k as its list, an identity 1_a as the list (a) with no N, another cell N as (1, N, 1), and a cell x of lower dimension as the list (1^d_x). Concatenate, and multiply the two entries that meet, in X′_d. A list with no N is the identity on its entry, and (1, N, 1) is N. An arrow f acts on all entries, with f · T[N₁, …, N_m] = T[f·N₁, …, f·N_m], f · L_k[a₀, N₁, …, a_m] = L_k[f·a₀, f·N₁, …, f·a_m], f · 1_a = 1_{f·a} and f · (f′·α·g) = (f f′)·α·g. For k = 0 this is the only product. V_r has no product along 0 of two cells of dimension above 1. The coherence for it is a free head there, so it may have the value of a filler.

*The equations hold.* On lists, associativity along k is that of concatenation and of X′_d, and the units are clear. 1_a ∗_k 1_b = 1_{a ∗_k b} and padding hold by definition. The action of f commutes with concatenation, since it does so in X′_d by (D₀) there. It keeps trees reduced: f·N is an identity only if N is, and f·a is an iterated identity only if a is. So it is an action of the category of arrows, and (D₀) holds for every k ≥ 1. Nothing relates products along different k. (X′_r is the free algebra, on the atoms, for the operad P ⋊ Act of `whisker-distribution-resolution.md` §0. The trees are the usual normal forms of a coproduct of operads over common constants.)

*Evaluation.* As in §2, with case 3 for all glued disks of dimensions a and b along k with k < min(a, b), where min(a, b) = 1 if k = 0, and A of dimension max(a, b). The value is the product in X′, if it is defined and has the boundary ⟦A⟧τ. Lemmas 1 and 2 use only that a value is a function of the arguments. Lemma 3 has one more case, a = b > k + 1. There the ends of A are the products of the sources and of the targets of the two disks. (a) and (c) are as before. (b) holds because a product of cells that are not identities contains exactly the atoms of its factors. The ends contain the sources and the targets of the top entries, and these are different atoms. Lemma 4 is the same, and Lemma 5 uses the laws (A), (U), (D₀), which are among the equations. §5 is the same.

*(V) for V_∞.* The evaluation of a coherence at (D, A) is a function of its arguments and of the class of A, since the ends of A enter only through their values. The equations for products hold by Lemma 3(c). If the ends of A are equal in the lower theory, then by induction on r they have one value in the generic environment, so case 1 gives the identity. This is the identity prescription. The ends of a product are the products of the ends, which X′ computes entry by entry, and a head on the arity of a product at the same type has the same value, since case 3 looks only at the arity and the values. These are all the equations of V_r. So in every environment that fits D, evaluation is a map from V_∞D, and terms that are equal there have one value.

*Words keep their normal form.* X is the set of formal words up to (A), (U) and (D₀) (`equal_iff_nf`), and X′ satisfies these. So there is a map e : X → X′ that keeps atoms, identities and products. It is injective. A normal form is an identity or a sequence of blocks. By induction on dimension and size,
  - a sequence of two or more blocks goes to T of their images;
  - the block of an atom goes to f·α·g. In `NormalForm.v` arrows stand only at atoms (`before` and `after` push them down through sequences and whiskers), so there is no other block with a whisker along 0;
  - a block θ ∗_k N ∗_k θ′ goes to L_k[1_θ, e(N), 1_θ′], with the iterated identities of dimension d on e(θ) and e(θ′). The normal form asks that N is no block at the same k and no identity, and that θ and θ′ are not both units. So the tree is reduced.

  The form of the tree tells which case it is, and the parts are read off, since x ↦ 1_x is injective. So the generic environment gives a word e of its normal form, and §6 goes through. ∎

*What this means for the surface.* With the larger equality in clause (i′), the surface identifies a few more pure terms, such as x ∗₁ 1²_a and x. For words nothing changes, and comparing normal forms still decides. To decide clause (i′) for all pure terms one can compare trees in X′ only if equal values imply equality in V_∞. That is false, because a coherence that is no product has the value of a filler. So this section gives no decision procedure for pure terms.
