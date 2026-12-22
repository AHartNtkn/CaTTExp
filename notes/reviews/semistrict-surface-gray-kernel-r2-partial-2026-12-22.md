# Review: the partial gray-kernel-r2 response (S65)

*Thread "Verify the repaired inner interchange proof", 2026-12-22. Reviewed: commit 434392b1, that is `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md` ("analysis"), `-wide.md` ("wide note") and `-check.py`. Since filed as `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md`. Compared with `raw-inner-interchange-gray.md` and its two reviews ("our proof"). Owner of the response: thread SID. Scripts: `tools/researcher-checks/gray-kernel-r2-2026-12-22/`.*

## Verdict

| Part | Result | Level |
|---|---|---|
| Raw-parallel theorem (analysis §§1–5) | **passes**; it is a second proof, by a different intermediate theory, and it proves more than ours | word lemma and positional comparison at argument level, rank step at construction level |
| Coverage of the all-cuts reading and of surface instances of (ii) | **correct**; our proof covers both too | argument |
| Return algorithm (analysis §6) | **correct**; the uniform bound needs one sentence more for wide S (§3 below) | argument |
| Wide §1, one route equality suffices | correct | argument |
| Wide §2, the sharper dimension bound | correct | argument, given round 1 |
| Wide §3, P_H ≉ Q_H under the kernel reading | true, but **the written argument skips a case**; repaired in §4 below | argument, finite test |
| Wide §4, the integer model fails at a gap | correct | argument |
| Wide §5, status table | correct, entry by entry | — |

**Convention.** While this check ran, SID decided that ≈_S is closed under *surface*-typed substitutions (verification section of the answered file). By wide §1 that closes Q1(a): both no-unit sets fail. The raw-parallel theorem holds under the same convention, in both proofs: words are read on their pasting context, and then any tuple that is well typed in the intermediate theory may be substituted. What must stay kernel-typed is the pair of *words*, not the tuple. Wide §3 then only describes the relation with kernel-only closure. Q1(b) stays open.

## 1. The raw-parallel theorem

**The intermediate theory.** D_N imposes temporal category laws, joint functoriality of the products F_j at 0 < j < r − 1, and functoriality of each single cut-0 whisker W_f, for every arrow f. It has no law between different coefficients, no W_{1ₓ} = id, and no law commuting left and right whiskers. Every law is true in 𝔉 (composition with a fixed arrow is a strict functor on the hom) and has literally equal outer faces on its two sides. So no law has a consequence at a lower face.

**Word lemma, re-derived.** Let t be a word of rank d = r − 1.
- For r ≥ 3, give each rank-d leaf of t a path of r-generators, and let R_t(p) be the reading by recursion on t: F_j at a product with j ≥ 1, with identities on padded operands, W_f at a cut-0 node, and an identity at an identity leaf.
- The laws give R_t(∅) = 1_t and R_t(p) ; R_{t′}(q) = R_t(pq), where t′ is t with its leaves updated. By induction every kernel-typed word w with source t equals R_t(p(w)). The seams of w are literal, so t′ is the literal target.
- The Gray value determines p(w). A pasting context has at most one leaf of t on each slot, and the generators on a slot form one directed string.
- For r = 2 the reading is an ordered list of steps on the literal arrow tree. The Gray value is a directed path of degree-one tensor atoms, which determines the order.

This uses literal seams, so the words must be well typed in CaTT_G itself. The analysis says "literally parallel words"; it should say this too (the prompt does).

**Positional comparison.** The only law that is new compared with our proof is f ▷ (a ; b) = (f ▷ a) ; (f ▷ b) for arbitrary f. The two copies of f on the right sit on the common middle face, so they carry the same sublabelling. A lift along a relabelling can therefore be factored on either side. The rest is the argument already checked for D̃^G.

**Rank step.** With every W_f a functor, a row is a list of variables, opaque events and boxes. Adjacent boxes merge exactly when label and seams agree. Cuts are the order ideals, and normal forms commute with substitution, also when a substitution makes two coefficients equal. The unary template G^m = U^m ∨₀ H(D₁) works because the coefficient contributes a tensor unit to the hom, so whiskering is an enriched functor and gives the cosimplicial map that is needed. One wording point: these templates are Reedy cofibrant only relative to *all* fixed lower data (input exterior and coefficient). The coefficient is a constant panel, and a constant cosimplicial object is not Reedy cofibrant by itself. The construction only uses the relative statement.

An opaque head with a slot of rank r has every other column of height 0, by the dimension formula. So no template moves cells in two adjacent homs.

**Finite tests.**
- `gray_words.py 7`: 166,212 words of positive dimension in 15 contexts of dimension ≤ 4. Among words of the same literal type, equal Gray value and equal reading coincide: 0 missed, 0 unsound. Gray values are computed independently, by Steiner tables in the tensor complexes.
- `unary_flags.py`: cuts match order ideals for four choices of object map (up to two events per arrow); 1,665,635 associativity triples and 1,175,352 substitution composites agree, half of the latter with two coefficients made equal.
- The response's own checker passes. It tests syntax and temporal lines only.

## 2. Comparison with our proof

| | Our proof (D̃^G) | The response (D_N) |
|---|---|---|
| Cut-0 whisker by a non-identity f | preserves identities only | functor |
| Cut-0 whisker by an identity arrow | functor (the repaired equation) | functor, as for every f |
| When a substitution makes f an identity | the operation changes kind, so special templates are needed | nothing changes |
| Word comparison | equality in the free {A, U, I⁺}-algebra | equality in 𝔉 |
| Laws used beyond ≈ʳ_{A,U,I⁺} | none | distribution for all f |

- **Same conclusion, partly independent.** The two proofs share the round 2 and 3 machinery (mixed cylinder, flags, rigidification, span return). They differ in the theory, the word lemma and the whisker templates, which is where our proof had needed repairs.
- **The response proves more.** Let ≈ʳ_𝔉 identify all pairs of kernel-typed words with literally equal types and equal 𝔉-image. It is conservative over CaTT_G in every finite context and dimension (variable form). It is strictly larger than ≈ʳ_{A,U,I⁺}: it contains f ▷ (a ; b) ≈ (f ▷ a) ; (f ▷ b) for every arrow f. The test finds such extra identifications in five of the 15 contexts.
- **All-cuts reading.** Every all-cuts instance with j ≥ 1 holds in 𝔉, so the word lemma covers it. Our proof covers it as well: these instances hold in the free {A, U, I⁺}-algebra, by padding with identities, and ≈ʳ_S is monotone in S.
- **Surface instances of (ii).** Both proofs interpret a head on its generic arity before substitution. There the two words agree, so the head is read as an identity, whatever tuple is substituted.

I recommend the response's version as the proof of record, because it is shorter and stronger.

## 3. The return algorithm

- *Records.* A kernel term of rank m > 0 at T is a variable or coh_{P,A}[σ]. No rank-m variable of P occurs in A or in another variable's type. So (P, A, σ restricted below rank m) is a record, and the rank-m arguments are kernel terms at types fixed by the record.
- *Exactness.* Each record is a Horn clause on literal types over Γ. A firing gives a well-typed term, and every term whose rank-m branches use only listed records gives a proof. First-reached pointers are acyclic.
- *Termination.* Conservativity gives some kernel term at T, hence a finite least record size B, and the loop stops at budget B. Only this is used, so the algorithm works for every conservative relation, raw-parallel or wide.
- *Cost.* At most 2^{B+1} candidates, and Horn saturation is linear in the total size. The saving over proof enumeration is real: the exponent is the size of the lower data of one application, not the size of the whole term. There is no bound on B in terms of the derivation beyond a recursive one, as the response says.
- *Repair for wide S.* The uniform recursive bound checks certificates "in the maximal positive-cut theory". That works for the raw-parallel relations. For wide relations that theory is not conservative, so the maximum could range over certificates with no witness. Instead, accept a certificate only if the finite set of laws it uses is one of the known conservative sets. Those sets are closed under subsets and the test on a finite set of cuts is decidable. This gives one recursive bound for all of them, and no oracle for S is needed.

## 4. The wide note

**§1.** P_H ≈ P_K and Q_H ≈ Q_K use (i) on kernel tuples only. If also P_H ≈ Q_H, then all four routes agree. On the generic pair of n-discs, the tile p → q is congruent to coh_{p→p} by (i), and coh_{p→p} compares with 1_p both ways by kernel coherences. Applied to the surface-typed tuple of rows, these comparisons are well typed because the routes agree. So letting only (i) range over surface tuples already gives both no-unit failures. The kernel-substitution convention is the one in `Surface/Conservativity.agda` (condition (E)).

**§2.** At inhabitant dimension h, a discarded exchange has j ≥ h − 3, so it first acts at rank j + 2 ≥ h − 1. At rank h − 1 its sides are literally parallel, hence mutually reachable, and at rank h they agree in the reachability preorder. This is round 1's truncation with the retained theory in place of A, U, and that theory's lifting and return are what the round 1 positive cases supply. The instances stated (second exchange plus 4 with A, third cut plus 3 without A, U) follow.

**§3, the missing case.** The claim is that P_H and Q_H are not identified when substitutions and tuples are kernel-typed. The proof says that a step of (i) at the root of a route "starts or ends at a raw term". That holds if the two words of (i) are kernel-typed. The wide relation also allows words w over a pasting context Δ that are typed only **by conversion**. Then w[σ] need not be a raw term, even for a kernel substitution σ, and the argument does not apply.

*Repair.* Suppose w[σ] has the shape of a route, with σ a kernel substitution. The changes X and Y come from variables of Δ, or lie inside the image of a larger variable. The faces of a variable of Δ are variables of Δ.
- *Associative case.* Suppose X and Y are images of variables x and y. Over Δ, the c-face of the moving X-row is an a-list [α, ·] with α a variable, σ(α) = u^± ∗ₐ g. The c-face of the moving Y-row is [·, β] with β a variable, σ(β) = g ∗ₐ v^±. A-equality over Δ respects these lists entry by entry. Exchange does not act on the a-list of a c-cell. The stationary row that shares the seam has a list of the same length, so the comparison passes to the other c-end when the two moving rows stand in opposite positions. Then entries with images of a-lengths (2, 1) and (1, 2) would be equal over Δ, which is impossible.
- *Three exchanges.* The corresponding faces are α ∗_b ρ and β ∗_b λ with α, β variables, σ(α) of rank pattern (c, b) and σ(β) of pattern (b, c). An exchange at such a root needs a product at cut a as first factor, and a variable is not one. So these faces are rigid at the root and differ.
- *Larger variables.* If a whole row comes from a variable, its c-face is a variable too. It cannot equal a product over Δ. Two variables are equal only if their images are literally equal, and the response's own argument excludes that.

So no word over Δ, kernel-typed or typed by conversion, has a route as its kernel instance, and the invariant of the wide note holds. The argument uses only cuts, ranks and factor positions, so changing irrelevant lower arguments by congruence does not affect it.

*Test.* `kernel_seams.py` lists every way to read each of the 32 routes as w[σ] and tests every seam in the free algebra. For cuts (1, 2) and (1, 3) with A: 1,352 candidate words each. For (1, 2, 3) and (1, 3, 4) without A: 7,688 each. None is well typed over Δ, even by conversion. As controls, all routes are well typed over the surface, and half of the single edges do have readings. The case (1, 3, 4) has c = b + 1; the last case with a gap, the sets of wide §4, is not tested.

**§4.** For b < l < c, the two displayed l-faces are the two sides of the ground equation at z = t_l u, w = s_l v, so the changes X and Y do lie in different factors below c. The tile on the rows x ∗_l s_c y, t_c x ∗_l y has correction 1, since its two tracks separate at c. The single comparison head on the l-pair has the same boundary and the same strict value, and correction 0, since the tracks separate at l. A kernel coherence joins them. So the integer model does not exist there. This excludes the model, not the failure.

**§5.** Each positive entry is a round 1 case, and it passes to the kernel reading by inclusion. The negative U row uses kernel tuples only. The negative surface entries are round 1's. The all-cuts entry with a triple follows by inclusion.

## 5. Open items

| Item | Owner |
|---|---|
| Q1(b): all-cuts exchange, three or more cuts, no triple a < b < c = b + 1 | SID (S65), prompt `archive/conjectures/retired/semistrict-surface-gray-kernel-r3.md`. *Closed as not needed 2026-12-22, prompt withdrawn unsent (`../archive/conjectures/retired/semistrict-surface-gray-kernel-r3.md`): the project uses the immediate reading.* |
| Add the repaired case to wide §3 and the bound for wide S to analysis §6, in the filed answer | SID (proposed) |
| New: is **wide** A, U with distribution f ▷ (a ; b) = (f ▷ a) ; (f ▷ b) at cut 0 conservative? §1 settles only its raw-parallel form | SID (proposed) |
