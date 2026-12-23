# What the kernel can stop assuming

**The clearest deletion is (unit-β).** Replace dependent induction on lifts by one path from the lift to each competing morphism. Normalising that path by its own value at the lift gives the computation cell. This works for first structures, last structures and the two rules with side inputs.

I used the [twelve assumptions](../spec/kernel-summary.md) at `25511241`. The table gives a proposed smaller basis for the same conclusions, including their computation cells. Sections 1–3 give the direct reductions. Section 4 is a further argument to check, especially the occurrence of naturality in the type of a lift. These are paper derivations, pending independent review. I have left the specification and the implementations unchanged.

| Item on the original list | What suffices |
|---|---|
| 1–3. Coherence, its comparison and (eqv) | Keep the pattern rule and its general form with comparison. The general form at an empty contraction can be expanded directly. |
| 4–5. First and last structures | Formation, a lift and a path from the lift to the given morphism. The entire dependent (unit) operation and (unit-β) follow (§1). For extra inputs keep positive disks and the two residuals (§2). |
| 6–7. Naturality and its comparison | Extend identity maps of covariant objects. For ≡ it suffices to extend into a fixed target over a single bare carrier (§§3–4). Keep the computation cells for those two cases. |
| 8–12. Tensor, product, image, detection and descent | Keep the comparisons. See §5 for the scope of the counterexamples. |

This removes a computation rule and several infinite families of instances. **The twelve headings survive.** The original count already includes both unit rules inside each universal property. I found no derivation removing a whole heading and no proof of a numerical minimum.

## 1. A path of lifts suffices

Fix all parameters of one lift. Write H for the telescope of competing morphisms and a for the lift with its comparison cells. For a based first structure take the morphism **over the base**. For a last structure reverse the morphism. For an input rule use **the whole pair (f, κ)**, including every component of κ. Each entry of H is a multimap or a cell. Its objects are parameters.

The only uniqueness data needed are

    h : H  ⊢  k(h) : Path_H(a,h).

Here Path is a list of ordinary ≡ cells. There is no type of contexts. For an empty list take the empty list. To append z : D(x) to a prefix x, append to q : Path(x₀,x) the entry

    r : move_D(q,z₀) ≡ z.

Use the move obtained by induction on the prefix path, with value z₀ at the reflexive path. The new component of the reflexive path is its computation cell move_D(refl,z₀) ≡ z₀. For an empty prefix move is literally the identity. This fixes the types in order, even if an end contains an opaque operation. Use the same expansion at each occurrence. A checker would have to verify the types of these paths in prefix order. This trades an arbitrary motive and its computation rule for a recursive definition on telescopes. It need never inspect how the ends were built.

**Why these operations are available first.** Single-entry induction with its comparison comes from (coh′) and (coh-β), sheet §11. For a path of a telescope induct on its prefix with the final pair as dependent parameters, then on the last path. At a reflexive prefix the last path starts at move_D(refl,z₀). Prepend the inverse of the computation cell to start at z₀. The two changes of starting point cancel by the path laws. This is the two-entry step in [induction without marks](../notes/ind-without-marks.md) §§1–2, including later variables. So moves, congruence, reversal, composition and cancellation for these lists use just §4. In particular the next transport uses only shorter prefixes. No step uses uniqueness of a lift.

**Construction.** For any multimap or cell type C over H and p : C(a), put

    n(h) = k(a)⁻¹ · k(h)                  : Path_H(a,h)
    p⦃h⦄ = move_C(n(h),p)                 : C(h).

At h = a, cancellation gives n(a) ≡ refl as paths of the telescope. Apply congruence of q ↦ move_C(q,p) to that comparison and then apply the computation cell of the move. The composite is exactly

    p⦃a⦄ ≡ move_C(refl,p) ≡ p.

This derives (unit-β) without a computation law for k. The normalisation is important. The term k(a) has the type of a loop. Nothing here converts that expression to refl.

**Check on two entries.** If H is (f : W → L, κ : f ; π ≡ c), the output is q : a_f ≡ f followed by r : move(q,a_κ) ≡ κ. At h = a the second comparison is over q, which can move the first end of κ. Cancelling the loop of pairs handles both entries. Cancelling q alone would give no comparison in a motive that mentions κ. The same issue occurs at every later preservation cell. This is why the carrier-only rule criticised in [the S117 reading](../notes/reviews/unit-by-contraction-reading-2026-12-23.md) is insufficient.

**Conversely**, the previous rule gives k by extending the reflexive path at a. Path_H(a,h) is a list, so use the rule one entry at a time and move the next base value back along the previous computation cells. Thus the new premise is a consequence of the previous rule and gives all its conclusions. It leaves no new freely chosen loop. Given a path t from a to h, path induction on (h,t) proves n(h) ≡ t, with the cancellation above as base. In particular k(h) is joined to n(h). This also gives higher uniqueness by repeating the argument at path types.

## 2. Extra inputs

Keep the rule on a list for just the single operations (A,X ▸ C) and (X,A ▸ C), with lists of arbitrary length including zero. Keep (shape) with sides for positive dimensions. Here is why those restrictions work, including the comparisons.

Write M(V⃗ ▸ T) for the *judgment* of multimaps and B(V⃗) for μ(X, m : (V⃗ ▸ X)). For each list V⃗, precomposition with m gives

    M(L,B(V⃗),R ▸ T)  ≃  M(L,V⃗,R ▸ T).

To see this, curry off the outer inputs one at a time, from the outside in. The two sides become maps B(V⃗) → H and multimaps (V⃗ ▸ H) for the same iterated residual H. Between them use the ordinary first structure of m. The resulting forward map agrees with substitution of m by planar associativity, since uncurrying is plugging into evaluation. All these steps are equivalences on terms with their ≡ cells. Explicitly, the fibre at a term is a map and comparison as in §1, with the lift as centre and k as contraction. For m the target action is postcomposition by §3 at maps, which needs no list rule.

* For V⃗ empty, B(V⃗) is ⟦D⁰⟧ and m is its point. This gives (shape) at zero, with either or both side lists empty as well. It says nothing about ⊤. The nullary product axiom stays.
* For a cone of operations d : (L_d,X,R_d ▸ T_d), apply the equivalence at every d. The tuple of values on V⃗ becomes an ordinary cone on B(V⃗). Lift it to a map to the limit and precompose with m. The same equivalence, now with empty sides, identifies competing maps. The comparison for each d commutes with this identification by associativity of substitution in that slot. Thus it identifies the entire fibre of (f,κ_d) with the ordinary lift fibre, also for the empty cone.

For precision, a commuting square with equivalences on the two vertical sides induces an equivalence of the fibres over corresponding values. Apply the upper inverse to the candidate, paste the commutation cell with its comparison, and move the endpoints along the inverse laws. The two round trips cancel by path induction, choosing the inverse laws from the contractions of the fibres. Equivalently insert the intermediate value and its comparison in the fibre of a composite, then contract the resulting based path pair. This argument uses only finite lists and §1. It proves uniqueness with the specified κ, which separate inverse laws on the underlying maps would miss.

## 3. Naturality at fewer types

Write 0 for (σ,1_σ) and b for (τ,h). First make an intermediate reduction. Keep (nat) and (nat-β) for

* the identity of T(0), at the type T(0) → T(b), for every allowed covariant T,
* types with outermost symbol ≡, with the original restrictions on sources and target and any prescribed base cell.

The first gives F_b : T(0) → T(b) with ε : F₀ ≡ 1. For a multimap p, use p ; F_b. Its computation cell is ε whiskered by p followed by the unitor. In particular the nullary case needs no chosen point of an input.

For a directed cell p with prescribed boundary, first postcompose its whole disk by F_b. Postcomposition with a map preserves the gap. Compare the resulting boundary to the required boundary, in order from the bottom up. At each entry, after moving along the previous comparisons, the goal has outermost symbol ≡, fixed inputs and target T(b). Hence the second retained case applies. The following describes exactly which base cell to use.

1. At b = 0 the postcomposed disk is joined to the original disk, including its top cell. Move along ε, then use the planar unit coherences. For a face of type ≡ the action is congruence, with its unit comparison by induction on that face. These are comparisons of entire disks, so the cell at a later face is over the comparisons at the earlier ones.
2. Suppose the comparisons up to face i have been extended, with a path from their values at 0 to those in step 1. Transport the next comparison of step 1 **back** along this path. That is the base argument of (nat) at the next ≡ type. Its (nat-β) followed by the round trip of transport extends the path of prefixes. The empty prefix starts this recursion.
3. Move the postcomposed top cell along the completed boundary comparison. At 0 the path of prefixes from step 2 identifies this move with the one in step 1, whose top comparison gives ≡ p. Both ends are now fixed.

For instance, for p : u₀ → v₀ the two base cells compare u₀ ; F₀ with u₀ and v₀ ; F₀ with v₀ by the *same* ε and the two unitors. The output is the moved p ▹ F_b. Arbitrary identifications at the lower faces could conjugate p by a loop.

Only the disk of the displayed type is traversed. The construction also applies to the occurrence of ⟨h⟩ in the type of h_e and to the component of 1_σ there. In those applications the two retained instances use the signature strictly before e. The base value of a cell in that formula is still S⃗(1) ; σ_e with the **literal** S⃗(1). No inspection of an opaque end, search for a pasting or equality by computation is involved. Expand in the generic context before substituting arguments. Conversely both retained instances are literal cases of the old rules. In the old syntax determination at the ≡ between any two extensions compares the expansion with the original choice, with its prescribed comparison at 0.

## 4. A smaller naturality rule using a last structure

The second case of §3 can itself be restricted. This step costs more in term size. Here is the proposed basis in full, with σ fixed and b generic as in §3.

    For any Δ and covariant T(b)
        F_b : T(0) → T(b)                     ε : F₀ ≡ 1
    For Δ = (X : ⋆) and σ = A, so b = (X, f : A → X)
        p : C(A,1_A)  ⟹  p⟨f⟩ : C(X,f)       β : p⟨1_A⟩ ≡ p
        C has outermost symbol ≡. Its inputs and target are fixed over Γ.
        Its ends can use X and f.

Both lines are instances of the existing rules. The first line still allows the terms inside T to mention τ and h, as specified in sheet §6. The second line has **no variable operations**. By §3 this gives the old rule at every cell type over a bare carrier with fixed inputs and target. In that use take F to be the identity for the constant target.

**Idea.** Package a cell as a point of a last structure, apply F to that object, then evaluate. The subtlety is that a last structure needs a linear input and its lift already uses naturality. The following construction uses just one extra input, cleared by the second line above.

### A parameter that can be discarded

Put U = ⟦D⁰⟧ with point x. By §2 apply (shape) at zero to 1_T to get d : (U,T ▸ T) with d(x,–) ≡ 1_T. By (prod) at zero the map U → ⊤ has an inverse j. Put ∗ equal to x followed by U → ⊤, so ∗ followed by j is joined to x. For any X use the multimap

    d_X = d(!ₓ ; j, –) : (X,T ▸ T).

For a disk of cells into T, plug it into the second slot of d_X. Write E_X for this operation. It adds an input at the far left and shifts every directed gap by one. At a point z of X, restricting back along z recovers the original disk up to a path, since z followed by !ₓ is joined to ∗. Indeed all nullary maps to ⊤ are joined through maps U → ⊤ by §2 and terminality. Use the same path at every face. At the level of maps this is planar associativity followed by d(x,–) ≡ 1_T. At directed cells it is the same coherence on the disk with one moving vertex. At ≡ apply congruence. Move along the resulting boundary path to compare top cells with their ends fixed. This works even if the original list of inputs is empty.

### The representing cone and its evaluation

Let C(b) be a cell type with fixed inputs S⃗ into T(b), and let p : C(0). Write C↑(b,X) for the type with input list (X,S⃗) and boundary obtained by E_X. Form

    P(b) = ∀(X, r : C↑(b,X)).

There is exactly one linear source X. The only varying target is T(b), in a target position. All the other dependence on b is in terms in the boundary. Thus P(b) is covariant by the grammar of §6. Its universal entry is π_b. A map v : ⊤ → P(b) gives a term read_b(v) : C(b) by restricting π_b along v, plugging in ∗ and moving the restricted boundary back as above. This construction works for every v. It never asks for an inverse of v.

At b = 0 use the ordinary last lift on the structure r₀ = E_⊤(p), giving s : ⊤ → P(0). We need **read₀(s) ≡ p**. Here is the check that this is available before general naturality.

* The prefix before r is just X. For a generic f : ⊤ → X let D(X,f) be the type of the restriction along f of a prospective r on X. This type depends only on the boundary. Its inputs are (⊤,S⃗) and its target is T(0). Write t(f) for the extension of 1_⊤ ◃ r₀ at this type, using the fixed-target rule over the bare prefix. By the definition of a morphism the lift supplies t(s) ≡ s ◃ π₀.
* Plug ∗ into t(f) and use precisely the boundary move in read₀ with X and f in place of P(0) and s. Call the result u(f). It has fixed type C(0). At f = 1_⊤ the computation for t, the unitor and the disk comparison for E_⊤(p) give u(1_⊤) ≡ p. The comparison uses the path for the point 1_⊤ applied to ∗, so it agrees with the boundary move even before dropping unitors.
* Apply the second retained line to **u(f) ≡ p**, and substitute f = s. Congruence on the lift cell gives read₀(s) ≡ p. The lift cell alone would have compared π₀ with t(s), whose value away from the identity was unknown.

Finally put

    p⟨h⟩ = read_b(s ; F_b)                  with F taken at P.

At 0, apply congruence of read₀ to ε and the unitor, then use read₀(s) ≡ p. This gives the required (nat-β). No selection of a filler at an unspecified boundary remains.

**Dependency check.** The unit object and terminal object have no cell entries in their defining signatures. For maps into a fixed target use the given map unchanged with refl as its computation. This gives the ordinary comparisons for the two residuals. For a bare carrier target use the carrier map itself, whose identity instance is literally the identity. The residuals in §2 have only an operation. Their morphism types need the map case of §3 alone. The cone for P has one cell entry, whose prefix uses the bare-carrier case at a fixed target. Use that direct expansion for every such prefix, with the source carrier A still generic. Never use the construction of P again in that step. Fix this convention on the displayed generic index before substitution, even if substituting for a parameter would make the instance look simpler. When extending a term in the type of h_e, the action F at P uses the original signature strictly before e. This gives a terminating order. It also explains why restricting the second line by forbidding f in the ends would break the argument.

**Cost and status.** This removes the general ≡ case from the premises at the cost of using (prod) at zero and last structures in its expansion. It makes the definition of morphism types substantially larger. If keeping that definition elementary matters more, stop at §3. I have not formalised the expansion, its compatibility with the closed indices of the checker, or the translation of the canonicity argument.

### Can even the bare-carrier line go?

There is a possible further saving if the comparison at r in this one cone can be written directly. I have kept it out of the count. The point is to define the morphism **for an arbitrary source structure** (A,r_A), before specialising to (⊤,E_⊤(p)).

For f : A → X the boundary of f ◃ r_X is the boundary disk obtained with f ; !ₓ in place of !ₐ, up to planar associativity. Join !ₐ to f ; !ₓ by terminality. Applying the disk construction to this path gives a path of boundaries b(f) from the boundary of r_A to the one required for f ◃ r_X. Move r_A along b(f). At f = 1_A the path between maps to ⊤ is joined to the unitor by §1, so the result should be joined to 1_A ◃ r_A. For r_A = E_⊤(p) the same change of discard map on the **entire** disk gives the comparison needed for read₀(s).

What remains to check is the syntax. The lift rule reads the comparison from the generic morphism type. It cannot simply be asked to return the desired comparison in this special case. One would need a substitution-stable expansion of that type using b(f), including its identity component and all higher faces, and a comparison with the old morphism telescope. Recognising the cone only after substituting the parameters could give two different types to one term. Until that check is available, the second line above avoids the problem.

## 5. What stops the other deletions

* **Computation.** With no contracted entries use the given pattern instance directly, with refl as comparison. For a genuine contraction the [circle test](../notes/canonicity-one-coherence-rule.md) §1 rules out deleting the comparison while keeping an unrestricted general head. Replacing one use by a corrected term still leaves that head available. The same error for naturality is discussed in [§6.2 of the earlier audit](../notes/rules-from-wanted-results.md). The M1 argument about weak initiality in [the older audit](../notes/what-could-still-go.md) does not apply to the present full uniqueness rule. M2 for the old naturality rule does not supply today’s identity morphism. I claim no independence theorem for 1–7.
* **Completeness.** Contraction consumes a path. It supplies no path from bare inverse data. An argument using (cells) would still owe Inv(Cell(f)), including the path itself. The missing object case cannot be discharged simply by currying.
* **First and last.** Signatures with just one carrier and no operations give the initial and terminal objects. Dualising a mathematical proof supplies no internal operation reversing all the required signatures. The sequence proposal in [the comparison](../notes/smallest-type-theory-comparison.md) §3.3 also needs iteration in ⋆.
* **Tensor and product.** [Tensor independence](../notes/tensor-rule-independence.md) §§1a–3 gives countermodels and the retract argument. Any unbounded set of right dimensions suffices for (D¹,Dʲ). Every such set has a smaller unbounded subset, so there is no least set of instances. The [degree models](../notes/what-could-still-go.md) §3a separate the product cases. The binary comparison uses discard from the nullary one.
* **Image and detection.** [Split idempotents](../notes/img-is-independent.md) add a retract to the image while preserving detection. [Marked cells](../notes/cells-and-ghost-disks.md) §2.7 defeat detection while keeping the other comparisons.
* **Descent.** [Effectivity](../notes/descent-is-effectivity.md) §8 separates the two gluing cases. In spaces the cylinder collapses. For gaunt categories the swap on two points obstructs gluing over the pseudo pushout. Universality and cartesian descent were already derived.

The older separation arguments for 8–12 still apply to the smaller premises, since each new premise is available from the corresponding old one. This audit concerns the rule sheet. The Rocq tables and native checker cover fragments of different revisions. Neither has been used as evidence for these general derivations.
