# Check of Proposition 9 and Theorem 10: null sets over the Cantor space (S125-R)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 4046). By hand, argument level. Read: `truth-values-without-a-universe.md` §4a (Proposition 9, with Theorem 8 as it stands after K-1 to K-3) and §4b (Theorem 10). The places to press were step 2 of Theorem 10 (the initial algebras of the null sets) and the paragraph on where effectiveness fails. I tried to break both results.*

## 0. Verdict

- **Proposition 9 holds.** WLPO is false in sheaves on the Cantor space K, and the kernel's rules hold there. Its argument for WLPO is right as written, and the continuity it leaves to the reader holds (N-4). The citations for hypercompleteness are the right ones.
- **Theorem 10 holds.** The null objects 𝓝 are a locally cartesian closed, extensive, **regular** category with ℕ and initial algebras of all signatures, in every slice and stable under pullback. In 𝓝, Σ is a point and 0 ≡ 1 in R. Equivalence relations are not all effective, and that is the only part of a pretopos that fails.
- **Step 2 holds.** The enlarged signature defines exactly the null algebras, and its initial algebra in 𝔛 is the initial algebra in 𝓝. Two steps need a sentence each: why 𝔛 has these initial algebras (N-2), and that every regular epi of 𝓝 is a cover in 𝔛 (N-1).
- **The paragraph on effectiveness holds.** Countable choice in 𝔛 holds for the reason given, once it is said for every open set and not only clopen ones (N-3).
- **I found no counterexample.** The attempts are in §3. Write-ins: N-1 to N-5. None of them changes a result.

## 1. Proposition 9

*WLPO.* Internally, ¬WLPO holds at K iff WLPO is forced on no non-empty open set. WLPO forced on U is forced on each V ⊆ U, so it is enough to refute it on a non-empty clopen V.
- Take x₀ ∈ V. It is not isolated, so V has clopen neighbourhoods C₀ = V ⊋ C₁ ⊋ … of x₀, with ∩Cₙ = {x₀}. Then Vₙ := Cₙ \ Cₙ₊₁ are non-empty clopen sets, disjoint, with union V \ {x₀}.
- In Sh(K), the object Bool^ℕ is the sheaf of continuous maps into Bool^ℕ. A map ℕ × U → Bool from the constant sheaf is a sequence of locally constant maps U → Bool, which is a continuous map U → Bool^ℕ.
- **N-4.** α is continuous at x₀: on C_m it is 0 or a sequence whose only 1 is at some n ≥ m, so its first m terms vanish there. The note should say this in one line.
- "α is constantly 0" is forced exactly on the interior of the set where α is 0, that is, on ∪_{n even} Vₙ. "α is not constantly 0" is forced on the largest open set disjoint from that, ∪_{n odd} Vₙ, because x₀ lies in the closure of the even part. Neither contains x₀, so no cover of V decides α. This holds.

*The rules.* They hold by Proposition 1 of `whitehead-and-cells.md`, with (fill) from hypercompleteness.
- K is metrizable of covering dimension 0, and so is every open subset. So Shv(K) and every Shv(U) have homotopy dimension 0 (Lurie, *Higher Topos Theory*, Theorem 7.2.3.6).
- An ∞-topos that is locally of finite homotopy dimension is hypercomplete (HTT Corollary 7.2.1.12).
- The reading of (fill) as "a map and all its diagonals are covers, so it is ∞-connected" is that of `whitehead-and-cells.md`, which is read.

This holds. As the note says, ¬D holds in this model, since it has Ω. So the model constrains only the means of Theorem 8.

## 2. Theorem 10

**Part 1.**
- Limits, dependent products along all maps, sub-objects, dependent sums over a null base, and trees are Theorem 8.2, read internally in 𝔛. They agree with those of 𝔛. ¬WLPO is a negation, so it is stable under pullback, and Theorem 8 can be used in every slice.
- Finite sums are Σ over Bool, which is null, so they are those of 𝔛: disjoint and stable. Images are sub-objects of null objects. ℕ is null and is the natural numbers object of 𝓝, and 0 ≢ 1 there.
- **N-1, regularity.** The note shows that a cover in 𝔛 between null objects is a regular epi in 𝓝. The converse is also needed, for the claim that only effectiveness fails: covers must be stable in 𝓝. Let e : A → B be a regular epi in 𝓝 and A → I ↪ B its image in 𝔛. Then I is null, being a sub-object of B, and e factors through I in 𝓝. A regular epi is extremal, so I = B. So the regular epis of 𝓝 are exactly the covers of 𝔛 between null objects. They are stable, and 𝓝 is regular and extensive.

**Part 2, the initial algebras.** For each sort X add c : X^T → X with c(x) = x(t) in the context X^T × T, for T = W, J.
- An algebra with such a c has x = const(c x) for every generalised x : T → X, so X → X^T is onto. It is monic because T has a point. So X is T-null internally. Conversely, on a null X, c is the inverse of the constant map, so it is unique.
- A homomorphism preserves c automatically: h(c x) = h(x(t₀)) = c(h ∘ x).
- So the algebras of 𝓝 for a signature, with their homomorphisms, are those of the enlarged signature in 𝔛. The domains of the operations are built in 𝓝, and so agree with those in 𝔛 (part 1). The arities W and J are objects of 𝔛, so the enlarged signature is of the allowed kind.
- **N-2.** The note says "𝔛 has its initial algebras in all slices, stable under pullback" without a reason. A reason: 𝔛 is a Grothendieck topos, so each slice is locally presentable. For fixed arities, X ↦ X^B is accessible. So the algebras for the operations form a locally presentable category, and those satisfying the equations, which are closed under limits and sufficiently filtered colimits, form a reflective subcategory with an initial object. Dependent sorts are treated the same way. Pullback to S is stable because Π_S lifts to algebras, pointwise, as in the stages review (`reviews/truth-values-stages-and-lifting-check-2026-12-23.md` §1). This is in the classical metatheory in which 𝔛 is given. The internal construction of Fiore, Pitts and Steenkamp, which uses WISC, is not needed.
- *Dependent sorts.* A sort over an earlier null sort Y gets c fibrewise. A map from T into a total object lies over a constant map, because Y is null. The total object is null by Theorem 8.2 (K-2). This holds.

So the initial algebra of the enlarged signature in 𝔛 is the initial algebra in 𝓝. In particular, a set quotient in 𝓝, as an initial algebra, is the null reflection of the quotient in 𝔛.

**Part 3.**
- ω-posets and separated complete premetric spaces are defined by limits, function objects and images of null objects, so a structure in 𝓝 is one in 𝔛. Σ_𝓝 is an ω-poset and W-null, so it is discrete by 8.3, ⊥ = ⊤, and it is a point.
- **N-5.** For R, read 8.3 in 𝔛, where R_𝔛 and Theorem 38a are available. R_𝓝 is a complete separated premetric space in 𝔛. The averaging map J → [0, 1] ⊂ R_𝔛 followed by the extension R_𝔛 → R_𝓝 of rat is a map from J into a J-null object, so it is constant, and rat 0 ≡ rat 1 in R_𝓝. Theorem 38a is never needed inside 𝓝, which does not have effective quotients. The note should say in which category 8.3 is applied.

**Where effectiveness fails.**
- Let E be "both or neither has a 1" on Bool^ℕ. It is a sub-object of a null object, so it is an equivalence relation in 𝓝. If E is the kernel pair of q_𝓝, then the map Q_𝔛 → Q_𝓝 induced by q_𝓝 is monic, so Q_𝔛 is null.
- **N-3.** Countable choice holds in 𝔛. Every open U ⊆ K is zero-dimensional and Lindelöf, so every open cover of U is refined by a disjoint cover by clopen sets. The note says this for clopen sets; it is needed for every open U, because forcing is at all opens. A section of Π_{n:ℕ} Yₙ over U is a sequence of sections, one for each n, since ℕ is the constant sheaf, a sum of points. So each n is chosen separately, on its own partition, and no common refinement is needed.
- With countable choice, every increasing sequence in Q_𝔛 lifts, so Q_𝔛 is an ω-poset. [const 0] ≤ [e₀], and these differ. So it is not discrete, and by 8.3 it is not W-null. E is not effective in 𝓝. This holds.

## 3. Attempts to break it

- *Ω.* If Ω_𝔛 were null, 𝓝 would have a subobject classifier and ¬D. It is not: w ↦ (w = 1) is a map W → Ω that is not constant.
- *J trivial?* If J were a point, J-nullness would be empty. But then J → [0, 1] ⊂ R_𝔛 would give 0 = 1 in R_𝔛. So J is not a point.
- *Does exactness sneak in?* Initial algebras in 𝓝 that are quotients are null reflections, not 𝔛-quotients. Nothing in parts 1 and 2 uses effectiveness in 𝓝. The only coequalizers claimed are covers in 𝔛, which are effective there.
- *Slices.* 𝓝/A for A null is the category of families with null fibres. The theorem's claims for slices are the same claims over A. Initiality there is stable by N-2.
- *The candidate countermodel at the end of §4b.* The quotients of null objects by null equivalence relations are closed under finite limits and quotients, as sub-objects and quotients pull back to null representatives, so they form an exact category. Over K it contains Q_𝔛, a non-discrete ω-poset, so it does not make D true, as the note says. Whether it has dependent products and initial algebras is still the author's open item.

## 4. Open items

None is new. The candidate countermodel, and the other kernel rules for null objects (§4b), stay with the note's author, "List wanted results from the literature". The note's own status lines for Proposition 9 and Theorem 10 (the header of §4b, and the rows in §5) can now say "read".
