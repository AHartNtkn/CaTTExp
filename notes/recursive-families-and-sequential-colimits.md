# Recursion on trees with objects as values, and sequential colimits

*2026-12-23, ledger S108. "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. **Read, holds** (`reviews/recursive-families-check-2026-12-23.md`; its points Q-1 to Q-3 are written in). These are the two proofs that chapter 9 §9.7 marked "to be redone". Rules: `../spec/kernel-summary.md` as of this day, with (effective) as the one descent rule. E≡, U≡, M≡ are the names of `wanted-rows-by-the-single-rule.md` §1.*

## 0. Outcome

| Result | Where | What it uses |
|---|---|---|
| A family by recursion over any inductive index has the fibres that its step says | §1, Theorem 1 | first structures only, **no descent**. That it is the only one uses U≡, for the usual steps |
| Rose trees: U over node(t₁, …, t_k) is the chain of the suspensions of the U over the t_j | §2 | §1; U≡ and E≡ to split lists by length |
| A sequence of objects is a family over ω, and its colimit is glued by e ≡ s e | §3 | E→, E≡, (K2′) |
| Families over a sequential colimit; their total objects; sequences of families, fibre by fibre | §4 | E≡, U≡, M≡ |
| Homs of a sequential colimit are the sequential colimits of the homs | §5, Theorem 5 | the same, and the Yoneda lemma |
| A sequential colimit of n-categories is an n-category, n ≥ −1 | §5, Corollary 6 | that, and (gen), (img) |

No new rule is needed. The last two results are more than was asked.

## 1. Families by recursion over an inductive index

Let T be the first structure with one map con : S₀(T) → T, and suppose T is a groupoid. Let Φ be a step: for X over T, an object Φ(X) over S₀(T), given by a covariant expression in X. *Examples.* T = ℕ, S₀ = ⊤ ⊔ T, with Φ(X) = A₀ over the first summand and S(X) over the second. T = rose trees, §2.

    U := μ( X over T;   a : Φ(X) → X over con )

> **Theorem 1.** a : Φ(U) → U is an equivalence over con : S₀(T) ≃ T. So con*U ≃ Φ(U). Up to equivalence U is the only family with this property.

*Proof.*
1. con is an equivalence, by the argument of step 2 for T itself.
2. View Φ(U) as an object over T by con. It carries the structure Φ(a) : Φ(Φ(U)) → Φ(U), where a : Φ(U) → U is a map over T. Recursion gives r : U → Φ(U) with a ; r ≡ Φ(r) ; Φ(a). The map a is a morphism from Φ(U) to U, by definition of the structure. So r ; a is an endomorphism of the first structure, and r ; a ≡ 1. Then a ; r ≡ Φ(r) ; Φ(a) ≡ Φ(r ; a) ≡ 1.
3. *Uniqueness.* Let F be a second family, with an equivalence Φ(F) → F over con. Recursion gives r : U → F. The locus G of the t in T at which r is an equivalence is an entry over the groupoid T. If all the parts of a point z of S₀(T) lie in G, then Φ(r) is an equivalence over z, since Φ(X) over z is made from the fibres of X at the parts of z. So G is closed under con, and G ≃ T by recursion. ∎

The last sentence of step 3 is a condition on Φ: its restriction along S₀(G) → S₀(T) depends only on X over G. For coproducts, products and pushouts this is U≡.

The step must not have X as the source of a function object, as in `wanted-rows-derivations.md` §1, of which this is the general form.

## 2. Rose trees

Let Θ₀ be the first structure with node : L → Θ₀, where L := List(Θ₀). Written with two sorts it is an ordinary first signature (spec §9.3). It is a set (`descent-and-what-it-gives.md` §4.7, for several sorts), so a groupoid, and node is an equivalence.

A tree node(t₁, …, t_k) stands for a pasting shape with k + 1 points in a row, and between the points j − 1 and j a copy of the shape of t_j, suspended. So the family U is

    U := μ( X over Θ₀;
            v : L × L → X                                       over (l, l′) ↦ node(l ++ l′)
            e : v(l, p x :: l′) → v(l ++ [p x], l′)             for (l, x, l′) in L × X × L )

Here p : X → Θ₀ is the structure map. (l, l′) is a cut of the list l ++ l′, so it is one of its k + 1 points. (l, x, l′) is a place in the list with an element x of the fibre over the tree at that place. The cell e lies over the associativity l ++ (t :: l′) ≡ (l ++ [t]) ++ l′. All targets are X, so this is a first signature. The entries v and e are together one map a : Φ(X) → X over node, where Φ(X) is L × L with (L × X × L) ⊗ I glued on along its two ends.

> **Theorem 2.** U over node([]) is ⊤. As families over Θ₀ × L, U over node(t :: ts) is the suspension of U over t, with its end glued to the first point of U over node(ts). So U over node(t₁, …, t_k) is ΣU_{t₁} ∨ ⋯ ∨ ΣU_{t_k}, glued end to end.

ΣY is Y ⊗ I with the two ends collapsed to points.

*Proof.* By Theorem 1, U over node(ts) is Φ(U) over ts. So we compute Φ(U) over L ≃ ⊤ ⊔ Θ₀ × L. Both summands are inclusions of coproduct summands, so Φ(U) splits as a coproduct over 2, and so do the pieces from which it is glued: L × L, L × U × L, and (L × U × L) ⊗ I, because – ⊗ I keeps coproducts. This is U≡ over 2, and by E≡ over 2 the parts are what they should be.
- *Over [].* A cut l ++ l′ ≡ [] has l = l′ = []. No place exists, since l ++ (t :: l′) lies in the other summand. So the part is ⊤.
- *Over t :: ts, the cuts.* Split by l. For l = [] the cut is ([], t :: ts). For l = t :: l₁ it is a cut of ts, since (t, –) ↦ t :: – is an equivalence onto its summand. So the cuts are Θ₀ × L ⊔ (the cuts of ts).
- *Over t :: ts, the places.* For l = [] the place is the first one, with x in U over t. For l = t :: l₁ it is a place of ts.
- *The glueing.* The first place gives a cell from ([], t :: ts) to ([t], ts). This is the first cut of t :: ts and the first cut of ts. The other places are glued to the cuts of ts as in Φ(U) over ts.

So the part is the pushout of ΣU_t and Φ(U)_ts at one point, with parameters in Θ₀ × L. The last sentence of the theorem follows by repeating this k times. ∎

*At one tree.* The theorem is about families over Θ₀ × L. For the fibre at a point, or at a map K → Θ₀ × L from a groupoid K, one pulls back. Pushouts are kept, by U≡. (W ⊗ I) pulled back to K is (W pulled back) ⊗ I. This is the following lemma.

> **Lemma F** (added by "Settle the kernel mark judgment"). Let B be a set, W → B any map, k : K → B with K a groupoid, and W_K := W ×_B K. Then (W ⊗ I) ×_B K ≃ W_K ⊗ I, where W ⊗ I → B is the projection to W followed by W → B.

*Proof.*
1. W_K → W is a fibration of both variances, as the base change of K → B, a map to a groupoid.
2. Pasting pullbacks, (W ⊗ I) ×_B K ≃ (W ⊗ I) ×_W W_K. This is (A ⊗ I) ×_A E₀ for A := W and E₀ := W_K, so it is G_→(1_{E₀}), because a pushout along an identity changes nothing.
3. By (C2) (sheet §11), L(1) → G_→(1) is invertible. L(1) is E₀ ⊗ I with its squares inverted at the vertical arrows of E₀.
4. A vertical arrow of W_K → W is an arrow of K over an identity of the set B, so it is invertible. The square of a lax transformation at an invertible arrow is already invertible. So L(1) ≃ E₀ ⊗ I. ∎

At a point, K = ⊤, W_K → W is monic and its only vertical arrows are identities.

*Suspensions with invertible cells.* With ≡ in place of → for the cell e the same proof gives chains of ordinary suspensions.

## 3. A sequence as a family over ω

A **sequence** is an object E → ℕ with a map s : E → E over suc. Write E_n for its fibres, so that s gives E_n → E_{n+1}. Its **colimit** is

    Q := μ( X;   ι : E → X,   g : ι ≡ s ; ι ),

the pseudo coequaliser of 1 and s. Let ω be the first structure with v : ℕ → ω and an arrow v → suc ; v.

> **Proposition 3.** Families over ω are the same as sequences. The localisation of the total object at the transport cells of every dimension is Q.

*Proof.* ω is ℕ ⊗ I with its ends glued to ℕ along 1 and suc. By E→ on the cylinder and E≡ at the ends, a family over ω is a family E over ℕ with any map E → suc*E over ℕ. Every map to ℕ is a fibration. This is a sequence. By U→ and U≡ the total object is E with (ℕ ⊗ I) ×_ℕ E glued on, along 1 and s. Its transport cells are those in the direction of I with E as a parameter: the cells y ⊗ c, for y a cell of E of any dimension. Inverting them turns (ℕ ⊗ I) ×_ℕ E into E, by (K2′) of `localisation-of-families.md` §1. A localisation of a pushout at cells that lie in one piece is the pushout with that piece localised, since both have the same maps out. *(Corrected by "Settle the kernel mark judgment": inverting only the arrows (x, 0) → (x, 1) does not suffice. ℕ is discrete, so by (C2)⁻ the squares at the arrows of E are already inverted, but the higher cells y ⊗ c at 2-cells y of E are not. See L-2 of `reviews/localisation-of-families-check-2026-12-23.md`.)* What is left is E with a cell 1 ≡ s glued on, so Q. ∎

So Q is the colimit of the family over the object ω, in the sense of spec §9.7.

> **Lemma (swap).** For f : Y → Z and g : Z → Y, coeq(1_Y, f ; g) ≃ coeq(1_Z, g ; f). In particular, dropping the first stages of a sequence does not change its colimit, and coeq(1, suc) on A × ℕ is A.

*Proof.* A map out of either side is a pair h : Y → X, k : Z → X with h ≡ f ; k and k ≡ g ; h: on the left, k is determined by h, and on the right h by k. For the second claim take Y := E, Z := the part of E over n ≥ 1, f := s and g the inclusion. Then f ; g is s, and g ; f is s on Z. For the last claim, a map h on A × ℕ with h ≡ suc ; h is given by its value at 0, by recursion. ∎

*Dropping the first m stages, with m a variable.* The m for which colim E_{≥m} → Q is an equivalence form a locus in ℕ. It contains 0 and is closed under suc by the lemma, so it is ℕ. §5 uses this form.

## 4. Families and sequential colimits

> **Proposition 4.** Let (E, s) be a sequence with colimit Q.
> 1. A family over Q is a family F over E with an equivalence F ≃ s*F, that is F_n ≃ s*F_{n+1} for all n at once. Maps of families are maps that respect the equivalences.
> 2. The total object of a family over Q is the sequential colimit of the total objects of the F_n.
> 3. Let the E_n be families over an object C, that is, E → C × ℕ is a fibration, and let s preserve transport over C. Then Q → C is a family, and for c : K → C, its pullback c*Q is the colimit of the c*E_n. So sequential colimits of families are computed in each fibre.

*Proof.* Q is glued from E by one cell of type ≡ over the index E, so it is a pseudo pushout. 1 is E≡ with M≡. 2 is U≡. 3 is Proposition B of `lost-results-still-wanted.md` §2.2, for the finite diagram with one object E and one labelled arrow with the two ends 1, s : E → E. E → C is a composite of fibrations, so it is one. The infinity of stages is inside E, so the diagram is finite. ∎

*Example.* A union of a growing sequence of subsets of C is a subset, and c is in it iff c is in some stage. The stages X_n of the quotient in `descent-and-what-it-gives.md` §4.10 and of `directed-classifier.md` are of the kind 1.

## 5. Homs

Let x be a point of E over 0, with any parameters, and write s^n x for its images.

> **Theorem 5.** For y in E_m,
>
>     Hom_Q(ι x, ι y)  ≃  colim_k Hom_{E_{m+k}}(s^{m+k} x, s^k y).

For x at a later stage, drop the stages before it (the swap lemma).

*Proof.*
1. *Notation.* Let T_n → E_n be the free family s^n x ↓ E_n, and T_• := ⊔ T_n over E. It is the free family on the section n ↦ s^n x over ℕ. s gives a map T_• → T_• over s : E → E, h ↦ s h. Let T_{m,k} over E_m be the pullback of T_{m+k} along s^k. Its fibre at y is Hom(s^{m+k} x, s^k y).
2. *The family.* Put H_m := colim_k T_{m,k} along σ : T_{m,k} → T_{m,k+1}, h ↦ s h. By Proposition 4.3 it is a family over E_m, with the fibres that the theorem claims. s*T_{m+1,k} is T_{m,k+1}. So s*H_{m+1} is the colimit of the T_{m,k} over k ≥ 1, and this is H_m, by the swap lemma. By Proposition 4.1 the H_m are glued to a family H over Q. It has the point u := 1_x over ι x.
3. *Its total object is colim_n T_n.* By Proposition 4.2 it is glued from the T_{m,k} by two kinds of cells, t ≡ σ t, and t ≡ j t for k ≥ 1, where j : T_{m,k} → T_{m+1,k−1} is the pullback map. They commute, since σ and j both act on (y, h) by s in one place and not in the other. So the two colimits can be formed in the other order. First take t ≡ j t only. A map out of ⊔ T_{m,k} that respects it is determined by its values at k = 0: for a target Z, it is a section of the family over ℕ with the fibres Fun(T_{•,k}, Z) that commutes with composition with j, and induction on k gives exactly one such section for each value at 0. So this colimit is T_•. On it σ becomes T_{m,0} → T_{m,1} → T_{m+1,0}, which is s. Hence H ≃ coeq(1, s) on T_•.
4. *The universal property.* Let F be a family over Q. By 3, maps H → F over Q are maps φ : T_• → ι*F over E with φ ≡ s ; φ, up to the equivalence of ι*F. Such a map preserves transport iff φ does: the transport of H_m comes from the T_{m,k} (Proposition B), and on T_{m,k} the map is the pullback of φ on T_{m+k}. By the Yoneda lemma over E, the φ that preserve transport are the sections of F over the points ι s^n x, for n in ℕ. Those with φ ≡ s ; φ are the families of points p_n with p_n ≡ p_{n+1}, along the equivalences F(ι s^n x) ≃ F(ι s^{n+1} x). By the swap lemma this is one point of F over ι x. So maps H → F are the points of F over ι x, by the value at u.
5. By encode–decode (Lemma 1 of `descent-and-what-it-gives.md`), H ≃ ι x ↓ Q. ∎

> **Corollary 6.** Let n ≥ −1. If every E_m is an n-category, so is Q. If every E_m is a groupoid, so is Q.

*Proof.*
- *Groupoids.* ι and the cells ι ≡ s ; ι factor through Core(Q) → Q. So it has a section, and it is monic.
- *n = −1.* Here the E_m are propositions. Let y be in E_m. Drop the stages before m. Each later stage has a point, so it is ⊤, and the colimit is coeq(1, suc) on ℕ, that is ⊤. So there is a map from E to the proposition "Q is contractible", and with it one from Q. An object that is contractible as soon as it has a point is a proposition.
- *n = 0.* Q is a groupoid, and by Theorem 5 its paths are sequential colimits of propositions, at x and y that come from E. "The paths from q to q′ are a proposition" is a locus in Q × Q. It contains the image of E × E, so by the universal property of Q, used in each variable, it is everything.
- *n ≥ 1.* By Theorem 5 and induction the homs between objects from E are (n − 1)-categories. Let G be the locus of the q in Core(Q) such that the homs from q to every object from E, and from every such object to q, are (n − 1)-categories, and then, inside it, the q for which this holds with every object of the first locus. E maps to the full sub-object M of Q on it, by (FULL-uni), and so do the cells 1 ≡ s. So M → Q has a section and is monic, and M ≃ Q. By `wanted-rows-derivations.md` §4, Q is an n-category. ∎

*What it is used for.* A union of a chain of groups, rings or categories. The homs of a localisation of a 1-category in `monads-and-fractions.md` §5: the remark there, that a filtered colimit of sets is a set, is this corollary for chains.

## 6. A second derivation, compared

"Settle the kernel mark judgment" derived §2 and §3 independently, before this note was merged.
- **Rose trees.** That derivation puts the family over L and uses entries st (a start point), i (the tail chain inside the longer one) and one cell σ from st(cons(t, ts)) to i(t, st(ts)) for each x over unnode(t). It then takes fibres by Proposition B over the set L and Lemma F. It gives the same recursive statement as Theorem 2. The cut-and-place signature here is more uniform, since it has no entry that refers to another. So the version here is kept. The step "At one tree" of the other version is Lemma F, now written out above.
- **Sequences.** The argument is the same as in Proposition 3, through the graph theorem of `descent-and-what-it-gives.md` §3 with V := ℕ, P := ℕ, (a, b) := (1, succ). It differs only in the localisation, which is now corrected above.
- That comparison did not check §1, §4 or §5. They are read in `reviews/recursive-families-check-2026-12-23.md`.

## 7. Items

| Item | Owner |
|---|---|
| A reading | done (`reviews/recursive-families-check-2026-12-23.md`) |
