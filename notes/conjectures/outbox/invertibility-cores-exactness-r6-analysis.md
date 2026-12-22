# Round six. What the lax restriction axiom adds to exactness

**Partial answer.** I found an obstruction to the proposed independence of density, and a separation of pseudo descent from the full question. I do not have a derivation of (a) or (b) in all interpretations, a countermodel satisfying all seven items, or a general answer for the special term or the high cores.

1. **A walking triangle obstructs restriction to lax families** is the main finding. The previously proposed decorated example with marks in every degree fails the natural restriction clause of item 7. A finite strict example detects the failure. Together with pseudo base change this forces every weight lattice to be trivial in the freely assignable class of §5. Both comparisons therefore hold throughout that class.
2. **A model with a countable closure rule** gives items 1–6. **Descent with the countable closure rule** proves all pseudo descent and base change for every fibration passing the bare tests, and isolates the failed lax clause. Below, (a) fails there even for ordinary posets. This rules out a derivation just from the pseudo part of item 7 and the first six items. It is important here that the model fails the full item 7.
3. **Exactness after coinductive completion** gives an argument for the intended ambient that avoids a compactness assumption on coinductively complete globes. **Passing maps in the countable example** explains the distinction between arbitrary sequences and the specified term. The finite check covers the triangle and the marking example.

## 1. The rule

Use higher categories with a replete class of marked arrows containing equivalences and closed under composition. Maps preserve marks. Make just the following addition. In the homotopy category of objects and arrows, given $f:x\to y$, consider strings
$$
 x\longrightarrow a_1\longrightarrow b_1\longrightarrow
 \cdots\longrightarrow a_r\longrightarrow b_r\longrightarrow y
 \tag{1}
$$
with composite $f$. Require the prefix to each $a_j$ and the suffix from each $b_j$ to be marked. The intermediate steps themselves have no marking requirement.

> If such a string exists for every finite $r\ge1$, mark $f$.

The strings need not be compatible. The homotopy category here identifies arrows by **invertible** comparisons with endpoints fixed. In particular the test is invariant under changing a representative of $f$.

This rule is vacuous on a finite poset with any composition-closed marking containing the identities. Indeed if $f$ is unmarked an $a_j$ and a $b_k$ in the string cannot be equal, since their two marks would compose to $f$. The alternating list thus has $2r$ distinct entries. This proof also works in any finite interval of a poset.

Colimits have the ordinary underlying colimit with the **least closed** marking containing all leg marks. The difference from the decorated example in the question is that generation now allows a countably branching inference.

## 2. The sequence

Let $P$ be the order
$$
 0<a_1<b_1<a_2<b_2<\cdots<\infty .
$$
Let $P_n$ be the full suborder on $0,\infty$ and the first $n$ pairs. Mark identities and precisely
$$
 0\to a_j,\qquad b_j\to\infty\qquad(1\le j\le n).
$$
This is composition-closed, and closed by §1. Put $Y=P$ with all arrows marked. Take $X=\coprod_{n\ge0}P_n$ graded by $n$, over $Y$ by inclusion, with $i$ the successive inclusions. This is an object and endomorphism of exactly the form in (a). The coproduct has the component markings since a string stays in one component.

The pseudo coequaliser of $1,i$ is the colimit of the sequence. On mapping out, the data are a map on each summand with a path to the successor map restricted along the transition. These compute the limit of the inverse sequence of mapping spaces. The underlying colimit is $P$, for instance by the union of the nerves, since every finite simplex belongs to a stage. This calculation also works with higher targets by the full core adjunction for ordinary height one. In $T$ the long arrow $f:0\to\infty$ is marked by (1). It was unmarked at every stage.

Let $Z$ be the interval with its edge marked, over $Y$ by $f$. Then
$$
 X\times_Y Z=\coprod_{n\ge0} I^{\flat},
 \qquad Q(X\times_Y Z,i\times1)= I^{\flat},
 \qquad T\times_Y Z=I^{\sharp}.
$$
Here flat means identities only, sharp means all arrows. There are no nontrivial endpoint identifications in the base. On the left the intersection marking never contains $f$, and the two-point interval has no long strings witnessing a new mark. On the right both projections mark $f$. Thus $c_Z$ is the identity of the underlying interval from flat to sharp. Its inverse would have to preserve the edge mark. This proves the failure.

## 3. Self base changes can fail

Replace $P_n$ by $P_n\amalg Z$, with the second summand constant and both maps to $Y$ as above. The new total and colimit are $X'=X\amalg(N\times Z)$ and $T'=T\amalg Z$. For base change by $T'$ isolate the summand with first coordinate in the order and second coordinate in the constant interval. It is exactly the failed comparison of §2. For base change by $X'$ take the second coordinate in grade zero of the constant interval summand. This gives the same failure. Pullbacks and the shifted coequalisers split in these calculations because no arrows join different summands, and (1) respects the splitting. An inverse over the underlying disjoint union would still have to preserve the missing mark.

This example does not pass $L_1$ over $Y$. In fact the map $Z\to Y$ does not lift the step $0\to a_1$ from the lower endpoint. The argument for pseudo base change along fibrations explains precisely how the missing strings are recovered when lifts exist.

## 4. Why decoration by itself did not decide this

For the ordinary finitary marking, an arrow obtained from finitely many marked factors has a common later stage in a filtered union. In this example there is a common stage for each separate witness (1). There is no common stage for all the required witnesses. The model restricts the **allowed assignments** of weights even on a fixed underlying category. The values of the weights are still just two truth values. No failure of distributivity of a lattice or of the interchange law is needed.

The accompanying finite check exhausts the small linear-order markings and tests the successive prefixes of this example. The unbounded argument in §§1–2 and the model verification are mathematical proofs, independent of that computation.

## 5. Two qualifications on the reductions in the question

There is a distinction between **lifting** and **detecting** in the weaker form of (C-bd). Write
$$
 e:Q(B_N(X),b)\to B(t),\qquad
 m:B(t)\times_{[D,Y]}[D,T]\to B(t).
$$
Once $t$ is monic, $m$ is monic. The map $e$ **already lifts** through $m$. On $B_N(X)$ use the successor constructor followed by the cocone. Its base cell is the prescribed one. The restriction to the boundary agrees over $Y$ with the cocone on the original boundary by the shift comparison. The comparison for $b$ lifts by monicity, so this descends through $Q$. What one still needs is that $m$ be an equivalence. Thus it suffices that $e$ **detect this mono**, meaning that the lift of $e$ implies a lift of the identity of $B(t)$. The existence of the lift of $e$ alone is not the detection argument. The stated sufficient criterion using an equivalence for (C-bd) is unaffected.

Also, for the inductive proof of $L_d(t)$, the quoted boundary test at cut $d$ uses the preceding low lifting rule. Reading the reduction as an induction conditional on the earlier comparisons supplies that rule. In the absence of a separate proof of those comparisons one should retain that dependency when using the statement that $t$ passes in an arbitrary interpretation. There is no preceding positive cut needed at $d=1$.

## 6. Finite checks

The check script compares all 35 hom posets for the lift adjunction of the walking triangle and tests the eight cartesian hom lifting problems. It computes the two forced endpoint values separately from the marking obstruction. It also enumerates 5,231 composition-closed markings of the orders of sizes one through six and checks the witness lengths in the example up to grade 32. These are sanity checks on the finite combinatorics. The results on arbitrary parameters, infinite closure and the two completions use the arguments above and in the companion notes.
