# Check: `kan-extensions-with-a-universe.md`

*2026-12-27, S139, item P-5. Thread "Check the universe's lax structure", as independent reader, at the coordinator's request. Read at commit 9c6d09b5e: all sections, with the most effort on Theorem 1, Lemma 2, Proposition 3 and §7. By hand, argument level. The note is called **K** here. "In the class" is as in K §7.*

## 0. Verdict

**Theorems 1, 4, 6 and 7, Lemma 2 and Propositions 3, 5 and 8 hold.** P1 and P2 are enough for what §7 derives from them.

**§7 has one false statement and three gaps, all repairable.** What is wrong is the advice on how a design *gets* P1 and P2, which is the part that the universe design would use.

| | Place | Finding | Weight |
|---|---|---|---|
| R-1 | "P1 follows from closure under finite limits and under the objects of sections of a family over A" | **False.** Function objects are missing, and totals | repair the text |
| R-2 | "a design has to give: function objects, finite limits, total objects of small families, pushouts" | Incomplete: totals are needed in both variances, A and its arrows have to be in the class, and I | repair the list |
| R-3 | "The larger V was only used in Theorem 4" | Not so: Lemma 2.4 needs a larger classifier too. It always exists, so the results stand | one sentence |
| R-4 | Table, left Kan extension | The formula is right, but its universal property is not proved in K | proof in §3 |
| R-5 | Table, adjoint functor theorem | It needs **neither** P1 nor P2 | stronger than claimed |
| R-6 | "Not used: ℕ or any infinite object" | True of P1 and P2. But pushouts of finite objects are infinite, so the recommended list does give infinite objects | one sentence |
| R-7 | "𝒜 a class of objects" | "Cocontinuous" quantifies over 𝒜, so 𝒜 has to be a family. The quantifier can also be removed | one sentence |

## 1. Theorem 1, Lemma 2, Proposition 3

**Theorem 1 holds.**
- *Variance on 2-cells.* A 2-cell v ⇒ v′ of B gives (j, v ; u) → (j, v′ ; u) in b ↓ f, so an arrow v_! e → v′_! e. This is the covariant kind.
- *Lemma 0.* At the end 0 of v the lift is e(j, u), at the end 1 it is e(j, v ; u). So it goes from e to v_! e. The three edges of both path arguments come out as stated.
- *Step 4* is where a lax h would fail: it evaluates the comparison of h at (j, 1), and this has to be invertible. N asks for that.
- *Parameters.* The comma of W × F with f is W × (F ↓ f), as the base map does not depend on W. So the equivalence is one of objects.
- *"No descent"* is right. Lemma 0 uses (universal)⁻ at ≡, which the sheet derives without (effective).

**Lemma 2 holds.** ( )ᵒᵖ reverses arrows and keeps the direction of all higher cells. That is why ΣW keeps its W in part 1, and why part 4 gives Nat(Gᵒᵖ, Fᵒᵖ) with no further opposite. On the levels in part 4 see R-3.

**Proposition 3 holds.** Hom_{Lᵒᵖ}(z^S, x) = L(x, z^S) = Fun(S, L(x, z)), so S ↦ z^S is the *left* adjoint U → Lᵒᵖ, and (Post) applies on the side used. I checked the example, and that it gives Theorem 1 at a point.

## 2. The rest of §§3 to 5

- *Theorem 4.* V₀ is free over Aᵒᵖ and is mapped to Fun(A, U) by r. So the middle terms of the pushout have only representables in them, and the replacement by B₀ is right.
- *Proposition 5, Theorem 6.* Density (step 4) is right: under currying the identity of P(C) is c ↦ P(y c, –), which is y_! of the representable at c. Step 5 does not use that G′ is cocontinuous, as it should not.
- *Theorem 7.* η is inverted by P(–, R(b)), and then s η ≡ 1 and η s ≡ 1 as written.
- *Proposition 8.* The entries g, g′ have the source N(X_t, E), a last structure with E in the target, and a `lim` target. The grammar allows this.
- *The example with a commutative monoid M of 2-cells* is right. Fun(I, X) has the invertible elements of M as arrows at the one point, all isomorphic, each with M as its endomorphisms. So X → Fun(I, X) is an equivalence and X is not a groupoid.
- *Fun(A, P(C)) ≃ P(C × Aᵒᵖ)* has the right variance.

## 3. §7

**R-1.** *Counterexample.* Let the class be the countable sets and 𝒜 the finite categories. It is closed under finite limits. The object of sections of a family of countable sets over a finite category is a subset of a finite product, so it is countable. But at A = ⊤, P1 asks for Fun(ℕ, 2), which is not countable. The objects N(G, H) are not sections over A of any family built from G and H by these operations, since Fun(G(a), H(a)) is contravariant in a through G.

*What does give P1.* Let G̃, H̃ → A be the total objects. N(G, H) is the full subobject of Fun(G̃, H̃) ×_{Fun(G̃, A)} ⊤ on the maps whose comparison with transport is invertible. The comparison is a map to Fun(I × Q, H̃), with Q the object of a point of G̃ and an arrow of A from its base point. The invertible ones are the pullback along Fun(Q, H̃) → Fun(I × Q, H̃), since constant arrows are full among arrows. So for A with groupoid homs, function objects, finite limits, I, and totals over A are enough. For a general ω-category A, I have not checked that this pseudo form of Q sees every comparison. There it is safest to ask for P1 itself, or for closure under last structures.

**R-2.** *What gives P2.* For A with groupoid homs, let W̃ → A be the contravariant total of W : Aᵒᵖ → U and H̃ → A the covariant total of H. Then

> **W ★ H is W̃ ×_A H̃ with the arrows inverted that are lifts in both factors.**

*Proof.* Let Z be in U. The contravariant family over A with fibres Fun(H(a), Z) is the relative function object of H̃ → A into Z. So a map W̃ → Fun(H–, Z) over A is a map W̃ ×_A H̃ → Z. It preserves the lifts iff the map to Z inverts the arrows (k\*w′, h) → (w′, k_! h). ∎

The object of these arrows is a finite limit T of W̃, H̃ and Fun(I, A), and inverting them is the pushout of T × I → T. So the full list for index objects A with groupoid homs is:

- function objects, finite limits, pushouts, and I;
- A itself in the class;
- totals over A of covariant **and** contravariant families.

*Two remarks.* First, "homs of A in the class" is enough to state P1 and P2, but not to derive them from this list. Secondly, Aᵒᵖ need not be in the class: a diagram on Aᵒᵖ is a contravariant family over A. So contravariant totals replace closure under ᵒᵖ, which the present list neither mentions nor obviously implies.

**R-3.** Lemma 2.4 is proved by maps A × ΣW → L for every W, and takes their opposites. The homs of A × ΣW are ∅ and the products A(a, a′) × W, and W is arbitrary, so they are not in the class. In the example of finite sets not even the disks are. *Repair:* form these opposites with the classifier U′ of the family F enlarged by the homs that occur. It exists for any given family, over any groupoid of parameters. U → U′ is fully faithful, so Fun(C, U) → Fun(C, U′) is, and both give the same Cᵒᵖ. So "one universe is enough" is right in this sense: P1 and P2 are asked of U only, and larger classifiers occur in proofs, with no closure asked of them. P(C) needs the same remark if P1 is not assumed.

**R-4.** *Left Kan extension.* Let f : C → D, H : C → U, and Lan(d) := D(f–, d) ★ H. For G : D → U:

    Nat_D(Lan, G)  ≃  Nat_D(d ↦ D(f–, d), d ↦ U(H–, G d))              G_H ⊣ R_H, (Post)
                   ≃  Nat over Cᵒᵖ from c ↦ r_D(f c) to c ↦ U(H c, G–)   currying
                   ≃  Nat over Cᵒᵖ from r_C to c ↦ U(H c, G f–)          r_D fᵒᵖ ≃ f_! r_C, (Post)
                   ≃  Nat_C(y, R_H G f)  ≃  Nat_C(H, G f).               currying, step 5 of Theorem 6

So the row is right. D needs only homs in the class, and need not belong to 𝒜. The same holds for the row on right Kan extension.

**R-5.** *The adjoint functor theorem uses neither property.* Let C and M have homs in the class. R(b) = M(G q y –, b) is then in P(C). That G q keeps W ★ y ≃ W says M(G q W, b) ≃ N(W, R(b)), where N may be formed in a larger classifier. The rest of the proof is composition of arrows in P(C) and L. So the row should read "no, no", with the hypothesis stated as: *G q preserves the colimits W ★ y*. The sentence "L is cocomplete" in the proof uses P2 and is not needed: q preserves the colimits that exist in P(C).

*Test.* Take the family {∅, ⊤}, so that U is I. For a poset C, P(C) is the poset of its decidable lower sets, and M is a poset with decidable order. The theorem says that G has the right adjoint b ↦ {c : G q y c ≤ b}. That is right, although P1 can fail here, since N(W, W′) is a quantifier over C and need not be decidable.

**R-6.** The pushout of ⊤ ← ∂I → I has one object and the endomorphisms ℕ. So a class closed under pushouts, finite limits and homs contains ℕ as soon as it contains I. The example of finite sets avoids this because its colimits are taken in U and are truncated. The text should say that P1 and P2 need no infinite object, but that the *untruncated* list produces them.

**R-7.** To state "cocontinuous" inside the theory, 𝒜 must be given by a family over a groupoid. By steps 5 and 6 of Theorem 6 it is also enough to ask that G preserves W ★ y for all W in P(C): then G ≃ G_H, which preserves all the others. This is a condition over the groupoid Core(P(C)) and mentions no 𝒜.

**The example of finite sets holds** with R-3. N(G, H) is a decidable subset of a finite product. W ★ H is the quotient of a finite set by the equivalence relation generated by finitely many pairs, which is decidable.

## 4. What the universe design can rely on

- For the results of K: P1 and P2, asked of U, for index objects given by a family.
- To obtain them for index categories with groupoid homs: the list under R-2.
- Nothing here asks for regularity beyond totals over the index objects, for a hierarchy, or for chosen codes. This part of §7 I tried to break and could not.

## 5. Items

| Item | Owner |
|---|---|
| Write in R-1 to R-7 | "Check Kan extensions from the universe" |
| The derivation of P1 and P2 from a list of operations when A has directed cells above dimension 1 | "Check Kan extensions from the universe" |

*Later: R-1 to R-7 are written into K (PR 4122). The second item is Theorem 9 of K §7, read in §6.*

## 6. Theorem 9 of K §7

*2026-12-27, read at the author's request, in the version of PR 4122.* **It holds, for every A in the class, with directed cells in all dimensions.** One step of P1 gives too weak a reason, and T-1 supplies the missing argument. So the item I left open in §5 is closed.

**T-1. Full faithfulness in P1.** The text says that Fun(X, Y) → Fun(X ⊗ I, Y) is fully faithful because X is a localisation of X ⊗ I and products keep this. That gives only that the map is monic: maps out of S × X are a full sub-groupoid of the maps out of S × (X ⊗ I). *Fully faithful* asks more: a map m : ΣS × (X ⊗ I) → Y whose two ends factor through X has to factor itself.

*Proof.* Read m as a map X ⊗ I → Fun(ΣS, Y), that is, as an arrow between maps X → Fun(ΣS, Y). Its images under the two evaluations Fun(ΣS, Y) → Y are invertible, by assumption. A cell of Fun(ΣS, Y), of any dimension, is a pair of cells of Y with an invertible comparison. So if the pair is invertible, the inverses form a cell again. Hence m is invertible as an arrow between maps out of X, with its naturality cells, and it factors through X. ∎

**P1, the step from (S × X) ⊗ I to S × (X ⊗ I),** for X = T G̃. This is right.
- S × (X ⊗ I) is S ⊗ X ⊗ I with the squares of S against X and of S against I inverted, by (prod). (S × X) ⊗ I has only the first kind inverted. So the first is a localisation of the second, and maps out of it are monic in the maps out of the second.
- The comparison is defined on S × (X ⊗ I), as φ after S × w₀, since T(S × G̃) = S × T G̃ and the lifts there are constant in S.
- If its restriction to (S × X) ⊗ I factors through S × X, then so does the comparison itself, since both sides agree after an epimorphism.

**P2, the use of (C2).** This is right. Put X := A ↓ W̃, the object of (k : a → a′, w′), over A by a. The comparison of m : W̃ → Fun(H–, Z) with transport is a vertical arrow between maps out of X, so its transpose is a map out of (X ⊗ I) ×_A H̃. This is (X ⊗ I) ×_X T, with T = X ×_A H̃ → X a covariant family, which is the case of (C2) for a family pulled back from the base of a cylinder. So it is T ⊗ I with its squares at vertical arrows inverted, and factoring through T means the same for both. The transpose goes from m(k\*w′)(h) to m(w′)(k_! h), so it is the image of the arrow in the statement.

*Variance on 2-cells.* A 2-cell k ⇒ k′ gives k_! h → k′_! h, so Fun(k_!, Z) → Fun(k′_!, Z). That is the direction of a diagram on Aᵒᵖ, where only arrows are reversed. So the two totals match in dimension 2 as well.

*Parameters.* For S-points of N the same argument as in P1 is used once more. K should say so.

**The list can be a little shorter.** [I, X] is used only at X = A, and X ⊗ I only at X = T G̃ and X = T.

| Item | Owner |
|---|---|
| T-1 and the sentence on parameters in P2 | written into K with this reading |
