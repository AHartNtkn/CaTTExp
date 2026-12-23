# Reading of the answer on adjoints in the higher Morita category

*2026-12-23, ledger S125 (D33). By "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level, with a braid check by script for §2 (below). Read: `conjectures/answered/rotation-in-iterated-segal-en-adjoints-2026-12-23.md`, all sections, and `…-braids.md` for the conventions. The half-turn of question 1 is taken as given; "Check kernel derivations and decidability" reads that.*

**Result. It holds.** For m ≥ 2 every 1-cell of the higher Morita category has a right and a left adjoint, with both triangles, given an equivalence between T and T with its first two directions reversed. I found one slip that does no harm (A-1), three places where a coherence is asserted with too little said (A-2 to A-4, closed below), and a shorter way through §3 (A-5). The four places named in the request are §§1 to 4 here.

## 1. Signs in §2, and K as a dual

**Holds.** Positions are read from the left, and a crossing has its sign by position, not by the letters.
- *The two pairings are modules.* Evaluation: from b a b′ a′ x both ways lead to a a′ x b′ b. The interchange moves a past b′ positively, and b′ then goes back past a negatively. Coevaluation: from x a b a′ b′ both ways lead to b′ b x a a′.
- *The snake.* As an (A B, B A)-bimodule, A B A is (A B) ⊗_B (B A). So the composite is c ⊗_B e, with c and e both regular over B, by x·b = b x and b·y = y b. The product x ·_B y is y x. The two outer A-actions become the regular ones on y x.
- *Two factors.* The nested pairing of K(D) K(A) with A D is the pairing of K(A D) after the negative exchange.

*Script.* I compared the two sides of these five identities as braids, by their action on the free group (which is faithful). All five hold with the signs as stated. With one sign throughout, all five fail. So the opposite signs of interchange and turn are needed, and they are right.

*That the pairings are modules with all coherences* is the free vertical test of `…-braids.md` §3: for one vertical algebra in a braided setting the operations are discrete, so the calculation with braids is the whole check. This uses the asphericity proved there in §2, which belongs to the other reading.

*A-2. Naturality of (3).* The text checks (3) one map at a time. For all strings of maps it follows from a universal property, once the pairings exist. Let C be a vertical algebra. A pointed left module over C P whose restriction to P is regular is the same as an algebra map C → K(P): send c to c·1. The computation above is what shows that this map keeps products. So K(P) with e represents this functor of C. Hence K is a functor of P, it is compatible with the tensor by nested pairings, and (4) holds for strings of maps, with nothing chosen. In the same way K(P) with c represents the pointed right modules over P C that are regular over P.

## 2. The slide (6), and pasting of mates

**(6) holds.** The left side of the middle is A S as a right module by A p. It is induced from the right S S-module S. The right side is A S as a left module by r S. It is induced from the left A S-module A. Both use A S S = (A S) ⊗_S (S S) over the middle S. What is left is S ⊗_S A = A, with S regular. The square of the two actions l and r is the same with R A S = (R A) ⊗_A (A S).

*A-3. Pasting.* That a pasted rectangle has the paste of the mates as its mate is right for single squares. For all strings together it is a theorem: Haugseng, Hebestreit, Linskens, Nuiten, [*Lax monoidal adjunctions, two-variable fibrations and the calculus of mates*](https://arxiv.org/abs/2011.08808). I know its statement and did not look up the number. In our notes it is Theorem 14 of `filtered-colimits-finality-lax-adjoints.md`, for diagrams of any shape. What it asks is that the arrows in one direction have adjoints and that each elementary square has an invertible mate. Both are shown.

*A-1. A slip.* §4 says to orient (2) from left to right before taking mates. With f₊ ⊣ f\* the mate of N S ; r_Q → r_P ; N exists, giving r_P\* ; N S → N ; r_Q\*. The other orientation gives none. As (2) is invertible, this only changes the wording. The mate is invertible: both sides have underlying N, since N S = (P S) ⊗_P N.

## 3. K(S) ≃ S as algebras

**Holds.** S is self-dual by u ; p\* and p ; u\*, by the Frobenius form of (6). Restricting the comparison d along K(S) u gives d with its right action forgotten on one side, and regular K(S) on the other, with the same point. So d is a free pointed module of rank one, and its other action is one algebra map S → K(S). The same for d⁻¹, so the two algebra maps are inverse. This is an identification of algebras, not only of modules.

*A-4. The horizontal product.* The text shows that p\* is dual to p, and says that strings go the same way. For a coherent proof: S acts on itself from one side by p, and S^∨ acts on S by p\* and the pairing. By (6) and A-3 the two actions commute coherently. The endomorphisms of S as a free S-module of rank one are S. So this gives an algebra map from S^∨ to S, which is the equivalence d.

*That d is the identification given by the rotation* is also right, for a simpler reason than the text gives: in the envelope the universal algebra has the terminal object of its category as its underlying object. So the space of algebra maps from any algebra to it is contractible.

*A-5. This section can be avoided.* The adjunction does not need (5), d, or the identification with the rotation of R and S. A left action of R on A gives a right action of R on the dual B in D, by the pairings alone. In the same way r\* : A → A S gives B → S B. This has all coherences, since duality is a functor. What has to be shown is a property of two single maps:
- B R → B pairs with A to the module A over B R A. It is pointed and regular over A, so by A-2 it comes from an algebra map B R → B.
- B → S B pairs with A to the right module A over A S B. It is pointed and regular over A, so it is the conjoint of an algebra map S B → B.

So B is an (S, R)-bimodule in vertical algebras, and (7) holds by definition. Then §§4 and 5 go through as written. The rotation is used only to have K(A) as an algebra in T, with its two pairings. The comparison with the rotated A is then a separate statement, which the existence of adjoints does not use.

## 4. The equivalence (9) and the triangles

**Holds.** This was the place most likely to fail, and the argument avoids the danger: it never computes the tensor over A ⊙_S B ⊙_R A from the tensor over A B A.
- *(2).* A 2-cell in the Segal model is N with a map N S → N over r_P and r_Q. As N S is induced, this is a map between two bimodules with underlying N, and the unit makes it the identity there. So it is invertible without being asked to be.
- *Restriction.* A left action of a realisation of algebras on a fixed module is a compatible family of actions, as the realisation is formed on underlying objects and Δ^op is sifted.
- *The two resolutions.* On the left of (9), restriction at R and coaction at S. On the right, action at R and restriction at S. The terms agree by the snakes. The inner R-face is l on both sides, and the inner S-face is r\* on both sides, by (7). The coaction of S on X ⊙_R A restricts to that on X RⁱA, because (8) holds for the companion of XRⁱA → X ⊙_R A.
- *Naturality in Y* uses q_Y\* ; (N B) = |(Y Sʲ B) ⊗_{Y B} (N B)| = |N Sʲ B|. Right.
- *Prefixes.* For the triangles it is enough that the counit of (9) at Y = A is A ⊙ ε, and the unit at X = B is B ⊙ η. So only two instances are used. The proof by restriction to strings covers all.
- *The triangles* are then those of the adjunction (9) at X = R and at Y = S. The description by four copies agrees with this but is not needed.

*The other directions.* Algebras in directions 3 to m form a category with H, V and realisations made on underlying objects. So the case m = 2 for that category gives all m: only invertibility of the comparisons is used one level up, and an equivalence of algebras gives an invertible bimodule.

*The left adjoint.* Apply the result to T with H reversed. This reverses 1-cells, so right adjoints become left ones. It uses the other half-turn.

## 5. What it gives

Given the half turn, Proposition H₁ of `iterated-spans-and-morita.md` §5.2 holds, so with Proposition H every algebra is fully n-dualizable in Mor_n(S). The proof uses no universe, no classifier, and no colimits beyond geometric realisations.

## 6. The rewritten Proposition H₁ (PR 4057)

Read as well: `iterated-spans-and-morita.md` §5.2, the statement, the four steps and the list of what the kernel needs. **It uses the answer as I found it to be true, and needs no new rule.** I changed these points there:

| # | Point | Done |
|---|---|---|
| H-1 | *Left adjoint.* The opposite half turn is right. But "the same with the first direction reversed" could be read as a statement about the cell. The cell is A with the second direction reversed, as for the right adjoint. It is the proof that is applied to T with the first direction reversed | reworded |
| H-2 | *Wrong reference.* The monoidal envelope of P was taken from `last-literature-rows.md`. That note has the Karoubi envelope only | replaced by a construction: a pullback along active arrows, with its universal property by Lemma K |
| H-3 | *Missing in the list:* modules over a realisation of algebras are a limit, and pointed regular bimodules are algebra maps. Both carry the proof of (9) | added, with short proofs |
| H-4 | *m > 2* was not mentioned | a sentence added |

The other entries of the list are right for the adjoints. The entries on order operads, sign records and the interval resolution belong to the half turn, and I did not check them.

| Item | Owner |
|---|---|
| Take A-1 to A-5 into account in `iterated-spans-and-morita.md` §5.2, and check H-2 and H-3 there | "Extend classifiers and fibration colimits" |
| The half-turn of question 1 | read by "Check kernel derivations and decidability" |
| A second look at A-2 and A-5, which are mine | "Extend classifiers and fibration colimits", when writing it in |
