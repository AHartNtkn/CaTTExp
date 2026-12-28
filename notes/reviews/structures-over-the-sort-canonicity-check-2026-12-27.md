# Reading of soundness and canonicity for first structures over ⋆


*[Correction 2026-12-28: this reading did not check cell entries of dimension ≥ 2 over ⋆. The sheet allowed values there that made it inconsistent, and the proofs read silently only arrows and cells ≡. With the repair of PR 4263 the verdict holds (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]*
*2026-12-27, ledger S139. Thread "Check canonicity of the closure rule", at the request of "Design a universe of ω-categories". By hand, argument level. Read in full: `structures-over-the-sort-canonicity.md` (called N) and `structures-over-the-sort.md`. The reviews of the rules, of two bases and of strength (SR) were used for the exact form of the rules.*

## 0. Verdict

**N holds, relative to the inputs of S107,** with four small repairs (S-1 to S-4). **On its open question: the base as a list is not needed as a rule.** First structures over a list (k : B; W : ⋆; v : W → D_k) can be derived from the base ⋆, the base B and the middle ⋆ (§5). So canonicity for open instances holds for the smaller rule too.

| The author's question | Answer |
|---|---|
| (1) Lemma 4 | right for every J. The proof given does not cover the shapes with 𝔼 (S-1) |
| (2) the right adjoints | right. "Fixed" is used at the end faces too (S-2), and p\* is needed with a further factor (S-3) |
| (3) §4, steps 2 to 4 | right |
| (4) is the list needed? | no: a detour is in §5 |
| W in place of V? | it does not shorten the row (§4) |

| | Where | Repair |
|---|---|---|
| S-1 | N §3, Lemma 4 | use the Grothendieck construction and not an induction over vertices |
| S-2 | N §3, "Here fixed is used, and only here" | also in the right adjoint for end faces, and in §4 step 3 |
| S-3 | N §3, constant diagrams | state it for J × K → J |
| S-4 | N §4, "Descent" | the row that is cited covers two gluings. The test ⋆ allows more |

## 1. The object M (N §2)

- *Lemma 1.* ✓ The comma has commuting squares, and v preserves lifts.
- *Proposition 2, entries.* ✓ w_c maps to G w_s, and this is G(d_s ; El_s) by the cell o_d. "Fixed" is what gives w a glued value at (M, X_s).
- *Proposition 2, full.* ✓ G preserves [I, –], as it does for every closed finite shape. An arrow of M over a given arrow of G X_s is a map L → L′ over the map of the El_s. By fullness in the syntax this is a point of Arr.

## 2. Diagrams (N §3)

**S-1. Lemma 4.** The statement is right: V_J(j) = Fun(j/J, V). The proof adds vertices one at a time and says that J has no loops. But the shapes of Theorem R are Λᵐ × 𝔼ⁿ, and 𝔼 is a walking equivalence. *A proof for every small J:* a family over the diagram B is a family over each B_j, with maps along the arrows of J. This is the same as one family over the total ∫B → J, since the transports of ∫B along J give the maps. And ∫B is the coend of B_j × (j/J). So maps ∫B → V are natural maps B_j → Fun(j/J, V). ∎ (Or contract the 𝔼 coordinates first, as M-2 does.)

**Values and existence.** ✓ The value at j is a finite limit over j/J of formations. For first structures over ⋆ inside w one uses a smaller good cardinal. The result does not depend on which one, by the universal property.

**End faces.** ✓ The extension at r by triples (k, L, L → F_{k(u)}) is the right adjoint on carriers with families: a map into it from Z is a map on U with the family of Z at r as L. It has the entries, because S(Y) restricts to end faces. *Full:* an arrow of the triples is an arrow of the limit with a map of the L's over it, and Y is full over U, so this is a point of Arr at r. ✓ If more than one vertex lies outside U, do this one vertex at a time.

> **S-2.** That a map Z → Ỹ preserves d at r needs w at the arguments in Z to agree with w at their images in Ỹ. This is again "fixed". So the condition is used in three places: here, for constant diagrams, and in §4 step 3, where the value at arguments in Y² has to be small.

**Constant diagrams.** ✓ The part of lim Y where the fibres do not vary is full, since a contractible nerve makes V full in Fun(J, V). It is closed under the entries.

> **S-3.** Theorem R needs p\* for every projection J × K → J, not only for J = pt. The same proof works: take the limit along K, and the part where the fibres do not vary along K. V_J(j) is full in V_{J×K}(j, k) = Fun(j/J × k/K, V), since k/K has an initial object. As for ordinary signatures, the counit p\*p_\*Y → Y is not invertible, so the ends of cell entries have to be natural along it. The induction has that.

## 3. The gluing, closed instances (N §4)

| Step | Check |
|---|---|
| (form), sources | ✓ For El_a beside the carrier, a point is a glued a with a map L_a → Y over G of the syntactic one. This is covariant in Y over M, since a map over M does not change L |
| (form), existence | ✓ κ is above every L and above the syntax |
| 2. Y¹ := Y_c ×_{G Y_s} G X_s is a structure over X_s | ✓ the restriction of a structure along the morphism h_s, as for ordinary signatures |
| 3. Y² is closed | ✓ the value at arguments in Y² is w there, by "fixed", and it is small. An argument c : El_a → Y² has small fibres too. Full entries and cells restrict to a full part |
| 4. Morphisms over h_s are morphisms X_c → Y² over M | ✓ by Lemma 1 a map to M over G X_s is a family with a map to D, so "over M" says El_c ≡ F_c over the syntactic equivalence |
| (unit), (unit-β) | ✓ The glued morphisms over the syntactic ones form a contractible space. The rest is C-4 of `universe-as-last-family-canonicity-check-2026-12-27.md`: p⦃h⦄ is a section over the space of morphisms, so it commutes with transport |

**S-4. Descent.** (lift) at the test ⋆ is allowed for every first signature without a carrier in a source. N cites the row for the two cases of (effective). *The general case has the same proof.* Let P be the first structure, with parts P_c and P_s, and let F_s be the syntactic glued family. The semantic data are families on the pieces, each with a map to the piece of G F_s. That is a structure of the signature on Fun(I, V), over the one on V given by G F_s. By the universal property of P_c in C it is one map P_c → Fun(I, V), so a family over P_c with a map to G F_s. ∎ One such sentence is enough.

## 4. W in place of V

SR asks whether one small closed part W of ⋆ in place of V makes the row shorter. **It does not.** With V, step 3 needs the size lemma. With W it needs that W is closed under the *glued* values, which is one more construction, by stages, of the kind in SR's Theorem 2. What W gives is strength: for lists such as ℕ, `fun` and finite limits the gluing then needs no inaccessible either. *Reason:* the stages of Theorem 2 can be run on the triples. The syntactic part is fixed, and the sources commute with the same unions. So canonicity should cost no more than existence. I have only outlined this, and nothing here uses it.

## 5. Open instances: the list is derivable

**What N needs.** ✓ The analysis is right: at a vertex r with arrows r → u, the apex X_r consists of points k of B := lim X_u, a family El_r, and maps v : El_r → D, with D made from the El_u. With the base ⋆ *used directly* one gets the wrong object, as N's example shows.

**The detour.** N §1 proves that a first structure over ⋆ is one over an object. The same can be said *inside the syntax,* with a universe for the object V.

Let Δ be a first signature whose carriers lie over lists. For the notation take one carrier X over (k : B; W : ⋆; v : W → D_k), with entries d : S⃗(X) → X over (b_d, w_d, ν_d).

1. *The triples.* For a carrier T over ⋆ put
```
P(T)  :=  ∀( W;  k : W → B,  a : W → T,  v : a ; El → k ; D )
```
   This is a last structure with ⋆ in the middle, like Arr(X). It is covariant in T, since a morphism preserves El.
2. *The universe of the values.*
```
T  :=  μ( T full in ⋆;   op_d : S⃗(P(T)) → T   over w_d,      for each entry d )
```
   Its base is ⋆ alone. Write P for P(T). Its arrows are the maps of triples, because T is full.
3. *P is a structure of Δ.* This is Proposition 2 of N in the syntax: d at s is δ_d(s) := (b_d, op_d, ν_d), and the cells over ω exist because T is full. *[2026-12-28: this gives arrows only. Cells of dimension ≥ 2 over ω hold after the repair of PR 4263, where each is an arrow over a larger base (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* If Δ asks for a groupoid, take Core(P) in the source of op_d. The entries are treated in order, so w_d may use the terms δ of the earlier ones.
4. *The first structure.*
```
X  :=  μ( X over P;   d : S⃗(X) → X over δ_d;   the cells of Δ;   "full over P" if Δ asks for "full" )
```
   This is an ordinary signature with an object as base. Put El_X := (the code) ; El_T.

> **Proposition.** X, with El_X and the k and v of P, is the first structure of Δ over the list. So (form), (lift), (unit) and (unit-β) for lists are derivable.

*Proof.* It is a structure by construction. Let (Y, q, F, φ) be any structure, with q : Y → B and φ : F → q ; D. Put
```
Y′  :=  ∀( W;  y : W → Y,  a : W → T,  e : a ; El ≡ y ; F )
```
- *Y′ → Y is fully faithful.* T is full in ⋆, so an arrow a → a′ is a map of the El, and it is determined by the arrow of Y. For the same reason a and e are unique if they exist.
- *Y′ lies over P,* by q, a, and e followed by φ.
- *Y′ has the entries.* At s in S⃗(Y′) take d_Y(s) and the code op_d(s). The value w_d is fixed, so it is the same for the El of the codes and for F: El at op_d(s) ≡ w_d(s) ≡ F at d_Y(s). Cells and full entries restrict to a full part.
- *Morphisms.* A morphism X → Y over the list is a map h that preserves q, F and φ. It is the same as a map X → Y′ over P: the component in T has to be the code of X, and it can be contracted, and e is El_X ≡ h ; F. The entries are preserved in the one sense iff in the other. By (lift) and (unit) for X over P there is exactly one. Contracting along this equivalence gives (unit) for every C, with (unit-β). ∎

*An unbased carrier* in Δ is given the base ⋆ with the value ⊤ in each entry that ends in it. This changes no morphism: a structure without a family gets the constant family ⊤.

*Test on N's example,* Img(F) with F_r → F_u not invertible. T is the first full part of ⋆ with the objects F_r(k). P has the triples (x in X_u, a in T, El_a → El_u(x)). X_r is the full image of K_r → P. Its arrows a → b are pairs of maps with a commuting square, as they should be. ✓

**Consequences.**
- *N §5 goes through with the smaller rule.* The apex X_r is built by 1 to 4 over the X_u. For a structure (A_j) one takes the unique morphisms at the u, pulls A_r back along them to B, and applies the Proposition.
- *The base (k : B; W : ⋆) of E-2 is derivable too:* it is the case D := ⊤. So are families of universes.
- *The base ⋆ is needed as a primitive only for signatures that are full in ⋆.* For any other Δ over ⋆, such as Ty, the case B := ⊤, D := ⊤ gives X as an ordinary structure over the object T.
- *The scheme gets no stronger.* The values and the parameters of T are those of Δ, so T has the same depth, and SR's Theorem 3 (a) gives both from the same d-good cardinal. The hypothesis (H) stays the same. *For a single Δ that is not full* the detour can ask for more than Δ itself: T is closed under the values at all maps El_a → P(T), and not only at those that come from codes. Where SR shows that such a Δ needs nothing beyond ZFC by its Theorem 2, T does not need more either, since P(T) commutes with filtered unions as X does, when no El_a → X occurs.

**What speaks for the list all the same.** Two things, so this is a choice for the design:
1. *Length.* The list is a line in the grammar, and the detour is a construction.
2. *Naturality proved from bodies.* That recursion translates its own output, and it counts nested signatures (C-3 of my earlier reading). The detour puts a new universe T into the translation, and this raises the depth. If the list is not on the sheet, a first structure over a list has to be a *named derived former* there, not unfolded, with its own clause. The clause exists, because lists are closed under diagrams (N §5). This is the device of B-8 in `naturality-from-bodies.md`.

By standard 14 I would keep the list off the sheet and name the derived former: "it can't be said" was the only reason for a rule, and it can be said. It costs the user nothing, since the surface language can offer lists in both cases.

*Semantic part.* ✓ §§3 and 4 apply together: diagrams of glued objects are a gluing of Fun(J, C), and M is the object of triples with V_J in the place of V. *𝔼 coordinates* are contracted first. *Constant parameters:* the apex over constant data is the constant one, by lifts in both directions and (unit). N does not say this, and Theorem R's clause for projections needs it on the syntactic side.

## 6. Open

| Item | Owner |
|---|---|
| S-1 to S-4, and the sentence on constant parameters, written into N | **done** for S-1 to S-4, by "Design a universe of ω-categories" |
| List on the sheet, or derived (§5) | **decided:** derived |
| A reading of the Proposition of §5 | **done**, it holds (`list-base-derivation-check-2026-12-28.md`) |
