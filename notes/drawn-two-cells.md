# Drawn 2-cells, and what "The Moduli of Pasting Diagrams" suggests for us

*2026-12-30. Source: Bustillo Vazquez, [arXiv 2612.47110](https://arxiv.org/abs/2612.47110), introduction and chapters 11 to 23, read for statements. Status: §§1 to 5 argued and tested by program. §2 is read and holds ([reading](reviews/drawn-two-cells-section-2-check-2026-12-30.md)); §§3 to 6 are unread. §8, the notation, is in the native checker. No kernel change is proposed.*

**How far to trust the paper.** Its section on AI methodology says that AI wrote it and that no human has checked the proofs line by line. So its theorems are treated here as conjectures with proof sketches. Nothing in §§1 to 5 uses them. §6 says what they would mean for us if they hold.

**Result.** A 2-cell drawn as a string diagram, without heights, has one definite meaning in the kernel if every vertex has at least one wire below and one above: the layout in which, of any two unrelated vertices, the right one comes first. It has a cell to every other layout, and we can say exactly which layouts have cells between them. So pictures can be a notation for 2-cells. They are not a calculus: rewriting a part of a picture can leave a layout that is no longer the one the picture stands for (§5).

## 1. Pictures, layouts, drags

Regions are objects, wires are maps, vertices are 2-cells, read from bottom to top; the first map of a composite is on the left.

- A **layout** is a picture whose vertices have different heights. It is a list of generators, each whiskered by the wires beside it.
- That is the normal form of words of 2-cells (`rocq/Surface/NormalForm.v`). So a layout is a word up to the surface equality ≈ (associativity, units, distribution of whiskers), and bracketing cannot be seen.
- Two consecutive vertices that share no wire can pass each other. That is an interchange, which ≈ does not contain. In the kernel it has a direction: from "right one first" to "left one first" (`ich`, `10-surface.ktt`). Call it a **drag**.

A picture without heights is a class of layouts under drags in both directions. In a single hom, where interchange is an equation up to ≡, drags have inverses, and the rest of this note is not needed.

## 2. Pictures with no vertex without inputs or outputs

Call these **positive**. Write a < b if a path of wires goes up from a to b. Call a and b unrelated if neither a < b nor b < a.

**Lemma 1 (sides).** If a and b are unrelated, then b is on the left or on the right of a, and this does not depend on the layout. If b is right of a, then a is left of b.

*Proof.* As the picture is positive, there is a path p of wires from the bottom boundary to the top through a. At the height of b, p is a wire that is not at b, since otherwise a and b are related. So b is right or left of p.

- *It does not depend on p.* Let b be above a, right of p and left of another such path q. Follow wires down from b. This path starts between p and q, which meet at a, so before or at the height of a it meets p or q at a vertex c, with a ≤ c < b. So a < b, a contradiction. The case below a is the same.
- *It is symmetric.* Let b be above a and right of p, and let q be a path through b. Going down from b, q cannot meet p at or above a, by the same argument. So q is right of a at the height of a.
- *It does not depend on the layout.* A drag of two other vertices leaves the wires at the height of b, or moves p to one of its own wires on the same side of b. A drag of a or b with a third vertex c does the same. A drag of a with b keeps their sides. ∎

**Proposition 2.** Let P and Q be layouts of one positive picture. Let inv(P) be the set of unrelated pairs of which the right one comes first in P.

1. The layouts are all the total orders that extend <.
2. There is a sequence of drags from P to Q iff inv(Q) ⊆ inv(P).
3. There is one layout ∂⁻ for which inv is everything. Every layout is reached from it. There is one layout ∂⁺ for which inv is empty. It is reached from every layout.

*Proof.*

- *A drag* swaps two consecutive unrelated vertices and removes exactly that pair from inv. This gives "only if" in (2).
- *"If" in (2).* Let Q be an extension of < with inv(Q) ⊆ inv(P) and Q ≠ P. Some x directly before y in P has y before x in Q. Then x and y are unrelated, and the pair is in exactly one of inv(P), inv(Q), so in inv(P). So x is the right one and can be dragged past y. The inclusion still holds, and inv(P) is smaller. Repeat.
- *(1).* The same argument with drags in both directions reaches every extension of <.
- *(3).* Take a layout with an unrelated pair l, r, where l is on the left and comes first, and choose the pair with the fewest vertices between. If there are none, a reversed drag puts r first, and inv grows. Otherwise let c be between them. By the choice, l < c or c is left of l, and c < r or r is left of c. There are four cases.
  - l < c and c < r: then l < r, a contradiction.
  - l < c and r left of c: one path goes through l and c, and r is right of it (seen from l) and left of it (seen from c). Contradiction.
  - c left of l and c < r: the same with a path through c and r.
  - c left of l and r left of c, all unrelated: take paths p_l through l and p_c through c. At the height of l, p_l is right of p_c. At the height of r, p_l is left of r, so left of p_c. So they meet at a vertex d between. If d is at or below c, then l < c. If d is above c, follow p_l up to d and then p_c. This is a path through l with r on its left. Contradiction.

  So a layout where inv cannot grow has every pair in it. An extension of < is determined by its inv, so there is one. The mirror image gives ∂⁺. ∎

(2) for Gray monoids is Prop. F1 of [`archive/closed-structure.md`](archive/closed-structure.md) (D11), which took the planar facts from memory. The proof above supplies them.

**In the kernel.** Each drag is `ich` with whiskers, so every arrow of (2) is a kernel cell. Over the variables of the picture there is no other: if inv(Q) ⊄ inv(P), a cell P → Q would give one from "α first" to "β first" for two generic cells, and D¹ ⊗ D¹ has none. The proof is in §2 of the [reading](reviews/drawn-two-cells-section-2-check-2026-12-30.md), and it uses that the kernel is sound in Cat_ω (E11). Two sequences of drags with the same ends are equal in a Gray-category. In 𝒦 the two ways around three unrelated vertices are joined by a further directed cell, so "the" drag from P to Q is not one cell on the nose.

**What this gives.** Q2.2 of the surface chapter says that `f ⋆ α` stands for the layout ∂⁻, "later factor first". Proposition 2 is the same choice for every positive picture, with the same reason: from ∂⁻ every other layout can be reached, with no marks.

## 3. Example

α : F → H ; K on the left, β : L → M ; N on the right, γ : K ; M → P above both. Here α < γ and β < γ, and β is right of α.

```
      H     P     N
      |     |     |
      |     γ     |
      |    / \    |
      |  K     M  |
       \ /     \ /
        α       β
        |       |
        F       L
```

- The picture means β, then α, then γ: `(F ⋆ β) · (α ⋆ (M;N)) · (H ⋆ γ ⋆ N)`.
- The only other layout is α, β, γ. There is a cell from the first to the second, `ich(α, β)` with γ after it.
- The same term is refused backwards, and so is the reversed interchanger as a coherence.

All of this is in vignette 227.

## 4. Test

- `tools/picture_layouts.py 4` takes every layout with at most 4 vertices, at most 2 wires at each side of a vertex, and at most 2 source wires. For the 2,444 positive pictures it confirms Lemma 1 and Proposition 2 by listing all drags. It takes 5 seconds.
- `tools/picture_to_term.py` writes a positive picture as a kernel term, ∂⁻ by the rule "always the rightmost vertex whose inputs are ready". With `--test` it runs `kcheck` with insertion of coherences:

| Test | Result |
|---|---|
| One drag with 0, 1 or 2 wires left of, between and right of the vertices, as one coherence | 27 of 27 accepted |
| The same, reversed | 27 of 27 refused: "𝔉(Δ) has no cell of this type" |
| The 168 layouts of the 68 positive pictures with at most 3 vertices and several layouts | all accepted as terms |
| Each drag between them, written as a whiskered `ich` | 100 of 100 accepted (72 before 2026-12-30) |
| The same as `drag` (§8), with these ends | 100 of 100 accepted, and 100 of 100 reversed ones refused |
| The filler asked for a cell back | refused 100 of 100 times |

The 28 that failed before need an argument of a whisker rebracketed first, or have a vertex with a composite boundary. The inserter does both now (`surface-producers.md` §6, vignette 270). It was a limit of the inserter, not of the rule: the coherences of the first row are the same drags.

## 5. Where it stops

**Vertices without inputs or outputs.** Two unrelated vertices may have no fixed side. For ε : v → 1 and η : 1 → u, both of v → v ; u → u and v → u ; v → u put η first, with η on the right in one and on the left in the other, and v → 1 → u puts ε first. The drags go v ; u, then 1, then u ; v. Delpeuch and Vicary ([arXiv 1804.07832](https://arxiv.org/abs/1804.07832), LMCS 18:1, a source independent of the paper) prove that right exchanges, which are our drags, terminate when the picture is connected or each vertex is connected to the top or bottom boundary (Thm 2.14, Def. 2.15, Cor. 2.16), and are confluent (Lemma 4.1, Thm 4.2). With the mirror image, such a picture has one ∂⁻ and one ∂⁺ layout, so it too has one canonical reading. The first script confirms this on 52,809 such pictures. The criterion by inv is claimed only for positive pictures.

**Closed parts.** If a part floats free, as a scalar 1 → 1 does, drags can go around in a circle (1,534 of the 21,791 remaining pictures). Then no layout is first, and a picture has to be given with its heights. Two scalars that go around each other once give the braiding twice, which is not an identity. This is one more reason why the surface must not identify interchanges.

**Rewriting in a box.** In a 2-category one may replace any part of a picture by an equal part and forget the heights. With directed interchange one may not. Take

- s : c → a, and r : a ; b → a′ ; b′ above it,
- a rule R : r → (q first, then p), with p : a → a′ and q : b → b′. Its target is the ∂⁻ layout of the picture with p and q side by side.

Before the step the picture has one layout: s, r. Applying R gives s, q, p. But the new picture has s and p on the left and q on the right, so its ∂⁻ layout is q, s, p. There is a cell from q, s, p to s, q, p, and none back. So R does not give a cell from the reading of the old picture to the reading of the new one (vignette 227; also in the first script). An editor for pictures has to keep the heights after a rewrite, or work in one hom or with pseudo cells, where drags have inverses.

**Higher cells.** Pictures of dimension 3 and more are not treated. A 3-cell can be shown as a sequence of layouts.

## 6. The other questions

What the paper says is unchecked (see the top). The right column is my inference.

| Question | The paper | For us |
|---|---|---|
| Does the geometry bear on composites that differ in bracketing? | Labelled diagrams up to deformation are the cells of the free (∞,n)-category (Thm C, Prop. 16.2.1). Two ways to cut a diagram have a common refinement (§14.6). | It agrees with S66: bracketing is invisible, interchange is a move. But the paper's deformations are reversible, since it studies a single category. For 𝒦 they have a direction, so its pictures cannot be used unchanged. It does not help with the indexes from dimension 5 on that have no literal member: there is no kernel term to draw. |
| Do nested boxes match substitution? | A box is a place where one generator is replaced by a diagram with the same boundary (Thm 17.3.20). | It is substitution for a variable that is used once, which is the case in our pasting contexts. Ours replaces a variable everywhere. A box is a good way to show an opaque definition or a selected subterm. In a lax picture a subterm is a box only in a layout where its vertices are consecutive. |
| Do the symmetries confirm our dualities? | The symmetries of the category of diagrams are the 2ⁿ reversals of directions and no others (Thm 23.3.22). The odd and the even reversal reverse the Gray tensor (§4.3). | They agree with `spec/08-closed-structure.md` §8.7. The lax core has fewer (`spec/02-lax-core.md` §2.7), because its interchange has a direction. No correction. |
| Is inverting cells the same as erasing strata? | Yes (Thm 22.1.10). The 2-globe with both of its arrows inverted is the free object with a scalar. | ⊢ct contracts entries of type ≡ where a pasting context remains. The example shows why it must stop there: what remains is a scalar, which is not contractible. No new rule. |

**Kernel additions (standard 14).** None. Everything in §§1 to 5 is written with coherences that the kernel has.

## 7. What is left

S198 in [`open-issues.md`](open-issues.md): drags whose ends are written by hand.

## 8. The notation in the checker

All of this is in the surface part of `kcheck` (`checker/src/draw.rs`, `checker/src/elab/draw.rs`). Each form gives an ordinary kernel term, with every rebracketing and interchange written out, and the kernel part checks it. Nothing is identified that the kernel does not identify.

| Form | Meaning |
|---|---|
| `layers{ row ; row ; … }` | A picture with heights. A row lists its wires and vertices from left to right, and the first row happens first. In a row with several vertices the right one is first. |
| `draw{ row ; row ; … }` | A picture without heights. It is the layout ∂⁻ of §2, however the rows are written. It is refused if a vertex has no inputs or no outputs. |
| `drag` | At a goal P → Q between two layouts of one picture: the composite of drags. If there is none, the message names two vertices in the wrong order. If a vertex has no inputs or no outputs, the criterion of §2 does not apply, and all sequences of drags are tried, up to 20,000 layouts. `drag` takes one sequence, and others with the same ends need not be equal to it (§2). |
| `rewrite(R)` | R : A → B is a 3-cell between two pictures. At a goal P → Q, the vertices of A stand at consecutive heights in P, and Q is P with B in their place. **All other vertices keep their heights.** If two places in P give Q, it is refused, since the two cells need not be equal, and `rewrite(at(k; R))` takes the place whose first vertex is in row k. |
| `kcheck --draw FILE` | Prints each 2-cell, and both ends of each 3-cell, as a picture, and says if it is the layout that `draw{ … }` means. |

`_` is a wire that passes. Wires may be left out where the vertices fit in one place only, and the first row names the wires unless the expected type gives them.

**Three examples** (vignette 250).

1. *Lax naturality.* For u : x → y and al : F → G, the square is `draw{ u al } -> layers{ u F ; _ al } := drag`. In the other direction `drag` answers: "u is left of al. The first layout does u first, and the second does al first."
2. *The example of §3.* Vignette 227 needs two coherences and three definitions for it. Here it is `draw{ a b ; H g N }`, and the drag to the other layout is `drag`.
3. *A monoid that is associative up to a cell* as : `draw{ f m ; m } -> draw{ m f ; m }`. One side of the pentagon is

```
layers{ f f m ; f m ; m }
  -> layers{ f f m ; m _ ; m }    rewrite(as)
  -> layers{ m f f ; _ m ; m }    drag
  -> layers{ m f f ; m _ ; m }    rewrite(as)
```

The step in the middle is an interchange, and the notation shows it. If `as` goes the other way, the drag that this side would need does not exist, and `drag` says so. So the direction of the associativity cell matters for a lax monoid.

**How the term is made.** A drag is first made over fresh variables for all regions, wires and vertices, and then substituted. Rebracketings are inserted one place at a time, and each is again made over fresh variables for what stands at that place. One coherence for the whole layer is often refused, because a vertex can have a composite boundary, or an identity as boundary.

**Test.** `checker/bench/pictures/run.sh`. Random pictures in which wires and vertices are variables. The first four rows are for positive pictures.

| Test | Result |
|---|---|
| Drags that Proposition 2 allows, 2 to 5 vertices | 1,218 of 1,218 accepted |
| Drags that it excludes | 1,286 of 1,286 refused by `drag` |
| `draw{ … }` from a random layout against ∂⁻ | the same term in all 420 pictures |
| `rewrite(R)` at random places, with up to 4 vertices around R, also with an identity as the target | 3,200 of 3,200 accepted |
| Drags with vertices without inputs or outputs, 2 to 5 vertices, where a separate search finds a sequence | 791 of 791 accepted |
| The same, where that search finds none | 348 of 348 refused by `drag` |
| `rewrite(R)` in pictures with such vertices | 630 of 630 accepted |

**Limits.** `draw{ … }` is for positive pictures only. When the ends of a goal are not written as drawings, `drag` first inserts coherences from them to the drawing (`surface-producers.md` §6). With the ends that `tools/picture_to_term.py` writes, all 100 drags of §4 are accepted and all 100 reversed ones are refused (`--test`). If the coherences are not found, the message proposes to write the end as `layers{ … }`.
