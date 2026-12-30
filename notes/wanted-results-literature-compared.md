# The literature list, compared with the kernel

*2026-12-23, ledger S125. Thread "List wanted results from the literature". Argument level. **§§2 and 3 are read** (`reviews/wanted-results-literature-check-2026-12-23.md`), and the points D-2, S-1 and S-2 are applied. §4 is read at the level of sketches (`reviews/literature-rows-check-2026-12-23.md`): one row became unknown (D9), and the rows marked *Checked* or *Corrected* there were changed. The list is [`wanted-results-literature.md`](wanted-results-literature.md). It was committed (`c23a68e`) before its author read the kernel. This note compares it with the sheet (`spec/kernel-summary.md`), with [`wanted-results.md`](wanted-results.md) ("the first list") and with [`wanted-results-additions.md`](wanted-results-additions.md).*

## 0. Outcome

### 0.1 The count

*Counted on 2026-12-23. This replaces the earlier count, whose "derivable" put proofs and sketches together. Each of the 183 rows is in one line.*

| Status | Number | Rows |
|---|---|---|
| **Derived, and read by someone else** | 167 | A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B26, B27, B28, B29, B30, B31, B32, B33, C1, C2, C3, C4, C5, C6, C7, C8, C10, C11, C12, C13, C14, C16, C17, C20, C21, C22, C23, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D15, D16, D17, D18, D20, D21, D22, D23, D24, D26, D27, D28, D29, D31, D32, D33, D34, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E20, E21, E22, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F19, F20, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, H1, H2, H3, H4, H5, H6, H7, H9, H10 |
| **Derived, unread** | 0 |  |
| **Sketched only** | 0 |  |
| **Open** | 0 |  |
| **Not derivable** | 0 |  |
| **Needs a universe** | 11 | B23, B24, B25, C9, C15, C18, C19, D14, D30, D35, E19 |
| **Outside the language** | 5 | D19, D25, F17, F18, H8 |

- *Derived and read* contains the 49 rows that are on the first list, whose proofs are read (`wanted-results.md` §3.0). It also contains 16 rows that are a definition or one use of a rule, with no proof beyond that: A23, B31, D20, D28, E3, E7, E10, E13, F13, G7, G8, G15, G16, H4, H5, H6. The rest have a proof in a note, named in §4, and a review.
- *Everything is at argument level.* None of this is checked by a machine, unless the note says so.
- *F11,* Whitehead's theorem without a truncation, was not derivable until 2026-12-23. It follows from (fill), the present assumption 10 (S137).

**The open rows:** none. D32 and D33 are derived in `iterated-spans-and-morita.md`, and both are read. C6 and C17 were counted under "needs a universe" until 2026-12-23. For one given bicategory or tricategory there is a direct proof (`strictification-without-a-universe.md`).

**Rows counted by their main statement, with a part that is left:**

| Row | Part that is left |
|---|---|
| A12, C20 | one object with all modules between the members of a given family of categories |
| G6 | that every continuous function is represented |
| G12 | that 0 ≢ 1 in the reals with no hypothesis (G38-2). The rest of "a complete ordered field" is proved and read, Theorem 38a of `sketched-rows-written-out.md` §15.7. 0 ≢ 1 follows from one poset with suprema of increasing sequences that is not discrete, Corollary 38d |
| F20 | cohomology of a sum over an infinite set, which needs a form of choice |
| E2 | (∞,1)-categories, where the structure cells have no finite list |
| A16 | sources that are not small for sequences, inside a given category |
| B30 | a base with directed 2-cells |
| D12 | the slice as a Gray functor |
| D20, G15, E10 | the statements about all computads, all presentations, or manifolds are outside |
| E14, E15 | the comparison with the little cubes operad |
| E22 | the form for stable ∞-categories |

### 0.2 The sketched rows

There are none left. Every row that was only sketched has a written proof in `sketched-rows-written-out.md`.

### 0.3 The order in which they were written out

They were ranked by how many other rows of this list use the row, as far as the sketches show. The numbers are my reading of the sketches.

**Done first** (`sketched-rows-written-out.md`): A11 and A12 (used by B12, B13, E16, E17), B17 (B18, B19, B20, F20), A15 and B22 (B20, F14), F4 (F5, F10), and with them A9, B12, B13, B20, E8. *Second batch:* C1 (C13, C16, E2), C11 (C12, C13), C14 (C11, D13), E1 (E2, E9), G4 (G6, G9), H1 (E21). These 17 rows are read (`reviews/sketched-rows-check-2026-12-23.md`). *Third batch,* read (`reviews/sketched-rows-check-2-2026-12-23.md`, `reviews/sketched-rows-13-15-check-2026-12-23.md`): A16 (F14), B19 (F20), F12 and F16 (F5), H10 (E22, F10), and with them B8, B16, B18, B28, C12, C13, E2, E21, F5, F10, F14, F20, G6, G9, G12, G13, H7, H9. *Fourth batch,* read: C23 (C16), and A24, C10, C16, C20, D13, D16, D23, E4, E9, E17, E20.

### 0.4 What the comparison shows

1. **No row needs a rule that was removed,** as far as sketches can show it.
2. **Three things were given up with the reason "no known use", and the literature has a use for each:**
   - *A coinductive object as the target of a first entry.* Use: the walking ω-equivalence. It can be written without such a target (`literature-rows-written-out.md` §1), so the table of places can stay.
   - *Invertibility of 2-cells of an (∞,1)-category in an inner gap.* Uses: lax and pseudo transformations agree when the target is an (∞,1)-category, and lax functors into an n-category form an n-category. The first is derived without it. The second is derived for n = 1, and for all n by Proposition D, read twice (§2.2).
   - *Lax functors out of an arbitrary A.* Use: the lax functor classifier. It is a first structure, once a groupoid of objects of A is chosen, for targets of any dimension if associativity is coherent, and for each n if it is directed (`literature-rows-written-out.md` §3).
3. **One standard construction was refused by the table, and the sheet has changed:** function objects along an exponentiable functor that is not a fibration. The condition on the extended carrier is gone since S126, and for (∞,1)-categories the construction is derived (§2.3).
4. **The largest gap is closed.** An object can be made from its objects, its homs and their composition: Theorems A to E of `objects-from-homs.md` and `segal-families-by-modules.md`, read. D32 and D33 are written out with them, and read.
5. **Whitehead's theorem without a truncation** (F11) was not derivable from the earlier rules (a model, `whitehead-and-cells.md`, read). It is derived from (fill), assumption 10 since S137.

**How much to trust this.** A sketched row has the idea of a proof from results on the sheet or in the notes, and one reader went through the first 94 sketches. That is no proof of any of them. The column "Verdict" in §4 still says "derivable" for sketched and derived rows alike. The status is the one in §0.1.

## 1. How the verdicts are used

| Verdict | Meaning |
|---|---|
| on the list | a row of the first list, or a rule of the sheet, gives it. Its support is stated there |
| derivable | with the sketch given |
| refused | a condition of the sheet stops the direct construction, or the result is not expected to follow. The condition is named |
| unknown | no sketch, with the step that is missing where I can name it |
| outside | a statement about all contexts, all computads or all models. The kernel has no object for these |
| universe | the statement quantifies over all objects. The form without a universe is in §5 |

## 2. Rows that touch what was given up

### 2.1 A coinductive target in a first entry (D22, D23, D24, D31)

*What was given up.* The comparison test admits a first entry S → T(X) with T(X) a coinductive object, such as the streams in X. The table of places refuses it, with the reason "no known use" (`three-researcher-notes-judged.md` §1).

*The use.* An **ω-equivalence** is an arrow with a left and a right inverse, whose unit and counit cells are again ω-equivalences, without end. The walking one is the free object E on such an arrow (Hadzihasanovic, Loubaton, Ozornova and Rovelli). Its signature is one entry ⊤ → Eq(X), where Eq(X) is the last structure of such towers in X. That is a first entry with a coinductive target.

*It is not an entry of type ≡.* A tower does not give a cell of type ≡, and no rule may say so (spec ch. 3, §3.2). So E is a different object from the walking cell of type ≡.

*What follows.* E can be written with allowed entries, by giving all cells of the tower at once, indexed by ℕ (§3.1). So the row does not ask for a wider table. The general claim, that every coinductive target can be unfolded in this way, is not proved. For streams it is clear: an entry S → Str(X) is an entry S × ℕ → X.

### 2.2 Lax and pseudo agree in an (∞,1)-category (D10, D18)

*What was given up.* The graded target clause of `mix`, and use_k in a gap that is not the last, for k ≥ 2. The sheet says of both that no wanted result needs them (§11). `ad-hoc-primitives.md` §2.1 names the statement to derive if a use turns up.

*The uses.*
- Let C be an (∞,1)-category. Then Fun(A, C) with lax transformations is Fun(A, C) with natural transformations. Equivalently, maps out of A ⊗ W into C are maps out of A × W. A user meets this as soon as an ordinary category is the target of one of the function objects for ⊗.
- If C is an n-category, both function objects A\C and C/A are n-categories. On one side the cells stand in the last gap, and this is the datum itself. On the other side they do not.

*What follows.* **Nothing has to be added.**
- *The first use is derived* from the datum in the last slot, (tensor), (prod) and full faithfulness tested on objects: `literature-rows-written-out.md` §6. It does not need use_k in an inner gap.
- *The second use* is Proposition D of `groupoid-on-the-right.md` §9. For (∞,1)-categories it follows from the first (Corollary 12 of the written-out note). For all n it is proved in that §9, by induction on cubes, read twice. This proof replaces one with a gap (D-1 of `reviews/wanted-results-literature-check-2026-12-23.md`).

### 2.3 Exponentiable functors (B30)

*The result.* For p : U → B, base change along p has a right adjoint if and only if p satisfies the condition of Conduché. Each fibration does. So does every p over ⟦D¹⟧, which need not be a fibration.

> **Update, 2026-12-23** (`extension-by-comma.md`, §§1 and 2 read and on the sheet): for (∞,1)-categories the adjoint is a full image that the present rules form (§3 there). The condition on X.N can go altogether, with the lax pullback N ↓ X as the source (§§1, 2 there).

*What stops it.* The right adjoint would be the last structure with a carrier X over B and an entry X ×_B U → C. A last entry may start from X.N only if N → P is a fibration (sheet §6). For p that is not one the entry is refused. The comparison test as it is written has the same restriction.

*Is the condition right?* It is stronger than soundness needs, but some condition is needed: for {0, 2} → [2] the adjoint does not exist (`wanted-rows-derivations.md` §2). A wider clause would take Conduché's condition as data. For (∞,1)-categories it is Inv of one comparison map, from a coend to a family of homs.

*Is it needed?* Of the rows here only B30 itself asks for it. By standard 14 that is a reason to look for a derivation first, not to widen the clause.

### 2.4 Lax morphisms out of a free algebra (C13, E2)

Cells into a lax morphism out of a first structure are derived under (PW), which allows operations with source X × X and not X ⊗ X (sheet §11). Lax monoidal functors between ordinary monoidal categories are covered. For a **Gray monoid**, whose product has source X ⊗ X, the condition fails. So for the free Gray monoid, uniqueness of a lax monoidal functor up to lax cells is not derived. The literature I cite states doctrinal adjunction and KZ monads for ordinary products, so no row fails by this. It is close to S111, naturality along directed cells.

### 2.5 An object from its homs (A19, A21, C20, C21, C22, D32, D33, E4, H2)

*What the rows ask.* Given a groupoid K of objects, homs H(k, k′) and a composition with its laws, there is an object with these homs. The usual form is that a Segal object is a category.

*What the kernel has.* Every such object so far is a full image in a larger one: BM in M-sets, a monad in its algebras, the object of a family's fibres. This covers homs that are sets (§3.2). It works when the wanted homs are **all** maps between some structures.

*Where it stops.* The homs of Span(C) are categories of spans. As functors C/x → C/y these are the ones of a certain form, so a full image has too many arrows. Two statements would help, and neither is on a list:
1. **A sub-object with chosen arrows.** Given C and a class of arrows closed under composition, the object with these arrows and all cells between them. It is the full image, one dimension higher.
2. **Realisation.** Given a Segal family over the opposite of Δ, its colimit has the given groupoid of objects, after completion, and the given homs.

The colimit in 2 can be formed, as a first structure. What is missing is the computation of its homs.

*Update (`objects-from-homs.md`, read).* Statement 1 is derived, for any monic family of homs and for chosen cells of every dimension, by the staged construction of `directed-classifier.md` with a target L. It gives relations, spans for every (∞,1)-category with pullbacks, and bimodules. Statement 2 holds for homs that are groupoids (Theorem B there). Homs that are ω-categories are open.

### 2.6 Lax functors out of an arbitrary object (D1, D2, D3)

The spec gives A^lax for finite categories with finitely many chains, and says that no former A ↦ A^lax for arbitrary A is given (ch. 9 §9.8). The lax functor classifier is a standard result. For 2-categories as targets it is a finite first signature, for every category A, and ch. 9 now says so. The same object serves for targets of any dimension if associativity is coherent. If it is directed there is a signature for each n (`literature-rows-written-out.md` §3), and one object for all n (`joined-cells-and-orientals.md` §§4, 4a, read).

### 2.7 Given up, and not asked for by any row

- The label `linv_p` on sorts, the objects V_d(F), (CONN), (G-abs), and the tests at a generic point.
- A last source X ⊔ Y. It is two entries.
- `grpd_k` on an operation p : S → T. The rows on groupoids over a directed base (A17, B15, F19) use the datum on a carrier over B, which the sheet keeps.
- (DESC_{k+1}) at a directed cell. Lax maps between families (D7, D14) use only one family at a time here.
- Sources P × (U ⊗ V). They are allowed now, since the sources of a first entry are open.

## 3. Three sketches

### 3.1 The walking ω-equivalence as a first structure

*Replaced by `literature-rows-written-out.md` §1, which needs only finitely many entries and no family over ℕ. The version below is kept as the first idea.*

Let D → ℕ be the family of all disks (sheet §6), with D_n the n-disk and ∂D_n its boundary sphere. Each of the following is a map of families over ℕ. It is given at the bottom and carried up by suspension, so it is a recursion on ℕ:
- the swap ∂D_{n+1} → ∂D_{n+1}, which exchanges the two n-disks;
- the composite D_{n+1} → D_{n+1} ⊔_{D_n} D_{n+1};
- the degeneracy D_{n+1} → D_n, for identities.

Let W_n be the words of length n in the letters l and r. A word names a cell of the tower. The signature has one carrier X, and w ranges over W_n, n over ℕ:

    d_w      :  D_{n+1} → X                   the cell; for the empty word, the arrow itself
    g_{wl}, g_{wr}  :  D_{n+1} → X            its left and its right inverse
    ∂g_{wl} ≡ ∂g_{wr} ≡ swap ; ∂d_w           they go back
    ∂d_{wl} ≡ (d_w composed with g_{wl},  the identity)
    ∂d_{wr} ≡ (d_w composed with g_{wr},  the identity)

Each line is one entry, whose source is a family over ℕ. All sources are fixed and all targets are X, so it is a first signature. The right sides are terms, by the maps above and by the lines before. Each condition is one cell on a whole sphere, so nothing has to be said about where two hemispheres meet.

*Left to check:* that the composites are in the order the inverses need; that the right sides are typed on whole spheres; and that maps E → Y are the same as points of Eq(Y). For the last one, a point of Eq(Y) gives all d_w and g by recursion on the word, and the other direction is corecursion.

### 3.2 A category from a set of arrows between each two objects

*Written out in `literature-rows-written-out.md` §4. Step 3 below needs a repair, made there: K → Act need not be monic, so its (−1)-truncation has to be taken first (S-2).*

*Claim.* Let K be a groupoid, H → K × K a family of sets, with units, composition and the three laws. There is an object C with a map j : K → C that hits every object merely, and Hom_C(j k, j k′) ≃ H(k, k′), with the given composition.

*Sketch.* This is `wanted-rows-second-batch.md` §1 with many objects. There M acts on sets. Here H acts on families of sets over K.
1. For k in K let H_k be the family k″ ↦ H(k″, k) over K. The object of such families, with maps over K as arrows, is that of `monads-and-fractions.md` §2 with base D := K.
2. An action of H on a family E over K is a map H ×_K E → E with two laws, which are a property. Let Act be the limit of these data. Its arrows are the maps that commute with the action, by descent at →.
3. Composition makes each H_k a point of Act. Let C be the full image of k ↦ H_k.
4. A map H_k → H_k′ in Act is determined by the image of the identity of k, by the laws. So it is an element of H(k, k′). ∎

The members of the family in 1 have to include all H_k, so K itself indexes them. The groupoid of objects of C is the completion of K: two objects that are isomorphic by H become joined by a cell of type ≡.

### 3.3 The lax functor classifier, for n-categories as targets

*Written out in `literature-rows-written-out.md` §3, with the condition at degenerate chains, which the text below leaves out. **The text below is wrong where A has isomorphisms:** a groupoid of objects has to be chosen, and the indiscrete category on S, as an object of the kernel, is the point.*

Let A be a category. For lax functors into 2-categories, take a carrier X that is a 2-category, and write Aₖ for the groupoid Core([⟦D¹⟧ ∨ … ∨ ⟦D¹⟧, A]) of chains of k arrows:

    u : A₀ → X
    m : an arrow from u(a) to u(b)  over A₁
    c : m(f) ; m(g) → m(f ; g)      over A₂
    e : 1 → m(1)                    over A₀
    the associativity law over A₃ and the two unit laws over A₁, of type ≡

All sources are objects over the context, so this is a first signature. For n-categories one goes on up to chains of length n + 1, with the cells that Street's orientals prescribe. For the point it is the free object on a monad, and for the indiscrete category on a set S its maps into a monoidal category are the categories enriched in it with objects S.

*Not covered:* lax functors into ω-categories, where the list does not end, and A with cells of dimension 2 that are not invertible, which need more entries.

## 4. Every row


### A. Ordinary category theory

| | Result | Verdict | Why |
|---|---|---|---|
| A1 | Yoneda lemma: Nat(C(–,c), F) ≅ F(c), natural in both | on the list | The Yoneda row |
| A2 | Yoneda embedding is fully faithful (**U** for the target) | on the list | Full faithfulness is Yoneda between two representables (`monads-and-fractions.md` §2). The embedding as a map into all presheaves is J1 |
| A3 | Limits and colimits are unique up to a unique isomorphism | on the list | Uniqueness of first and last structures |
| A4 | Right adjoints preserve limits; left adjoints preserve colimits | on the list | Adjoints and limit cones. The half about colimits is the same proof with arrows reversed |
| A5 | An equivalence is the same as fully faithful and essentially surjective | on the list | The row of the same name |
| A6 | General adjoint functor theorem (solution-set form) | derivable | For 1-categories. Over Core(C), take the given weakly initial family S of c ↓ U. The product of S, and then the joint equaliser of its endomorphisms, are limits of a given shape. If D has them and U keeps them, the equaliser is initial. Then use the row "adjoint from universal arrows". The hypothesis "D has all small limits" needs a universe (J4). The (∞,1)-form: `remaining-literature-rows.md` §1, read, holds |
| A7 | Monadicity (Beck) | on the list | The row of the same name |
| A8 | Eilenberg–Moore and Kleisli categories, and that they are terminal and initial among adjunctions giving the monad | on the list | `monads-and-fractions.md` §§1, 3 |
| A9 | Limits, adjunctions and Yoneda are all instances of Kan extension | derivable | From Theorem B of `pointwise-kan-extension.md`: at the target ⊤ it is a colimit, along the identity it is Yoneda, along a left adjoint it is composition with the right adjoint Written out: `sketched-rows-written-out.md` §1.5, read |
| A10 | Density: every presheaf is a colimit of representables | on the list | Families with groupoids as fibres |
| A11 | Ends and coends, with the Fubini theorem | derivable | An end in C is a limit weighted by the family of homs, and a coend is a first structure. Both iterated ends have the same cones, by (prod) at n = 2. That is Fubini Written out: `sketched-rows-written-out.md` §1.1, read |
| A12 | Profunctors and their composition by coends; the bicategory Prof | derivable | A profunctor is a family over A × B, contravariant in one variable and covariant in the other. Composition is a coend over the middle variable, and its associativity is Fubini. The bicategory of all profunctors needs a universe Written out: `sketched-rows-written-out.md` §1.2, read |
| A13 | Idempotent completion, and its universal property | derivable | Idempotents in C are maps K → C out of the free coherent idempotent. Each one splits C ↓ c as the limit of a sequence. Take the full image of the resulting family in the object of its members (`directed-classifier.md`). (img) is needed: in a model where idempotents split, a full image gains retracts (`img-is-independent.md`) |
| A14 | Localisation of a category at a class of arrows; calculus of fractions | on the list | The row of the same name |
| A15 | Factorisation systems, orthogonality, reflective subcategories | derivable | Orthogonality is Inv of one comparison map. A reflective subcategory is a full image with an adjoint Written out: `sketched-rows-written-out.md` §2.2, read |
| A16 | Small object argument (existence of generated factorisations) | derivable | For a given family of maps S_k → T_k and a given f, the factorisation is a first structure over the target of f. The fillers are an entry whose source contains [S_k, X], which is allowed because sources of a first entry are open *Checked:* this is for objects of the kernel. In a given category C, with sources that are small for sequences, iterate over ℕ in C. Larger sources: not derived (`remaining-literature-rows.md` §8) Written out: `sketched-rows-written-out.md` §10.1, read |
| A17 | Quillen's Theorem A | derivable | For f : A → B let E be the comma of B and f over B. Localise the fibres (`localisation-of-families.md`): by hypothesis the result is B. The map E → A has an adjoint, so A and E have the same localisation. Written out: `literature-rows-written-out.md` §5, Corollary 9, read (`reviews/initial-functors-and-quillen-check-2026-12-23.md`). |
| A18 | Quillen's Theorem B | derivable | After localising the fibres every transport is invertible, by hypothesis. So by descent at ≡ the family extends over the localisation of B, and its fibres are those of the localised map. Written out: §5 there, Theorem 10, read. |
| A19 | Regular and exact categories; relations in a regular category form a bicategory | derivable | Regular and exact categories are definitions, and relations compose by images. The bicategory of relations as one object: see §2.5 |
| A20 | Free cartesian closed category on a signature, with normalisation | derivable | A first structure. The exponential is an operation on Core of the carrier, and abstraction is an operation on arrows out of a product, so all sources are covariant. Normalisation: `remaining-literature-rows.md` §2, read |
| A21 | Internal categories in a category with pullbacks | derivable | In sets, or with a groupoid of objects and sets of arrows: §3.2. For the general case see H2 |
| A22 | Displayed categories, and fibrations as displayed categories with lifts | on the list | A map E → B is the displayed category, and Fib(B) adds the lifts |
| A23 | The simplex category, and simplicial objects in any category | derivable | Δ is the (∞,1)-core of the object of the family of finite ordinals (`directed-classifier.md` §0). *The core is needed:* the homs of that object are the posets of monotone maps, not sets. A simplicial object in C is a map from the opposite of Δ to C |
| A24 | Dold–Kan correspondence | derivable | For a 1-category with zero object, sums and split idempotents. Both sides are 1-categories, the functor is made of kernels indexed by ℕ, and the usual proof is an induction on ℕ. The stable form: `stable-dold-kan.md`, read, holds *Checked:* the way from complexes to simplicial objects needs functors out of a category given by its sets of arrows: Theorem 6a of `literature-rows-written-out.md`, read Written out: `sketched-rows-written-out.md` §19, read |

### B. (∞,1)-category theory

| | Result | Verdict | Why |
|---|---|---|---|
| B1 | Composition is unique up to contractible choice; associativity and units | on the list | The row of the same name |
| B2 | Dependent Yoneda (directed path induction): for covariant C over B and b initial, sections of C are C(b) | on the list | Directed path induction, sheet §11 |
| B3 | Being an isomorphism is a proposition; isomorphisms in a functor category are pointwise | on the list | The row of the same name |
| B4 | Transposing, unit/counit and half-adjoint adjunctions agree; adjoints are unique | on the list | The row of the same name |
| B5 | An adjunction extends to a homotopy coherent one, uniquely | derivable | Adjoint data on a map are a property, so an extension is unique. The coherent monad and its algebras are in `monads-and-fractions.md`. The free adjunction has the homs of Schanuel and Street (`last-literature-rows.md` §1, read) |
| B6 | A pointwise criterion for adjoints: one universal arrow for each object gives a functor | on the list | The row of the same name |
| B7 | Comma, arrow, slice and cone ∞-categories, with their universal property | on the list | The row of the same name |
| B8 | Joins, and join ⊣ slice | derivable | The join is the first X with A → X, B → X and an arrow between them over A × B. The slice is a limit. Maps out of the first are maps into the second, by (lift) *Corrected:* an arrow over A × B is lax along A × B, so the join of (∞,1)-categories needs the `grpd_2` datum on X as well Written out: `sketched-rows-written-out.md` §11.1, read |
| B9 | Cartesian and cocartesian fibrations; closure under pullback and composition; the internal (adjoint) characterisation | on the list | Sheet §11, "Transport and fibrations" |
| B10 | Yoneda for cartesian fibrations | on the list | The row of the same name |
| B11 | Fibrewise equivalence of cocartesian functors is an equivalence | derivable | `wanted-rows-derivations.md` §2, Theorem 1. Read there, but it has no row of its own |
| B12 | Two-sided fibrations and modules, with the two-sided Yoneda lemma | derivable | A definition with one variance on each side. The two-sided Yoneda lemma is the one-sided one, applied in each variable *Checked:* for modules, so with groupoids as fibres. Without that a section over A need not preserve lifts Written out: `sketched-rows-written-out.md` §1.3, read |
| B13 | The calculus of modules: a virtual equipment, with companions and conjoints | derivable | Modules are families as in A12, multicells are maps of families out of a fibre product, and restriction is base change. Companions and conjoints are the two commas of a functor. All modules together need a universe Written out: `sketched-rows-written-out.md` §1.4, read |
| B14 | Pointwise Kan extensions, their formula, and existence | on the list | The row of the same name |
| B15 | Initial and final functors; final functors preserve colimits | derivable | f is final if the restriction of cones along f is an equivalence. The test by contractible localised commas is A17, made in families. Written out: §5 there, Theorem 7 and Corollary 8 (HTT 4.1.3.1), read. The general form, cocartesian sections of any fibration, and the converse: G-1, G-2 of that reading, **read** (`reviews/mirror-transfer-and-b15-check-2026-12-23.md` §2: both hold; G-1 at the level of categories needs B-1, the fibrewise arrow object; G-2 needs the hypothesis at L(f) only). |
| B16 | Smooth and proper base change | derivable | The value of Lan_f at b′ is the localisation over the comma A′ ↓ b′, and not the colimit of a fibre. If the base map p is a cartesian fibration, A′ ↓ b′ → A ↓ p b′ has an adjoint, so the localisations agree (F19, in families). If f is cocartesian, both sides are computed on fibres. Smooth and proper maps in the general sense are defined by this property Written out: `sketched-rows-written-out.md` §11.2, read |
| B17 | Pointed and stable ∞-categories; fibre and cofibre sequences agree; equivalent definitions | derivable | A stable category is an object with finite data and properties. The equivalence of definitions is a finite diagram argument Written out: `sketched-rows-written-out.md` §3.1, read |
| B18 | The homotopy category of a stable ∞-category is triangulated | derivable | The homotopy category is the first 1-category under C. The axioms, the octahedron included, are finite pastings of pushout squares. Long, not written Written out: `sketched-rows-written-out.md` §12.2, read |
| B19 | Spectra as a limit of loop functors, and their universal property | derivable | A limit over ℕ, that is a last structure with source W × ℕ. The universal property among all stable categories needs a universe Written out: `sketched-rows-written-out.md` §12.1, read |
| B20 | t-structures and their truncations | derivable | Two full subcategories with adjoints, and closure properties Written out: `sketched-rows-written-out.md` §3.2, read |
| B21 | ∞-categorical Barr–Beck | on the list | The theorem is there, with colimits stated through algebras. The form with split simplicial objects is Theorem 2a of `monads-and-fractions.md`, read |
| B22 | Localisations as idempotent monads | derivable | An adjunction with invertible counit. The full image of L gives back the subcategory Written out: `sketched-rows-written-out.md` §2.1, read |
| B23 | Presheaves as the free cocompletion (**U**) | universe | J2 |
| B24 | Straightening and unstraightening (**U**) | universe | J3 |
| B25 | Adjoint functor theorem for presentable ∞-categories (**U**) | universe | J4 |
| B26 | Ind-completion, compact objects, filtered colimits commute with finite limits | derivable | `filtered-colimits-finality-lax-adjoints.md` §1: for families of groupoids, by Theorem B, with "filtered" as one finite condition on spans. Ind(C) quantifies over all filtered diagrams and needs a universe |
| B27 | Descent and Giraud's axioms for ∞-topoi (**U** for the object classifier) | on the list | For one family over one colimit this is descent. The object classifier is J5 |
| B28 | Twisted arrow category, and Hom as a two-sided discrete fibration | derivable | From the opposite category (`wanted-rows-second-batch.md` §4) and the family of homs. It cannot be defined directly as a last structure: a map W → Tw(C) is a map out of a join of W and its opposite, which is not a source starting from W Written out: `sketched-rows-written-out.md` §11.3, read |
| B29 | Opposite ∞-category as a functor; groupoid core as right adjoint to the inclusion | on the list | The opposite as an object, and the core. A map C → D gives one of the opposites by the universal property of the target |
| B30 | Exponentiable (Conduché) functors | derivable | For (∞,1)-categories: `extension-by-comma.md` §3, read, given a lemma on initial functors (`literature-rows-written-out.md` §5 has one). A base with directed 2-cells is unknown. The first case to try is an inert (discrete Conduché) map; for ⊤ → 𝔹ʲBool and any ω-category as target it is done (`inert-maps-and-directed-attachments.md` Proposition 9, unread; S196) |
| B31 | Directed univalence: a map in the category of spaces is a function (**U**) | derivable | J6: descent at → for the walking arrow |
| B32 | Localisation of an ∞-category at a set of arrows, and at all arrows (its classifying space) | on the list | The row of the same name |
| B33 | K-theory of a stable or Waldhausen category: additivity and localisation | derivable | For stable categories: `k-theory-additivity.md`, additivity in §3 (read, given Span as a functor) and localisation for Verdier sequences in §4. §1a (Span as a functor) and §4 are read. Waldhausen categories: §4a there, read (`reviews/waldhausen-additivity-check-2026-12-23.md`): additivity, the fibre sequence of an exact functor, and the fibration theorem for weak equivalences with cylinders |

### C. 2-categories, bicategories, tricategories

| | Result | Verdict | Why |
|---|---|---|---|
| C1 | Mates correspondence, and its compatibility with pasting | derivable | For pseudo cells on the list, and for all 2-cells of a given 2-category, where interchange is invertible. *Corrected:* **false for lax cells between maps**, also when units and counits are pseudo (counterexample in `reviews/literature-rows-check-2026-12-23.md` §2) Written out: `sketched-rows-written-out.md` §6.1, read |
| C2 | Every equivalence improves to an adjoint equivalence | on the list | Inverse data are a property |
| C3 | Bicategorical pasting theorem | on the list | The coherence rule: a pasting diagram has a composite, unique up to ≡ |
| C4 | Whitehead theorem for bicategories: biequivalence is local equivalence and essential surjectivity | on the list | The row on objects and homs, at n = 2 |
| C5 | Bicategorical Yoneda lemma | on the list | The row of the same name |
| C6 | Every bicategory is biequivalent to a 2-category (**U** in the usual proof) | derivable | `strictification-without-a-universe.md`, Theorem 1, **read, holds** (`reviews/strictification-without-a-universe-check-2026-12-23.md`): for one given bicategory, with lists of arrows as 1-cells. The usual sets of objects and arrows are part of the hypothesis |
| C7 | Fibrations inside a 2-category, as pseudo-algebras for the slice 2-monad | derivable | `cocart-as-comma-algebras.md` |
| C8 | The Grothendieck construction is a lax colimit | on the list | The row of the same name |
| C9 | The Grothendieck construction is a 2-equivalence (**U**) | universe | J3 |
| C10 | Fibred bicategories and their Grothendieck construction | derivable | One fibration at a time, for the variance that Fib has. For the other variances see D7 Written out: `sketched-rows-written-out.md` §17.4, read |
| C11 | Formal theory of monads: the 2-category Mnd(K), Eilenberg–Moore objects as a right adjoint | derivable | Let M be the free object on a monad in dimension 2. Then Mnd(K) is the object of maps M → K with lax arrows, one of the two function objects of ⊗, and an Eilenberg–Moore object is a weighted limit. For K with higher cells M needs all coherences: use `monads-and-fractions.md` Written out: `sketched-rows-written-out.md` §6.3, read |
| C12 | Distributive laws as monads in Mnd(K); composite monads; iterated laws and the Yang–Baxter condition | derivable | A distributive law is a map M ⊗ M → K, by currying C11 twice. This needs ⊗ and not ×. Three laws with the Yang–Baxter condition are a map M ⊗ M ⊗ M → K Written out: `sketched-rows-written-out.md` §14.2, read |
| C13 | Lax-idempotent (KZ) monads: structure is adjoint to unit | derivable | Finite data, and structure is unique because an adjoint is. For cells into lax morphisms out of a free algebra see §2.4 Written out: `sketched-rows-written-out.md` §14.1, read |
| C14 | Weighted bilimits; comma objects, inserters, equifiers; construction from products, inserters, equifiers | derivable | Weighted limits in an object are cones. That products, inserters and equifiers are enough is a comparison of cones Written out: `sketched-rows-written-out.md` §6.2, read |
| C15 | Yoneda structures and 2-toposes, with a discrete-opfibration classifier (**U**) | universe | J8 |
| C16 | Biadjunctions and biequivalences improve to coherent ones (swallowtail equations) | derivable | Gurski's proof is a finite calculation with cells, so it is a term. Not written Written out: `sketched-rows-written-out.md` §16.2, read |
| C17 | Coherence for tricategories: every tricategory is triequivalent to a Gray-category (**U** in the usual proof) | derivable | The same note, Theorem 2, **read, holds** (same review) |
| C18 | Bicat is not triequivalent to Gray (**U**) | universe | J9. The theorem compares the tricategories of all bicategories and of all 2-categories. The fact behind it, for two given 2-categories: Proposition 3 of `strictification-without-a-universe.md`, **read, holds** (same review) |
| C19 | Bicategories form a tricategory (**U**) | universe | J9. The composition operations for variable objects are coherences and the function objects |
| C20 | Double categories; framed bicategories (equipments); their equivalences | derivable | As definitions: a category object in categories, that is a family over the opposite of Δ with the Segal condition. For examples see §2.5 Written out: `sketched-rows-written-out.md` §17.3, read |
| C21 | The framed bicategory of monoids and bimodules, Mod(D) | derivable | The bicategory of algebras and bimodules: `objects-from-homs.md` §2.3, read |
| C22 | The bicategory of spans; monads in Span are categories | derivable | `objects-from-homs.md` §2.2, read |
| C23 | Adjunction cores: when half the data of an adjunction determines it | derivable | A finite calculation in a 2-category Written out: `sketched-rows-written-out.md` §16.1, read |

### D. Lax and (∞,n)- or ω-categorical results

| | Result | Verdict | Why |
|---|---|---|---|
| D1 | Lax and oplax functors, lax transformations, modifications, icons | derivable | §3.3, into 2-categories. For higher targets `literature-rows-written-out.md` §3 |
| D2 | Lax functors compose; monads are lax functors from the point; enriched categories are lax functors from an indiscrete category | derivable | Monads and enriched categories (`literature-rows-written-out.md` §3, with A the point and a point or a set S as the chosen objects). Composition: `remaining-literature-rows.md` §3, read |
| D3 | The lax functor classifier (lax morphism classifier) and its universal property | derivable | §3.3, for 2-categories as targets. With directed associativity one object for all n, normalised or with directed units (`joined-cells-and-orientals.md` §§4, 4a, read) |
| D4 | Lax limits and colimits; lax cones; preservation by adjoints | on the list | The row of the same name |
| D5 | Finality for lax colimits | derivable | `filtered-colimits-finality-lax-adjoints.md` §2, for every base and all marks: the condition on slices implies that the limits agree. The converse is derived for families; for functors alone: `remaining-literature-rows.md` §4, read |
| D6 | A lax colimit is computed from the fibration by inverting cocartesian arrows | on the list | The Grothendieck construction and the marked colimit |
| D7 | Four variances of fibration over a 2-category, with arrows and 2-cells lifted in independent directions | derivable | All four are definitions: cocartesian or cartesian, with the comma's cylinder on either side of ⊗. Since 2026-12-23 the sheet states (effective) for both sides, and the sign is derived on each (`descent-four-variances.md`, `descent-two-sides-judged.md`) |
| D8 | A lax transformation has an adjoint exactly when its components do and the mates are invertible | derivable | `filtered-colimits-finality-lax-adjoints.md` §3, for a 2-category as target. A pseudo transformation into any object has the adjoint if its components do |
| D9 | Lax transformations of right adjoints ≃ oplax transformations of left adjoints | derivable | `filtered-colimits-finality-lax-adjoints.md` §3.1 (read, orientation corrected), for a 2-category as target: one object maps to both kinds of square, and both maps are equivalences. As an equivalence of (∞,1)-categories: §3.2 (read, with N-1 closed by `fibrewise-tensor.md`, read). With all modifications as 2-cells: §3.3 there, read (`reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md`), so the published theorem in full. C1 for lax cells is not used |
| D10 | Functor categories with lax transformations are closed under Gray tensor: Fun(A⊗B,C) ≃ Fun(A,Fun(B,C)^lax), up to the lax/oplax convention | on the list | The function objects of ⊗. That lax and pseudo agree when C is an (∞,1)-category: §2.2 |
| D11 | The Gray tensor product on ω-categories is associative and biclosed | on the list | The rule for multimaps |
| D12 | Join and slices of ω-categories; the slice as a Gray functor | derivable | The join is the first X with A → X, B → X and a multimap (A, I, B ▸ X) with the given ends, and slices are limits. *Corrected:* the arrow stands between A and B, not after them. The join is associative (`last-literature-rows.md` §4, read). The Gray functor of slices is unknown |
| D13 | The comma construction is functorial in lax triangles | derivable | A comma is a last structure. A lax triangle pasted with its universal cell is another cone Written out: `sketched-rows-written-out.md` §17.2, read |
| D14 | Lax Grothendieck construction for (∞,ω)-categories (**U**) | universe | J3. For one diagram over a graph it is descent at → |
| D15 | Yoneda for (∞,ω)-categories (**U** as an embedding) | on the list | The embedding is J1 |
| D16 | Hom of a functor category is a lax end: Hom(f,g) ≃ laxlim Hom(f a, g a) | derivable | (lift→): an arrow into a limit is a structure on W ⊗ ⟦D¹⟧, which gives the lax end Written out: `sketched-rows-written-out.md` §17.1, read |
| D17 | Adjoints and Kan extensions for (∞,ω)-categories | on the list | Kan extension along lax cells: `pointwise-kan-extension.md` §4 |
| D18 | k-transfors for every k, and (∞,n)-categories of lax and oplax functors | derivable | A k-transfor is a cell with ⟦Dᵏ⟧ as an extra input. That lax functors into an n-category form an n-category uses §2.2 on one side |
| D19 | Pasting theorem for (∞,n)-categories | outside | A statement about all pasting diagrams. Each case is the coherence rule |
| D20 | Free ω-categories on a computad; homs of a computad are free | derivable | A finite computad has a free object, by rule. That homs are free is derived for graphs. The general case is outside, since computads are not objects |
| D21 | Orientals, and nerves of ω-categories | derivable | Each oriental is a finite context. All of them with faces and degeneracies are one family over Δ (`joined-cells-and-orientals.md` §§2, 3, read) |
| D22 | Coinductively invertible cells: closed under composites, 2-out-of-3, uniqueness of inverses | derivable | §3.1. A tower is a point of a last structure. For closure under composites, take the formal composites of towers as the state and use corecursion |
| D23 | Coinductive invertibility agrees with a bi-invertible form | derivable | The same corecursion between the two last structures Written out: `sketched-rows-written-out.md` §16.3, read |
| D24 | The coherent walking ω-equivalence, and that it is contractible | derivable | §§2.1, 3.1 for the object. That it is contractible must not be derivable: it is false in the reference model, where only a cell of type ≡ is an identity *So the second half is derivable only in this form: any two parallel cells are merely joined* (`joined-cells-and-orientals.md` §1, read) |
| D25 | Computads with invertible generators generate the same weak ω-categories as ordinary ones | outside | A comparison of two kinds of syntax |
| D26 | Core of a weak ω-category, and truncations to n-categories | on the list | The k-cores and truncations |
| D27 | Eckmann–Hilton in every pair of directions, and the coherences among them | on the list | Coherence |
| D28 | Naturality for all pasting diagrams: cylinders and cones, composed | derivable | For each diagram a coherence, for terms over a variable structure (nat-c). As a statement about all diagrams it is outside |
| D29 | Hom ω-categories, suspension, and opposites in each dimension | derivable | Suspension and homs are on the list, with the opposite in dimension 1. Opposites in a dimension k ≥ 2: `opposites-and-stabilisation.md` §2, read |
| D30 | ω-categories as a terminal coalgebra for iterated enrichment | universe | J12. The object of all ω-categories. What stays is the row "an object is an n-category if its homs are", and (cells) |
| D31 | Condensation monads and the n-categorical Karoubi envelope | derivable | For n = 1: `remaining-literature-rows.md` §5, read. For every n: `last-literature-rows.md` §3, read |
| D32 | (∞,n)-categories of iterated spans | derived, read | `iterated-spans-and-morita.md`: Theorem S, by iterating Theorem C through Theorem F, with duals at the first level (§5) |
| D33 | Higher Morita categories of E_n-algebras, with duals and adjoints | derived, read | `iterated-spans-and-morita.md`: Theorem M, by iterating Theorem C through Theorem F; duals of objects, and adjoints of k-cells for 1 ≤ k < n (Propositions H, H₁, §5.2), with the half turn from the order construction of `conjectures/answered/rotation-in-iterated-segal-en-analysis-2026-12-23.md` |
| D34 | Presentation of (∞,2)-categories by squares; the squares functor | derivable | [`objects-from-their-squares.md`](objects-from-their-squares.md), read: the squares functor is fully faithful, its image is the double categories with companions in which each horizontal arrow is the companion of one vertical arrow, and the universal property. By Theorem C of `segal-families-by-modules.md` |
| D35 | Folk (canonical) model structure on strict ω-categories (**U**) | universe | J13. A model structure on the category of all ω-categories |

### E. Monoidal structure and higher algebra

| | Result | Verdict | Why |
|---|---|---|---|
| E1 | Mac Lane's coherence theorem | derivable | The free monoidal category on a groupoid A has List(A) as an object: a monoidal structure on List(A), and uniqueness of first structures Written out: `sketched-rows-written-out.md` §7, read |
| E2 | Lax, oplax and strong monoidal functors; lax monoidal right adjoint ↔ oplax monoidal left adjoint | derivable | Doctrinal adjunction is C1 applied to the structure cells. For Gray monoids see §2.4 *Checked:* for monoidal 1-categories, and n-categories with n fixed. For (∞,1)-categories the structure cells have no finite list Written out: `sketched-rows-written-out.md` §14.3, read |
| E3 | Braided, sylleptic and symmetric monoidal bicategories | derivable | Finite signatures |
| E4 | Degenerate cases: a doubly degenerate tricategory is a braided monoidal category (and extra structure) | derivable | From the tricategory to the braiding: Eckmann–Hilton. The converse builds an object from its homs, §2.5 Written out: `sketched-rows-written-out.md` §18.1, read |
| E5 | Stabilisation: k-fold monoidal n-categories stabilise at k = n+2 | derivable | For groupoids: `blakers-massey-and-pi4.md` §5. For n-categories: `opposites-and-stabilisation.md` §§3, 4, read |
| E6 | Drinfeld centre of a monoidal category is braided; the E_n-centre and its universal property | derivable | For a monoidal 1-category or 2-category: the last W with W → V and half braidings W × V → V. The centre of an E_n-algebra given by its delooping: `remaining-literature-rows.md` §6, read |
| E7 | Rigid, pivotal, ribbon, traced and compact closed monoidal categories, with string diagrams | derivable | Definitions. The theorem on string diagrams is outside |
| E8 | Duals are unique, and duality is functorial | derivable | Dual data are a property, as for adjoints Written out: `sketched-rows-written-out.md` §5, read |
| E9 | Int construction: every traced monoidal category embeds in a compact closed one | derivable | For a 1-category, by §3.2: objects are pairs, and the sets of arrows with their composition are given. The embedding and the compact structure are functors, so they use Theorem 6a of `literature-rows-written-out.md`, read Written out: `sketched-rows-written-out.md` §18.2, read |
| E10 | Fully dualisable objects; the cobordism hypothesis (n-category of bordisms given by generators) | derivable | The free symmetric monoidal n-category with duals on given generators, n fixed, is a first structure. That manifolds give it is outside |
| E11 | Lax twisted field theories are classified by lax arrows | derivable | `filtered-colimits-finality-lax-adjoints.md` §5: they are the n-dualisable objects of the object of lax arrows, for C of any dimension. That these are the arrows that are n times adjunctible is derived for every n (§§5.1, 5.2 there, read: `reviews/lax-arrows-n-dualisable-reading-2026-12-23.md`) |
| E12 | Multicategories, coloured operads, polycategories, and their algebras | derivable | With sets of operations: a family over lists with finitely many laws. For ∞-operads: `remaining-literature-rows.md` §7, read |
| E13 | Free operad, free monoidal category, free symmetric monoidal category on given data | derivable | First structures |
| E14 | E_n-algebras as coherent nested operations; additivity E_m ⊗ E_n ≃ E_{m+n} | derivable | [`en-algebras-and-additivity.md`](en-algebras-and-additivity.md), read: E_n-algebras by n nested Segal conditions, additivity, and the same as deloopings in groupoids. For this definition additivity is currying. That these are the algebras of the little cubes operad, which is the theorem in the literature, is unknown |
| E15 | Recognition: grouplike E_n-spaces are n-fold loop spaces | derivable | `filtered-colimits-finality-lax-adjoints.md` §4, for E_n-monoids defined by their deloopings. These are the E_n-algebras by nested Segal conditions (`en-algebras-and-additivity.md` §3, read). For algebras over the little cubes operad unknown |
| E16 | A∞-monoids and their modules as internal structure, and relative tensor (bar construction) | derivable | With a monoid read as a category with one object: modules are families over it, and the relative tensor is a coend. That this agrees with an A∞-structure, in groupoids: `remaining-literature-rows.md` §7, read |
| E17 | Day convolution | derivable | The Kan extension of A11 and B14 along the monoidal product Written out: `sketched-rows-written-out.md` §18.3, read |
| E18 | Enriched categories, functors, and the enriched Yoneda lemma | derivable | For V a monoidal 1-category: finitely many laws, and the usual proof. For ∞-categories V the definition is in `remaining-literature-rows.md` §7, read; the Yoneda lemma is in `last-literature-rows.md` §2, read |
| E19 | Enriched categories as a free cocompletion | universe | J14. Quantifies over all enriched categories |
| E20 | Polynomial functors; polynomial comonads are categories | derivable | A polynomial functor acts on families over groupoids by fibre products, function objects over a base and sums. That comonads are categories, for sets, is a finite calculation with §3.2 Written out: `sketched-rows-written-out.md` §18.4, read |
| E21 | Univalent monoidal categories are identified by monoidal equivalence | derivable | H1 Written out: `sketched-rows-written-out.md` §14.4, read |
| E22 | Tannaka reconstruction | derivable | [`tannaka-reconstruction.md`](tannaka-reconstruction.md), read: an abelian category with an exact faithful functor to finite dimensional spaces is the category of comodules of the coend, with the monoidal form. No excluded middle, except that elements of k are 0 or invertible. The form for stable ∞-categories is unknown |

### F. Homotopy theory

| | Result | Verdict | Why |
|---|---|---|---|
| F1 | ΩS¹ ≃ ℤ | on the list | The row of the same name |
| F2 | Eckmann–Hilton: Ω² is commutative; the syllepsis on Ω³ | on the list | Coherence |
| F3 | Truncation, connectedness, and the n-connected/n-truncated factorisation | on the list | The row of the same name |
| F4 | Long exact sequence of a fibration | derivable | Exactness at each place says that a truncated fibre is merely inhabited. Write it with loops and truncations Written out: `sketched-rows-written-out.md` §4, read |
| F5 | Hopf fibration, π₃(S²) = ℤ | derivable | The fibration is glued over S² by descent at ≡, with multiplication of S¹ on the overlap. Its total object is S¹ * S¹, by descent. Then S³, F4 and πₙ(Sⁿ) Written out: `sketched-rows-written-out.md` §13.2, read |
| F6 | Freudenthal suspension; πₙ(Sⁿ) = ℤ | on the list | The row of the same name |
| F7 | Seifert–van Kampen, for homotopy pushouts | on the list | The row of the same name |
| F8 | Blakers–Massey, for any modality | derivable | `blakers-massey-and-pi4.md` §2, from (effective) at ≡ and first structures: the two families of codes are glued along one object that maps to both |
| F9 | π₄(S³) = ℤ/2 and the James construction | derivable | π₄(S³) ≃ ℤ/2 in `blakers-massey-and-pi4.md` §4, by the 3-connected cover of S³. The James construction is a first structure or a sequential colimit; it is not used there |
| F10 | Eilenberg–Mac Lane spaces; ordinary and cellular cohomology | derivable | Truncated iterated suspensions, with F6 for the homotopy groups. Cohomology is a truncated function object *Corrected:* F6 gives the groups from dimension 2 on. The step π₂(ΣK(G,1)) = G is not in the range of Freudenthal. It uses that K(G,1) has a multiplication for G abelian, by the argument for the Hopf fibration Written out: `sketched-rows-written-out.md` §13.3, read |
| F11 | Whitehead's theorem, for truncated types, and its failure in general | derivable | From (fill), sheet §§8, 11 (`reviews/whitehead-by-coinduction-reading-2026-12-23.md` §3, read). With (cubes) in place of (fill) it is derivable for truncated groupoids only, by a model: `whitehead-and-cells.md` |
| F12 | Higher groups: G ≃ ΩBG; actions as families over BG; orbits and fixed points | derivable | BG is on the list for sets. For G := the loops of a pointed connected groupoid it is a definition. Orbits are total objects and fixed points are sections Written out: `sketched-rows-written-out.md` §13.4, read |
| F13 | Mather's cube theorems; descent and flattening for pushouts and sequential colimits | derivable | Descent |
| F14 | Modalities, localisation at a map, separated types | derivable | For a given map: a first structure with [S, X] and [T, X] in the sources. A theorem about all modalities needs a universe Written out: `sketched-rows-written-out.md` §10.2, read |
| F15 | Classification of covering spaces | on the list | The row of the same name |
| F16 | Pushouts, joins and smash products, with associativity | derivable | The 3 × 3 lemma: both sides have the same cocones. For the smash product this is long Written out: `sketched-rows-written-out.md` §13.1, read |
| F17 | Homotopy hypothesis for groupoids: weak ω-groupoids model homotopy types | outside | Compares the theory with topology |
| F18 | Every type is a weak ω-groupoid | outside | About all contexts. Each instance is the coherence rule |
| F19 | The classifying space of a category; a category with an initial object, or an adjoint pair, gives contractible or equivalent spaces | derivable | An adjunction becomes an equivalence after localising, since its unit and counit become invertible |
| F20 | Prespectra, spectra, and generalised cohomology theories | derivable | B19 Written out: `sketched-rows-written-out.md` §12.3, read |

### G. Data: inductive, coinductive and nested

| | Result | Verdict | Why |
|---|---|---|---|
| G1 | ℕ, induction, arithmetic; ℕ is homotopy-initial | on the list | The row of the same name |
| G2 | W-types and indexed W-types are homotopy-initial algebras | on the list | The rule for first structures |
| G3 | Lists, trees and terms; the free monoid, with its universal property | on the list | The row of the same name |
| G4 | M-types and indexed M-types: final coalgebras, bisimulation is identity | derivable | Last structures with target a sum of function objects. Bisimulation is uniqueness of lifts Written out: `sketched-rows-written-out.md` §8, read |
| G5 | Streams: map, zip, corecursion up to guards, coinduction principle | on the list | The row of the same name |
| G6 | Nested fixed points νX.μY: stream processors represent continuous functions | derivable | The last X with an entry X → μY. ((B × X) ⊔ [A, Y]). Targets of a last entry are open, so the nested first structure is allowed. Evaluation is a lift. That every continuous function is represented is unknown Written out: `sketched-rows-written-out.md` §15.3, read |
| G7 | Nested data types (perfect trees, finger trees, de Bruijn terms) | derivable | A carrier over ℕ, or over the index that grows |
| G8 | Inductive–inductive and inductive–recursive definitions | derivable | Inductive–inductive: types and terms are two carriers, and the index is an operation between them with cells of type ≡. Inductive–recursive with values in a fixed object: a carrier over that object, when the clause for the value is a term over it. Universes: J11 |
| G9 | Interaction trees, with recursion and weak bisimulation | derivable | A last structure. Weak bisimulation is a nested one, as G6 Written out: `sketched-rows-written-out.md` §15.2, read |
| G10 | Set quotients, effectiveness, unique choice | on the list | The row of the same name |
| G11 | General higher inductive types as homotopy-initial algebras | on the list | The row of the same name |
| G12 | Cauchy reals as a higher inductive–inductive type | derivable | Sources are limits (Cauchy approximations), and closeness is a carrier over the positive rationals with a cell that makes it a proposition Written out: `sketched-rows-written-out.md` §15.6, read. The row is the definition. What is proved about the reals is in §15.7 there |
| G13 | Hedberg's theorem; decidable equality | derivable | The usual proof Written out: `sketched-rows-written-out.md` §15.1, read |
| G14 | Directed higher inductive types: a type generated by points and non-invertible arrows (directed circle, whose endomorphisms are ℕ) | on the list | The row of the same name |
| G15 | Finite presentation: word problems, coherent presentations, Squier's theorem | derivable | A presentation is a finite signature. Squier's theorem quantifies over presentations and is outside |
| G16 | Coinductive structures: ω-graded types with composition at each level (globular types, noncoherent ω-categories, coinductive isomorphisms) | derivable | Coinductive isomorphisms are last structures. A globular type is a family over ℕ with source and target, and a composition on it is a family of operations. The object of all of them needs a universe |

### H. Structure, internal models and reasoning about structures

| | Result | Verdict | Why |
|---|---|---|---|
| H1 | Structure identity principle: isomorphic structures satisfy the same statements | derivable | For one kind of structure at a time: induction along ≡, and descent for the family of structures Written out: `sketched-rows-written-out.md` §9, read |
| H2 | Semisimplicial types, and Segal-type definitions of ∞-categories inside the theory | derivable | The definition is a family over the opposite of Δ (A23). A Segal family comes from exactly one object, and maps of such families are functors: Theorems C, D and E of `segal-families-by-modules.md`, read |
| H3 | ∞-groupoids and ∞-categories as internal coinductive structures (opetopic types) | derived, read | [`opetopic-types-in-the-kernel.md`](opetopic-types-in-the-kernel.md), read: a category-like opetopic type with truncated homs gives a Segal family, so a category. [`free-operads-and-slices.md`](free-operads-and-slices.md), read: the free operads this uses, and the converse. In spaces the two notions are equivalent ([`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md), read). Homs that are not truncated: [`opetopic-types-without-truncation.md`](opetopic-types-without-truncation.md), read |
| H4 | Homotopy-coherent diagrams of any finite or infinite shape | derivable | Maps out of the free object on the shape. An infinite shape is a family of cells over ℕ |
| H5 | Models of a theory in a category; categorical semantics of type theory (CwFs, comprehension categories) | derivable | As definitions, for a given category |
| H6 | Comprehension bicategories: semantics of directed type theory | derivable | As definitions, in dimension 2 |
| H7 | Lawvere theories, and the monad–theory correspondence | derivable | For one theory: a category with products generated by one object, and its models. The correspondence as an equivalence needs a universe Written out: `sketched-rows-written-out.md` §15.5, read |
| H8 | Internal language results: a statement about groups, rings or posets proved once and used in any topos | outside | A variable object already makes a proof valid in every model |
| H9 | Order theory: lattices, frames, Knaster–Tarski, dcpos and fixed points | derivable | Joins over a given index. In Knaster–Tarski the index is the locus of the x with x ≤ f(x), which is an object Written out: `sketched-rows-written-out.md` §15.4, read |
| H10 | Basic algebra: groups, rings, modules, exact sequences, tensor products | derivable | Sets with finitely many operations and laws Written out: `sketched-rows-written-out.md` §15.6, read |

## 5. The rows that need a universe

The forms without a universe are those of `wanted-results-literature.md`, section J.

| Row | The form without a universe | Verdict |
|---|---|---|
| J1 | maps between the families of homs of a and b are the arrows between a and b | on the list, Yoneda |
| J2 | each family is the colimit of its representables; a functor extends along a given family | on the list for families of groupoids |
| J3 | a type depending on C is a fibration, one at a time | on the list, descent and the Grothendieck construction. Over all of C and not a graph: `directed-classifier.md` |
| J4 | the adjoint exists for a given functor with a given solution set | derivable for 1-categories, as A6. For ∞-categories `remaining-literature-rows.md` §1, read, holds |
| J5 | descent for a given family | on the list |
| J6 | a family over ⟦D¹⟧ is a functor between its two fibres | derivable, descent at → |
| J7 | one given bicategory is presented by a strict 2-category, and one given tricategory by a Gray-category | derivable: `strictification-without-a-universe.md`, **read, holds**. So C6 and C17 have left the list |
| J8 | Yoneda for the families that are given | on the list |
| J9 | the operations on functors and transformations, for variable categories | on the list, function objects and coherence. For C18: two given 2-categories and a functor between them that is not equivalent to a strict one (the same note, Proposition 3, unread) |
| J10 | the four variances, one family at a time | derivable, as D7 |
| J11 | induction–recursion with values in a fixed type | derivable, as G8 |
| J12 (D30) | an object is an n-category if its homs are (n−1)-categories, and cells of every dimension detect an equivalence | on the list, "an object is an n-category if its homs are", and (cells) |
| J13 (D35) | for given strict ω-categories, given by sets: a given functor factors as a cofibration followed by a trivial fibration, and as a trivial cofibration followed by a fibration, with the lifts | not written. The first factorisation is an instance of A16 |
| J14 (E19) | for given categories enriched in V: each is the collage of its homs, and a map out of V into an equipment with collages extends to them | not written. The enriched Yoneda lemma is E18, and modules compose by the bar construction (E16) |

## 6. Open items

| Item | Rows | Owner |
|---|---|---|
| A. Readers | all "derivable" | §§2, 3 and the sketches of §4: done. A full proof is read when it is written (`wanted-results.md` §3.4) |
| B. The gap D-1 in Proposition D: **done**, `groupoid-on-the-right.md` §9, read twice | D18 | – |
| C. The free ω-equivalence: **written out**, `literature-rows-written-out.md` §§1, 2. That any two parallel cells are merely joined: `joined-cells-and-orientals.md` §1. **Done**, all four rows are read | D22, D23, D24, D31 | – |
| D. An object from its homs: **done**, Theorems A to E. D32 and D33 are read | D32, D33 | – |
| E. Exponentiable functors: **done** for (∞,1)-categories (S126). Left: a base with directed 2-cells | B30 | "Learn from paper's free categories" (S196) |
| F. The lax functor classifier: **written out**, §3 there: coherent associativity into any target, directed associativity for each n. All n at once, and the homs: `joined-cells-and-orientals.md`. **Done**, the three rows are read | D1, D2, D3 | – |
| G. Descent for the two variances that the exchange of the sides of ⊗ does not give | D7, J10 | "Settle the kernel mark judgment" |
| H. The other unknown rows. **F8, F9 and E5 (for groupoids) are done** (`blakers-massey-and-pi4.md`, read), and B26, D5, D8, E11, E15 (`filtered-colimits-finality-lax-adjoints.md`, read). D9 is done too (§3.1 there, read). B33 is done for stable categories (`k-theory-additivity.md`, read). D34 is done too (`objects-from-their-squares.md`, read). E22 is done (`tannaka-reconstruction.md`, read). E14 is done for the definition by nested Segal conditions (`en-algebras-and-additivity.md`, read). H3 is done and read as well (`opetopic-tower-of-a-category.md`, `opetopic-types-without-truncation.md`) | those rows | "Check the strict inner interchange proof" |
| J. The rows that nobody owned: **done**, `remaining-literature-rows.md` and `last-literature-rows.md` (both read) | A6, A20, B5, D2, D5, D12, D31, E6, E12, E16, E18, J4 | readers named by the coordinator |
| K. The rows that were only sketched: **all written**, `sketched-rows-written-out.md` | those rows | "List wanted results from the literature" |
| I. Whitehead's theorem without truncation: **derived** from (fill), assumption 10 since S137 (`reviews/whitehead-by-coinduction-reading-2026-12-23.md`, read) | F11 | "Check the strict inner interchange proof" |
| L. Coherence for one bicategory and one tricategory: **written and read**, `strictification-without-a-universe.md` (`reviews/strictification-without-a-universe-check-2026-12-23.md`) | C6, C17 | done |
| M. The forms J13 and J14 | D35, E19 | "List wanted results from the literature", low priority |
