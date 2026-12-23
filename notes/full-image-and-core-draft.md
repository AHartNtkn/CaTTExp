# Full sub-objects by the full image: draft of the sheet section and the chapter text

*2026-12-23, "Review the conservativity reduction proof", owner of this replacement (coordinator). It builds on `full-by-image.md` and `core-and-points-operations.md` §§2A–2B (both by "Make the kernel uniform in CaTT style" and "Check the strict inner interchange proof"), and on the readings `reviews/full-by-image-check-2026-12-23.md` and `reviews/full-mark-2026-12-23.md`. Argument level. **A draft, to be agreed with "Make the kernel uniform in CaTT style" before it goes into `spec/`.***

## 0. In one paragraph

An object is its groupoid of objects with the arrows between them, and a full sub-object is a choice of some of those objects. The kernel says exactly this, with **no bound point**:
- **Core(Y)**, the largest groupoid in Y, given by its universal property (`core-and-points-operations.md` §2C, a limit with the entry |W| → Y);
- **Img(g)**, the full image of a family g : G → L, an initial model (no new rule);
- **(img)**: the full image of a monic family adds no objects;
- **(gen)**: the full image of the core is everything.

(img) and (gen) are the unit and the counit of **one** statement: Core and Img are inverse equivalences between monic families of objects G → Core(L) and fully faithful maps X → L (§2). They replace FULL's four rules, (G-abs), (GLB), (EQ-pt), (INV-pt) and (T-hom-pt). Each old use is rederived over the core or dropped (§4).

## 1. Sheet text (replaces "FULL" and "G-abs" in §6, and the point tests in §11)

### Full sub-objects (ch. 6 §6.8)

A family of objects of L is a map g : G → L from an object G with a `grpd_1` datum. It is **monic** if G → Core(L) is, that is, with an element of Inv(G → G ×_{Core L} G).

**The full image** is the initial model

    Img(g) := μ( X over L by p;   j : G → X over g;
                 d : (X × X) ×_{L×L} [⟦D¹⟧, L] → [⟦D¹⟧, X] over X × X,   with cells c ∘ d ≡ 1 and d ∘ c ≡ 1 )

where c : [⟦D¹⟧, X] → (X × X) ×_{L×L} [⟦D¹⟧, L] is the comparison. So Img(g) → L is fully faithful, and it has the objects of g with all the arrows of L between them. This is an ordinary μ, and it needs no rule.

**Two operations.**
```
(img)   arity:  L : ⋆,  G : ⋆ with a grpd_1 datum,  g : G → L,  an element of Inv(G → G ×_{Core L} G)
        type:   Inv( ⟨j⟩ : G → Core(Img(g)) )
(gen)   arity:  B : ⋆
        type:   Inv( Img(ι_B) → B )
```
In words: (img) says that taking the full image adds no objects, and (gen) says that the core misses none. Both arities are finite contexts. Neither binds a variable, and neither has a premise at a generic point. By the agreed form, each is two operation symbols, one for each entry of Inv.

### Derived (§11)

| Name | Statement | From |
|---|---|---|
| (E′) | f : P → B fully faithful, s : Core(B) → P, f s ≡ ι  ⟹  Inv(f) | (gen) and initiality, `core-and-points-operations.md` §2A |
| (FULL-uni) | h : W → L, h ∘ ι_W factors through G  ⟹  h factors through Img(g), essentially uniquely | (E′) for the pullback Img(g) ×_L W → W |
| (FULL-lift) | cells between maps into Img(g) lift, at every level | d, and full faithfulness |
| (FULL-pr) | a map W → Img(g) restricts on Core(W) to a map into G, over L | (img) and (CORE-uni) |
| (INV-pt) over the core | α a pseudo k-cell between maps W → Z, with α ∘ ι_W invertible ⟹ α invertible | (E′), with steps 1–3 of `collage-rule.md` §5, Proposition 3 |
| (EQ-pt) over the core | = (E′) | |
| Lemma GM | a monic map into a groupoid with a section is invertible | trivial |
| (CORE-uni) for a general W | from the core of `core-and-points-operations.md` §2C and (E′) | the proof of §2B there, with §2C's theorems as its inputs; checked in `reviews/full-by-image-check-2026-12-23.md` §6. Not free from §2C alone: Y is not a groupoid |

The **properties** that FULL took are given by their locus. For a test on a cell c of a fixed object Z, given over Core(L):

    G := Core(L) ×_{C_k Z} C_{k−1} Z

is the locus where c is degenerate up to an invertible cell. It is a limit, and it is monic over Core(L) by `collage-rule.md` §5, Proposition 3, step 2. Then Img(G → L) is the old Full(L; x. Inv(c(x))).

## 2. (img) and (gen) as one statement

Let Sub(L) be the monic families G → Core(L), and FF(L) the fully faithful maps X → L.

**The adjunction is free.** Initiality of Img(g) says that maps Img(g) → X over L, for X in FF(L), are the same as maps G → Core(X) over Core(L). So **Img ⊣ Core** between Sub(L) and FF(L), with no rule:
- the unit is G → Core(Img g);
- the counit is Img(Core X → L) → X. Since X → L is fully faithful, this is Img(ι_X) → X.

An adjunction is an equivalence exactly when its unit and its counit are invertible, and **those are (img) and (gen)**. So the one statement is: *Img and Core are inverse equivalences between Sub(L) and FF(L).*

**It cannot be one weaker rule.** The two halves are independent in at least one direction. The model over D¹ satisfies (gen) and refutes (img) (`reviews/full-by-image-check-2026-12-23.md` §5). So any single rule that gives both is their conjunction. Two forms of it:
- *as an iff:* for X in FF(L), g in Sub(L) and k : G → Core(X) over Core(L), the induced map Img(g) → X is invertible exactly when k is. At X := Img(g), k := j this gives (img), and at G := Core(X), k := 1 it gives (gen);
- *as two operations*, (img) and (gen), as in §1.

I propose the two operations, with the sheet saying that they are the unit and the counit of Img ⊣ Core. That is the same content, and each operation has its own wanted result (§3).

**Not a limit.** One might hope to state the full image by maps *into* it, like the core in `core-and-points-operations.md` §2C. But that would be a cone with an entry whose source is the objects of W, that is W ↦ Core(W). This does not preserve colimits, so it is not an allowed entry. In Cat_ω the full subcategory is the pullback of L along a codiscrete object coDisc(G) → coDisc(L₀). For complete (∞,ω)-categories, coDisc does not exist, since the objects functor does not preserve colimits. This agrees with `full-subobjects.md` Theorem 1. So the full image is stated by maps *out of* it (a μ), and its two equivalences are the operations.

## 3. Which wanted results need (img) (standard 14)

(img) is what makes the objects of a full sub-object **have the property**. Without it, Img(g) is only *some* fully faithful object containing G, and nothing can be concluded about the objects it receives.

**Worked example: inverting an arrow that lies in Inv(Y).** Let L := [⟦D¹⟧, Y] and G := the locus of invertible arrows, so Img(g) = Inv(Y). Let h : W → Inv(Y), and t := ι ∘ h, a family of arrows of Y over W.
- *With (img):* h ∘ ι_W : Core(W) → Inv(Y) factors through Core(Inv Y), by (CORE-uni), and so through G. That gives inverse data for t over Core(W): an inverse at every object of W, uniformly.
- *Without (img)* no inverse can be obtained. In ω-Cat over D¹, the analogous full image of ⊤ ⊔ ⊤ → I contains the identity section, which is not an end (`primitive-rules.md` §5.5).

**Where the kernel uses it.** The example is about any map into Inv(Y), so it does not depend on the `linv_p` datum. If that datum goes when cones become contexts, the example still stands for every use of Inv(Y), Ps(Y) and lim^pt.
- The `linv_p` datum, while it exists. "Every d-cell is invertible" is read off from s_d : [⟦Dᵈ⟧, C] → V_d(C) by exactly this example, at the level of objects of W.
- The generic model of a `linv_p` signature (spec ch. 9, §9.3). The former step was FULL-uni into V_d(μΔ) at a generic point. Now it is (FULL-uni) for the full image: the map from the source of s_d must factor through the locus on the core. On Core(W) the d-cell is invertible by the same use rule and (LAM-inv), and (CORE-uni) gives the map into Core([⟦Dᵈ⟧, μΔ]), so it factors through G_d(μΔ).
- Inv(Y) and Ps(Y) as types of invertible and pseudo arrows.
- The objects of lim^pt.
- Generally, using an object of the full sub-object on "commutative monoids in L" as a commutative monoid, which is the reason given in `full-by-image.md` §2.

**A second worked use, independent of all of these, from `full-by-image.md` §4: a property of the objects of a free category.** Let L be free on a graph with vertices V, and let a property P hold at each vertex. Then V → G, so V → Img(G → L). The edges lift by full faithfulness, so recursion gives a section L → Img(G → L), and Img(G → L) → L is an equivalence. By (img), Core(L) ≃ G: P holds at every object of L. This is the use of FULL in the homs of free categories (T-graph), and it needs (img).

**Where (gen) is used:** every "maps into" statement. (FULL-uni), (CORE-uni) for a general W, and (INV-pt) over the core.

## 4. Every present use, rederived or dropped

| Present rule or use | New status | How |
|---|---|---|
| (FULL-form), ι | Img(g) | §1 |
| (FULL-pr) at points | over Core(W) | (img), §1 |
| (FULL-uni) with a premise at a generic w | premise over Core(W) | (gen) via (E′) |
| (FULL-lift) | derived | d |
| Inv(Y), Ps(Y), lim^pt, V_d(C) (`linv_p`) | kept | a locus of a test on cells of a fixed object, §1 |
| ⟨–⟩ of gap data, Inv(□) | kept, if □ is a cell of fixed objects | the same. To check case by case |
| V of formula (4), (Ends) | **dropped** | they served the derivation of (EQ-pt), which is now (E′) |
| object-mark tests Inv(κ_{C(x)}) | **dropped** | object marks are gone. The data of `grpd_k`, `linv_p`, `trunc n` are entries, not tests. Where a test on a varying object is wanted, use the next row |
| tests on objects that depend on the point (P_x contractible, C(x) a set, the hom formula of T-graph) | **kept** | `full-by-image.md` §4: the locus of "m_x is an equivalence" for m : A → C over K = Core(L) is a universal object with entries s, s′ : X ×_K C → X ×_K A. It needs the cone shape (F) of `wanted-results.md` §4, apex pulled back over a groupoid. It is monic over K, so (img) applies |
| Full(B; b. E_b trunc n) | by the row above, once `trunc n` is data | a varying test. Needed for truncated families, which went with the fibration types |
| Map^cc, FULL at `cocart`, `cart` | **dropped** | fibration types are gone |
| (G-abs) | **dropped** | its last use with a proof was Lemma A1. Lemma A1 is now stated for the two outer positions only. The inner position needs D¹ ⊗ U ≃ D¹ × U for a groupoid U, which is open, owned by "Verify the repaired inner interchange proof" (`core-and-points-operations.md` §2C, correction to §2A). No proof used its data at a generic point (`reviews/full-mark-2026-12-23.md` §7.3) |
| (wh) | **dropped** | replaced by (E′) |
| (EQ-pt) at points | over the core: (E′) | §1 |
| (INV-pt) at points | over the core | §1 |
| (GLB), cells over a groupoid, Theorem C | **dropped** | they reduced premises to ⊤ and ΣA. (MIX-intro) and (GRPD-intro) keep their premise at a generic X, which is a parameter and not a point |
| (T-hom-pt) | **open** (ledger) | agreed: the present `trunc n` stays. Later, either "trunc n" is defined by recursion through homs over the core (`core-and-points-operations.md` §2A, end), or it needs (E″) and the hom formula. Decided by the wanted use |
| (CORE-tail), (CORE-grpd), (CORE-cons), (CORE-η) | theorems of the core as a limit | `core-and-points-operations.md` §2C |
| (CORE-uni) for a general W | from §2C and (E′) | as above |
| k-cores T_k | the same limit with \|W\|_k | §2C there |

## 5. What to agree with "Make the kernel uniform in CaTT style"

1. The form of the two operations (§1), and whether to present them as the two halves of §2.
2. ~~The groupoid datum with both sides~~. Agreed: the datum is §2C's two ≡-entries. Lemma A1 is stated for the outer positions, and the inner one is open.
3. (T-hom-pt): agreed, neither goes in now. The present definition of `trunc n` stays, and the version over the core is an open question.
4. The `spec/` edits: §1's grammar line for FULL and G-abs, the LIFT rows FULL and G-abs, §6's two subsections, §11's point tests, the `linv_p` row, the trusted-base rows, and ch. 6 §§6.8–6.10.
