# Simplifying the rules for carriers over ⋆: an independent attempt

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". Anthony can accept the rules but asked for real effort on unifying and simplifying them first. This attempt is independent: it starts from `structures-over-the-sort-sheet-text.md` and sheet §§6–8, and from no new note of the design thread. It counts the whole sheet, old rules included. Standard 14 applies: a rule that only shortens a proof should go.*

## 0. Result

Five simplifications work. Together they make the additions *shorter than what they replace*, by my estimate, and they bring the assumptions from eleven to ten.

| | Change | Removes |
|---|---|---|
| **S1** | One clause, "a carrier over a base B, where B is an object over Γ or ⋆", in place of "carriers over an object" (§6) and "carriers over ⋆" | a duplicated declaration block, and one idea |
| **S2** | One marker, "X full over its base", for the full image of §8 and for full parts of ⋆ | the separate Arr / d / d′ block |
| **S3** | One sentence, "El is fixed", in place of the paragraph *Places* | three special cases |
| **S4** | Two forms of fixed family, not three. (structure) is the grammar of §6 read over a core | the form ∫_F G and its own sentence |
| **S5** | **Descent is (lift) at the test object ⋆.** Assumption 11 becomes a case of assumption 4. The object G_∼(h) and its "maps in the type" move to §11 as definitions | about 800 words of §7, and one assumption |

Six other attempts fail. They are in §2, with the reason each one fails.

## 1. The five that work

### S1. Carriers over a base

The sheet has "X : ⋆ over B" with entries over a term w : (S⃗ ▸ B), stated twice: once in §6 for objects, and once in the new paragraph for ⋆. The two blocks have the same shape, with p in place of El and "a term" in place of "a fixed family". Write them once:

> A carrier may be declared X : ⋆ over B, with B an object over Γ or ⋆. This gives p : (X ▸ B), written El when B = ⋆. An entry that ends in X is declared over a term w : (S⃗ ▸ B), and stands for d and o_d : d ; p ≡ w. A cell is declared over ω, and stands for r and r ▹ p ≡ ω. When B = ⋆, a term is a *fixed family* (S4), and a cell stands after the whole source or before it.

> *Correction, same day:* "after or before" is too much. For a fixed side of El only its own gap gives a map of total objects. The other gap fails for the reason of D-3. Read "in the gap of the side of the families" (`structures-over-a-base-check-2026-12-28.md` §4).

*Why the difference is not a second idea.* For B over Γ, *every* term into B is preserved by morphisms, by (nat). For ⋆, the fixed families are exactly the terms for which (nat) holds. So "fixed" is the meaning of "a term into ⋆", and the sentence on (nat) ("the target of C may be a cell of type ≡ between fixed families") is (nat) at the target B, read at B = ⋆. It needs no sentence of its own.

### S2. Full over the base

§8 defines Img(g) by the entries d, d′ with c ∘ d ≡ 1 and d′ ∘ c ≡ 1 over L. The new paragraph repeats them with ⋆ for L, plus Arr(X). With S1 there is one marker:

> X is **full over its base** B if it has the entries d, d′ : X ×_B X ×_{B×B} [⟦D¹⟧, B] → [⟦D¹⟧, X] with c ∘ d ≡ 1 and d′ ∘ c ≡ 1. At B = ⋆ an arrow of ⋆ between El_a and El_b is a map El_a → El_b, so the source is Arr(X). These entries are not declared over a value.

Then Img(g) := μ(X over L, full; j over g) and U := μ(X over ⋆, full; nat, fun, sum). The full image and the universe are the same construction at the two kinds of base. (img) stays as it is. The remark in §2 of the sheet text shows that it is not needed again for ⋆.

### S3. El is fixed

The paragraph *Places* lists three cases:
- El_t as the K in K\X;
- N ↓ X with ⋆ for P and El for x;
- the (nat) sentence (gone by S1).

They are one fact: **El, and every fixed family, may stand wherever §6 allows a fixed object or a fixed map**, with ⋆ in the place of P. It is "fixed" in the sense of §6, since a morphism preserves it by a cell of type ≡. The sentence "no entry of a last signature ends in ⋆" stays. It is the one case where ⋆ would be a target, not a place.

### S4. Two forms of fixed family

The three forms are a leaf t ; G, the total ∫_F G, and (structure) over a core. Over a core S, ∫_F G is already a case of (structure): it is the object ∫G over S, so a place by itself. Over a source that is not a core, no entry on the list uses a total: `sum`, `fun` and `next` are over cores, Img's j is a leaf, and the full entries have no value. So:

> A **fixed family** over S⃗ is a leaf t ; G, with G a family over Γ or El, or, if S is a core, any object over S built by the grammar F of §6 with base S, whose fixed places are the objects t\*G.

The second form is the grammar the sheet already has, read over the base S. So the only new words are "a core", and it says nothing that §6 does not.

*Loss:* totals of fixed families over a directed source, such as El_x × El_x over a directed, non-full X. If one is wanted, it is the case of a fibre product over S of the leaves, which can be added back in one word. I found no use.

### S5. Descent as (lift) at ⋆

This was proposed in `families-as-maps-to-the-sort.md` §2 and put aside, because "the text of (effective) says which object the glued family is, and that has to stand somewhere". **That reason does not hold:**

- (lift) at the test ⋆ for the pushout or the cylinder gives a family [σ] : (μΔ ▸ ⋆), and cells of type ≡ from its restrictions to the given families. That is a fibration over S with the given restrictions, so it is the content of (effective) in full: its type is "a fibration with these restrictions".
- *Which object it is* follows. (universal) is derived without (effective) (sheet §11, from (ext) and (lift→)). It gives Inv(G_∼(t) → ∫[σ]), with t the transport along the cell, which is h by the cell eᵢ of (arrow). So G_∼(h) ≡ ∫[σ], and G_∼(h) carries a fibration structure by transport along ≡. That is the old type of (effective), now derived.
- (unit) at ⋆ is derived from (universal) and (DESC-maps) (M-2 of `families-as-maps-to-the-sort-check-2026-12-27.md`). So the case ⋆ of assumption 4 adds no strength beyond (lift).

**The text.** Assumption 4 gets one clause:

> The test object of (lift) may be ⋆, for a first signature in which no carrier stands in a source, every target is a carrier, and cells stand after the whole source or before it.

These conditions are M-1. They are needed and enough. Their instances are (effective) at ≡ and at →, on both sides (one instance of (arrow) at j = 0 gives both sides), and finite colimits, which are derived from these anyway (`descent-finite-colimits.md`). §7 keeps Fib, the sides and the variances. The table of G_∼, the block "the maps in the type, as terms", and the arity of (effective) go to §11 as the definition of G_∼ with the statement of (universal).

*What it costs.* Nothing in decidability. The type of (lift) at ⋆ is "Fib(μΔ) with cells of type ≡ to the σ_d", which is shorter than the present type. *Strength:* none added, since the instances are the present ones. *Order:* the dependence "descent, then full parts of ⋆" becomes "(lift) at ⋆, then full over ⋆", inside one assumption.

**Why it is the right reorganisation (standard 14).** It removes an assumption rather than shortening a proof. It also explains the two things that (effective) states without a reason:
- "any map h" at →: cells between maps to ⋆ are maps of totals;
- why the universe is a first structure *over* ⋆: ⋆ is something that can be mapped into, and a test object.

## 2. What failed

- **Deriving (img) from (unit).** For universes, "no objects beyond the entries" is induction for properties (N-5). For Img(g) the same argument needs the full sub-object on the image of G as a structure, and forming it is Img again. (img) stays.
- **One of the two bases from the other.** A carrier over B gives a map, and one over ⋆ gives a family. Neither gives the other. The list derivation (`list-base-derivation-check-2026-12-28.md`) needs both as primitives.
- **(B ▸ ⋆) as a judgment, with conversion from Fib.** "Fixed" comes back as a side condition on (nat): the constant family of a carrier X is a term into ⋆ by conversion, and (nat) at it is O1. The formers it would add over cores are §6 over a core (S4). So there is no gain over S1 and S4, and there is one rule more.
- **Only leaves as fixed families.** `fun`, `sum` and `next` have values built from El by formations, so they cannot be leaves. A universe needs the second form.
- **Dropping leaves over directed sources.** Img(F) for a directed family F needs j : K → X over F with K directed.
- **X.N with an object P from the middle ⋆, or the reverse.** One relates points of objects and the other relates families. Neither reduces to the other.

## 3. The sheet after S1–S5, in outline

- **Assumptions:** 4 gets "the base may be ⋆" (S1) and "the test may be ⋆" (S5). 11 goes. Ten in all.
- **§6:** "Carriers over a base" (S1), with "El is fixed" (S3) and the two forms of fixed family (S4). "No entry of a last signature ends in ⋆."
- **§7:** Fib, sides and variances, and the clause of S5. The text of (effective) goes to §11.
- **§8:** "Full over the base" (S2), Img and the universe as its two cases, and (img) and (fill) unchanged.
- **§11:** G_∼, (universal) with G_∼(h) ≡ ∫[σ], (DESC-maps), and the list as a named former.

*Estimated length:*
- §7 loses about 800 words;
- the new paragraph shrinks from about 35 lines to about 15;
- §6 and §8 change by a few lines.

So the sheet with universes would be shorter than the sheet today.

## Open items

- Comparing this attempt with the design thread's and deciding what goes to Anthony: "Design a universe of ω-categories".
- If S5 is taken, §7 has to be rewritten and the derivations in §11 that cite (effective) re-pointed to (lift) at ⋆ with (universal). The same thread owns that, after the decision.
