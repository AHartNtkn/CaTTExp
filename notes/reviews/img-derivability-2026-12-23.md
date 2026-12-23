# Is (img) derivable? From (gen), and from descent

*2026-12-23. Thread "Review the conservativity reduction proof". The question comes from ledger E32: does (img) follow from (gen) and the rest of the kernel, and is there a model with one and not the other? If (img) followed, the kernel would need one rule and not two.*

> **Answered 2026-12-23:** (img) does not follow. The model asked for in §5 is the ω-categories in which idempotents split (`img-is-independent.md`, unread).

## 0. Outcome

- **No derivation found, and the obstacle is identified.** §1 shows that (img) is equivalent to one existence statement: every monic family of objects G → Core(L) is the core of *some* fully faithful B → L. (gen) says nothing about existence, so a derivation has to build such a B by other rules. §2 explains why none of them do this.
- **Not from descent.** Descent glues *fibrations*. The content of (img) is about monic families of objects, which are not fibrations (§3). In fact the dependence goes the other way. The results about the objects of glued and free objects need (img). An example is "Core(⟦D¹⟧) is two points": it follows from (img), disjoint coproducts and initiality (§3.2), and the old proof used FULL at exactly the step that (img) now takes.
- **The independence claim is withdrawn.** `full-by-image-check-2026-12-23.md` §5 said that ω-categories over D¹, read by sections, satisfy (gen) and refute (img). It did not check that this is a model of the *whole* kernel, and it probably is not one: the closed structure of chapter 8 fails there (§4). So it is open whether (img) and (gen) are independent. The spec text that called them independent is corrected.
- **One rule or two.** (gen) says that Core : FF(L) → Sub(L) is fully faithful, and (img) says that it is essentially surjective (§1). Both are orders, so the pair is "Core is an equivalence of orders". No single smaller statement was found that gives both. So the two operations stay, presented as that one equivalence (spec ch. 6 §6.8).

## 1. What (img) says, as an existence statement

Write Sub(L) for the monic families G → Core(L) and FF(L) for the fully faithful maps X → L. Both are orders, because a map between two monics over a fixed base is unique when it exists. Img ⊣ Core between them is free from initiality.
- (gen): the counit Img(Core X) → X is invertible. For orders this says that Core is an order-embedding.
- (img): the unit G → Core(Img g) is invertible.

> **Proposition 1.** Given the rest of the kernel, (img) at g holds iff there is a fully faithful B → L with Core(B) ≃ G over Core(L).

*Proof.*
- (⇒) Take B := Img(g).
- (⇐) G → Core(B) is invertible, so B is a model of the signature of Img(g). Initiality gives Img(g) → B over L, and Core then gives Core(Img g) → Core(B) ≃ G over Core(L). The unit gives G → Core(Img g). Both are monic over Core(L), because Img(g) → L is fully faithful and so monic on cores. So they are mutually inverse. ∎

So (img) is a comprehension of objects: every family of objects spans a full sub-object with exactly those objects. Img(g) is the least candidate, and (img) says that the least candidate has no extra objects. (gen) is about a B that is already given, so it cannot supply one.

## 2. Why the other rules do not build B

- **Limits.** Core preserves limits, but G is a monic family over Core(L). It is not the core of a limit of objects built from L, unless the test that cuts out G extends from Core(L) to L. For the locus of a cell test, B would have to be an object of invertible cells. That is Inv(Y), which is not a marked cotensor for any shape (`full-subobjects.md` §1, Theorem 1).
- **The levels as limits.** In Segal form the full sub-object has levels Core([⟦Dⁿ⟧, L]) ×_{Core(L)^{n+1}} G^{n+1}, and each level is a finite limit. The kernel has no rule that assembles a Segal object into an object, so this gives no B.
- **The mapping-in form.** In Cat_ω, Img(g) represents W ↦ {h : W → L with h ∘ ι_W through G}. So a cone entry with source Core(apex) and target the locus would state B by maps *into* it, and (img) would then be immediate: for a groupoid W, Core(W) ≃ W (§2C), so a map W → B gives W → G. But BREP does not admit Core(apex) as a source. And even with that shape, the full faithfulness of B needs "the objects of W ⊗ ⟦D¹⟧ lie at its two ends", which is a statement of the same kind as (img) (§3). So this design moves the content and does not remove it.
- **Initial models in general.** (img) is "no junk objects" for Img(g). The usual proof forms the sub-model on the objects that are reached, and forming that sub-model is (img)'s own comprehension. This is why FULL's (FULL-mark) carried the same content before.

## 3. Descent

### 3.1 Why descent does not give (img)

(DESC-po) and (DESC-lax) (`descent-from-algebras.md` §3.2) build and compare fibrations over colimits.
- *Img(g) is not a colimit* of pieces built from G and L. So no descent statement is about fibrations over Img(g).
- *The family that (img) is about is not a fibration.* At ⟦D¹⟧, the family {0} ⊔ {1} → ⟦D¹⟧ is neither cocartesian nor cartesian: the arrow 0 → 1 has no lift from 0 and none into 1. Descent compares fibrations that agree at the ends, so it says nothing about this family. "A generic point b : W → ⟦D¹⟧ lies over 0 or over 1 on cores" is a statement about it, and it is what (img) gives (§3.2).
- *Fibrations with fibres ⊤ or ∅* exist (the cosieve {1} → ⟦D¹⟧), and they give disjointness. They do not give the case split at a generic point.

### 3.2 The dependence goes the other way: a wanted result for (img) with descent

> **Corollary.** Core(⟦D¹⟧) ≃ ⊤ ⊔ ⊤, by the two ends.

*Proof.*
1. The two ends {0} ⊔ {1} → Core(⟦D¹⟧) are monic. Each end is monic (the meet argument of `truncation-of-initial-models.md` §5.2), and the two are disjoint. Disjointness uses descent: glue ∅ → ⊤ over the arrow, as in `collage-rule.md` §4.1, Lemma 4, step 2.
2. Img(g) for g : ⊤ ⊔ ⊤ → ⟦D¹⟧ is fully faithful over ⟦D¹⟧ and contains both ends, so the arrow lifts into it. The universal property of ⟦D¹⟧ gives a section ⟦D¹⟧ → Img(g). A monic map with a section is invertible, so Img(g) ≃ ⟦D¹⟧.
3. (img) gives Core(Img g) ≃ ⊤ ⊔ ⊤. ∎

This is `collage-rule.md` §4.1, Lemma 4, step 3. That step used F := Full(I; b. c(b) inv) together with (FULL-mark) at the point r b, and (img) now takes the place of that pair. So "the points of a glued or free object are its generating points" (Lemma 4, Theorem C, T-graph) needs (img) together with descent. Descent supplies the disjointness and (img) supplies the case split.

## 4. The old independence model

`full-by-image-check-2026-12-23.md` §§1, 5 used ω-categories over S = ⟦D¹⟧, with ⊤ := S and points read as sections. (img) fails there at S ⊔ S → S × I, because the diagonal section is a point of the core that does not come from G. That calculation stands. What was not checked is whether this is a model of the whole kernel. The chapter 8 closed structure needs a Gray-type tensor with ⊤ as its unit, and both homs.
- In the slice, the candidate tensor is A ⊗_S B := (A ⊗ B) ×_{S ⊗ S} S, along the lax diagonal S → S ⊗ S. That diagonal is coassociative (it is the Alexander–Whitney diagonal of the oriental).
- For this tensor to be closed, pullback along the diagonal needs a right adjoint. The diagonal is not Conduché: the image of 0 → 1 factors through (1, 0), and no object of S lies over (1, 0). So the tensor is very likely not closed.
- The unit of ⊗_S is also not ⊤ = S in any evident way.

So the model is **not known** to satisfy the kernel. This leaves open both a derivation of (img) and a model of the kernel with (gen) and without (img). Every model checked so far satisfies (img): Cat_ω, presheaves and sheaves with stagewise cores and images, internal models, and the model of `without-fibration-types.md` §3.

## 5. Open, and owners

| Item | Owner |
|---|---|
| A model of the whole kernel with (gen) and descent and without (img), or a derivation of (img) | this thread. Next step: a model whose initial models of non-linear signatures are not computed stagewise |
| Is the slice over ⟦D¹⟧ a model of the closed structure? If not, is some modification of it one? | this thread |
| (gen) from (DESC-lax) (`wanted-results.md` §2: "(gen) may be a lemma") | "Make the kernel uniform in CaTT style", with the descent work |

## 6. (full): (img) and (gen) as one rule

*Checked for "Find what was smuggled into the kernel" (`rules-from-wanted-results.md` §7.2).* Let p : X → L be fully faithful, g : G → L a monic family, and k : G → Core(X) a map over Core(L), with h : Img(g) → X its map by initiality.

    (full)    Inv(k)  ⟺  Inv(h)

- **(⇐) gives (img).** Take X := Img(g), p the structure map, k := ⟨j⟩ and h := 1. ✓
- **(⇒) gives (gen).** Take L := X := B, p := 1, G := Core(B) and k := 1. Then h is Img(ι_B) → B. ✓
- **(img) and (gen) give (full).** (⇐): k = Core(h) ∘ ⟨j⟩, so both factors are invertible. (⇒): an invertible k identifies g with Core(X) → L over L, so h is, up to k, the map Img(Core X → L) → X. Because p is fully faithful, that image over L is the image over X, so (gen) at X applies. ✓
- **Nothing false.** In Cat_ω, h is a map between fully faithful objects over L. So it is fully faithful, and it is an equivalence iff it is essentially surjective. Core(Img g) is G, so h is essentially surjective iff k is. The same argument holds stagewise in presheaf and sheaf models, in internal models, and in the model of `without-fibration-types.md` §3. ✓
- **Hypotheses.** k is automatically monic, as a map between monics over Core(L). (⇐) needs g monic: without it Core(Img g) is the image of G and not G, and (⇐) is false (G = ⊤ ⊔ ⊤ → ⊤ with h = 1). (⇒) does not need g monic, but it is stated with the same arity so that (full) is one statement.

So (full) is exactly (img) ∧ (gen), stated once. As operations it is still two symbols, one per direction. It replaces the two operations in the spec (ch. 6 §6.8, sheet §6), with (img) and (gen) kept as names for its two instances. *Correction to `rules-from-wanted-results.md` §7.2:* its last sentence, that the two are independent by the model over D¹, is withdrawn by §4 above.
