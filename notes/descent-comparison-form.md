# Descent as comparisons: the directed case

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. It completes `what-could-still-go.md` §2, whose sketch at T = → was wrong (§5). Argument level, **unchecked**. The case ≡ is checked in `reviews/descent-comparison-form-check-2026-12-23.md`. I = ⟦D¹⟧, with ends 0, 1 and generating arrow c. L-forms and fibrations are over the stated base, and "vertical" means over an identity of the base.*

## 0. Outcome

The two comparisons (universal) and (effective) give (DESC) and (DESC-maps) at T = →, **with two corrections to their statement and one more closed fact**:

1. (effective) must also say that the transport of the glued family is the given map (§1).
2. (universal) has to present the total object by E₀ ⊗ I with its vertical squares inverted, and not by the pullback (A ⊗ I) ×_A E₀ (§1).
3. The proof uses **(arr): the free arrow has one arrow from 0 to 1**, Inv(⊤ → Hom_I(0, 1)). I could not derive it from (universal) and (effective) (§4). At present it follows from (DESC-maps).

4. It also uses **(lax-sq): the comparison ⟦D²⟧ → I ⊗ I / ~ is invertible**, where I ⊗ I / ~ is I ⊗ I with its sides 0 ⊗ I and 1 ⊗ I collapsed. This is the question of ledger S113, open for the present kernel too. The first version of this note used it without saying so, through Lemma S of `descent-finite-colimits.md` (§3.3, step 4; §4a).

So the form is not yet two comparisons of the same strength as the present rules. The proof below is conditional on (arr) and (lax-sq).

## 1. The statements at T = →

Let S := A ⊗ I, with ends ι₀, ι₁ : A → S. For fibrations E₀, E₁ over A and **any** map h : E₀ → E₁ over A put
```
L(h) := μ( X;  i₁ : E₁ → X,  m : (E₀, I ▸ X),  m|₁ ≡ h ; i₁,   and Inv of the square of m at the universal vertical arrow of E₀ )
```
with its map to S. This is the Grothendieck construction of h: arrows e → h(e), natural in vertical arrows up to ≡, and lax along A.

- **(universal)** For F : Fib(S) with ends E₀, E₁ and transport t := tr_c, the map L(t) → E given by the lifts e → t(e) and by E₁ → E is invertible.
- **(effective)** For any h, L(h) → S has a fibration structure, the maps E_k → ι_k*L(h) are invertible, **and the canonical vertical comparison tr_c ⇒ h is invertible.**

*Why the last clause.* At ≡ the arrows e → h(e) are of type ≡, so they are lifts and nothing has to be said. At → the first two clauses speak only of the ends. The comparison tr_c(e) → h(e) exists, since m(e, –) is an arrow over c, but I see no proof from the other two that it is invertible. Without it (DESC)'s cell ζ is missing. It is again Inv of a map one can write down.

*Why L(h) and not the pullback.* The two are equal by (C2), since (A ⊗ I) ×_A E₀ is E₀ ⊗ I with its vertical squares inverted. But the proofs of (C2) and of (COLL′) use (DESC-maps). With L the statement contains this fact, as the case of a family pulled back from A, where t = 1:

> **(a)** For a fibration G → A, maps (A ⊗ I) ×_A G → Z are the multimaps (G, I ▸ Z) whose squares at vertical arrows are invertible.

*Both hold in the present kernel.* (universal) is (U-lax) at one unmarked arrow, and (effective) follows from it at F := glue, with ζ for the last clause.

*A general span at →* is a cylinder glued at its ends along ≡, so the cylinder and the checked case ≡ are enough. The cartesian images are used too, written (universal)⁻.

## 2. Preliminaries

**Lemma 1 (equivalences).** Let F, F′ be fibrations over S, with equivalences g₀, g₁ of their ends over A and a cell t′ g₀ ≡ g₁ t. Then F ≃ F′ over S, inducing these. *Proof.* The data give L(t) ≃ L(t′) over S. Apply (universal) twice. An equivalence over the base is a map of fibrations (`descent-finite-colimits.md` Lemma E). ∎ The same holds over an object glued along ≡, and so over the finite colimits below. (DESC-maps) is not used.

**Lemma 2 (ends).** S ×_I {0} ≃ A by ι₀, and S ×_I {1} ≃ A by ι₁. An arrow of S whose source lies over 1 is an arrow of A at the end 1. An arrow whose target lies over 0 is an arrow of A at the end 0.
*Proof.* L(∅ → ⊤) over I is ⊤, with the map 1. So by (effective) {1} → I is a fibration, and it is monic, since its fibre over 1 is ⊤. Hence S ×_I {1} → S is a monic fibration with ends ∅ and A, and by (universal) it is L(∅ → A) = A. Transport in a monic fibration shows that an arrow starting in it stays in it. The other end is the cartesian image. ∎

**Lemma 3, from (arr).** [I, I] ≃ I ⊔_⊤ I, the chain (0→0) → (0→1) → (1→1).
*Proof.* [I, I] → I by the target is the free fibration on 1_I. By Lemma 2 its end over 0 is ⊤. Its end over 1 is I ↓ 1, which is cartesian over the source, with ends Hom_I(0, 1) ≃ ⊤ by (arr) and ⊤ by Lemma 2. So it is I, by (universal)⁻. By (universal), [I, I] is L(⊤ → I) at the point 0→1. ∎

## 3. Maps of fibrations

> **Theorem.** (universal), (effective), their cartesian images, (arr) and the case ≡ with (lax-sq), give (DESC-maps) at the cylinder S = A ⊗ I: for F, F′ over S, a map of fibrations F → F′ is a pair of maps of fibrations h₀ : E₀ → E₀′, h₁ : E₁ → E₁′ with a cell σ : t′ h₀ ≡ h₁ t of maps over A.

A parameter W is put into the target: maps (W, E ▸ E′) over S are maps from E to the vertical cotensor of E′ by W, which is a fibration, with restriction and transport taken pointwise (`reviews/descent-maps-finite-form-check-2026-12-23.md`). So let W = ⊤.

### 3.1 At most one map

By (universal), a map n : E → E′ over S is a multimap m : (E₀, I ▸ E′), a map h₁ : E₁ → E₁′ and a cell at the end 1. If n preserves transport, then m is n applied to the lift e → t(e). So it is the lift of h₀(e) followed by the comparison cell of n at c. Hence n is determined by h₀, h₁ and σ, up to ≡. This gives a map Φ from data (h₀, h₁, σ) to all maps over S, with Φ ∘ res the inclusion of the maps of fibrations among all maps. The inclusion is monic.

So it is enough to find N, from data to maps of fibrations, with res ∘ N ≡ 1. Then Φ ∘ res ∘ N ∘ res ≡ Φ ∘ res, and as the inclusion is monic, N ∘ res ≡ 1.

### 3.2 The case S = I

Here A = ⊤. Let n := Φ(h₀, h₁, σ). Its restrictions are h₀, h₁ and σ. We show that its comparison cell c_n, over E ×_I [I, I], is invertible.
1. By Lemma 3 and the case ≡ of (universal), for the pullback of E → I along the source [I, I] → I, the object E ×_I [I, I] is (E₀ × I) ⊔_{E₀} E. In the first part the arrow of I runs through 0→0, 0→1. In the second it is the arrow from the point to 1.
2. *On E₀ × I.* c_n is the identity at 0→0 and is σ at 0→1. The square between them says that σ after the lift of h₀(e) is n of the lift of e, which is how Φ was made. So it is ≡.
3. *On E ≃ L(t).* c_n is σ on E₀ and the identity on E₁, and the square along e → t(e) is ≡ for the same reason.
4. *From these to all of c_n.* A cell between two maps out of L(t), or out of E₀ × I, is by (shape) a square of cells between multimaps out of E₀, with the cell on E₁. If two opposite sides and the filler are ≡, contract them. What is left is an identity. So c_n is of type ≡. ∎

### 3.3 The general case

Write B := A × I, with the second factor called r, and Z := B ⊗ I, with the last factor called s.
1. *Two cylinders.* Since h₀ and h₁ preserve transport over A, C₀ := Cyl(h₀) and C₁ := Cyl(h₁) are fibrations over B, with transport h₀, h₁ along r (the case ≡, step 2, with (effective) over ⊤).
2. *A map between them.* t, t′ and σ give q : C₀ → C₁ over B. It need not preserve transport along A. Over I, that is, along r, it is the map Φ(t, t′, σ) of §3.2 for C₀, C₁ → I. So its comparison along r is of type ≡.
3. *Glue along s.* By (effective), q gives a fibration G over Z = B ⊗ I with ends C₀, C₁ and transport q.
4. *G descends to S × I.* By (a) for B → A, S × I = (A ⊗ I) ×_A B is Z with the squares of r against s inverted. The family of these squares is V ⊗ ⟦D²⟧ → Z, with V := A × [I, I] the vertical arrows of B → A.
   - A fibration over V ⊗ ⟦D²⟧ is given, up to equivalence, by its ends over V and a map μ over V ⊗ I (`descent-finite-colimits.md` Lemma S, with Lemma 1). **This is where (lax-sq) is used:** Lemma S takes ⟦D²⟧ to be the lax pushout ⊤ ← I → ⊤. By (a), μ is a cell between maps over V.
   - For G this cell compares v_! ∘ q with q ∘ v_!, so it is the comparison of q at v, and by 2 it is of type ≡. Contract it. So G over V ⊗ ⟦D²⟧ is pulled back from V ⊗ ⟦J²⟧ ≃ V ⊗ I.
   - By (effective) at ≡ there is a fibration K over S × I whose pullback to Z is G.
5. *The ends of K.* The inclusions of S at r = 0 and r = 1 factor through Z. There G is glued from t and from t′. By Lemma 1, K is E at r = 0 and E′ at r = 1.
6. *The map.* Let N(h₀, h₁, σ) : E → E′ be the transport of K along r. It preserves transport over S, because the squares of r against S in S × I are of type ≡. At s = 0 it is the transport of C₀, which is h₀, and at s = 1 it is h₁. Its comparison along c is the comparison of q along r at E₀, which is σ. So res ∘ N ≡ 1. ∎

**Corollary.** With the case ≡ this gives, under the same two conditions, (DESC) and (DESC-maps) for every span at both types.

## 4. The fact (arr)

> **(arr)** Inv( ⊤ → Hom_I(0, 1) ), at the generating arrow.

*It is a wanted result:* the arrows of ⟦D¹⟧. *It holds in the present kernel,* by encode–decode with (DESC-maps) (`descent-and-what-it-gives.md` Theorem 2). It is used here only in Lemma 3.

*What (universal) and (effective) give without it.* Let H := Hom_I(0, 1), with the point c.
- 0 ↓ I is L(c : ⊤ → H), by Lemma 2. Let g be its endomap over I that is the identity on the arrows e → c and constant at c on H. Applied to the arrow 1₀ → u of 0 ↓ I it gives a cell from u to c, natural in u in H.
- The cartesian image gives a cell from c to u in the same way.
- So c is both an initial and a final object of H, in a lax sense. This does not make H contractible: a category with a zero object need not be ⊤. To conclude one needs that g preserves transport, and that is (DESC-maps) for S = I.

*So the case of the arrow is where (DESC-maps) adds something.* I have neither a proof of (arr) from the other rules nor a model without it. Rules to try next: (cells), with I compared on its cells; (C1′) at I and I.

**What this means for the choice.**

| | The present form | The comparison form |
|---|---|---|
| Rules | (DESC), (DESC-maps) | (universal), (effective), and (arr) unless it is derived |
| Also open | (lax-sq) | (lax-sq), which the comparison of the two forms uses as well |
| Span at → | any B ← A → C | the cylinder only. No wanted result uses more (`wanted-results.md` §3.2), and the general span follows |
| New objects and notions in the text | glue, Map_Y, Fib(G, G′), P, ζ | L(h) |
| Shape | an object with cells, and Inv of a map of map objects | each is Inv of a map; (effective) also gives a fibration structure |

(arr) is closed and has no premise, as (C1′) has none beyond its objects, so the comparison form still looks better to me. But the claim that the change is free, with two rules for two, was too strong.

## 4a. What the form says about ⊗

*Asked by the coordinator: Cat_ω with × for ⊗ satisfies every rule but descent at →, so a new form has to fail there too, and it should give the lax square.*

**It fails in that model, already in the first clause of (effective).** There L(h) is (E₀ × I) ⊔_{E₀} E₁, for any h over A. Take A = I. Let E₀ := I over I, with one point over each end. Let E₁ have the end ⊤ over 0, the end I over 1, and transport 0 : ⊤ → I. Let h send the point over 1 to 1 ∈ I. Start from the point of E₀ over (0, 0). Lifting first along s and then along A ends at 0 ∈ I. Lifting first along A and then along s ends at 1 ∈ I. The two paths are equal in A × I, and composites of lifts are lifts, so if L(h) → A × I were a fibration the two results would be joined by an invertible arrow over the end. They are not. So "for any h" is what says that ⊗ is not ×, as in (DESC). (universal) does not fail there: the transport of a fibration over A × I is a map of fibrations. ∎

**The lax square is not derived.** What the form gives, and what it does not:
- *It gives:* a fibration over I ⊗ I is a square of objects X₀₀, X₀₁, X₁₀, X₁₁ and four maps, with a cell between the two composites X₀₀ → X₁₁ that need not be invertible. For this, use (universal) and (effective) over A = I and over ⊤, and take the comparison of h at the arrow of I.
- *This does not mention ⟦D²⟧.* The cell between the composites is a multimap (X₀₀, I ▸ X₁₁), a cell of dimension 1 between maps. The cells of dimension 2 of an object T are the maps ⟦D²⟧ → T, by (shape). The rules of descent speak of ⟦D¹⟧ and ⊗ only, so they say nothing directly about maps out of ⟦D²⟧. The interchange cell gives the comparison ⟦D²⟧ → I ⊗ I / ~. A map back is what is missing, that is, an arrow of Hom_T(x, y) from a 2-cell of T.
- *Encode–decode does not supply it as it stands.* To compute the homs of ⟦D²⟧ one needs to know the fibrations over ⟦D²⟧, and that is Lemma S, which assumes the statement.

This applies to (DESC) and (DESC-maps) in the same way. I have no model where descent holds and (lax-sq) fails, so this is a failed attempt and not an independence proof. If it is not derivable, the comparison to assume is Inv(⟦D²⟧ → I ⊗ I / ~), or equally Inv(⟦D¹ ⊗ D¹⟧ → ⟦D¹⟧ ⊗ ⟦D¹⟧). Whether that one pair of disks gives all others is not checked.

*A possible way around it in §3.3.* The squares of r against s are a multimap (V, I, I ▸ Z) to begin with, so step 4 could glue along V ⊗ I ⊗ I → V ⊗ (I × I) instead of along ⟦D²⟧. That needs a fibration over I × I from a square with an invertible cell, without (DESC-maps). Not done.

## 5. What was wrong in the sketch

`what-could-still-go.md` §2 said that a map out of (A ⊗ I) ×_A E₀ that preserves transport is determined by its part at 0. The map (A ⊗ I) ×_A E₀ → E does not preserve transport: over an arrow u of A at the end 1 it compares t(u_! e) with u_! t(e), and t is arbitrary. What is determined by its part at 0 is the composite of this map with a map of fibrations (§3.1). And "to write out: that the map so defined preserves transport" was the whole difficulty.

## 6. Items

| Item | Owner |
|---|---|
| A reading, above all §3.3 step 4 and §3.2 step 1 | "Extend classifiers and fibration colimits" |
| (arr) from the other rules, or a model without it | this thread |
| (lax-sq), S113 | "Settle chapter 8's multimap judgment" |
| §3.3 step 4 without (lax-sq) | this thread |
| Theorem R and canonicity for (universal), (effective), (arr) | after the reading, "Build comparison cells for closed binders" |
