# Proposition C without a whiskering convention

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", ledger S66(c). [argued; read 2026-12-23 by "Check kernel derivations and research answers", `reviews/mc.md`: correct, with M1 to M5, written in below]. It replaces the open "determinism claim" of Proposition C in `reviews/g-loops-lemma-o-2026-12-22.md` §3, on which Theorem G rests (point C-1 of `reviews/theorem-g-check-2026-12-23.md` §6).*

## 0. Result

The danger is Example X: the values P(w) and P(w′) of ≈-related words whisker a matched leg by h and by h′, which differ by interchanging two index cells α and β. A diagram that sends α and β to the same scalar identifies h with h′, and the loop is then a braiding.

There are two places where this could happen, and they need different arguments.

1. **Word heads** (whiskerings and composites along the top). *It cannot happen, for any choice of fillers.* The rules (A), (U) and (D₀) live over patterns in which no two index cells can be interchanged (§1).
2. **Coherence heads** coh_{Q,B} and coh_{Q,B′} with B ≈ B′. *It cannot happen if the fillers of ≈-related heads are chosen together* (§2). This is always possible. It is a condition on the choice, and it is needed: with unrelated choices, Example X is not excluded.

So the claim "each whisker is a function of the 𝔉-class of the subterm" is not needed for word heads, and for coherence heads it is made true by the choice.

## 1. Word heads

**Patterns.** Every generic instance L ≈ R of (A), (U) or (D₀) lives over a linear pattern Q₀, a pasting context with these cells: one moving cell X (or several, X ∗ Y ∗ Z, composed along their top cut), and whiskers. A whisker at cut j has dimension exactly j + 1, and there may be whiskers at several cuts, on both sides.

**When can two cells be interchanged?** In a strict ω-category, u ∗ⱼ v can be interchanged only if both u and v have dimension ≥ j + 2. If one has dimension j + 1, the composite is a whiskering and has one form.

> **Lemma 1.** Over S(Q₀), for S a sink shape:
> - (a) no two index cells can be interchanged;
> - (b) no two cells that contain a leg can be interchanged;
> - (c) so each interchange is between a cell with a leg and an index cell.

*Proof.*
- (a) Two different index cells of Q₀ meet along a cut j at which one of them is a whisker, so of dimension j + 1, or along the top cut of the moving cells, where both have dimension j + 1.
- (b) Take the cone. The leg over a cell of dimension d has dimension d + 1, and legs over cells that meet along the cut j are composed along the cut j + 1. A whisker at cut j has faces of dimension ≤ j + 1, so the legs over it have dimension ≤ j + 2 = (j + 1) + 1. So one of the two is again a whisker. Legs over faces of one and the same cell are nested. For Tr_n the same count is made one cell e of Dⁿ at a time: e adds dim e to the dimension of the leg and to the cut. Co-shapes are dual.
- (c) is what is left. An example is I(p_f, X). ∎

> **Lemma 2.** Let L ≈ R be an instance over Q₀, and let ℓ and ℓ′ be the whiskers of the same leg z_{e,X} in P(L) and P(R), for any fillers of the word heads. Then ℓ and ℓ′ differ by ≈ on index words, by the comparisons p of P-values of faces, and by interchanges of a leg with an index cell. The order of the index cells among each other, and that of the legs among each other, is the same in both.

*Proof.* ℓ and ℓ′ have the same 𝔉-image, because each layer of a chosen cell is determined by the image of the cell and the order of the layers (`layer-decomposition.md` §2.1, Lemma 3), and a change of the order is again an interchange. By Lemma 1 it is of kind (c). Two pastings with the same image differ by (A), (U), functoriality of whiskering, and interchange. Functoriality of whiskering duplicates a whisker and moves nothing. ∎

> **Proposition C, words.** Let w ≈ w′ be related by (A), (U) and (D₀) at word heads, and let γ be a diagram for which matched labels ℓ and ℓ′ are ≈ after γ. Then they agree before γ up to ≈, comparisons p of values of smaller dimension, and interchanges of legs with index cells that γ sends to units.

*Proof.*
1. A chain of rules, applied at subwords, changes the labels of the outer heads only through their arguments: index words change by ≈, and values of faces change by p. So Lemma 2 holds for the chain.
2. Compare ℓ[γ] and ℓ′[γ] as sequences of atoms, level by level as in §2 of `g-loops-lemma-o`. The index atoms come in the same order on both sides, and so do the legs. γ sends an index cell that is not γ-unit to a non-empty sequence, and it leaves legs alone, whatever their names. So the number of non-unit index cells before each leg can be read off after γ, and it is the same on both sides. Hence the two interleavings agree, except for the places of γ-unit cells.
3. Interchanges of a leg with a γ-unit cell are treated as in Theorem G: over the scheme with that cell put to 1, where Lemma U applies. ∎

This is where Example X fails for words. Its h and h′ need two index cells side by side, both moving. No rule of ≈ has such a pattern, and by step 1 the cells α and β of a larger index keep their order.

## 2. Coherence heads

Now Q is any pasting context. It can contain α and β side by side, and Lemma 1 (a) fails. For a head h = coh_{Q,B} with B = s → t, Theorem L gives a cell of the prescribed type

    φ₀ ; L₁ ; φ₁ ; … ; L_k ; φ_k.

The part M := L₁ ; φ₁ ; … ; L_k has the same 𝔉-image for all heads in one ≈-class, because ≈ is sound in 𝔉.

**Canonical normal forms (M1).** Normal forms are determined only up to rebracketing, so one has to be fixed for the pieces below to compose literally. Let nf(s) be the normal form in which every composite is bracketed to the left, at every cut and inside every whisker, and in which literal units are removed. It is a function of the ≈-class of s. N(s) is taken to end with the rebracketing comparison into P(nf s), so its target is literally P(nf s).

> **Choice (CL).** Fix one representative B₀ = s₀ → t₀ for each ≈-class of heads over Q, with s₀ = nf(s) and t₀ = nf(t) for every s → t in the class, one middle part M for it, and pure cells ψ₀ and ψ₁ from the values of s₀ and t₀ to the two ends of M (for the cone, with the usual reversal). For each B in the class put
>
>     Π(Q, B) := N(s) ; ψ₀ ; M ; ψ₁ ; N(t)⁻¹,
>
> where N(s) : P(s) → P(s₀) is the splitting comparison of Theorem G, built by recursion on terms, one dimension down.

- The type is the prescribed one, since N(s) starts at P(s) and N(t)⁻¹ ends at P(t).
- It is a deterministic choice, made in the order of dimension. It is stable under substitution, because it is made over S(Q).
- For a class with trivial heads (s ≈ t, clause (ii)), take M empty and s₀ = t₀. Then Π(Q, B) = N(s) ; N(t)⁻¹.

> **Proposition C, coherence heads.** With (CL), Π(Q, B) and Π(Q, B′) for B ≈ B′ have literally the same middle part ψ₀ ; M ; ψ₁. In particular their layers have the same whiskers. They differ only in N(s), N(t) against N(s′), N(t′), which are comparisons of values of ≈-related words of smaller dimension.

This is immediate from the choice.

**What R2 needs.** `desc-cocone-route-check` §4.6 used a *decorated* comparison between Π(Q, B) and Π(Q, B′) over S(Q). That is too much: if s and s′ differ by (D₀), then P(s) and P(s′) are not even ≈ over S(Q). What holds, and is enough, is this.
1. Take N° at a coherence head to be the comparison with ψ₀ ; M ; ψ₁ whose sides are N(s) and N(t). By (CL) it is an identity cylinder.
2. Suppose q matches the values of the two heads after γ. The middle parts are the same term. Their arguments are the values of the arguments of the heads, which are related by ≈, so R2 applies to them by the recursion. This part of q is that head term applied to decorated changes, by follow-up §3.1 and (CYL-ind).
3. The outer parts N(s)[γ] and N(s′)[γ] are matched factor by factor. Each factor is one splitting coherence, with the same head on both sides, applied to arguments that are values of smaller dimension. q on such a factor is given by q on the arguments. The canonical comparison is the same head applied to the comparisons p. By Theorem G in smaller dimension, p[γ] and q agree on the arguments, and (CYL-ind) carries this through the head.
4. Step 3 compares fillers and not only paths, so it uses Theorem G for spheres. That theorem is stated for all spheres, as (Σ_n), and proved by an outer induction on the index dimension n (`reviews/desc-cocone-route-check-2026-12-22.md` §4.6). Step 3 uses it only at values of faces, whose index dimension is n − 1. Step 2 uses the inner recursion only at arguments, whose weight is smaller. So nothing is used at the case being proved.

## 3. What this changes

| | Before | Now |
|---|---|---|
| Word heads | (LF), with (LF-χ) and T-1 | nothing. Any fixed filler for each word head |
| Coherence heads | the same | (CL): one middle part for each ≈-class |
| Proposition C | argued, with an open determinism claim | argued, with no such claim |

- **(LF), (LF-χ) and T-1 are not needed for Theorem G,** if this holds. They still describe an admissible choice for the word heads.
- (F2) of `displayed-fillers.md` can then be replaced by (CL) and the conditions (N′) and B-3′. (CL) can be checked on a table by comparing entries of ≈-related keys. This is (F1≈), or D2 of `reviews/displayed-fillers-check-2026-12-23.md`, in the corrected form: the middle parts agree, and the outer parts are the N's.
- (LF) alone does not obviously imply (CL). It fixes the form of side-by-side cells, but not the places of the cells φ_i. So an elaborator that uses (LF) should also choose by classes.

## 4. What a reader should check

1. Lemma 1 (b), the dimension count for legs, for Tr_n at a cell e of positive dimension.
2. Lemma 2: that a label can change only by the listed moves.
3. §2, step 4: the recursion with spheres, now (Σ_n) in §4.6.
4. That a surface pair w ≈ w′ uses no rule outside (A), (U), (D₀), clause (ii) and congruence. A pattern with two moving side-by-side cells, as in a rule (D_j) for j ≥ 1 with a whisker of dimension > j + 1, would break Lemma 1. (D_j) as proposed in `higher-whisker-distribution.md` has whiskers of dimension j + 1, so Lemma 1 covers it.
