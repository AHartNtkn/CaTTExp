# Q0.3 when signatures and cones are contexts

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Ledger S66. Checks the (BREP-cone) exception of Q0.3 against `sheet-section-6-draft.md`, where signatures and cones are contexts and the user writes the cone entries. To go into spec Q0.3 together with that change. [argued, unread]*

## 1. Answer

**Yes, the exception goes, with one condition on the sheet's open item 2.** Whisker distribution and dropping an identity in the type of a bound entry become ordinary uses of ≈, by congruence. The user sees nothing.

**The condition.** "Moved along the earlier ones by a coherence" (open item 2 of the sheet draft) has to be the one generic coherence that moves a cell along cells at its two ends, over (a, a′, b, b′, k_a : a ≡ a′, k_b : b ≡ b′, m : a ≡ b) at a′ ≡ b′, or its arrow form, applied to the naturality cells ν_u(h), ν_v(h) of the entry's ends. It must not be a recursion on the word of the entry. If it were, the old problem would come back for (D₀), as in item 3 of §2.

## 2. Why

1. *Where the exception came from.* In the present §6 the type of a model morphism's component at an entry m : w → w′ is P(w)[h], computed by recursion on w. At a whisker, P(f ◃ x) contains the interchanger of h's component at f with P(x). For x = α ∗ β that is one interchanger, and for (f ◃ α) ∗ (f ◃ β) it is two. So the two computed types are not ≈, and congruence of cone_h in the signature is not typed. (A) and (U) do not change the count (`surface-faithfulness.md` §1, point 8).
2. *What the draft does instead.* The cell part of T(h) is "r ▹ K(h), whose ends are moved by the naturality of the terms over Δ along h". The naturality cell ν_t(h) of a term t is one instance of (cone), for the term s ; t over Δ_W with W := S[σ] (`brep-without-higher-cells.md` §6, checked in `reviews/lemma-n-check-2026-12-23.md`). It uses S and T only, not how t is built. So:
   - its type is a template in t, t[σ] ; T(h) ≡ S(h) ; t[τ];
   - ν_t(h) ≈ ν_{t′}(h) whenever t ≈ t′, by congruence of the limit former in its bound context, which is not an index.
   With the generic moving coherence, the component at m has the type m[σ] moved along ν_w(h) and ν_{w′}(h). That is ≈ for w ≈ w′, by congruence in the arguments of an atom (`surface-faithfulness.md` §3.1.3, step 4). This holds for every clause of ≈, (D₀) and (ii) included.
3. *If item 2 recursed on the word.* ν_{f ◃ x}(h) would be built from ν_f(h) and ν_x(h) with an interchanger of an invertible factor. That is a mixed coherence and an atom, and it must never be ≈ 1 (`surface-faithfulness.md` §0). Then f ◃ (α ∗ β) and (f ◃ α) ∗ (f ◃ β) would again give one and two such atoms, and the exception would stay for (D₀) and (ii). It would go for (A) and (U), as point 8 of the note argues.
4. *Faithfulness.* Row (c) of `surface-faithfulness.md` §3.2 asks for the re-indexing of the former along a change of the signature by cells of type ≡, with loops acting trivially. The re-indexing is (intro) and (β) of the sheet draft applied to the cone moved along the cells, and loops act trivially by (uniq). The old row was blocked only by the typing in item 1, which the template types remove.
5. *Indexes.* In the sheet draft an index is a finite context Θ inside the free object ⟦Θ⟧, and a Θ-diagram is a substitution instance of Θ, so its cell types are templates too. Cone entries are written by the user and are not computed as P(w). So the literal comparison of an index, its normal form (Lemma N) and the written forms N_Θ of `surface-faithfulness.md` §§1.1–1.2 should go as well. Filler tables leave with (FIL). *This part is argued more briefly. A reader should check that no type in the draft is still computed by recursion on a word of an index.*

## 3. What the user sees

- Two signatures that differ in the type of a bound entry by associativity, units, whisker distribution, or a coherence between ≈ words give the same free models, cone formers and legs, up to ≈. Nothing is inserted and nothing is shown.
- Two indexes that differ in the same way give the same limits, with no normal form and no splitting cell.
- What stays visible: the interchanger, also with an invertible factor, and two reasons for one arrow, as everywhere else.

## 4. Q0.3 text to go in with the sheet change

Replace the bullets **Exceptions**, **Indexes in normal form** and **Written forms** of the item "The relation ≈" by:

> - **Signatures, cones and indexes.** Congruence holds in them like in every other context: the types of their entries, and the arguments of the formers ∀Δ.Φ, μ, ⟦Θ⟧ and their legs, are compared up to ≈. This is typed because every type that a former computes from a signature is a template in its entries: the naturality cell ν_t(h) of a term is one instance of (cone), and an entry is moved along the naturality cells of its ends by one generic coherence (chapter 6). So whisker distribution, units and associativity in a bound entry need nothing from the user. *Before signatures were contexts:* the component types were computed by recursion on words, f ◃ (α ∗ β) gave one interchanger and (f ◃ α) ∗ (f ◃ β) two, and cone formers were identified only for instances of one telescope. Indexes were compared literally and put in a normal form.

and in **Status of the faithfulness claim** add: "Row (c) of §3.2 there, for signatures as contexts: `notes/drafts/spec-00-surface-signatures.md`."

## 5. Open, with owners

| Item | Owner |
|---|---|
| The sheet's open item 2 fixed as the generic moving coherence of §1 | the thread that owns `sheet-section-6-draft.md` |
| A reading of §2, above all item 5 on indexes | requested from the coordinator |
| Applying §4 to the spec, with the sheet change | SID |
