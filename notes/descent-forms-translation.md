# The two forms of descent translate into each other: what carries over

> **Reading path:** The forms compared here are both earlier than [`descent-is-effectivity.md`](descent-is-effectivity.md). Kept because Theorem R, T5 and the sheet cite §1 for the carry-over of soundness and canonicity.

*2026-12-23, "Make the kernel uniform in CaTT style", at the coordinator's request, ledger S109. Argument level; §3 and §1 read (`reviews/descent-forms-translation-argued-lines-check-2026-12-23.md`). K₁ is the kernel with (DESC) and (DESC-maps). K₂ has (universal) and (effective) of `descent-comparison-form.md` §1 in their place, at the cylinder and at ≡, at both variances. ((universal) at ≡ is a theorem of K₀, so K₂ with it or without it is the same kernel. Since then (universal) at → and the variance v = − are theorems too, `descent-is-effectivity.md`, and the sheet has (effective) alone. K₂ as described here contains it and the derived symbols, so what is said of K₂ holds for the sheet.) K₀ is the common part. It contains the clause of (lift) and (unit) for arrows into a limit (sheet §6, ledger S113), which (C2) uses.*

## 0. Result

1. **The translation goes both ways, rule by rule** (§1), and the direction from K₁ to K₂ is by `universal-from-descent.md` (read).
2. **Soundness and Theorem R carry over without new proofs** (§2).
3. **Canonicity carries over, but not by translating the closed proof.** After going to K₁ and back, a term contains the derived terms where it had the rules of K₂, so the proof obtained is about another term. The repair is to run the gluing of K₁ over the syntax of K₂ (§3). No row has to be proved again.
4. **Naturality needs nothing.** (nat) is a rule of K₀ for every term, and a constant's own type is not changed by it.

## 1. Rule by rule

A rule here is an operation symbol: a fixed finite arity Δ_c and a type B_c, which may mention the earlier symbols. It has no computation rule besides the cells in B_c. So a translation is a term of type B_c over Δ_c, for each symbol c, and nothing else has to be preserved.

| Symbol | Its term in the other kernel | Status |
|---|---|---|
| **In K₂, for K₁'s symbols** | | |
| glue, at ≡ | the pushout of the total objects, (effective) | checked |
| glue, at → | L(e) over A ⊗ I by (effective), glued to F_B and F_C at the ends by the case ≡ | checked |
| γ_B, γ_C | the inverses of the invertible maps of (effective), composed with those of the case ≡ | checked |
| **the cell ζ**, at ≡ | the cell of the pushout | checked |
| **the cell ζ**, at → | the last clause of (effective), moved along γ. Without that clause there is no term here | checked |
| (DESC-maps), at ≡ and → | the theorem of `descent-comparison-form.md` §3 for the cylinder, and the case ≡. For the span at →, S_T is the cylinder glued along ≡, and Fib(F, F′) is a pullback of three such objects. The term is Inv of the map displayed in B_c, by two-out-of-three | checked |
| **In K₁, for K₂'s symbols** | | |
| (universal), at ≡ | not needed: it is a theorem of K₀, from last structures with source N ×_P X (`universality-from-last-structures.md`, read). It was (U1) of `universality-new-kernel.md` | checked |
| (universal), at → | the collage lemma, §5.1 there, with L(t) for the collage by (C2) | §5.1 checked; (C2) read in the present kernel (`reviews/c2-present-kernel-check-2026-12-23.md`). A shorter direct proof is `universal-from-descent.md`, read (`reviews/universal-from-descent-check-2026-12-23.md`) |
| (effective), the fibration structure and the ends | F := glue of (E₀, E₁, h). By (universal) L(tr_c) ≃ F over S, and L(h) ≃ L(tr_c) by ζ. A fibration structure moves along an equivalence over S. The ends are γ | read (W-1) |
| **(effective), tr_c ⇒ h invertible** | under L(h) ≃ F the arrows m(e, –) go to the lifts e → tr_c(e), followed by ζ. So the comparison is ζ_e, which is invertible | read (W-2) |

The case v = − of each line is its image under the duality that reverses cells of every dimension.

*Not circular.* In K₂ the case ≡ uses (effective) at → over ⊤, and the case → uses the case ≡. These are uses of the symbols of K₂, which are all given at once. In K₁, (universal) comes before (effective).

## 2. Soundness, Theorem R, and derivability

Regard K₁'s symbols as opaque definitions in K₂, with the terms of §1 as bodies. Theorem′ of `opaque-definitions.md` §4.5 (read) then says:
- every derivation of K₁ translates to K₂, by replacing each symbol by its body and moving the components of morphisms along the cells ϑ. *These moves are needed:* the type of a morphism depends on whether a term is a symbol or a composite, so plain replacement does not keep types;
- a judgment without descent symbols that is derivable in K₁ is derivable in K₂;
- every model of K₂ is a model of K₁.

The same with K₁ and K₂ exchanged. So the two have the same models and the same theorems over K₀. **Soundness of K₂ in C and in D is the soundness of K₁.** Theorem R holds in the same way: the value of a symbol is the value of its body, and (E), (I), (S) hold for every term.

## 3. Canonicity

**What does not work as it stands.** Let t be a closed term of type ℕ in K₂, and t₁ its translation. K₁ gives t₁ ≡ n for a numeral n. Translated back this is t₂₁ ≡ n, where t₂₁ has the term c° := (c)₂₁ in place of each symbol c. To conclude t ≡ n one needs t ≡ t₂₁. That is a replacement theorem through all rules, including signatures and objects.

**What works.** The proof of K₁ glues over a syntactic category. Let U₂ be that of K₂, and Gl₂ := C ↓ G over U₂.
1. *Gl₂ is a model of K₁.* U₂ satisfies the rules of K₁, by §1. The rows of the canonicity proof for descent (`canonicity-descent-and-image.md` §1, `canonicity-new-kernel-assembled.md` §15) ask of the syntactic part only that it satisfies (DESC) and (DESC-maps). The rows of K₀ do not mention descent.
2. *So Gl₂ is a model of K₂*, by §2, with a symbol c read as its term in K₁. The projection Gl₂ → U₂ sends this value to c° and not to c.
3. *Repair.* c and c° have the same type, and **the types of K₂'s symbols are properties**: (universal) is Inv of a map. (effective) is a fibration structure on a given map, then Inv of two maps, then Inv of a cell, and each is a property given the earlier ones. So c° ≡ c, over the arity Δ_c. A value in Gl₂ can be moved along a cell of its syntactic part. Move the value of c along c° ≡ c, the symbols in their order, since B_c mentions earlier ones, and with the components of morphisms moved along the same cells (Theorem′ of `opaque-definitions.md` §4.5). The cell c° ≡ c is a term of K₂, by (eqv) and, for the fibration structure, `fibrations-by-lifts.md` §2. Each move is a cell over Δ_c, so it is natural in the arguments. Now the projection sends it to c.
4. *Open terms.* The span translation needs a transition cell for each symbol. Its type is a property, so there is one (O8, as for (img)). Lemma P_𝒞 needs a clause for each symbol, and none is new: atoms of type Inv as for (img), the maps given by Inv through (eqv), and the lifts of (effective) through the clause for legs.
5. *Clashes.* A symbol without computation rule adds no pair to the clash list.

So the interpretation of K₂ in Gl₂ is a section of the projection, and canonicity is read off as for K₁: t ≡ n in K₂. The numeral is the same as K₁'s for t₁, since both are the value of t in C. ∎

*In the other direction* step 3 would need (DESC)'s type to be a property. It is unique only up to an equivalence of objects, so the argument is more delicate. It is not needed.

## 4. What this leaves

| Item | Owner |
|---|---|
| `universal-from-descent.md`, with its Lemma 2, which (C2) needs too | reader requested from the coordinator |
| A reading of §3 | done, "Build comparison cells for closed binders": it holds, and its remarks are written in (`reviews/descent-forms-translation-step3-check-2026-12-23.md`) |
| A reading of the lines "argued here" in §1 | done, "Review the conservativity reduction proof": both hold, with W-1 (cite Lemma 1's first step for L(h) ≃ L(tr_c)) and W-2 (the comparison is ζ_e), and R-1 for §3 (`reviews/descent-forms-translation-argued-lines-check-2026-12-23.md`) |
| The form on the sheet, after the rule for cells between structures and Fib(X) | "Make the kernel uniform in CaTT style" |
