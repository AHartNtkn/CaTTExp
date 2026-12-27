# Families as maps to ⋆: descent and the universe as two cases of old rules

*2026-12-27, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read**. It answers the question left in `universe-as-last-family.md` §9: can descent (assumption 11) and the rule for the universe be one? Nothing in the sheet is changed by this note.*

> **Read:** `reviews/families-as-maps-to-the-sort-check-2026-12-27.md`. It holds, with these corrections.
> - *§2.* It is also needed that every target is a carrier itself, and that cells stand in an end gap (M-1). (unit) at ⋆ uses (DESC-maps) at ≡ too (M-2). (nat) must not be read at the target ⋆ without a condition (M-3).
> - *§4.* The place has to show its evidence, S with S ≡ F_b, as (lift) does. Otherwise the clause is circular. Then the case of contravariant families is derived, since the fibre of El⁻ at c is El_c.
> - *§5.* The text of assumption 4 changes. "Ten in place of eleven" is a way to count.
>
> **Continued** in `structures-over-the-sort.md`, where ⋆ may also be the base of a carrier. There the universe is a first structure, and §§3–4 here are not needed.

## 0. Outcome

> **Let ⋆ stand as the target of a multimap: write F : (B ▸ ⋆) for a family over B. Then descent is (lift) for first structures, at the target ⋆. The universe is a last structure with an entry whose target is ⋆.**

So the two are not one rule. They are the two halves of one permission, "⋆ may be a target", in the two rules we have.

1. *Descent:* a structure of a pushout or a cylinder on ⋆ gives a family over it (§2).
2. *Universe:* U := ∀(X; El : (X ▸ ⋆) small) (§3). "A family" is no longer a new kind of entry. It is a last entry with a new target.
3. *Totals:* the third clause of "small" becomes the second (§4).

What does not go away: the judgment "small", and the generic point in it. A last structure with target ⋆ and no bound would contain a code for itself.

## 1. The reading

All of this is notation for what the sheet has.

| Written | Means |
|---|---|
| F : (B ▸ ⋆) | F : Fib(B), covariant, at the side ◁ |
| r : F → G | a map of the total objects over B. It need not preserve lifts |
| e : F ≡ G | the same with an inverse |
| f ; F, for f : A → B | the pullback f\*F |
| F at b : ⊤ → B | the fibre, an object, so a map (▸ ⋆) |

⋆ is a target only. It is never a source, so there are no variables of type ⋆ → ⋆. A cell r : F → G stands in the gap after all of B, since F is a family at ◁. The families at ▷ are a second reading, with cells in the gap before B.

## 2. Descent is (lift) at the target ⋆

(lift) for a first signature Δ reads: σ : Δ[A] ⟹ [σ] : υ → σ. Put ⋆ for A. An entry d : (S⃗ ▸ X) then asks for a family over S⃗, and this makes sense only if no carrier stands in S⃗. So Δ is a signature **without carriers in the sources**, that is, a finite lax or pseudo colimit of objects over Γ.

- **Pushout,** Δ = (X; b : B → X; c : C → X; j ; b ≡ k ; c). A structure on ⋆ is F_B, F_C and h : j\*F_B ≡ k\*F_C. The conclusion is a family over B ⊔_A C with its restrictions. *This is (effective) at ≡.*
- **Cylinder,** (arrow) at j = 0: p, q : (A ▸ ⋆) and r : p → q in the gap after A ⟹ [p, q, r] : (A, I ▸ ⋆), with e₀, e₁ for the ends and eᵢ for the arrow. *This is (effective) at →.* "**Any** map h" is not a special feature of descent. It says that arrows between maps to ⋆ are what §1 says they are. The cell eᵢ, that transport along I is h, is a theorem on the sheet, and here it is part of the rule.
- **All finite indices.** Every Δ of this kind is reached by these two, by `descent-finite-colimits.md`.

(unit) at the target ⋆ says that a family over the glued base is the glue of its restrictions. That is (universal), which is derived.

*The case j ≥ 1 of (arrow)* does not apply as written. There the new cell stands in the gap before I, and a cell between families at ◁ stands after it. The statement with the cell after I is (DESC-maps) at →: a map over A ⊗ I is a map at each end and a comparison p ; t[i] → s[i] ; q. It is derived.

*What stops at ⋆.* For a signature with a carrier in a source there is no such rule, and there must not be. The image Im(a) has the entry pr₁ ≡ pr₂ over X ×_H X. A family over the image of B → ⊤ is not a family over B with its two pullbacks identified, without higher conditions. Recursion with an operation, F(n+1) := T(F(n)) for T covariant, is not lost: it is a first signature with a carrier over ℕ.

## 3. The universe is a last structure with target ⋆

A last entry is (K⃗, X, K⃗′ ▸ F). Allow ⋆ for F:
```
U := ∀(X;  El : (X ▸ ⋆),  small)
```
The text of §6 then gives the rules without change:
- *structure:* an object B with F : (B ▸ ⋆) small;
- *morphism:* h : B → B′ with h_e : F ≡ h ; F′. So the square of total objects is a pullback, by the meaning of ≡ in §1;
- *(lift), (unit), (unit-β):* those of the design.

*Reason that such an entry is last:* the sheet asks that it can be glued over colimits. For target ⋆ this is descent. So **descent is the reason why the universe is a last structure**, and it has to come first.

*More entries with target ⋆.* ∀(X; F, G : (X ▸ ⋆) small; r : F → G) is the object of maps, [I, U]. ∀(X; F : (K, X ▸ ⋆) small) is K\U. All of them can be built from U, so the rule for U alone is enough.

*What the arrows of U are.* A map (A, I ▸ U) is a small F : (A, I ▸ ⋆), so p, q and any r : p → q, by §2. This is directed univalence, in one line.

## 4. Totals

The total of F : (B ▸ ⋆) is the object of its elements:
```
∫F  =  ∀(W;  b : W → B;  s : ⊤ → b ; F)            s a cell between maps (W ▸ ⋆), so a section of b*F
```
Its places are B and F. Let a *place* hold an object or a family, and call a family F : (B ▸ ⋆) small if it is so at a generic point of B. Then the clause

> U_X(Φ) is small if everything over Γ in a place of Φ is small

covers totals, and the third clause of the design goes. The size lemma for places that hold families needs the regularity of κ: a small sum of small objects is small. That is where it was used before.

*Is this only a change of words?* As mathematics, yes. ∫F is E, the object that F is notation for. As a definition of "small" it has one clause less, and it says why totals belong there: a family is one of the things that a signature can mention. An object El or U stands in no place of ∫(f ; El), because El is not mentioned as an object but as a family, with fibre El_{f(b)} at b.

*Contravariant families.* A place may hold a family of either variance. This gives the totals of contravariant families too, which Kan extensions need (`universe-as-last-family.md` §8).

*Check against U : U.* ∫El has the place U, by its base, so it is not small. ∀(X; El small) is not a signature of sheet §6, so U is refused as before.

*Check against many parallel arrows.* A map E → I with small fibres that is not a family is not of the form (I ▸ ⋆), so ∫ does not apply.

## 5. What it means for the list of assumptions

| Now | With ⋆ as a target |
|---|---|
| 4. first structures | first structures, tested against objects **and ⋆** |
| 5. last structures | last structures, with targets objects **and ⋆, if small** |
| 11. descent | a case of 4 |
| (a universe, not adopted) | a case of 5 |

*For it.* The two assumptions that speak about families get the same reason: *objects form something that one can map into.* The words "with any map h between them" in descent, and pullback squares for U, need no explanation of their own.

*Against it.* It does not remove a rule from the sheet. The notation of §1 unfolds to the terms of (effective), and these still have to be written somewhere: that G_∼(h) is a family, and that its restrictions are the given ones. And Fib(B) stays a definition with seven entries. If (B ▸ ⋆) were a judgment of its own and not notation, one would need a rule that turns a fibration into such a map, for every B. That is the rule of the design again, without the bound.

## 6. Open

| | Owner |
|---|---|
| An attack on §§2–4, above all §4: does a family in a place hide a large object? | "Check kernel derivations and decidability" |
| Whether the sheet should present descent in this way | "Design a universe of ω-categories", after the reading |
