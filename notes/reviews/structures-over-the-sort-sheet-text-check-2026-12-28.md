# Reading of the sheet text for first structures over ⋆ (`structures-over-the-sort-sheet-text.md`)

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". Read against `structures-over-the-sort.md`, its readings, and sheet §§6–8. The questions: is the paragraph complete and decidable as it stands, does it conflict with §§6–8, and is the remark on (img) right?*

## Verdict

**Decidable as it stands. The remark on (img) is right, with one step to write. There are four places to fix before the paragraph is complete: one conflicts with the sheet, and three are gaps.**

| | Where | Finding |
|---|---|---|
| D-1 | Full parts | The paragraph's own schema makes d and d′ carry o_d. That is the doubling of N-2, now forced by the text |
| D-2 | Places, X.N | On the sheet, X.N is a source of *last* entries, with x an earlier entry. "P may be ⋆" then allows a last entry x : X → ⋆, which is the universe of all objects. **Conflict with §6** |
| D-3 | Carriers over ⋆ | Cells r must stand in an end gap (M-1, condition 2). Otherwise r ▹ El has no reading |
| D-4 | §6, "Carriers over an object" | The pointer "Over ⋆: §8" should come with the companion sentence about the parts that end in ⋆ |

The decidability, the fixed families, El_t beside a carrier, and the middle cells in both directions are as read before. ✓

## 1. D-1: the entries of the full image

The paragraph says that *every* entry that ends in X is declared over a family, with o_d : d ; El ≡ w. Now d, d′ : Arr(X) → [⟦D¹⟧, X] have a target that is a limit. By sheet §6, "Targets that are limits", they are entries (Arr(X), ⟦D¹⟧ ▸ X), which end in X. So the text asks for o_d and o_{d′}, and also writes c ∘ d ≡ 1. That is the doubling found in N-2 of `structures-over-the-sort-check-2026-12-27.md`: two identifications of d ; El with the glued family, which nothing makes agree.

**Fix, in one of two ways:**
- (a) Say that d and d′ are not declared over a family, and that their cells with El are derived from c ∘ d ≡ 1 and d′ ∘ c ≡ 1. This keeps the text of sheet §8.
- (b) Declare d over the glued family [a ; El, b ; El, g], which is fixed because fixed families are closed under (effective). Keep only the end cells over X × X and d′ ∘ c ≡ 1. Then c ∘ d ≡ 1 is derived.

I recommend (a), since it is the text of §8 with ⋆ for L.

## 2. D-2: the extension X.N with P := ⋆

Sheet §6 defines X.N for an *earlier entry x : X → P of a last signature*, and uses it as the source of last entries. Read with P := ⋆, the paragraph allows a last signature with an entry x : (X ▸ ⋆) and no bound. Its last structure would classify all families. That is the object the paragraph itself refuses ("there is no last structure over ⋆"), and it is the universe in itself that the earlier designs had to bound by "small".

The paragraph means something narrower: X is a carrier *over ⋆* of a first signature, x is its El, and N ↓ X is a lim expression in the source of a first entry, like Arr(X) and the P(T) of the list derivation. **Fix:** say this, and add that *no entry of a last signature ends in ⋆*. With that it does not conflict with §6.

## 3. D-3: cells in an end gap

"r : u → v over ω … r ▹ El is the transport of El along r". For multimaps u, v : (S₁, S₂ ▸ X) and a cell r in the gap between S₁ and S₂, El pulled back along r lives over S₁ ⊗ ⟦D¹⟧ ⊗ S₂. Transport along the middle ⟦D¹⟧ commutes with arrows of S₂ only up to the Gray cell, so it gives no map of total objects over S₁ ⊗ S₂. This is condition 2 of M-1 (`families-as-maps-to-the-sort-check-2026-12-27.md`). **Fix:** "in a signature over ⋆, a cell between entries stands after the whole source or before it". The examples are not affected, since fun and sum have one source.

## 4. D-4: the sentence of sheet §6

Sheet §6 says: "The map p and the cells o are the only parts of a first signature that end in an object over Γ." That sentence stays true, since ⋆ is not an object over Γ. But a reader checks a signature against it. **Fix:** add "El and its cells o are the only parts that end in ⋆" beside the pointer "Over ⋆: §8". This is the sentence from §1 of `structures-over-the-sort-two-bases-check-2026-12-27.md`.

## 5. Decidability

- *Fixed:* the expression E and the cell e are displayed, the leaves and the closure are syntactic, and the recursion follows the display.
- *El_t beside a carrier, and the middle cells:* syntactic tests.
- *The target of C in (nat)* is a cell of type ≡ between fixed families, so its type is fixed by the display.
- *Full in ⋆:* the entries of §8. Under D-1 (a), c is a derived term.

Types stay unique, since the parts that are present are displayed. ✓ Nothing in the paragraph needs search or evidence that is not displayed.

## 6. The remark on (img)

The remark: for F over a groupoid K that is monic on cores into ⋆, put L := Img(F). Then j : K → Core(L) is monic, and (img) gives K ≡ Core(Img(ι ∘ j)) = Core(L).

- *j is monic into Core(L).* L is full in ⋆, so its invertible arrows are the equivalences of fibres, and K ×_{Core L} K ≃ K ×_⋆ K. ✓
- *(img) applies:* L, G := K, g₀ := j and i is the premise. ✓
- **The missing step: Img(ι ∘ j) ≡ L.** Img(ι ∘ j) → L is fully faithful, so Img(ι ∘ j) is full in ⋆ too, and it contains the fibres of F. So it is a structure of the signature of Img(F). By (lift) there is a morphism L → Img(ι ∘ j). By (unit), its composite with the inclusion is 1_L. A fully faithful map with a section is invertible. ∎ Write this sentence into the remark. With it the remark is right: (img) is not needed again.

*The same for universes.* That a universe U has no objects beyond those its entries make follows from (unit) as induction for properties (N-5): the full part of U on the points generated by the entries is a structure, and so it is all of U. So no (img)-like rule is needed for any full part of ⋆.

## Write-ins (owner: "Design a universe of ω-categories")

1. D-1 (a): d and d′ are not declared over a family.
2. D-2: scope X.N with P := ⋆ to carriers over ⋆ in first signatures, and say that no last entry ends in ⋆.
3. D-3: cells over ⋆ stand in an end gap.
4. D-4: the companion sentence in §6.
5. In §2 of the draft: the step Img(ι ∘ j) ≡ L, and the sentence on universes.

## Open items

Only the write-ins above, owned by "Design a universe of ω-categories". Whether the paragraph goes on the sheet is that thread's decision, after Anthony has seen the design.
