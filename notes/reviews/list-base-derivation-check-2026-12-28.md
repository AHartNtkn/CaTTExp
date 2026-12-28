# Reading of "the list is derivable" (§5 of the canonicity reading for first structures over ⋆)

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Check canonicity of the closure rule". The text read is §5 of [its reading](structures-over-the-sort-canonicity-check-2026-12-27.md). There, the base (k : B; W : ⋆; v : W → D_k) is derived from the bases ⋆ and B and the middle ⋆. This is done through the universe T of values and the object P(T) of triples. Three places were asked about: (1) S⃗(P(T)) as a source, (2) w_d staying fixed, (3) unbased carriers. The background is §4 of [the two-bases check](structures-over-the-sort-two-bases-check-2026-12-27.md), where I found the list legal as a rule.*

## Verdict

**The derivation holds.** The Proposition and its proof are right: Y′ is the full part of Y with fibres in T, and morphisms over the list are morphisms over P. All three places pass. Each needs one sentence, and only the first needs one convention on the grammar. So the list need not be on the sheet. I agree with naming it as a derived former, for the reason given there: standard 14, together with the naturality clause of B-8.

## 1. S⃗(P(T)) as a source (question 1)

- **P(T) itself.** Its cell v : a ; El → k ; D goes *from* El into a fixed family. "Middle" in `structures-over-the-sort.md` §1 is written only in the other direction, r : a ; n → b ; El. The grammar is already used in this direction, though: Arr(X), in the source of d for full parts, has g : a ; El → b ; El, with El on the left. **Convention:** a middle cell may go either way between El and a fixed family. Covariance holds in both directions for the same reason, El ≡ h ; F. This is the generality offered at the end of §4 of the two-bases check. With it, P(T) is a lim expression in T, covariant along morphisms, and a legal source. ✓
- **Arr and [I, –] at P(T).** T is full, so the arrows of P(T) are the maps of triples. Arr(X) at a carrier over the list is read as [I, P(T)]. ✓
- **El_t beside a carrier (N-3).** At a point x = (k, a, v) of P(T), El_x is El_a with a the component in T. So El_x\P(T) is El_a beside the carrier T, through P, which is N-3. ✓
- **Core.** If Δ asks for a groupoid, the source is Core(P(T)), as §5 says. Core of a lim expression in the carrier is legal (sheet §8). ✓

So every source of N-1 to N-3 stays legal under X ↦ P(T), given the convention.

## 2. w_d stays fixed (question 2)

The substitution goes by recursion along Δ, in its order:
- a point t made from earlier entries becomes the term made from the δ of those entries;
- El_t becomes El_T at the T-component of δ(t), which is a leaf of N-1;
- p(t) becomes the k-component of δ(t), and a leaf t ; G with G over Γ stays one;
- **a cell entry r of Δ** becomes the unique cell of P over (ω, ω′, ω″), which exists because T is full. So r ▹ El, wherever it is used inside w_d, for example as the gluing map of a descent in E, becomes ω′. That is a term already given by the declaration of r.

No step brings the carrier T into a place, a base or a source of the expression E. So w_d at P(T) is fixed in the closure sense of §2 of the two-bases check, and (nat) applies. ✓ The proof also uses invariance at one more place: in "Y′ has the entries", w_d computed through Y and through P agree along the El-preserving map Y′ → P. That is the N-1 argument, which applies to every map that preserves El by ≡, not only to morphisms. ✓

## 3. Unbased carriers (question 3)

Give the carrier the base ⋆, with El := ⊤ and value ⊤ in each entry that ends in it.
- From the first structure (X, ⊤), a morphism to (Y, F) has ⊤ ≡ h ; F. So h lands in the full part of Y where F is contractible, and that part is closed under the entries.
- Between (X, ⊤) and (Y, ⊤), a morphism is h together with an equivalence ⊤ ≡ h ; ⊤ of families over X. The space of such equivalences is contractible, since ⊤ is terminal among families.

So the morphisms are those of the unbased signature, and nothing changes. ✓ If no entry ends in the carrier, ⊤ need not be in T, and nothing uses it.

*Several carriers.* Use one T with an op_d for every entry of every carrier with a W-part, and one P_X(T) for each carrier, with its own B and D. The proof is the same.

## 4. One remark, for the strength reading

§5 says that no strength is added. T closes under op_d at *all* arguments in S⃗(P(T)). For a source of the form El_a → X, those arguments are all maps El_a → P(T), which are more than the maps into the codes of a non-full Δ. The values stay within the same regular bound, by Theorem 2 of the strength reading with the same λ. So I expect the claim to hold. It is a statement about strength, so I leave it to "Verify the repaired inner interchange proof".

## Open items

- The convention of §1 (middle cells in both directions): to write in `structures-over-the-sort.md` §1, "Design a universe of ω-categories". That thread also decides whether the list goes on the sheet.
- The remark of §4: **answered** in `structures-over-the-sort-canonicity-check-2026-12-27.md` §5, *Consequences* ("Check canonicity of the closure rule").
