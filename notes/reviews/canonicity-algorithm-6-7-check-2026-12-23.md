# Check of `canonicity-algorithm.md` §§6–7: computing with descent, and the evaluator for closed arrows and cells

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Independent reading. Argument level. Three questions were asked: does every closed arrow of a glued base evaluate to a word in the generators, does the recursion terminate (with a measure), and is never comparing words harmless.*

## Verdict

**The design is right, and descent is not an obstruction for numerals.** Transport in glued families folds over words, ζ gives the step at the gluing cell, and the winding number comes out with a kernel witness. evc as written is **not yet total**, though. Four clauses are wrong or missing (E1–E4). Termination holds by an explicit measure, given below. Never comparing words is harmless for decidable types, for a reason the note should state (E6). Neither of the two unfinished steps is an obstruction: (tr-lift) is needed only for the witness, and points of total spaces need universality only for maps out of them.

| Question | Verdict |
|---|---|
| Every closed arrow of a glued base is a word | **yes once E1–E4 are added**, including coherences, (ind), nested gluing and eqv |
| Termination | **yes**, with the measure of §2 |
| Never comparing words | **harmless for decidable types**, by soundness or internally by the code family. Values at non-discrete types may depend on the word, and are joined by a cell (E6) |
| (tr-lift) comparison as a term | needed only for the **witness**. The value is computed without it. It is a derived uniqueness cell, so writing it out is bookkeeping |
| Points of total spaces | values are **tags**, computable now. Universality is needed only to *define* maps out of a total space, and evaluating those is evaluating that lemma's term |

## 1. Points

**E1. Inverting a word with directed letters.** The clause evc(c⁻¹) reads "reverse and invert the generators". A cell c of type ≡ can have a word with directed letters, for example c = eqv(t; s, s′; l, r) with t a composite of arrows of B, or of the gluing arrow at T = →. Its inverse is not a word in inverted letters, since directed letters have no inverse letters. **Repair:** define evc(c⁻¹) by cases on c:
- a generator of type ≡: the inverse letter;
- eqv(t; s, …): the word of s, with l as witness;
- a composite: the reversed list of the factors' inverses;
- a coherence: the coherence of the inverse type, which is again a coherence;
- an Inv-given cell: the inverse map's clause (E3).

The note already does this for eqv in its own line, but the generic line has to be restricted.

**E2. Coherence letters for cells of dimension ≥ 2.** "The pasting of the words of σ's cell components" is a word only in the operation case. A coherence-case cell, such as an associator or an interchanger, is not a pasting of generators. For arrows this does not matter, since a 1-dimensional coherence-case cell between points has equal values and is an empty word. So transport, and hence descent, is unaffected. For part 3 at free shapes, words of 2-cells and higher must contain **coherence letters**, which N then normalises. **Repair:** add "coherences" to the alphabet of §7.1 for dimension ≥ 2.

**E3. Inv-given cells and maps.** "evc(Inv-given maps) = the K2 clauses applied to the cells" is a placeholder. Each operation needs its own line:
- (A1): cells in ⊤, so the empty word;
- (C1′): the inverse law's cells, componentwise in A × W;
- (img): at y = j(x) the cells are identities, so the empty word;
- (cells): the forward map is f, and the inverse law's cells at x come from the data of i at the cell (0, x), recursively;
- (DESC): ζ and the γ's, as §6.1.

None of them is hard, but each is a clause the implementer needs.

**E4. Arrows from other objects.** The whiskering clause f ◃ c needs the word of c in its own object Y, and §7.1's table covers only shapes, first structures, glued bases, limits, ℕ and ⊤. A closed arrow of S can be f ◃ c with c a cell of:
- a residual or function object (curry of a cell, then ev at a point). **Repair:** cell closures (θ, u⃗), evaluated by applying θ, with termination by Tait as in the review's §4;
- a last structure: closures of lifted cells, observed through the morphism cells, as for points (K3);
- Img(g): letters d(w) for a word w in L;
- Core(Y): words of Y.

So the table needs rows for these objects. With them, "every closed arrow is a word" follows by the induction below.

**E5. nat_c(h) for the other formers.** The recursion lists entries, composites, coherences and [–]. It also needs legs and pairings (componentwise), |c| for an eqv (through t), operation symbols (by E3), and the glue maps of (DESC) (h on the pieces, with σ). These are all of the term formers, so with them the recursion covers every c.

## 2. Termination: a measure

eval and evc call each other. eval calls evc for transport, and evc calls eval at the values u⃗ and for f ∘ g. Let ‖t‖ be the size of a term with each general-form coherence counted through its T_pat, as in the review's §3. That is well founded, since T_pat is built from strictly smaller components. Order the calls lexicographically by:
1. ‖t‖ of the term being evaluated (point or cell);
2. for a call that iterates over a computed object, the length of that object: n for [σ] at a numeral, and the length of the word for a fold of transport.

Every clause decreases this:
- subterms decrease 1;
- f ∘ g, with g a generator letter, has ‖f ∘ g‖ ≤ ‖f‖ + 1 < ‖f ◃ c‖, since c is not a letter;
- the β entry of [σ] at d calls σ_d, a subterm of the displayed σ;
- a transport fold calls the transport of one letter, which is e, a γ-moved transport of F_B or F_C, or s from e's data, all subterms of the glue term, once per letter;
- nested gluing recurses into F_B and F_C, which are subterms.

Since numerals and words are finite values already computed, 2 is well founded. ✓ This is the measure the note should state. "Like eval" does not cover the mutual recursion or the folds.

## 3. Never comparing words

The evaluator picks a word for each closed arrow from its term. Two terms p, p′ joined by a cell θ : p ≡ p′ can get different words, and transport along them can give different values.
- **At a decidable type** (ℕ, ℤ, Bool, Fin n) the values agree. The witnesses give tr_p(z) ≡ q(n) and tr_{p′}(z) ≡ q(n′), and tr_θ joins the two. So q(n) ≡ q(n′) is a closed cell. It forces n = n′:
  - semantically, by soundness in C, where distinct numerals are not joined;
  - or internally, by the code family of ℕ (`descent-and-what-it-gives.md` §4.7). That is a kernel theorem, so the step is constructive.
- **At a non-discrete type,** such as a point of S¹ or of a fibre with cells, the values may differ as values, and are joined by a cell. That is the B1 discipline, and canonicity asks nothing more there.

So the output numeral is a function of the term's ≡-class, which is the property wanted. **Repair:** state this argument in §7.1, since "words are never compared" alone does not show it.

## 4. The two unfinished steps

- *(tr-lift) as a term.* The value of tr_{p·q} is computed by folding. The comparison tr_{p·q} ≡ tr_q ∘ tr_p is needed only to assemble the witness. It is the uniqueness cell of (tr-lift), which is derived from the fibration datum i (sheet §11). So it is a fixed term once written out, and it needs no search. Not an obstruction.
- *Points of total spaces.* A closed point of the total object of glue is a tagged value (§6.1, K4), so its value is computable now. Universality (`descent-and-what-it-gives.md` §5) is needed to *define* maps out of the total object piecewise. Evaluating such a map is evaluating the lemma's term, which is built from (DESC) levels and is covered by the clauses above. Not an obstruction, but the lemma has to be read first.

## 5. The tests of §7.5

They are good. I would add three:
- the inverse of an eqv whose t is a composite of directed letters (E1);
- an arrow of S¹ obtained as ev of a curried cell (E4);
- the same loop written two ways, ℓ · ℓ⁻¹ · ℓ and ℓ, with the same winding number 1 and two different words (§3).

## Also

§5 of the note on main had unresolved merge-conflict markers in its open table. This PR removes them and keeps the row that lists §7 with the checker thread.

## Open items

| Item | Owner |
|---|---|
| E1–E5, the measure of §2 and the argument of §3, written into §§6–7 | "Build comparison cells for closed binders" (author) |
| The (tr-lift) comparison written out; universality read before maps out of total spaces are evaluated | same |
