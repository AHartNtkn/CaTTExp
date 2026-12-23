# Check of coverings and Freudenthal without the lax square

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request (ledger S113). Read: `wanted-rows-second-batch.md` §5.1a with §§2, 3, 5.2–5.4; Lemmas G and G′ of `wanted-results.md` §3.2a; and what they use: `wanted-rows-derivations.md` §5, `descent-and-what-it-gives.md` §§3.1, 4.1, 4.10, 4.11. Argument level. I wrote `wanted-rows-derivations.md` §5, so for that part I only looked for squares.*

## 0. Verdict

**It holds, with one step to add (§2).** No step uses a comma projection over a base that is not a groupoid, and none builds a square from a directed 2-cell. The rules used are first, last, (eqv) and descent at ≡. **The two rows, and πₙ(Sⁿ), do not wait for S113.**

## 1. Where a square could enter

| Place | Finding |
|---|---|
| Lemma G | **Holds.** For X a groupoid X → [I, X] is an equivalence, so η : E → E ×_X [I, X] is one. α is its inverse, and u is a cell of type ≡, so it is not built from sides |
| Lemma G′ | **Holds.** Restriction to the pieces is the only thing done. The product S × Z → S is a map to a groupoid. For maps with further inputs, put the function object for Z |
| (DESC) at ≡ | Its bases S are groupoids by recursion into the core. By Lemma G the entries Fib(B), Fib(C) and the result Fib(S) hold no data beyond the maps |
| Encode–decode, Lemma 1, as used in §§4.1, 4.10 and in BAut(F) | It uses the free fibration W ↓ C. C is S¹, Q or B, always a groupoid, so W ↓ C ≃ W and Lemma G applies |
| BAut(F), steps 2 to 6 | The total objects are glued by Lemma G′. All X_n, T_n, E_n are groupoids, as F is one. The sequential colimit is a pseudo pushout of groupoids over ℕ, so G′ covers it |
| Lemma S | Splits ℕ, by §4.11. Its bases are groupoids |
| Fun(E′_t, E″_t) over T, sections, Q(a) in Lemma 6, Π_y in Proposition 3 | Last structures with one source of shape (F) over a groupoid. The fibration data that such an entry displays are those of Lemma G |
| Products such as X × P_N and A × X_{n+1} | Total objects of pulled-back families. A × – preserves pushouts because × has a function object, a last structure. (prod) is not used |
| Proposition 9, step 2 | λ is a section over S¹ of a family of paths. Take [S¹, S¹] to be the function object for × |
| (cells), (gen), (img) | Not used. Every "it is an equivalence on fibres, so it is one" is over a groupoid, where it is a locus with an entry of shape (F) |

**Levels of groupoids.** `trunc n` is stated on the sheet with cells of level n + 1. The proofs use paths: loops of an n-type form an (n−1)-type, and an n-type over an (n+1)-type is an (n+1)-type. For a groupoid the two agree without a square. Each of its cells of level ≥ 1 is of type ≡, and a cell p ≡ p′ between two points of a path object is the same as a cell between the two cells, by path induction one way and by the projection the other way. This needs no ⟦D²⟧ as a collapsed square. One sentence in §5.1a would help, since item 2 of §3.2a makes a reader ask.

## 2. The step to add: two meanings of "connected"

- §1 of the note says that X is connected when ‖x₀ ≡ x‖₋₁ over X is all of X (**merely**).
- §§3 and 5 say that X is n-connected when ‖X‖ₙ ≃ ⊤, so 0-connected is ‖X‖₀ ≃ ⊤ (**truncated**).

Theorem 4a uses the first meaning: "the locus contains x₀, and X is connected, so it is X". Lemma 6, Theorem 7 and the induced statement in Corollary 8 give it objects that are connected in the second meaning. Corollary 5a at n = 0 says that the two agree, but its proof is Theorem 4a at −1, which already needs the first meaning. **As written this is a circle.**

*Repair.* It is available without a classifier. By `descent-and-what-it-gives.md` §4.10, last part, which uses descent at ≡ only, for a groupoid X

    (|x| ≡ |x′|) in ‖X‖₀   ≃   ‖x ≡ x′‖₋₁.

So if ‖X‖₀ ≃ ⊤, then ‖x₀ ≡ x‖₋₁ holds for every x. *Conversely,* let ‖x₀ ≡ x‖₋₁ hold for every x, and let f : X → Z be a map to a set. Then f x ≡ f x₀ is a proposition, so it holds for every x, and ‖X‖₀ ≃ ⊤. ∎

With this sentence before Theorem 4a everything stands, and Corollary 5a at n = 0 is this statement.

## 3. The rest of §5.1a

- *Theorem 4a, families.* ✓ BAut(F) has the loops F ≅ F, monic in Core(Fun(F, F)), an n-type as F is one in every context. Path objects are n-types at (j, j), and B × B is connected in the first meaning, so B is an (n+1)-type. n = −1 is included: the loops are then propositions.
- *Sections and maps.* ✓ The composite T → Z → T is 1 by uniqueness of maps to an (n+1)-type.
- *Corollary 5a.* ✓ x₀ is fixed, and only y varies, so a pointed connected X is enough.
- *Corollary 8, the new argument.* ✓ The fibre of Ωg over p is the object of paths from (y₀, refl) to (y₀, p) in the fibre of g. The first end is fixed and is the base point, so Corollary 5a applies with y varying, in the context p. The fibre is m-connected by Proposition 3. For the k-th step m = 2n − k + 1 ≥ 1, so the condition m ≥ 0 holds.
- *Coverings.* ✓ To use Proposition 2 for ‖X‖₁, one also needs that E → ‖X‖₁ is connected iff η*E is. η*E → E is a pullback of the 1-connected map η, so by Proposition 3 it is 1-connected and induces an equivalence on ‖–‖₀. The loops of ‖X‖₁ are ‖ΩX‖₀ by Corollary 5a at n = 1.

## 4. Items

| Item | Owner |
|---|---|
| Add the statement of §2 before Theorem 4a, and the sentences on levels and on coverings | "Verify the repaired inner interchange proof", the author |
