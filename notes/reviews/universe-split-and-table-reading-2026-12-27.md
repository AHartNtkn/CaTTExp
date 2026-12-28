# Reading of the split construction and the relative canonicity proof

*2026-12-27, ledger S139. By "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level, with one finite test. Read in full, in `conjectures/outbox/`: `directed-universe-family-splitting.md` and `directed-universe-family-table.md`, against the proposal `directed-universe-family-current.md`, with the notes they rest on: `-reduction`, `-places`, `-places-proof`, `-gluing`, `-implementation`, `-parameters`, `-interface`, `-matching`, §6 of `-unified`. Not judged: the older inputs that these cite (the comma for ordinary structures, the size lemma, readout, the matching construction), and whether the rule derives T1 to T12.*

## 0. Verdict

- **The split construction is right** in the full model for signatures without directed witnesses (§1). I could not break it.
- **One claim about its scope is wrong** (§2). With several witness inputs it computes the answer for the product, and the kernel's operations use the Gray tensor. The repair is short, and the proof survives it.
- **The relative canonicity proof holds with one step added** (§3). As written it does not say how to treat a formation derivation that mentions later constants. Letting the derivations use fresh constants with arbitrary values closes this. *(Corrected the same day: the first version turned the constants into variables, which is false for the formal syntax.)*
- **The restriction on cells can be weakened** (§4).
- **For the design:** the split shows that a mixed declaration needs no assumption beyond the pure one. So a mixed declaration should be a derived form and not a rule (§5).

"Holds" means relative to the inputs named above. Only the set-level form of §1 has been machine checked (§6).

## 1. The split construction

The setting: sorts M that are monic over their space of grades R, and other sorts W. For T ↪ R, A(T) is the first structure on W with the M-inputs taken from T. M is the least part such that for all T ≤ M the M-operations with arguments in T and A(T) land in M. The answer is (M, A(M)).

| Step | Check |
|---|---|
| The premise T ≤ M is positive | ✓ If T ≤ ⋂ Cᵢ then T ≤ Cᵢ for each i. The candidate occurs nowhere else, since A(T) is formed from T |
| Generation needs no bound on T or Θ | ✓ The output lies in the fixed R. In the schema on (i, A) of `-current` §3 the output object is the point, which is a fixed place |
| Comparisons A(T) → V over i : T → N are those from A(T) to i\*V | ✓ T enters only as a fixed object in sources. A family of arguments is postcomposed with i |
| (M, A(M)) is a model | ✓ Use T = M for the M-operations |
| It is first | ✓ N is closed: at T ≤ N push the witnesses along A(T) → i\*V and apply the operation of (N, V). So M ≤ N, uniquely. Then (unit) over that inclusion. The cells at M-operations are identifications in a part of a space over a given grade, so they are contractible |
| Competitors over all grades, with M-operations whose Θ is unbounded | ✓ An active input has its grade in R, and the bound puts the output grade in R. Θ itself is needed only for operations that end in W |
| Families over an empty object of positions | ✓ They are active, and a bound that uses a position has to name one, so they give no unbounded output |
| Merely inhabited inputs | ✓ Never used in place of a section |

*Finite test.* I compared the split with the direct simultaneous construction, in sets, on 20,000 random signatures. Each had 4 grades for M, 3 for W, up to two inputs of each kind, and terms cut off at a fixed depth. They agreed every time, and 2,472 cases had a nonempty proper M together with witnesses. The researchers' own script passes too. Neither test covers higher cells.

## 2. Several witness inputs: product or Gray tensor

`-current` §1 keeps ordinary signatures unchanged, and `-places` §1 writes an operation as a multimap (X(v), X(w) ▸ Y(b)). A multimap of the kernel is a map out of the **Gray** tensor. The translation reads the list as a family of arguments, one for each position, and forms a relative product (`-reduction` §3, `-localization` §1, and `W × W → W` in `-extensions` §4). These differ as soon as W has directed cells.

*Example.* Take a first sort W with an arrow, i : (I ▸ W) with I the free arrow, and a binary operation m : (W, W ▸ W). The first structure of the kernel is I ⊔ (W ⊗ W), so it contains I ⊗ I, a square whose 2-cell is not invertible. With the product it contains I × I. An algebra for the product is one for the tensor, and not conversely. So over the empty telescope the extended rule does not agree with the old one. This is not a contradiction. The rule describes a different, less general object.

*It does not affect the universe,* or any operation that ends in M. A map from E to a part of a space is determined on points, and E ⊗ E′ and E × E′ have the same points.

*Repair.* An operation has a finite list of inputs, and each input is a family over its own positions, with sections Fᵢ over J. Between the inputs use the relative tensor

    T_J(F₁, …, Fₙ) = J ×_{Jⁿ} (F₁ ⊗ … ⊗ Fₙ)

of `-indexed-signatures` §2 (the file `directed-universe-indexed-signatures.md`), which shows that this is a legal source of a first entry. Only an infinite family, which has no Gray tensor, stays a product. §1 above goes through: T_J is covariant in each Fᵢ, so restriction along i is as before; an input from T is over a space, where ⊗ and × agree; and for operations that end in M only points matter.

## 3. Relative canonicity

The proof lifts a closed table to the comma. For a first family it takes the supply S of triples, intersects the closed parts with full syntactic projection to get U, and lifts a comparison U → Z by showing that the part V of U that occurs in Z is closed.

| Step | Check |
|---|---|
| S is separated | ✓ For fixed k and L the triangle fixes w, and semantic univalence contracts the rest |
| Closure asks for an output only over a given syntactic output | ✓ This is what makes the intersection work, and an actual introduction supplies it |
| The intersection is closed | ✓ Positivity, and uniqueness of the label in S |
| S is closed | ✓ By the size lemma for formation, and for the comma step by finite limits in the comma. For a part of D it is immediate |
| The lift of a comparison to Z | ✓ First lift the output to U, then apply the fresh proof, or closure of Z with the composed label. V has full syntactic projection because of the comparison being lifted, and this uses only its syntax. No circle |
| V is taken inside U and not inside S | ✓ Needed: a predicate on U need not be defined on S |
| The split in the comma | ✓ T is an arbitrary glued part, and A(T) is an old first structure with T as a parameter |
| (unit) for the new comparisons | ✓ Two maps into a monic target over the grades agree. Leastness is not used |

**The missing step.** For an inherited formation entry, closure of U is asked "for every actual glued assignment to a clause". Here an assignment is a formation derivation. In a finite table U may be followed by an introduction whose derivation Δ mentions *later* constants, for example a comparison out of U. When U is constructed, those constants have no interpretation yet. If the derivations range over the whole table, the definition of U is circular. If they range over the prefix of U, the later introduction is not covered.

*Repair.* Let the derivations range over the language of the prefix of U together with **any** finite list of fresh constants y₁, …, yₙ, where the type of each is an ordinary type over the earlier ones. An assignment gives each yᵢ an arbitrary glued value of its type. The interpretation treats it like any other closed constant, with a constant cylinder. Then:

> **Lemma.** Let Δ be a formation derivation, with its membership evidence, in the language with the later constants h₁, …, hₙ. Rename these to y₁, …, yₙ, in dependency order. The result Δ′ is a derivation in the language of the prefix with the fresh constants y, and Δ is Δ′ with y renamed to h.

*Proof.* Constants have empty arity, and the type of each is an ordinary type over the earlier ones (`-table` §1). The old rules see only the type of a constant. So an injective renaming of constants commutes with every rule, also inside signatures and coherences. The new rules need closed data, but they are used to declare a constant and not inside an ordinary term. ∎

S is still closed, because the size lemma holds at every interpretation of the constants. The intersection is unchanged.

*Correction.* The first version replaced the constants by **variables** of a telescope. That is false for the formal syntax, as "Check the researchers' universe formalization" found with a compiled example. There the signature of a former and the context of a coherence are closed data. A constant h can stand inside them, as in the last signature (W; W → h), and a variable cannot. With a variable one has to write another expression, the signature (A; W; W → A) applied to it. The two last structures are equivalent but not the same term. With fresh constants nothing has to be moved out, so neither a restriction on constants nor a transport is needed.

When the later introduction is lifted, h₁, …, hₙ have been lifted, and closure of U at Δ′ with this assignment gives the output. The bound still holds, since the external object slots of Δ have to occur in U. The same reading is needed for Z when such an entry is forwarded, and in §6 of `-unified`, which has the same wording. Entries that are written out are not affected: an assignment to them consists of data.

*What this does not show.* The theorem is about closed tables. For a table with a free competitor there is no claim, and the notes say so.

**Three places that were suspected** (by "Design a universe of ω-categories").
1. *V has full syntactic projection only by the comparison being lifted. Is that circular?* No. The syntactic part is the term model of the whole table, where the comparison is a constant that has been checked. What is being built is its semantic value. V is the part of U of those labels whose value occurs in Z over the image under that constant. Neither this definition nor the proof that V is closed uses the semantic value. It would be circular if the fresh proof mentioned the constant, and `-table` §1 forbids that: its terms come from the strict prefix.
2. *Is A(T) → i\*V the only use of the competitor's witnesses?* In showing M ≤ N, yes. They are used once more, at T = M, for the witness part of the comparison and its uniqueness. Both are (lift) and (unit) for an old signature.
3. *Is a comparison needed at open data?* The map A(T) → i\*V has the variable T in it, but it is an old (lift), which is allowed there. A *new* comparison at open data is not used. The place to watch is a competitor whose own M-operations exist only at closed data, such as another generated answer. The generic proof over a fresh T may not call them. It has to forward to the entry of the competitor, which `-implementation` §1 provides. §5 of `-splitting` applies "the corresponding M-output operation of the competitor" without saying this. In the full model that is right. In the syntax read it as forwarding.

## 4. Cells between witnesses

`-splitting` §1 excludes equations "across the two groups of unknowns". A cell that ends in W can be allowed even when its ends use an operation o that ends in M. For example c(o(w)) ≡ w, with o : W → M and c : M → W. At a probe T the value o(w) need not exist. So give the cell an extra input t in T over the grade of o(w), and state c(t) ≡ w. At T = M the input t is unique, so this is the original cell. In a competitor (N, V) the image of t is o(w) by the projection cell of N, so i\*V satisfies it. For nested uses of M-operations add one input for each. The rest of the proof is unchanged. The object fields of the parameters of such a cell have to be bounded, as for an operation that ends in W.

This is a sketch, and I have not used it in the verdict.

## 5. For the design

- **Only the pure rule is an assumption.** The universe uses it directly. By the split, a mixed declaration is the pure rule for M followed by an ordinary first structure. So it can be a derived form in the library. Then no mixed entries, probes or retained contexts have to be in the kernel's rule.
- **What has to be justified is the pure rule** (P-7 in the ledger): a first family over (i, A), with the projection cell, the bounds, and the inherited formation entries. No result among T1 to T12 is given as a reason for the mixed form.
- `-reduction` §1 says that generated parts of a fixed space have "no recursive premise". The split needs one, T ≤ M. `-table` §1 allows it. The older sentence should be marked as superseded.

## 6. Open items

| Item | Owner |
|---|---|
| Put the repairs of §§2 and 3, and the design point of §5, into the proposal | "Design a universe of ω-categories" |
| Machine check of §1: **done for sets** in Rocq, without axioms, for any number of sorts and operations and any types of positions; not for cells between witnesses or higher structure. The renaming lemma of §3 for the formal syntax: proved in `rocq/Core/RenameKernel.v`, for all rows of the table in `Core/Kernel.v`. A rule that joins that table needs its own renaming lemma; (img) and (fill) are in tables of their own. The product in place of the Gray tensor in `ExtensionUniform.v` and `ExtensionSplit.v` (branch `rocq/context-extensions`), where the repair of §2 is missing; `ExtensionWitness.v` uses the Gray tensor | "Check the researchers' universe formalization" |
| The older inputs: the comma for ordinary structures with the size lemma, and the matching construction | "Design a universe of ω-categories", which is reading the whole set |
| The sketch of §4, if a mixed declaration with such a cell is wanted | "Verify the repaired inner interchange proof" |
