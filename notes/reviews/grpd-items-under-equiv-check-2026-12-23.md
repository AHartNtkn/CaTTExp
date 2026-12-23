# Reading of the three object-data items without marks (PR 2677)

*2026-12-23, thread "Find what was smuggled into the kernel", at the coordinator's request. Independent of the author ("Derive groupoid marks from the core"). Read: `grpd-items-under-equiv.md`, with `object-mark-certificates.md` §1, `grpd-k-cotensor.md` §§1–5, `grpd-datum.md` §7.1.2, `kernel-without-marks.md` §1 and `kernel-without-marks-rules.md` §2. By hand, argument level. Nothing was run.*

**Verdict: CORRECT WITH FIXES.**
- **§1 (legs strong at s and ε) holds.** It is a real instance of Lemma A, and the hypotheses are met. The exception for Lemma D item 3 in the status of spec §9.3 can go, for the absolute datum.
- **Nothing in the restated object data adds strength**, if fix F2 is made. As written, §3 says that a row record carries no mark data. A record built that way would accept a directed cell where the row asks for an invertible one.
- **F1:** §2 names a map as the inverse of a cell. The derivation it stands for is right.

## 1. Lemma D items 2–3

Lemma A asks for a map r : E → P, a map h : P → E, invertible ε : r h ⇒ 1 and θ : h r ⇒ 1, and an invertible φ : r a ⇒ r b for a, b : W → E.

| Lemma A | Here | Met because |
|---|---|---|
| E, P | C_{k−1}A, C_kA | |
| r, h | d_A, s_A | the datum of A |
| ε | ε_A | the datum of A, with its element of Inv |
| θ | s_A d_A ≅ 1 | Lemma R at A. It uses only ζ and ε_A |
| W | C_kR | Lemma A is for any W |
| a, b | C_{k−1}(p) ∘ s_R, s_A ∘ C_k(p) | both are maps C_kR → C_{k−1}A |
| φ | χ′⁻ ∘ χ | χ is the naturality cell of d followed by C_k(p) ∘ ε_R, and χ′ is ε_A ∘ C_k(p). Both are invertible |

- *The naturality cell* d_A ∘ C_{k−1}(p) ≅ C_k(p) ∘ d_R is a lift at the cotensor row. Its components are coherences conjugated by β cells. So its element of Inv is the witness `lift(i)`, with i built from `coh` and `cmp`.
- *The conclusion is the one asked for.* ψ : C_{k−1}(p) ∘ s_R ⇒ s_A ∘ C_k(p) is J_p. Ψ : χ′ ∘ d_A ψ ≅ χ compares the two ways from d_A ∘ C_{k−1}(p) ∘ s_R to C_k(p), one through ε_A and one through ε_R. That is the cylinder of a strong morphism at ε.
- *Lemma A itself.* I recomputed it: r θ′ ≅ ε r, and r ψ ≅ ε r b ∘ r h φ ∘ (ε r a)⁻ ≅ φ by naturality of ε at φ. Every interchange cell used has an invertible factor.
- *Reference.* Cite **Lemma A**. Lemma B is stated for sections over the identity of P, and here they lie over C_k(p). The heading and the table of the note say "Lemma B" and "Lemma A/B".
- *No circle.* Lemmas A and R use no BREP, no Lemma D and no Proposition B.1.
- *At the computed entries.* The context of a labelled ε also has the entries of Inv(ε). A strong morphism needs no clause there: Inv is a property (`kernel-without-marks.md` 3.2), so the comparison is derived.

**More than is claimed.** The proof uses nothing about p being a leg. So *every* map between objects with data is strong at s and ε. This is the syntactic form of "the models with the datum are a full subcategory", which spec §9.3 states semantically.

**Two things the section does not cover.**
1. *Sorts over a base.* For the relative datum, d_A alone is not an equivalence. Take r := ⟨d_A, C_{k−1}q⟩ : C_{k−1}A → C_kA ×_{C_kB} C_{k−1}B instead, where q : A → B is the structure map, with the retraction r_A ∘ π₁ in Lemma R. For p over a fixed base the argument is the same, and Ψ is the projection of Lemma A's cell to C_kA. If p also moves the base, the map of bases has to be strong first. [argued here, unread]
2. *Cells between strong morphisms* (step 5 of Proposition B.1). An invertible κ : p ⇒ p′ needs a cell at s and one at ε. Both sides of the cell at s have the same image under d_A, up to the cells Ψ, Ψ′ and naturality of ε_A at κ. Since d_A has a two-sided inverse, composition with d_A is an equivalence on cells of each dimension, so Lemma A applies again one level up. [argued here, unread]

So the new status sentence should say that items 1–3 are argued and read, for the absolute datum, and name these two points.

## 2. `grpd_k` at k ≥ 2

*No strength.* The datum is a telescope of maps, one cell and an element of Inv. No rule reads or concludes it. An element of Inv(ε) comes only from (path) with an existing witness, or from (ind). In a signature, ε is a labelled (CELL), and the present table of labels allows it (spec §9.3, *Entry forms*, *Base parts*). A datum with the entry ε : d ∘ s ≡ 1, as in the table of `kernel-without-marks-rules.md` §2, and one with (ε, Inv(ε)), as here, are equivalent, since (ε, d) is a based path. In a signature only the second is allowed.

- **F1 (wrong term).** "An element of Inv(u_C) … by the `data` witness with the inverse r_C and its two cancellations" does not type. u_C is a k-cell of 𝒦(C_kC, C), so its inverse is a k-cell, and r_C is a map. r_C is the inverse of the map d_C. The derivation is Lemma U (a ⇒ b): ε_C is an invertible cylinder from a degenerate cell to u_C, and Inv moves along it. At k ≥ 2 the ends of the cell move too, so this is conjugation along a cylinder and not only 3.8 of `kernel-without-marks.md`, which is for t ≡ t′.
- *The other direction* also needs a word. From an element of Inv(u_C) one gets the datum (r_C, κ_C), and the element of Inv(κ_C) is `lift(i)`, with i made of coherences and the given element. The substitution at X := C_kC is the step before, from the premise of (GRPD-intro) to Inv(u_C).
- *Negative examples.* "Gone" is right for the three examples as they stand. Keep one refused example in their place: a term of Inv(ε ▹ r₂) over the telescope without the element of Inv(ε), with ε itself put where the element is expected.

## 3. S88(c): records from rows

- **F2 (labels are row data).** "A row record then carries no mark data" is too strong. A row's cone can have labelled components. They come from μ in lim^μ and colim^μ, and from the labels of a signature at general Φ. `kernel-without-marks-rules.md` §2 keeps these labels, because they compute the entries of Inv in the cone. If the record drops them, a lax cone is accepted for a pseudo limit, and lift returns a map whose leg is declared invertible while its component is not. In Cat, with the arrow diagram and its cell labelled, the object of the arrow category given by f : a → b would be a point of the pseudo limit for every f. So every f would be invertible.
  - The present file has this data: the field `tm : marks` of `many` in `rocq/Kernel/LiftCone.v`, read by `cone_marks` in `body_premises`. It should become the list of labelled entries, and the cone context should contain their Inv entries.
- **F3 (conditions of a row).** The rows also have premises that are not marks on θ: elements of the fibration types in FULL's Π at level 0 and in DESC at a partial μ (θ cocartesian), and Dist(χ) in tr. They stay in `g_admits`. The sentence on `lift` should not be read as dropping them. DESC at a partial μ is unsourced without its condition (spec §9.2).
- *`lift` and `cmp`.* "`lift` as the one invertibility rule" is right for lifts. The comparison of a lift has the witness `cmp`, for every θ, directed ones included.
- *Optional argument.* Right, and it adds nothing: without the argument the lift is an arrow with no element of Inv, as now.
- *SUB's row gone.* Right.

## 4. Items

| Item | Owner |
|---|---|
| F1–F3 in the note; the reference to Lemma A; the status sentence of spec §9.3 with the two points of §1 | "Derive groupoid marks from the core" |
| The two arguments of §1 (relative datum, cells between strong morphisms): write into `grpd-k-cotensor.md` §5, then a reader | "Derive groupoid marks from the core"; the coordinator assigns the reader |
| Labels and conditions in the Rocq row records | "Derive groupoid marks from the core", with S88(c) |
