# Second reading of `cells-of-structures.md` §5, from its uses

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request (S113). The first reading is `cells-of-structures-check-2026-12-23.md`. Here the squares that `wanted-results.md` §3.2a waits for are written with the rule exactly as stated, and each displayed type is compared with the type the rule asks for. Commas, free fibrations and Yoneda are not repeated (`../fibrations-from-cells.md`). By hand, argument level. f ; g is f first. I = ⟦D¹⟧, with arrow c : 0 → 1.*

## Verdict

| Point | Verdict |
|---|---|
| The connections m⁺, m⁻, the fold and its dual | **right**, each 2-cell is a unit coherence (§1) |
| The law of the fold | **right**, it is the associator (§2) |
| (Q) and (Q′) | **both hold**, by (unit) at k = 1 (§3) |
| ⟦Dⁿ⁺¹⟧ is ⟦Dⁿ⟧ ⊗ I with its ends collapsed | **holds**, with the inverse maps written out (§4) |
| The definition of a k-cell of cones | **one condition is missing: the gap** (§5). Without it the type of k_e does not exist for some legal cones. No wanted row uses such a cone |
| (unit), and "≡ c" in (lift) | right, two sentences to add (§6) |

So with the condition of §5, and with the correction for sources N ×_P X (`../fibrations-from-cells.md` §1), item 2 and the squares of item 1 of `wanted-results.md` §3.2a are free.

## 1. The squares

Take Φ = (a, b, r : a → b), so U = [I, X]. A square (W, I, I ▸ X) is a map (W, I ▸ U) followed by the entry r : (U, I ▸ X). So **the first I is the direction of κ and the second is that of r.** A 1-cell k from (x, y, f) to (x′, y′, f′) is
```
k_a : x → x′,     k_b : y → y′,     k_r : f ; k_b  →  k_a ; f′
```

| Square | from | to | k_a | k_b | type of k_r | k_r |
|---|---|---|---|---|---|---|
| m⁺ | (0, 1, c) | (1, 1, 1) | c | 1 | c ; 1 → c ; 1 | identity |
| m⁻ | (0, 0, 1) | (0, 1, c) | 1 | c | 1 ; c → 1 ; c | identity |
| fold, f to f ; g | (x, y, f) | (x, z, f ; g) | 1 | g | f ; g → 1 ; (f ; g) | unit |
| fold, f to g | (x, y, f) | (y, z, g) | f | g | f ; g → f ; g | identity |
| dual fold, f ; g to g | (x, z, f ; g) | (y, z, g) | f | 1 | (f ; g) ; 1 → f ; g | unit |

Every type is the one that the rule asks for. By υ ∘ [k] ≡ k the sides of the multimap r ∘ [k] are the given ones, and its 2-cell is k_r. All rows are over a parameter W. A parameter on the right is curried into X first, that is, X/R in place of X.

## 2. The law of the fold

Fix f : x → y, g : y → z and h : x′ → z′. Squares from f ; g to h with sides a, b have a 2-cell (f ; g) ; b → a ; h. Squares from f to h with sides a and g ; b have a 2-cell f ; (g ; b) → a ; h. The associator is a bijection of the data, natural in W.
- *It is pasting with the fold.* The composite of the first row of fold with (a, b, φ) has the components 1 ; a, g ; b and the pasting of the unit cell with φ. Up to units this is assoc⁻¹ ; φ.
- *It is an equivalence of the objects of squares.* Such an object is a limit with an entry κ, a 1-cell between maps into [I, X]. By (lift) at the generic data and (unit) at k = 1 it is equivalent to the limit with the entries k_a, k_b, k_r. There the map is composition with assoc⁻¹, which is invertible.

No cancellation law of the connections is used.

## 3. The laws (Q) and (Q′)

*The tool.* **Two 1-cells κ, κ′ : W → U whose components are joined by cells of type ≡, each moved along the earlier ones, are joined.** Contract the components by (ind), so [υ ∘ κ] ≡ [υ ∘ κ′], and use (unit) at k = 1 on both sides. (coh′) allows this, since the type may contain the former [–].

**(Q′).** m⁻ and m⁺ are composable in the first I: m⁻ ends at (0, 1, c), where m⁺ starts. Let κ be the composite.
- κ_a ≡ 1 ; c and κ_b ≡ c ; 1.
- r with a composite 1-cell is the pasting of the two interchange cells. This is a coherence over the chain with [2] in the first place and I in the second. Both cells are identities, by (lift). So κ_r is made of units over the single arrow c.
- The degenerate square is η ∘ c, for η : X → [I, X], x ↦ (x, x, 1). Its components are c, c and the interchange cell of c with an identity. That is also a coherence over the single arrow c.

Two parallel coherences over one arrow are joined. So κ ≡ η ∘ c. ∎

**(Q).** m⁻ and m⁺ are composable in the second I: m⁻(–, 1) ≡ c ≡ m⁺(–, 0). Their composite Z, read as a 1-cell in the first I, goes from (0, 1, 1 ; c) to (0, 1, c ; 1).
- Its components are 1 at a, 1 at b, and the interchange cell with the composite of two 1-cells. By the coherence over the chain with I in the first place and [2] in the second, this is the pasting of the two identity 2-cells.
- So it is made of units over the arrow c, and Z ≡ 1 at (0, 1, c). ∎

These replace §3 and §4 of `connections-from-descent-check-2026-12-23.md`. The step that was missing there, that a cell between maps into [I, I] is known from its components, is the rule.

## 4. ⟦Dⁿ⁺¹⟧ as a suspension

Σ⟦Dⁿ⟧ is the first structure of (s, t : ( ▸ X), m : (⟦Dⁿ⟧, I ▸ X), with m ≡ s and m ≡ t at the two ends of I). This is the disk that (cells) uses.

Take Hom_A(x, y) = ∀(r : ! ; x → ! ; y) and a k-cell κ into it, from f to g.
- *The type.* It is that of the total cell of ⟦Dᵏ⟧ ⊗ I. Its faces along κ are (! ; y) ◃ κ and (! ; x) ◃ κ. They factor through the cell ! ◃ κ of ⊤, which is ≡ to an identity by (unit) at the empty cone. So for k = 1, k_r : c_r ; 1 → 1 ; c′_r. After the move this is a 2-cell c_r → c′_r. In general it is a (k + 1)-cell, and **the direction is kept,** since the shape of κ comes first.
- *⟦Dⁿ⁺¹⟧ → Σ⟦Dⁿ⟧:* the total cell of m, moved along the ends.
- *Σ⟦Dⁿ⟧ → ⟦Dⁿ⁺¹⟧:* the lift κ := [α] of the generic (n+1)-cell α, and m := r ∘ κ. Its ends are constant.
- *Composites.* On ⟦Dⁿ⁺¹⟧ the total cell of r ∘ [α] is α, by (lift). On Σ⟦Dⁿ⟧, m is an n-cell of Hom(s, t), by (shape). It is joined to the lift of its own total cell by (unit). ∎

*A remark on orientation, for `cells-of-structures-design-check-2026-12-23.md` §1.2.* Step 1 there writes ⟦Dᵏ⁺¹⟧ as I ⊗ ⟦Dᵏ⟧ with the ends of the **first** factor collapsed. That is also a disk. But for k = 1 its 2-cell goes from the arrow at the end 1 of ⟦Dᵏ⟧ to the arrow at the end 0, and in general sources and targets are exchanged in dimensions ≥ 2. The proof there names the top cell by its own ends, so it stands. A text that identifies the two disks has to say this.

## 5. The missing condition: gaps

An arrow between multimaps stands in a gap. The rule says "a k-cell between maps W → U" and "a cell with the type of the interchange cell of κ and r" without naming the two gaps. That type exists only if the shapes stand together in the input word (sheet §8, SC over a tree).

*Where it fails.*
- Φ = (f, g : (X, A ▸ C), r : f → g in the gap **after** A). This is a legal cone, and its limit is C/(A ⊗ I). For κ in the gap after W the word is (W, ⟦Dᵏ⟧, A, I). The shapes are separated by A, so there is no total cell, and k_r has no type.
- Φ = (a, b, r : a → b in the gap **before** X), whose limit is I\C. For κ in the gap after W the word is (I, W, ⟦Dᵏ⟧).
- A cone on a list (W₁, W₂) with κ between W₁ and W₂, and r after X: the word is (W₁, ⟦Dᵏ⟧, W₂, I).

*Is it only wording?* No false cell can be made, because the checker finds no total cell. But the definition by recursion breaks off at such an entry, and so the rule says nothing about that cone.

> **Condition.** κ stands in a gap of the word of W. At a cell entry r the component is a cell with the type of the total cell if the shapes of κ and r stand together. Otherwise it is **the value of the entry at the apex with ⟦Dᵏ⟧ in its gap**, with the given ends. At an operation it is a k-cell between the values, in the gap where κ stands.

- *It is the clause that is there already.* The correction for sources N ×_P X takes the value at the apex too. So there is one rule with one distinction: the component is a total cell where the shapes stand together and the linear source is X, and otherwise the old description.
- *It is sound,* because both descriptions are true.
- *It loses nothing.* The cone with r after A is the same as the cone with one operation (X, A ⊗ I ▸ C) and two cells of type ≡ for its ends, and that has no cell entry in the wrong gap.
- *Entries of type ≡ need no condition,* since a cell of type ≡ exists in every gap.
- *The mirror image is included:* κ before W, with r before X. The type then has the shape of r first.

*The wanted rows.* In §§1–4 κ stands after W and r after X, so the shapes stand together. The same holds for A\C, C/A, and for limits over them whose cells stand next to X. I found no row that needs another cone.

## 6. Two sentences to add

1. *(unit).* For f : f₀ → f₁ the cell [υ ∘ f] goes from [υ ∘ f₀] to [υ ∘ f₁]. So [υ ∘ f] ≡ f is over the cells (unit) of the ends, by mv.
2. *(lift).* "υ ∘ [c] ≡ c" is one cell for each entry, and each is moved along the cells of the earlier entries **and** of the ends of c. The faces along κ are included (`cells-of-structures-ch8-uses-2026-12-23.md` §4 says the same for the types).

## 7. Items

| Item | Owner |
|---|---|
| The condition of §5 and the sentences of §6, in §5.1 and §5.2 of the note | "Make the kernel uniform in CaTT style" |
| (Q) and (Q′) are settled if the rule is adopted | recorded in `../connections-from-descent.md` §3a |
| Soundness, naturality and canonicity at entries where the value at the apex is taken | with the same question for N ×_P X, `../theorem-r-proof.md` §4.13 |
