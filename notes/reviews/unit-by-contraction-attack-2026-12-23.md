# (unit) by contraction of a generic morphism: an attack

*2026-12-23, ledger S117, by "Ask researchers for the smallest kernel", at the coordinator's request. "Make the kernel uniform in CaTT style" and I came to the same form independently. That thread writes the rule up in `morphisms-by-contraction.md`. This note tests the form. By hand, argument level. It is not an independent reading, since I proposed the form too.*

## 0. The rule and the verdict

Let Δ be first or last, τ a structure of Δ over Γ, and h a generic morphism υ → τ (first) or τ → υ (last). Let C be a type of cells or of multimaps over Γ, h. **C is any such type.** It is displayed in the term.
```
(unit)      p : C[[τ]]      ⟹   p⟦h⟧ : C       for the generic h, and so for every h
(unit-β)                    ⟹   p⟦[τ]⟧ ≡ p
```
In words: *to give a cell for every morphism between υ and τ, give it for the lift.* It is (coh′) and (coh-β), with h contracted to [τ].

**It holds up.**

| Question | Answer |
|---|---|
| Does it need a cell between two morphisms? | no |
| Does it settle the loop of S117? | yes (§1) |
| Can (unit-β) be dropped? | no (§2) |
| Is it stronger than the universal property? | no (§3) |
| Does it give uniqueness at every level? | yes, with one step that has to be written (§4) |
| Can it be checked without search? | yes (§5) |
| Is it sound in Cat_ω? | yes (§3) |

The two lines for inputs beside the carrier have the same defect and the same repair (§6).

## 1. The old conclusion, at every entry

- *Carrier X.* C := ([τ]_X ≡ h_X), with p := refl. At τ := υ and h := 1_υ this is [υ]_X ≡ 1.
- *Any other entry e, an operation or a cell with any ends.* Let T_e(h) be the type of h_e. Then [τ]_e : T_e([τ]), so ([τ]_e)⟦h⟧ : T_e(h). Take C := (([τ]_e)⟦h⟧ ≡ h_e), with p from (unit-β). Both sides have the type T_e(h) literally, so nothing is moved.

*The loop.* Δ = (X, x : ⊤ → X, E : 1_X ≡ 1_X). Let ω(h) be a loop that is made for every h and is trivial at h = [τ]. Then ω(h) is trivial, by the rule at the type ω(h) ≡ refl. The two ways to compare [υ]_x with (1_υ)_x give such an ω. The bad reading of S117 followed the right cell at X by E. Now it violates (unit-β), since at h = [τ] the cell has to be refl.

*Determination.* Let p⟦h⟧ and p⟦h⟧′ be two readings of the rule, each with its β. The type p⟦h⟧ ≡ p⟦h⟧′ is inhabited at [τ] by the two β, so the readings agree at every h. The β cells then agree too, up to this cell.

## 2. (unit-β) is needed

Let C := (b ≡ b), for the base point b of a circle. This type does not mention h. Take p := refl. Without β, refl⟦1_υ⟧ is a closed loop on the circle, and no rule says which one. A reading that takes the generating loop here, and the right value elsewhere, satisfies (unit) alone. With β, the type refl⟦h⟧ ≡ refl is inhabited at [τ], so the loop is trivial.

This is the same reason as for (coh-β) and (nat-β). The former (unit) had no β, but it had no complete statement either.

## 3. Strength and soundness

**In Cat_ω.** The space of morphisms between υ and τ is contractible: this is the universal property, for a first or a last structure. C is a family of spaces over it. A family over a contractible space has a section with a given value at one point, and the pair of the section and its value is unique up to a contractible choice. That is (unit) with (unit-β). There is no condition on C, since the morphisms h form a space, and no direction enters. For (nat) it was different, because there τ varies and the morphisms σ → τ are directed in τ.

**Glued and diagram models.** The same argument applies where the universal property holds. A lift with a prescribed syntactic part exists, since the pair of section and value is a contractible choice. So canonicity and Theorem R get the clause that they have for (coh′) and (coh-β). I have not written these rows.

**From cells between morphisms.** Suppose instead that a cell between morphisms is defined entry by entry, and that (unit) says [υ] ≡ 1_υ in that sense. With (nat) one gets a cell from [τ] to h for generic h, and one can correct it to be trivial at h = [τ]. Then (coh′) moves p along its entries, one after the other. So that form gives this one. By §1 the converse holds too. The two have the same strength.

*Why not that form.* Let c_X : [τ]_X ≡ h_X. To compare the next entries one moves [τ]_d along c_X. To compare the entry after that one moves along both, and the second move starts from a coherence at refl, which is only ≡ to [τ]_d. So a (coh-β) cell is needed for every pair of entries. This is computable without search, but it is a program in the trusted text.

## 4. Uniqueness at every level

**The way back.** The rule goes from [τ] to h. For uniqueness one also needs: from q : C[h₀], for a given h₀, an element of C[[τ]]. This is **not an instance**. q depends on h₀, and the rule has no variables after h, unlike (coh′). It is derived, by recursion on the dimension of C.
1. *Objects.* Let X(h) be an object that occurs in C. The rule at the types (X([τ]) ▸ X(h)) and (X(h) ▸ X([τ])), with p := 1, gives maps i(h) and j(h). At [τ] both are ≡ 1.
2. *Multimaps.* A map q : X(h₀) → Z(h₀) goes to i_X ; q ; j_Z. With several inputs, put i before each.
3. *Cells.* For u(h) : X(h) → Z(h) the rule gives i_X ; u(h) ; j_Z ≡ u([τ]), since at [τ] it is a unit coherence. A cell q : u(h₀) → v(h₀) goes to i_X ◃ q ▹ j_Z, moved along these cells at its two ends. In higher dimensions the same is done at all lower ends.

At h₀ = [τ] the result is ≡ q. The two ways, there and back, are inverse to each other: this is the rule once more in one direction, and the statement at [τ] in the other.

**Every level.** So anything that holds or is given for one morphism is given for every other, and the passage is trivial at the identity. For two given cells in C[h], the type "they are ≡" is again a type C. So the argument repeats in every dimension, and Lemma U of `ad-hoc-primitives.md` §2.3 follows. It no longer needs its remark on lists of pairs.

*Should the rule allow later variables?* It is not necessary, by the above. (coh′) allows them since its context is arbitrary. I would keep the shorter statement.

## 5. Checking

The term displays Φ, τ, C, p and h. The checker does the following.
1. It checks τ as a structure, and h as a morphism. The types of the h_e are computed by the recursion on the length of Δ that is there already.
2. It checks that C is a type of cells or multimaps over Γ and the generic h.
3. It writes out [τ], substitutes it in C, and compares the result syntactically with the type of p.

There is no search, and no test of variance. The type of the term is C[h], so types are unique.

## 6. Inputs beside the carrier

Here (unit) says [f|_{Dᵏ}] ≡ f. The same loop is open, already at k = 0. There f is a point, and two cells join [f|] back to f: the one of (unit), and the one of (lift) at α := f|. Nothing compares them.

The repair is the same rule. Let h be the pair of a multimap and its cells:
```
at Dᵏ, for α:       h = ( f : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A),   θ : f|_{Dᵏ} ≡ α )            [α] with the cells of (lift) is one such h
at a cone, for σ:   h = ( f : (W₁, …, Wₙ ▸ ∀Δ),   θ_d : f ; υ_d ≡ σ_d )           [σ] with the cells of (lift) is one such h
```
with α and σ over Γ. θ is a list of cells whose types are already on the sheet, since (lift) uses them. So both lines of (unit) go, if *morphism* is taken to include these two cases.

## 7. What changes elsewhere

- **Syntax.** unit_e(Φ; f) becomes two formers. The bracket ⟦ ⟧ is used for free objects, so another one is better. The parameter f goes.
- **Count.** (unit) becomes a pair of rules, like (coh′) with (coh-β) and (nat) with (nat-β). The three pairs have one form: *a variable is contracted to a given value, and the term there is the given one.*
- **Rocq.** The row `s_unit` of `Core/Structures.v` is at carriers only. In its place comes a row whose context is the generic morphism, with C and p displayed, and a second one for β. The row for (nat) displays a type in the same way. Owner: "Prove SUB's binder laws".
- **§11, *Uniqueness*,** can be replaced by §1 and §4 here.
