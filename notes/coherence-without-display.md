# Coherences written as in CaTT: the replacement text

*2026-12-23, ledger S105. By "Rewrite the kernel summary sheet", at the coordinator's request. **In the spec since 2026-12-23** (sheet §§1, 4; chapter 1 §1.1; chapter 3 §3.2), with one change to the text of §2: in the general case Δ displays only the **set** C of contracted cells, without ends or order (`reviews/contraction-and-descent-terms-check-2026-12-23.md` §A3). So ℓ below is replaced by C.*

## 1. What can go

A pattern (Θ, A₀) displays the list that contracts Θ, the end each cell removes, and the order of what is left. `contraction_unique` and `accepts_when_possible` (`rocq/Core/ContractOrder.v`, `ContractComplete.v`) prove that for a contraction of **all** cells of type ≡ to a **pasting context** every accepted display gives the same Θ₀, κ and A₀[κ]. So the display is not data. "Θ contracts to a pasting context" is a property of Θ, as ⊢ps is, and the term is CaTT's coh_{Θ,A₀}[σ].

**What the theorem does not cover: the list for Δ in the general case.** There only some cells are contracted, and what is left is any context.
- *Which cells* is a real choice. To move d : p ≡ q along c, with q a variable, one contracts c and not d. Contracting d too gives another value at (coh-β).
- *The end and the order* are needed to name the variables of Γ₀, over which ρ is written. The rigidity of pasting contexts, which the proof uses, is not available for Γ₀.

So Δ keeps its list. It plays the part of the variable that an induction is on. Θ, A₀ and ρ stay as well: they say which coherence the term is at the identities.

| | Now | New |
|---|---|---|
| coherence over a pattern | coh_{Θ, A₀}[σ], with a list and an order inside Θ | coh_{Θ, A₀}[σ], nothing else |
| general case | coh_{Δ, A; Θ, A₀, ρ}[σ], with a list and an order inside Δ and inside Θ | coh_{Δ, A; ℓ; Θ, A₀, ρ}[σ], ℓ the list for Δ |

## 2. The text

**Sheet §1, grammar.**
```
       | coh_{Δ,A;ℓ;Θ,A₀,ρ}[σ] | cohβ_{Δ,A;ℓ;Θ,A₀,ρ}[γ] | eqv(…) | eqv°(…)     invertible cells (§4)
```
*Displayed boundaries,* in place of "Δ and Θ in the index of coh carry their lists of contracted entries (§4)": "ℓ lists the entries of Δ that are contracted (§4)."

*Judgments,* the row Γ ⊢ps: "Γ is a pasting context: globular (ch. 1), or a planar tree (§8)", and a new row: "Θ ⊢ct Θ₀ | Θ contracts to the pasting context Θ₀ (§4)".

**Sheet §4.**

> **Contraction.** For an entry c : u ≡_B y or c : y ≡_B u, with y a variable that u does not mention: remove y and c, and put u for y and refl_u for c. For a list ℓ of entries of Δ, each with the end it removes, and an order of the entries that are left, this gives a context Γ₀ and κ from Γ₀ to Δ. If an entry of ℓ cannot be contracted, or Γ₀ is not well formed in that order, ℓ is not a contraction.
>
> **Θ ⊢ct Θ₀** holds if some contraction of Θ removes all its cells of type ≡ and leaves the pasting context Θ₀. Then Θ₀ and κ do not depend on the contraction. So the judgment is a property of Θ, like ⊢ps, and it is decided without search. For a context without cells of type ≡ it is ⊢ps.
>
> **Pattern.** (Θ, A₀), with A₀ a type of cells over Θ, is a pattern if Θ ⊢ct Θ₀, its types and A₀ are built from variables and coherences over patterns, and A₀[κ] satisfies SC over Θ₀ (§2). For a type t ≡ u it has to be the coherence case.
```
(coh)    (Θ, A₀) a pattern,   Γ ⊢ σ : Θ                                         ⟹  coh_{Θ, A₀}[σ] : A₀[σ]
(coh′)   ℓ contracts Δ to Γ₀ by κ,   Δ ⊢ A a type of cells,
         (Θ, A₀) a pattern,   Γ₀ ⊢ ρ : Θ,   A[κ] = A₀[ρ],   Γ ⊢ σ : Δ           ⟹  coh_{Δ, A; ℓ; Θ, A₀, ρ}[σ] : A[σ]
(coh-β)  the same premises,   Γ ⊢ γ : Γ₀          ⟹  a cell  coh_{Δ, A; ℓ; Θ, A₀, ρ}[κ][γ] ≡ coh_{Θ, A₀}[ρ][γ]
```
> (coh) is the case of (coh′) with Δ = Θ, A = A₀, ℓ empty and ρ the identity, so there is one rule. It is CaTT's, with ⊢ct in place of ⊢ps.

**Chapter 1.** §1.1: the grammar as above. The sentence "The index of coh also lists the cells of Δ that are contracted and those of Θ, each with the end it removes" becomes "ℓ lists the cells of Δ that are contracted, each with the end it removes, and the order of what is left". The row of the table becomes "| coh_{Δ, A; ℓ; Θ, A₀, ρ}[σ], cohβ_{…}[γ] | Δ, A, ℓ, Θ, A₀, ρ; σ : Δ, or γ : Γ₀ | Γ₀ and κ are computed from Δ and ℓ |". The row for coh_{Δ, A}[σ] covers patterns.

**Chapter 3 §3.2.** "Contraction" and "The rule" as on the sheet. Clause 1 of the definition of a pattern becomes: "Θ ⊢ct Θ₀, where Θ₀ is a globular pasting context (chapter 1, §1.3) or a planar tree (chapter 8, §8.1)". After it:

> *Why nothing is displayed.* In (x, z, f : x → z, y, c : y ≡ x) one may remove y, which leaves x, z, f, or remove x, which leaves y, z, f once y is moved to the front. Both give the same pasting context. This holds always: two contractions of all the cells that leave pasting contexts leave the same one, by the same κ (`contraction_unique`, Rocq). The reason is that a pasting context has no symmetry: its order can be read off the sources and targets.

*Decidability* becomes: "⊢ct is decided without search (§3 of this note, to be filled in). A term of the general case displays Δ, A, ℓ, Θ, A₀ and ρ. The checker computes κ, compares two expressions, and decides SC."

**Chapter 2 does not mention the display.** Its rule is the case without cells of type ≡, and nothing changes there. **Chapter 8 §8.1** says "Cells of type ≡ are contracted first", which stays true and needs the planar case of §3.

**Arrows into a limit** (sheet §6; chapter 9) need no change. [κ, m] displays the signature, f, f′, κ and m. The type of m is A_T[ρ], and it is computed: T is fixed by the dimension j and the gap of the last entry r : u → v, and ρ by κ, f, f′ and r. The faces at f and f′ are moved along the cells h_u and h_v at the ends of r, which the program for the type of a morphism computes from u and v. For each j and gap the move is one fixed coherence, applied to these cells and, for j ≥ 2, to those at the lower ends. So the type is one expression. Confirmed by "Make the kernel uniform in CaTT style"; the wording is on the sheet.

## 3. What has to be proved first

| | Statement | State |
|---|---|---|
| 1 | Uniqueness of Θ₀ and κ, globular | proved (`contraction_unique` for two indexes, `accepts_when_possible` in `ContractComplete.v` for any contraction) |
| 2 | Θ ⊢ct is decided without search, and accepts what some display accepts | argued in [contraction-without-display.md](contraction-without-display.md), Rocq in work: "Move the formalization to Rocq" |
| 3 | 1 and 2 when Θ₀ is a planar tree | rigidity argued: `reviews/planar-rigidity-2026-12-23.md`, so 1 holds. 2 does not use the form of Θ₀ but for the last listing, which rigidity's proof gives from the root up. Rocq, next to `Core/PlanarTree.v`: "Settle chapter 8's multimap judgment" |

*For 2: not every order does, but from the highest dimension down every order does.* The guess that one may contract any cell that can be contracted, until none is left, is wrong. A run with the kernel's checker: over x, y, p : x ≡ y, q : x ≡ y, d : (p⁻¹)⁻¹ ≡ q, f : p ≡ q, e : W(f) ≡ d, with W(f) the evident coherence, contracting p and then d leaves f : refl ≡ (refl⁻¹)⁻¹ stuck, while contracting e, f and p succeeds. The procedure is: contract a cell of the highest dimension that is left, whichever and at whichever end, until none is left. Then list the rest in the one order that makes it a pasting context. Proof: [contraction-without-display.md](contraction-without-display.md) §3 and §4 (on paper, Rocq in work).
