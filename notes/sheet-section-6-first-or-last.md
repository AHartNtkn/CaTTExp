# Draft: section 6 of the kernel sheet with one rule, the first or the last structure

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet", for the design of `ad-hoc-primitives.md` §2.3, which comes from `rules-from-wanted-results.md` §§6–6.4. It would replace the binder ∀Δ.Φ. It goes into the spec when the five checks listed at the end of `ad-hoc-primitives.md` §2.3 are done. **Unchecked.** Signatures, cones, sources over the apex, the core and the full image are on the sheet already (`spec/kernel-summary.md` §6), and the draft takes them from there. An earlier version, with two separate rules and no naturality clause, is in the history of this file. Below the line is the text, and after it what has to be checked.*

---

## 6. Objects with a universal property

### Signatures and structures

A **signature** Σ over Γ is a context that extends Γ by carriers X : ⋆ and entries
```
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel terms over the earlier entries, between multimaps as above
```
It is given with a direction, *first* or *last*. The Sᵢ and T are expressions in the carriers, and the direction says which are allowed:

| Direction | Sources | Targets |
|---|---|---|
| first | `lim` expressions | `lim` expressions |
| last | sources over the carrier: linear, or with inversions | objects over Γ |

- **`lim` expressions** are as on the sheet now: objects over Γ, carriers, ⊤, limits of `lim` expressions, and cotensors A\F, F/A, A\ᵐF by an object A over Γ.
- **Sources over the carrier** are as on the sheet now, "Cones": S(X) = μ(Y; Δ′), with every entry linear or an inversion. An entry into a groupoid K may come first, and then X ×_K A is a source.
- A signature with the direction *first* has a base model t, as on the sheet now. Carriers may lie over an object of Γ.
- There is no entry S ≡ T between objects.

A **structure** σ of Σ on A is a substitution σ : Σ[A/X]. A **morphism** h : σ → τ has a map h_X for each carrier, a cell
```
σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d
```
for each operation, and for each cell r a cell of type ≡ between σ_r and τ_r, moved along the earlier ones. T(h) and S(h) are the actions of the expressions on h. A cell of type ≡ between morphisms is a cell for each carrier, and one level up for each entry.

*Examples.* For z : ⊤ → X, s : X → X this says that h preserves z and s. For a : X → A, b : X → B it says σ_a ≡ h ; τ_a and σ_b ≡ h ; τ_b, a map of cones.

### The rule

```
(form)     Σ a signature with a direction             ⟹   U_Σ : ⋆ for each carrier,   υ : Σ[U_Σ]
(lift)     σ : Σ[A]                                   ⟹   [σ] : υ → σ   (first)        [σ] : σ → υ   (last),      a morphism
(unit)                                                ⟹   [υ] ≡ 1,  as morphisms
(nat)      Γ, Σ ⊢ c : (S₁, …, Sₙ ▸ T), or a cell between such terms,   h : σ → τ a morphism
                                                      ⟹   c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ],   and one level up for a cell
(nat-β)    the cell of (nat) for c at [υ]             ≡   the cell that (unit) gives, from c[υ] ; T([υ]) ≡ c[υ] ≡ S([υ]) ; c[υ]
```
In (nat), the context is exactly Γ, Σ, S and T are expressions on which a morphism acts, and c is any term. It may contain opaque definitions, or pass through objects on which h does not act. (nat-β) fixes which cell (nat) gives, as (coh-β) does for the coherence rule. In particular (nat) at an entry d of Σ gives the cell h_d.

*Derived.*
- **Uniqueness.** Any two morphisms h, h′ : υ → σ (first), or σ → υ (last), are ≡. *Proof:* [–] is a term over the variable structure. For the direction *first*, (nat) gives [υ] ; h ≡ [σ], and [υ] ≡ 1. For *last*, h ; [υ] ≡ [σ].
- **Change of structure.** [σ] ; h ≡ [τ] for h : σ → τ (first), and h ; [τ] ≡ [σ] (last).
- **Composites.** The cell of (nat) at f ; h is the composite of those at f and at h, and T(f) ; T(h) ≡ T(f ; h).
- **Terms over a variable structure.** For c : W → T over Γ, Σ with W over Γ and the direction *first*, Λc := c[υ] : W → T(U) satisfies Λc ; T([σ]) ≡ c[σ], and it is the only one. So U_Σ is the limit of the carriers of all structures.

**Notation.** For the direction *first*: μΣ := U_Σ is the initial model, η := υ, rec_σ := [σ]. For *last*: ∀Φ := U_Φ is the limit of the cone Φ, π := υ, and Λc := [c], with π ∘ Λc ≡ c.

### Instances
```
last                                                      first
A × B      ∀(a : W → A, b : W → B)                        U ⊗ V      μ(X, m : (U, V ▸ X))
f ×_C g    ∀(a, b, r : a ; f ≡ b ; g)                     A ⊔ B      μ(X, a : A → X, b : B → X)
f ↓ g      ∀(a, b, r : a ; f → b ; g)                     A ⊔_C B    μ(X, a, b, r : f ; a ≡ g ; b)
A\C, C/A   ∀(e : (A, W ▸ C)),  ∀(e : (W, A ▸ C))          ⟦Θ⟧        μ(X, Θ placed in the maps ⊤ → X)
A\ᵐC       ∀(e : A × W → C)                               ℕ          μ(X, z : ⊤ → X, s : X → X)
Core(Y)    ∀(e : |W| → Y)                                 |W|        μ(X, η : W → X, the grpd_1 datum of X)
```

### Cells

The rule speaks about maps. Its consequences for directed cells between maps, in every dimension, follow from the rule about shapes, which is on the sheet already. Θ is a finite list of points and cells, of type → or ≡, whose boundaries are terms over the earlier ones.
```
(shape)    ϑ a Θ-diagram in the multimaps (A, –, B ▸ T)     ⟹  rec ϑ : (A, ⟦Θ⟧, B ▸ T),   (rec ϑ)|_Θ ≡ ϑ
           f : (A, ⟦Θ⟧, B ▸ T)                              ⟹  rec(f|_Θ) ≡ f
```
A *Θ-diagram* gives a multimap for each point and a cell for each cell, with the boundaries that these terms take on it.

*Derived:* a k-cell of cones, or of structures, between two maps comes from a k-cell between the maps, unique up to ≡ (`brep-without-higher-cells.md` §2).

---

## Against the sheet as it is now

| | Binder ∀Δ.Φ | First or last structure |
|---|---|---|
| Object | a cone Φ inside a variable model of Δ | one signature with a direction |
| Clauses | form, leg, cone, intro, β, uniqueness | form, lift, unit, nat, nat-β |
| Premises over a variable structure | intro, β, uniqueness | nat, nat-β |
| ∀Δ.Φ with both parts | an instance | derived: T(μΔ) for T the limit of Φ (`signatures-reduced.md` §1) |
| Coinductive objects | no | if targets of a *last* signature may contain the carrier |

**Changes in other sections if it is adopted.** §1: the formers ∀, π, Λ, β, cone_h, u become U_Σ, υ, [σ], and the cells of (unit), (nat) and (nat-β). §10: the program that types a morphism serves both directions. Chapter 6 is the direction *last* and chapter 9 §9.3 the direction *first*. The derived cells (C1)–(C4) of chapter 9 are to be derived again from (unit) and (nat).

## The derivation of "Composites"

*Argument level, unchecked.* Let c : S ▸ T be a term over Γ, Σ, and let Σ² be the signature of two composable morphisms f : ρ → σ, h : σ → τ of Σ.

1. Σ² is a signature with the direction of Σ. Its new entries are the maps f_X, h_X and the cells of type ≡ of the two morphisms. The sources S(X) and the targets T(X′) of these cells are those of Σ.
2. The first (or last) structure of Σ² is (υ, υ, υ; [υ], [υ]). A structure of Σ² gets its morphism from [ρ], [σ], [τ], and uniqueness for Σ supplies the cells.
3. Over Σ² there are two cells of the same type: (nat) for c at f ; h, and the composite of (nat) at f and at h. They differ by a loop over Σ².
4. At the structure of step 2 both are the cell that (unit) gives, by (nat-β), and [υ] ; [υ] ≡ [υ]. So the loop is trivial there.
5. By (nat) for the loop, along the morphism of step 2, it is trivial at every structure.

T(f) ; T(h) ≡ T(f ; h) at a limit T is the same argument for the legs of T, by recursion on the length of Σ and the size of T. So (nat-β) answers the question that an earlier version of this draft left open, whether the cells of (nat) agree with the ones constructed in `brep-without-higher-cells.md` §6: they do, since both are the cell of (unit) at υ.

*To be checked in it:* step 2 as a statement about structures, in particular that the morphism from (υ, υ, υ; [υ], [υ]) has its cells at f and h; and for the direction *last*, that the entries of Σ² have linear sources when T is not linear. The cell of f at d has source S(X) and target T(X′), so T appears only in a target there.

## Structures on [K, A]

*Argument level, unchecked. The lemma that the check `binder-and-one-rule-check-2026-12-23.md` §3.3 asks for.* Let K := ⟦Θ⟧ be free on points and cells of type ≡, such as Sⁿ, and write A^K := [K, A].

> **Lemma.** Let σ be a structure of a signature Σ, direction *first*, on carriers A. Then there is a structure σ^K on the A^K whose restriction to each point of K is σ. A morphism ρ → σ^K is the same as a Θ-diagram of morphisms ρ → σ.

*Proof.* Two facts are used.
- **(a) K has a diagonal** K → K ⊗ K, and a map K → ⊤, with the usual laws up to ≡. By (shape), a map (K ▸ K ⊗ K) is a Θ-diagram, so it is enough to give a value to each generator. A point x goes to x ⊗ x. A cell c : u ≡ v goes to the cell from u ⊗ u to v ⊗ v got from c in both slots, by contracting c (ind).
- **(b) K can be moved past any input.** The multimaps (P, K, Q ▸ T) are the Θ-diagrams in the multimaps (P, Q ▸ T), by (shape). Its cells are of type ≡ and stand in no gap, so the same diagrams are the multimaps (P, Q, K ▸ T).

*Expressions.* T(A^K) ≃ T(A)^K for a `lim` expression T, where an object B over Γ is sent to B by K → ⊤, giving a map B → B^K. Limits commute with limits, and (F\X)^K ≃ F\X^K and (X/F)^K ≃ X^K/F by (b).

*Operations.* For σ_d : (S₁, …, Sₙ ▸ T), let σ^K_d be the multimap (S₁(A)^K, …, Sₙ(A)^K, K ▸ T(A)) that splits K by the n-fold diagonal (a), moves the i-th copy next to Sᵢ(A)^K by (b), evaluates, and applies σ_d. For n = 0 it uses K → ⊤.

*Cells.* For r : u → v, the term u at σ^K is u[σ] taken pointwise, up to ≡. This is (nat) for u along the evaluations at the points of K, together with its cells over the cells of K, and by (shape) it is enough at the generators. So r^K is r[σ] pointwise. The same holds for ≡.

*Based sorts.* For p : X → B the carrier is the fibre product A^K ×_{B^K} B along B → B^K, so that its points are the diagrams over a constant point of B. Limits commute with limits, so nothing else changes.

*Morphisms.* A morphism h : ρ → σ^K has a map C → A^K, that is, a Θ-diagram of maps C → A, and a cell ρ_d ; T(h) ≡ S(h) ; σ^K_d for each d. By the formula for σ^K_d this cell is a Θ-diagram of cells, where S(h) is taken at the same generator in every input. ∎

*Consequences.* 1. The space of morphisms υ → σ is contractible: an n-loop of morphisms is a morphism υ → σ^{Sⁿ}, and two of these are ≡, so every loop is trivial, by the argument of `brep-without-higher-cells.md` §2, Step 1. 2. It does not apply to K with directed cells: (b) fails, and the diagonal is not natural. That is why lax cells between morphisms need the condition (PW) of chapter 9.

*To be checked in it:* that the diagonal in (a) agrees on cells whose boundary is a composite or refl, for n ≥ 2, and "Cells", where (nat) is used for the terms before r only.

## To be checked

The five checks of `ad-hoc-primitives.md` §2.3: (nat) for the last structure, (nat-β), the comparison with BREP, existence of last structures with entries that are cells, and canonicity. And for this text:

1. **The type of a morphism uses naturality.** At a limit in T, and at the boundary of a cell r, the ends are moved by (nat) for the terms in them. These terms are over the entries before r, so (nat) is used for a shorter signature, and there is no circle. So for *first* no condition on these terms is needed. For *last* this depends on (nat) at the last structure.
2. The derivation of "Composites" above.
3. **Coherence of uniqueness.** That the space of morphisms υ → σ is contractible, and not only connected: a loop of morphisms is a morphism to the structure of loops on [⟦Sⁿ⟧, A] (first), or from the structure on W ⊗ ⟦Sⁿ⟧ (last). For *first* this is "Structures on [K, A]" below.
4. That [–] as an open term is a *morphism* over the variable structure, so that uniqueness gives a cell of morphisms: (nat) for the cells that make up [–].
5. Natural maps S(W) → S′(W) on the side of the apex, in the formula for morphisms of cones.
