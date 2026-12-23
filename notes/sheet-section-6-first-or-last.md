# Draft: section 6 of the kernel sheet with one rule, the first or the last structure

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet", for the design of `ad-hoc-primitives.md` §2.3, which comes from `rules-from-wanted-results.md` §§6–6.4. It would replace the binder ∀Δ.Φ. It goes into the spec when the checks listed at the end of `ad-hoc-primitives.md` §2.3 are done. The rule itself has two readings (`reviews/first-or-last-structure-check-2026-12-23.md`, `reviews/binder-and-one-rule-check-2026-12-23.md`). **Unchecked.** Signatures, cones, sources over the apex, the core and the full image are on the sheet already (`spec/kernel-summary.md` §6), and the draft takes them from there. An earlier version, with two separate rules and no naturality clause, is in the history of this file. Below the line is the text, and after it what has to be checked.*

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
| first | covariant | `lim` |
| last | linear | covariant |

- **Covariant:** a morphism of the carriers acts on it. `lim` expressions, and initial models whose parameters are covariant, such as |X| and ⊤ ⊔ X.
- **`lim` expressions** are as on the sheet now: objects over Γ, carriers, ⊤, limits of `lim` expressions, and cotensors A\F, F/A, A\ᵐF by an object A over Γ.
- **Linear** expressions are the sources over the apex of the sheet now, "Cones": X, S ⊗ K, K ⊗ S, K × S, N ×_P S for a fibration N → P, and |S|, |S|_k, for S linear and K over Γ.
- There is no condition on the terms inside a signature, only on the sources and targets of its entries.
- A signature with the direction *first* has a base model t, as on the sheet now. Carriers may lie over an object of Γ.
- There is no entry S ≡ T between objects.

A **structure** σ of Σ on A is a substitution σ : Σ[A/X]. A **morphism** h : σ → τ has a map h_X for each carrier, a cell
```
σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d
```
for each operation, and for each cell r a cell of type ≡ between mv(σ_r ▹ T(h); k_u, k_v) and S(h) ◃ τ_r, with mv the generic moving coherence of the sheet now, and k_u, k_v the cells that move the ends of r along h. T(h) and S(h) are the actions of the expressions on h. At a limit in T, and at the ends of r, terms u over Σ are moved along h. The cell that moves a term u over the signature along h is computed from u: h_d at an entry d, the identity at a term over Γ, the pasting of the cells of its arguments at a coherence or a composite, and the cell of (nat) for u at S(h), T(h), any other former and an opaque definition. So opaque definitions may occur in u. *Why (nat) is not used for all of u:* that (nat) at an entry d gives h_d is a consequence of (nat-β), and its proof needs a morphism whose type already moves d by h_d (`reviews/theorem-r-new-packages-check-2026-12-23.md` §6). The program that computes this type recurses on the length of Σ and then on the size of T, and u is over the entries before the one in question, so it stops. A cell of type ≡ between morphisms is a cell for each carrier, and one level up for each entry.

*Examples.* For z : ⊤ → X, s : X → X this says that h preserves z and s. For a : X → A, b : X → B it says σ_a ≡ h ; τ_a and σ_b ≡ h ; τ_b, a map of cones.

### The rule

```
(form)     Σ a signature with a direction             ⟹   U_Σ : ⋆ for each carrier,   υ : Σ[U_Σ]
(lift)     σ : Σ[A]                                   ⟹   [σ] : υ → σ   (first)        [σ] : σ → υ   (last),      a morphism
(unit)                                                ⟹   [υ] ≡ 1,  as morphisms
(nat)      Γ, Σ ⊢ c : (S₁, …, Sₙ ▸ T), or a cell between such terms,   h : σ → τ a morphism
                                                      ⟹   c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ],   and for cells c of every dimension, relative to their ends
(nat-β)    the cell of (nat) for c at 1_σ             ≡   the coherence cell c[σ] ; T(1) ≡ S(1) ; c[σ],   σ any structure,   and for cells c of every dimension
                      In both, c may be a directed cell. h is a morphism, and never a cell between morphisms.
```
(nat) is stated for every signature whose sources and targets are covariant, whether or not it has a first or a last structure. The context of c is exactly Γ, Σ, S and T are expressions on which a morphism acts, and c is any term. It may contain opaque definitions, or pass through objects on which h does not act. (nat-β) fixes which cell (nat) gives, as (coh-β) does for the coherence rule. In particular (nat) at an entry d of Σ gives the cell h_d.

*Derived.*
- **Uniqueness.** Any two morphisms h, h′ : υ → σ (first), or σ → υ (last), are ≡. The object of these morphisms is contractible, at every level (`ad-hoc-primitives.md` §2.3, Lemma U). *Proof of the first level:* [–] is a term over the variable structure. For the direction *first*, (nat) gives [υ] ; h ≡ [σ], and [υ] ≡ 1. For *last*, h ; [υ] ≡ [σ].
- **Change of structure.** [σ] ; h ≡ [τ] for h : σ → τ (first), and h ; [τ] ≡ [σ] (last).
- **Composites.** The cell of (nat) at f ; h is the composite of those at f and at h, and T(f) ; T(h) ≡ T(f ; h).
- **Terms over a variable structure.** For c : W → T over Γ, Σ with W over Γ and the direction *first*, Λc := c[υ] : W → T(U) satisfies Λc ; T([σ]) ≡ c[σ], and it is the only one. So U_Σ is the limit of the carriers of all structures.

**Notation.** For the direction *first*: μΣ := U_Σ is the initial model, η := υ, rec_σ := [σ]. For *last*: ∀Φ := U_Φ is the last structure, π := υ, and Λc := [c]. When the targets are over Γ, Φ is a cone and ∀Φ its limit, with π ∘ Λc ≡ c. When a target contains the carrier, ∀Φ is a coinductive object.

### Instances
```
last                                                      first
A × B      ∀(a : W → A, b : W → B)                        U ⊗ V      μ(X, m : (U, V ▸ X))
f ×_C g    ∀(a, b, r : a ; f ≡ b ; g)                     A ⊔ B      μ(X, a : A → X, b : B → X)
f ↓ g      ∀(a, b, r : a ; f → b ; g)                     A ⊔_C B    μ(X, a, b, r : f ; a ≡ g ; b)
A\C, C/A   ∀(e : (A, W ▸ C)),  ∀(e : (W, A ▸ C))          ⟦Θ⟧        μ(X, Θ placed in the maps ⊤ → X)
A\ᵐC       ∀(e : A × W → C)                               ℕ          μ(X, z : ⊤ → X, s : X → X)
Core(Y)    ∀(e : |W| → Y)                                 |W|        μ(X, η : W → X, the grpd_1 datum of X)
streams    ∀(hd : X → A, tl : X → X)                      lists      μ(X, nil : ⊤ → X, cons : A × X → X)
```
For streams, a structure (C, h, t) gives [h, t] : C → ∀(hd, tl) with [h, t] ; hd ≡ h and [h, t] ; tl ≡ t ; [h, t]. Uniqueness is coinduction.

An object of cells with inverses at every level, all the way up, can be formed as a last structure. A point of it does not give a cell of type ≡, and no rule may say so: it is false in the model.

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
| Coinductive objects | no | yes, as last structures with the carrier in a target |

**Changes in other sections if it is adopted.** §1: the formers ∀, π, Λ, β, cone_h, u become U_Σ, υ, [σ], and the cells of (unit), (nat) and (nat-β). §10: the program that types a morphism serves both directions. Chapter 6 is the direction *last* and chapter 9 §9.3 the direction *first*. The derived cells (C1)–(C4) of chapter 9 are to be derived again from (unit) and (nat).

## The derivation of "Composites"

*Argument level, unread.* Let c be a term over Γ, Σ, and f : ρ → σ a morphism. For h : σ → τ there are two cells of one type: (nat) for c at f ; h, and the composite of (nat) at f and at h. Their difference is a loop δ(h).
1. Put σ, ρ and f into the context. The structures under σ, that is, (τ, h : σ → τ), are the structures of a signature Σ_σ. Its entries are those of Σ, the map h, and the cells h_d. So δ is a cell over Σ_σ.
2. (σ, 1_σ) is a structure of Σ_σ, and h is a morphism from it to (τ, h). So by (nat) one level up, δ(h) is δ(1_σ) moved along cells.
3. At h = 1_σ both cells are (nat) at f, up to coherence, by (nat-β). So δ(1_σ) is trivial, and δ(h) is.

T(f) ; T(h) ≡ T(f ; h) at a limit T is the same argument for its legs.

The same argument shows that (nat-β) determines the cell of (nat) (`ad-hoc-primitives.md` §2.3, Lemma). So that cell agrees with the one constructed in `brep-without-higher-cells.md` §6.

## To be checked

What `ad-hoc-primitives.md` §2.3 lists as open: that (nat-β) determines (nat), with step 2 at entries that are cells; Lemma U (read by this thread; it holds, and step 2 also needs that the contracted h′ is only ≡ to h, see below); canonicity; and coinductive objects together with finite depth. For this text:

1. "Composites" above.
2. That the program for the type of a morphism is total (`ad-hoc-primitives.md` §2.3).
3. Natural maps S(W) → S′(W) on the side of the apex, in the formula for morphisms of cones.

**Lemma U, step 2, at an operation or cell entry d.** The step contracts (h′, ℓ) to (h, 1).
- After h′_X is contracted to h_X, the type of ℓ_d is w(h_d) ≡ h′_d. Here w(h_d) is h_d composed with coherences, those of moving along refl. So h′_d contracts to w(h_d), and not to h_d itself.
- The cell k at this contracted morphism is k with w(h_d) put for h_d. That is not a coherence of k(h) as a variable, so step 2 as written does not apply.
- *Repair.* There is a coherence c_d : w(h_d) ≡ h_d, and the pair (h_d, c_d) lies in the family (y, w(h_d) ≡ y). Prove the statement at (h_d, c_d), which is (h, 1) and where the step is right. Then move it to the centre (w(h_d), refl), by (ind) along c_d with the statement as a later variable (chapter 3, "Induction into a telescope, and with later variables"). From the centre (ind) gives it at every (h′_d, ℓ_d).
- For a cell entry r the same holds one level up, since the component of a morphism at r is a cell of type ≡. The entries are treated in the order of Σ.
