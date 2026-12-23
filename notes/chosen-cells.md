# Every cell that a rule chooses, and the triangle that relates it (ledger S83)

*Thread "Check the strict inner interchange proof", 2026-12-22. By argument; nothing here is formalized. §3 has a second reading, whose fixes F1–F3 are applied (`archive/reviews/r6-chosen-cells-second-reading-2026-12-22.md`).*

**This table is part of adding a rule.** A PR that adds or changes a rule of `spec/kernel-summary.md` adds or changes its row here. `python3 tools/check_chosen_cells.py` lists the rule names of the summary that this note does not mention. It checks names only, not the argument in a row. The conditions of a rule's proof have their own list, `rule-conditions.toml` (`tools/check_rule_conditions.py`).

## 1. What is being tested

A rule may introduce cells that a user cannot replace by derived ones. If the rules also give a second cell with the same boundary, and no cell joins the two, then one of them can be twisted by an automorphism. That broke conservativity of the surface twice (`comparison-triangles.md`; `archive/reviews/semistrict-surface-heads-r6-collapse-test-2026-12-22.md` §3).

The test for a rule has two questions:
1. Is the whole package of data that the rule introduces determined up to contractible choice by the rule's inputs?
2. Is that provable **inside** the kernel, so that any two cells built from the package with one boundary are joined by a derivable `inv` cell?

Semantic contractibility answers only the first. The naturality of Λ passed the first and failed the second.

These are the forms that pass both. Every row of §2 names one of them.

| Form | Data | Why it passes |
|---|---|---|
| **(P)** property | a cell of type ≡ or an element of Inv, for an arrow that is already there | two elements of Inv(t) are joined, as Inv(t) is a property; two elements of a fibration type are compared through their cells |
| **(K)** coherence | a cell whose side condition is that both ends have one image | two of them are joined by the coherence rule one dimension up |
| **(B)** bi-invertible | a left inverse with one cell, a right inverse with one cell | each half is a point of a contractible fibre; the join is the standard composite |
| **(F)** fully faithful | a point y with one comparison R y ≅ x, and for arbitrary parallel u, u′ a lift of each θ : R u → R u′ with one comparison | two lifts v, v′ of θ have E_{v′}⁻ˡ E_v between their images, and its lift joins them |
| **(H)** half-adjoint | an adjoint, unit, counit and **one** triangle | `reviews/comparison-triangles-check-2026-12-22.md` §4 |
| **(D)** determined | one cell with one equation that fixes it, because the map it is whiskered with is an equivalence | cancellation of that equivalence |

What fails:
- two quasi-inverse comparisons with no triangle (the old η);
- half-adjoint data with the second triangle also given;
- a derived cell that is *also* given;
- a cell given for every object T or term c when the generic one determines the rest.

The last two are the ones that are easy to write by accident, since they read as harmless extra generality.

## 2. The table

### Chapters 1 to 4: core and invertible cells

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| (op), (coh) | coh[σ], coherence case | any other coherence with the same ends | (K) |
| (op), (coh) | coh[σ], operation case | another term with image τ_Δ | (K): equal image, so joined by a coherence |
| (refl) | refl_a | another term of a ≡ a that is joined to refl_a | nothing to relate: refl_a is the constant path |
| (ind) | ind(A; d; b, q, c), and comp(A; d) at (a, refl_a) | another term over (b, c) with a cell to d at refl_a, for example ind at another base joined to d | (F): joined by ind at the type of cells between them |
| (path) | path(t; w) and path°(t; w) | the pair for another witness of the same t | (P): Inv(t) is a property, so the two pairs are joined |
| (DES), (DES-inv), (COMP), (INV-fac), (INV-obj), (OP-inv), (S-conj), (CYL-ind), derived | terms of type ≡ | terms derived another way | (P), as for (path); (B) for two sets of inverse data |
| (GRPD-intro) | the datum (r_C, κ_C), by a substitution | another datum for the same C | (F): the datum's space is contractible (`notes/grpd-k-cotensor.md` §1), and Lemma R joins any s_C to r_C |
| (LIFT) | the lift and its comparison, at each row of its table (kernel summary §6) | a second lift of the same θ | (F), at every row; the rows are listed below by former |
| (G-abs) | abs(t), β_t, and the lifts one level up | a second section over G with the same restriction | (F): joined by (LIFT) at the next level |
| (EQ-pt), which gives (INV-pt) and invertibility at maps on a full sub-object; (GLB), (GRPD-intro-rel) | elements of Inv only, built by derived terms | – | (P) |
| `grpd_k`, `linv_p` data | s_C with ε_C; s_d with ε_d | two data for one object, for example from two clauses | (F): Lemma R for `grpd_k`; for `linv_p`, as maps into V_d, by (FULL-lift) |
| (proj), (inst), (fib) | the entries of an element of a fibration type | the recipe's cell and the projection of fib_j(𝒞; σ); the entries of two elements for one map | (H) for (CF-1): joined by cells of type ≡ (`kernel-without-marks-rules.md` §3.3). The other clauses: (P) |

### Chapters 6 and 9 §9.3: representability

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| entries of a signature | variables, with the comparisons d°, r° with the base | | inputs, not choices. A morphism has a component at each |
| (form), (lift) | the object and its structure; the morphism [σ], with a cell for each entry | another morphism υ → σ (first), σ → υ (last) | (F): Lemma U of `ad-hoc-primitives.md` §2.3 joins any two, at every level |
| (unit) | [υ ; f] ≡ f, with [υ] ≡ 1 as a case | the cell that Lemma U gives | (F), by Lemma U one level up |
| (nat) | nat_c(h) | h_d at an entry d; the pasting at a composite; nat_c(f) and nat_c(h) at f ; h; any other cell natural in h | (F): (nat-β) determines nat_c(h), so each of these is joined to it (the Lemma and "Composites", §2.3 there) |
| (nat-β) | nat_c(1_σ) ≡ the unit cell | a loop on nat_c(1_σ) that is given for every c, for example by (nat-β) for a composite | (F) for the cells that are natural in c and σ, by the same lemma one dimension up |
| (uniq) (derived) | u(θ), with π ∘ u(θ) ≡ θ | another cell with the same image | (F), by the theorem of `brep-without-higher-cells.md` §2 |
| (shape), an instance of (lift) and (unit) | rec ϑ with its cell, and rec(f\|_Θ) ≡ f | another map with the same restriction | (F): the two lines are inverse operations over Γ |
| (higher) (derived) | Λ on cells, with its comparison | η; naturality of Λ | (F). η and (C1) are derived, not given |
| the binder ∀Δ.Φ of older notes (derived) | β_σ, cone_h, u and w | | terms now. §§3.1, 3.2 are about the kernel that had them as rules |
| Legs at labelled entries | an element of Inv(r) for the leg r | another element of Inv(r) | (P) |
| Ch. 6 (J1), (J2) | uni^w with the comparison transfor E | | (F): uniqueness for limits |
| INIT, colimits, free objects, attaching | instances | | as (form), (lift); J1, J2 and LIFT are derived |

### Chapter 6: sub-objects

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| (FULL-form), (FULL-pr) | ι; pr(q) : Π(q ; ι) | another element of Π(q ; ι), for example π at q = w ; ⟨h; π⟩ | (P): each entry of Π is a property |
| (FULL-uni) | ⟨h; π⟩, ε_h | η, derived | (F) with the next row |
| (FULL-lift) | ᾱ, E_α | η_f ▹ ι against ε_{ι∘f} | (F): this is E |
| Core(Y) and its derived rules (CORE-uni), (CORE-cons), (CORE-η), (CORE-tail), (CORE-grpd) | ⟨h⟩, ε_h, ē, η, all derived terms of a limit | another tupling into the limit | (F): the limit's uniqueness joins them |
| T_k(Y), k ≥ 2, and its lifting rule | the factorisation of h through t, a derived term | another factorisation | (F): t is monic (`notes/k-core-theorem.md`), so they are joined |

### Chapter 9 §9.2: descent

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| Fib(X), (CF-1) | ℓ^♮, unit, ε^♮, τ_ℓ | τ_r | (H). τ_r is derived |
| Fib(X), (CF-hom) | the dual data on hom maps | the data at x, y : T → E, and those at the generic pair pulled back | (H), **if given at the generic pair only.** Wording repaired: §3.3 |
| Fib(X), (CF-wh) | elements of Inv for comparisons | | (P) |
| k-cells of Fib(X) | components on the lift data | the mates of the component on E | (D): the unit and counit components fix them |
| (FIL) | none: the fillers are supplied in a table, which is an index of the shape | the same head filled in another table | a different shape, related by the map τ (`notes/reviews/displayed-fillers-check-2026-12-23.md` §3) |
| Desc^μ | E_v with one boundary identification | two identifications, one for each face | one only, as stated |
| (DESC₀) | glue, gp with its Fib data, R_μ(gp e) ≅ e | two gluings of one e | (F) with the next row. The Fib data are determined by gp, by (H) |
| (DESC_{k+1}) | v, R_μ v ≅ θ | | (F). An `inv` θ meets the cocartesian condition, so the join of two lifts exists at a partial μ too |
| (DESC-univ), and the element of CC on the filler of (DESC_{k+1}) | an element of Inv, and of a fibration type | | (P) |
| (DESC-tr) | glued families and maps, with comparisons | the gluing by (DESC₀) when Y is a colimit | (F), **once stated as a lifting rule.** Wording repaired: §3.4. A lemma since 2026-12-22 (`archive/truncation-descent-derivation.md`) |
| (LOC-fib), derived since 2026-12-23 | Fib data on q_L; marks; that G → L and Loc(f) are maps of Fib | the pushout's universal property | (H) for the data. The rest are properties of maps that the pushout already gives: (P) |
| (DJ-cocart_L) | the lift structure of π_a : a ↓ C → C | another lift structure on π_a, for example one built from limits | (F): the data of a cocartesian fibration are unique up to contractible choice, as half-adjoint data at every level |
| (FIB-tr), (tr-mark), (tr-lift) | tr_c with one lax lift λ_c over c; for each distinguished χ and each candidate, a filler T ⇒ T′ with its comparison | a second filler over the same candidate; the cell from ℓ^♮ at a pseudo c; composites of base changes and of transports | (F): (tr-lift) is LIFT, so two fillers over one candidate are joined by LIFT₁. The comparisons (tr-ps), (tr-nat), (tr-comp) and (tr-map) are derived fillers. Fillers through different distinguished χ are compared by the derived (tr-cc). (tr-mark) is a mark: (P). Soundness of (tr-lift) for families is ledger E25 |

### Chapter 8: multimaps

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| (SLOT-coh) and (SLOT-coh⊗), all forms (bare, `inv` cells, rewriting and cylinder; `slot-coherence.md` §2.6; tensored form over Π ⊗ J, §2.7, whose (HR) cells are also identities semantically, `kernel-soundness.md` §41.1, joined to any other by (K)) | coherences for planar substitution; over a cylinder, the (HR) comparisons | another (SLOT-coh) head with the same boundary; **a slot-law cell built through BREP's rows (Lemma R) with the same boundary** | (K) against other heads. Against BREP-built cells: **open**. They are not joined by any given rule (`reviews/slot-coh-rewriting-collapse-test-2026-12-22.md` §3; owner "Settle chapter 8's multimap judgment") |
| (prod), so (A1) and (C1′) | witnesses for (path) at canonical comparisons | | (P) |
| (target), (source), (cut), (MIX-intro), derived | elements of Inv(□_t) | | (P) |
| (transport) | an element of Cocart built from given data; no cell is introduced | – | (P) |
| (CONN) | witnesses for (path) at two fixed squares | | (P) |
| Universal multimaps, rows, (GB-cut), (GB-dcut) | c with ε; d with its comparison | two goals over one b | (F). They are derived from BREP with the marks above. The shape-pair multimap is derived too, and must not also be given |

### Chapter 9 §9.1: h-levels

| Rule | Cells it introduces | A second cell with the same boundary | Verdict |
|---|---|---|---|
| `C : ⋆^{≤n}` | s_C, ε_C, fill_C; ctr_C at n = −2 | two fillers of one pair; ctr_C ∘ ! and 1_C at n = −2 | joined by the derived (T-fill) one level up. No triangle is needed, because every parallel pair above level n has a filler |
| (T-init), (T-hom-pt), derived | none: the fillers are terms | fillers derived another way | the same |

## 3. What was found

### 3.1 The cone cells at Φ = X_i, and the clauses (C3), (C4)

(C2) says that cone_h : h ∘ rec_σ ≅ rec_τ is a cell of model morphisms, with one component for each entry of Δ. That fixes it.

**Lemma.** *Let a, b be `inv` cells of model morphisms between the same two model morphisms μΔ → τ. Then a and b are joined by an `inv` cell of model morphisms.*
Proof. It is enough to take a loop l := a⁻ˡ b on rec_τ. It is a model morphism from the generic model to τ^{S¹} = τ ×_{τ×τ} τ, the pseudo limit, with the pointwise model (`binder-representability.md` §2, step 5). So is the constant loop. (INIT-J2) at τ^{S¹} joins the two, so l is conjugate to the identity loop, and so it is joined to it. (INIT-J2) uses (BREP-cone), (C2), η and the derived (C1) only, so there is no circle. The same with Sᵏ gives every higher level. ∎

So both sides of (C3), cone_{h;h′} and the paste of cone_h and cone_{h′}, are joined by a **derived** cell, and also cone at the identity and the identity. The spec gave a cell there as well. The clause (C4) then had to relate the two, and as worded it did not say so. The PR of the r6 test added a sentence for that. It is simpler to have only the derived one: (C3) is a consequence, and so is (C4). Compatibility of cone_h with an `inv` cell φ : h ⇒ h′ of model morphisms is also a consequence, since cone_h and the paste of φ with cone_{h′} have the same ends. The apex part of (C4), W ⊗ Dᵏ in place of W, is whiskering, because the cone cells are cells between maps out of ∀Δ.Φ.

### 3.2 The cone cells at a general Φ

(C2) mentions model morphisms, which exist only for Φ = X_i. For another Φ the cell cone_h : Φ(h)·π_σ ≅ π_τ was tied to β only by the words "coherent with the β cells". If that is not read as a rule, cone_h can be twisted: take automorphisms ζ_σ of the legs and replace cone_h by its conjugate by ζ_σ and ζ_τ. Composites and identities are preserved.

One cell with one triangle is enough. Write G for the generic model on the carriers ∀Δ.X_i, and rec_X : G → X for the leg model morphism over Γ, Δ. Take the instance

  u := cone_{rec_X} : Φ(rec_X)·π_G ≅ π_X   over Γ, Δ.

- **(C2_Φ)** *a cell w : u[G] ≅ Φ(κ)·π_G, where u[G] is u with G substituted for the variable model, and κ : rec_G ≅ 1 is the cell derived from the case X_i.*

*It fixes u.* Two choices of u differ by an automorphism ζ of the cone π_X. By Λ on cells, ζ is z ▹ π_X for an automorphism z of the identity of ∀Δ.Φ. At G the condition gives z ▹ π_G ≅ 1. Now π_G has the two-sided inverse L := Λ_Δ(Φ(rec_X)·−). By u, L(π_G) ≅ Λ_Δ(π_X) ≅ 1. By β at G and then Φ(κ), π_G ∘ L(c′) ≅ Φ(rec_G)·c′ ≅ c′. So z ≅ 1.

*The pair (u, w) is unique* (added after the second reading, F2). The kernel has no equations, so w is itself a chosen cell. Two choices w, w′ over one u differ by an automorphism α of the cell u[G]. Whiskering with π_G is an equivalence on cells of every dimension, by L. So α is joined to ζ[G] for an automorphism ζ : u ⇒ u over Γ, Δ, unique in the same sense. Then ζ joins (u, w) to (u, w′). The same argument one dimension up gives the uniqueness of the join.

*It gives the rest.* For h : σ → τ, cone_h is joined to the composite of Φ(h)(u_σ⁻ˡ), Φ at the cell cone_h of the case X_i, and u_τ. So for Φ ≠ X_i the rule gives only u and w, and cone_h for a general h is **notation** for that composite. Φ(h) acts here on a cone that factors through a leg, where the naturality of θ's arrows along h is derived (`reviews/lemma-cyl-check-2026-12-22.md` §6). If the rule also gave a cell cone_h for each h, it would be a derived cell that is also given, since at a variable h it is not an instance of u. Their laws for composites follow from §3.1, and their compatibility with β from (F).

This also shows what BREP adds to limits and initial models: ∀Δ.Φ is the limit of Φ at G, and u is the comparison of its legs.

### 3.3 (CF-hom)

"For all generalised elements x, y : T → E" reads, in a conclusion such as (DESC₀)'s, as a separate choice of lifts for each T. The data at T would then have a second version, pulled back from T := E × E. The spec now gives the data at the generic pair only.

### 3.4 (DESC-tr)

It said "base change is an equivalence" and named no cells. The spec now says that it is the schema LIFT of chapter 7 for base change, as (DESC₀) and (DESC_{k+1}) are for R_μ. No inverse functor with a unit and a counit is given.

### 3.5 Declared schemes

A scheme that is a property passes. A proof-relevant scheme, for example adjoints with two triangles, does not, and need not: its projections take the evidence as an argument, so two pieces of evidence give two data, as they should. Two conditions make this safe, and both are in the spec:
- projections of a proof-relevant scheme never drop the evidence (§3.9);
- FULL takes only property schemes in ms (§6.8), since its lifts would otherwise forget data.

How the checker recognises a property scheme is open (ledger S35, the property criterion). Until it is settled, only Inv, Ps, the object marks and schemes with a certificate of being a property may stand in ms.

## 4. What this does not show

- That conservativity holds. The table removes the known mechanism of failure.
- That the Agda encodings have the repaired form. `Binder/BrepCoh` has primitives for (C1) and (C3), which are now derived.
