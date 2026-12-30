# The rules are well typed at every signature

*2026-12-28, ledger S153, thread "Encode structures over ⋆ in Rocq". Argument level. The theorem and its proof (§§1 to 4) are read independently (`reviews/rules-typed-check-2026-12-28.md`). Its corrections R-1 to R-4 are written in, and the corrected text got a second look. §4.6 (cells of a cone in ⋆, F7) was added later the same day by "Verify the repaired inner interchange proof", whose reading had missed the case. It is read and holds (`reviews/cells-of-a-cone-in-the-sort-check-2026-12-28.md`; N-1 and N-2 are written in). The note is the paper proof of Thm 6 of `conjectures/outbox/complete-rocq-formalization.md` (a gap there before). f ; g is f first.*

## 0. Result

> **Theorem.** Let Δ be a signature over Γ (sheet §6), with any number of sources, nested signatures, X.N, carriers over an object and carriers over ⋆. Then
> 1. (form) and (lift) have well-formed types at every carrier and entry;
> 2. the type of the component h_e is a type, for every entry e and all σ, τ;
> 3. 1_σ is a morphism σ → σ;
> 4. in Γ ⊢ E ▷ δ, in all three forms, Γ, E is a context and δ a point of it. So (con) and (con-β) are well typed at every C that they allow.

For signatures without ⋆ this is an induction on the length of Δ. It never looks into a term (§§2, 3). `morphisms-by-contraction.md` §2 has its main step. Over ⋆ the same induction works once the parts of a morphism at El and at the cells o are written out (§4).

**The sheet had to say these things for this**, and it does. Each is judged by standard 14: does it make explicit what the sheet means, or does it change the kernel?

| | What | Where it is used | Kind |
|---|---|---|---|
| F1 | what a morphism has at El and at the cells o over ⋆. The formula for h_e can't be read at El: its left side would be (nat) at C := (X ▸ ⋆), which is no type of cells | §4 | explicit. The sheet says that a morphism preserves El and every o, and this says how |
| F2 | (nat) at w ≡ w′ is used at w′ := S(h) ; w[τ], a term of ⋆ *after a map*. For w = U(Ψ) that is of neither of the two forms of §8. And the sources of w and w′ are over Γ | §4.3 | the first part allows more types C and proves nothing new, since the case follows from the narrower clause. The second part excludes an inconsistent reading |
| F3 | a type t →_A u is formed only if A has no level of type ≡ | §1 | takes types away from the grammar. No rule or example on the sheet uses one, and the metatheory already assumed that there is none (§1) |
| F4 | El with its lifts is one entry, and so is each cell o with its inverse data. An initial part of Δ never cuts them | §4.1 | explicit. El is one family, and o is one equivalence |
| F5 | S(h) is (nat) over the initial part that the signature *records* with S. Before, it was the shortest part that has the entries S mentions | §§2, 5 | a better definition of the same strength. With it, unfolding an opaque definition commutes with the type of a morphism |
| F6 | mv in (arrow) at j ≥ 1 is (con) along its two cells. The sheet called it one coherence, but for j ≥ 2 the type ∂ᵢ need not be operation-free. *Withdrawn 2026-12-30 (S178(a)):* with the sphere and c in its context ∂ᵢ is operation-free, so mv is one coherence at every j (`reviews/sheet-s178a-mv-coherence-check-2026-12-30.md`) | §3 | withdrawn |
| F7, **dropped 2026-12-29** (§4.6) | (nat) at w → w′, and at cells ≡ between two elements of w → w′ or w ≡ w′, for terms of ⋆ with sources over Γ. A cell r : u → v of a cone in ⋆ has a component of this type | §4.6 | allows more types C and proves nothing new: derived from F2 (Lemma 2) |
| F8, 2026-12-29 | the map of a cell between families ends in a covariant expression, as the target of every other entry | §4.6 | refuses entries that only signatures without a universal structure can have |

## 1. Whiskering by a list of maps

Let k⃗ = (k₁ : S₁ → S₁′, …, kₙ : Sₙ → Sₙ′), where some k_i may be left out, and then S_i′ = S_i. Let c be a multimap (S⃗′ ▸ T) or a cell between such multimaps, of any dimension, in any gap g.

> **Lemma 1.** k⃗ ◃ c is one coherence over a planar tree. Its type is k⃗ ◃ A for c : A, where k⃗ ◃ (S⃗′ ▸ T) := (S⃗ ▸ T), k⃗ ◃ (t →_A u) := (k⃗ ◃ t →_{k⃗ ◃ A} k⃗ ◃ u), and the same with ≡. It commutes with substitution literally.

*Proof.* The tree has a root vertex with inputs S⃗′ and output T that carries the disk of A, in gap g, and a vertex S_i → S_i′ without cells for every i that is not left out. The input word is S⃗ with one shape in gap g, so the shapes stand together. By induction on the levels of A, k⃗ ◃ t and k⃗ ◃ u are typed, with the type k⃗ ◃ A.
- *All levels of type →.* The total cell of the tree is the top cell of the disk with the maps before it. Its boundary is the value of k⃗ ◃ t and k⃗ ◃ u, by the induction hypothesis. So SC holds, in the operation case.
- *Some levels of type ≡.* By F3 they are the top levels, so the type of c itself is a ≡ b. Contraction puts a for b and refl_a for c, then does the same one level down, until the disk with only levels → is left. After it the two ends of the type of k⃗ ◃ c are the same term, so SC holds, in the coherence case.
- A coherence takes its arguments by substitution, so it commutes with it. ∎

*Why F3.* Over (x, y, p : x ≡ y, q : x ≡ y, c : p → q) contraction removes y and p, and then q : x ≡ x has no end that is a new variable. So the context does not contract to a pasting context, and no coherence whiskers c. `rocq/Core/Typing.v` forms no such type, and `canonicity-without-marks.md` uses that there is none. The sheet's grammar allows it, and nothing on the sheet uses it.

*Can F3 be avoided?* Only by leaving such types out of the entries of a signature, which is the same restriction in a special place, or by a rule of its own for whiskering them. A cell of type ≡ stands for an invertible cell, and between two of them only ≡ is meant. So the grammar is where it belongs.

*n = 0.* The multimaps are points ( ▸ T), k⃗ is empty and k⃗ ◃ c is c. The same holds if every k_i is left out. In these cases k⃗ ◃ c is notation for c, and no coherence stands there.

## 2. The induction

Write Δ_{<e} for the entries before e. An initial part of a signature is a signature. For (mor) this is enough, since it asks for any signature and not for a first or a last one.

Let G be any context over Γ, and σ, τ structures of Δ over G. The type of a morphism h : σ → τ, the terms S(h) and the morphism 1_σ are defined by one recursion on the length of Δ:
```
at a carrier X          h_X : σ_X → τ_X                                                   (1_σ)_X := 1
S covariant             S(h) := h_X at S = X,   left out if S is recorded as over Γ,   1_{S(σ)}⟨h⟩ otherwise
at e : A, not ⋆         C_e  := S⃗(h) ◃ A[τ]                                                S⃗ the sources of e
                        h_e  : (S⃗(1) ◃ σ_e)⟨h⟩  ≡_{C_e}  S⃗(h) ◃ τ_e                        (1_σ)_e := the cell of (nat-β)
```
Here ⟨h⟩ in S(h) is (nat) at (S(σ) ▸ S(τ)), over the initial part Δ_S that Δ records with S, and ⟨h⟩ in h_e is (nat) at C_e over Δ_{<e}. For an operation, A[τ] is (S⃗(τ) ▸ T(τ)) and C_e is (S⃗(σ) ▸ T(τ)). For a cell r : u → v, C_e is S⃗(h) ◃ u[τ] → S⃗(h) ◃ v[τ].

**M(Δ)** is the telescope (τ : Δ, h : σ → τ) over G.

> **Proposition.** For every initial part Δ′ of Δ: (a) M(Δ′) is a telescope of types over G; (b) (σ, 1_σ) is a point of it; (c) both, and S(h) for every S over Δ′, commute with substitution in G and with instances of τ and h.

*Proof.* By induction on the length. Let Δ′ = (Δ_{<e}, e : A), and assume (a), (b), (c) for Δ_{<e} and its initial parts.

*S(h) is typed.* Let S be a source of e. S is typed over the recorded part Δ_S, which is an initial part of Δ_{<e}. (nat) over Δ_S needs four things.
1. M(Δ_S) with the point (σ, 1_σ): the induction hypothesis.
2. C := (S(σ) ▸ S(τ)) is a type over G, M(Δ_S): S[σ] and S[τ] are objects by substitution.
3. C is allowed: its source S(σ) is over G, and its target is a covariant expression in the carriers of τ, since S is one in those of Δ.
4. 1_{S(σ)} : C[σ, 1_σ]: this type is (S(σ) ▸ S(σ)).

So S(h) : S(σ) → S(τ), and S(1_σ) : S(σ) → S(σ) is its instance.

*h_e has a type.* C_e is a type over G, M(Δ_{<e}), τ_e: A[τ] is a type by substitution, and Lemma 1 gives the rest. It does not mention τ_e. It is allowed for (nat): all its multimaps have the sources S⃗(σ), over G, and the target T(τ), and T is covariant or over Γ. (A cell of a cone in ⋆ has T = ⋆. That case is §4.6.) The term S⃗(1) ◃ σ_e has the type S⃗(1) ◃ A[σ] by Lemma 1, and this is C_e[σ, 1_σ] literally, by (c) and since S⃗(1) is S⃗(h) at 1_σ. So the left side has type C_e. The right side has type C_e by Lemma 1. C_e is a type of cells or of multimaps, so ≡ over it is formed.

*1_σ.* The type of h_e at (σ, 1_σ) is (S⃗(1) ◃ σ_e)⟨1_σ⟩ ≡ S⃗(1) ◃ σ_e, literally the type of (nat-β) at C_e.

*A carrier* is clear. *(c)* A former binds the entries of Δ, and C and E are displayed, so substitution goes into its arguments only. The records are about bound variables, and a substitution in G does not change them. ∎

**Points where one could expect a problem.**
- *The ends u and v of a cell* may be any terms, also with (con) in them. They occur only as u[τ] and v[τ].
- *Several sources, any gap.* Only Lemma 1 sees them.
- *Nested signatures.* S is μΔ₁ or ∀Δ₁ with carriers of Δ in its open places. The proof uses only that S is an object over Δ_S and covariant. Nothing is computed inside Δ₁.
- *X.N* is a last structure whose cell r ends in P, and which mentions the entry x : X → P. So S(h) is over an initial part with X and x. The morphisms of X.N's own signature, for P = ⋆, are in §4.6.
- *A carrier X over an object B.* The entries p : X → B and o_d : d ; p ≡ w are entries with a target over Γ, and the text above covers them. An initial part may end between X and p.
- *`lim` targets, tensor sources, `grpd_k`, `trunc n`* are notations for entries.

## 3. The rules

**(form)** U_X : ⋆, and υ_e : A[υ_{<e}] is a type since Γ, Δ is a context.

**(lift)** [σ] : υ → σ is a point of the telescope of morphisms at two fixed structures. At each entry its type is the type of h_e at the earlier terms of [σ], a type by the Proposition. For last structures it is the same with σ → υ.

**(con) at (lift).** E is that telescope, and δ = [τ] is a point of it by (lift). **At (mor)** E = M(Δ) and δ = (A, σ, 1_σ), by the Proposition. **At (≡)** it is clear.

**(con)** in general: C is a type over Γ, E and p : C[δ], so C[e] is a type by substitution, and con(p)[δ] ≡ p is formed over C[δ].

**Inputs beside the carrier.** *Residuals:* [σ] : (W⃗ ▸ A\C) and [σ] ; υ ≡ σ are typed by one planar composite. The telescope (f, κ) has the point ([σ], the cell of (lift)). *(arrow):* c[0], c[1] and c[i] are planar coherences. For c[i] the root carries the disk of c in the gap before the slot of I, and the slot is filled by the vertex of i. Their shapes are neighbours in the input word, so the tree has a total cell, and SC holds for a displayed type whose ends have the value of its two boundaries. Such a type exists for every j: `../spec/05-derived-constructions.md` §5.3.1 writes one by recursion on j, whose lower faces are s[0], s[i], t[0], t[i] literally. mv(m; k, l) is one coherence at every j, over the sphere, c, a, b, e and the cells k and l (S178(a)). Contracting k and l leaves the planar context of c[e], so it is operation-free, and mv(m; refl, refl) ≡ m is a coherence of the coherence case. Until 2026-12-30 this paragraph had (con) at j ≥ 1 (F6, withdrawn).

**(prod), (img), (fill)** are not indexed by signatures. Their types are finitely many closed expressions over a generic context, and are typed by the parts above and by §8.

## 4. Carriers over ⋆

### 4.1 What the entries are

A family F over S is a context (W, p_F : W → S, λ_F), where λ_F is the lift data α, o, ℓ, c, j of Fib(S) (§7). W is the *total object* of F. For a list S⃗, S is S₁ ⊗ … ⊗ Sₙ, a covariant expression, and a multimap or a cell in the last gap out of S⃗ is one out of S by (lift). For the gap before S⃗ read the mirror.

- **X over ⋆** has one more entry El = (E, p : E → X, λ). *It is one entry (F4).* An initial part has all of it or none of it.
- **E counts as a covariant expression,** as the sheet's X.N does at N := ⊤: E is ⊤ ↓ X. So is the total object S ×_X E of t ; El, for t : S → X.
- **d over w,** with total object W → S of w: o_d : d ; El ≡ w is a map d̂ : W → E, the cell sq : d̂ ; p ≡ p_w ; d, and the datum that W → S ×_X E is invertible.
- **r : u → v over ω:** o_r says that two maps S ×_u E → E are joined by ≡, the transport r ▹ El and ω, and that their cells over X agree. If r is a cell ≡ between arrows, the same with cells ≡ between such maps. Directed cells of dimension 2 and higher are written as arrows (`directed-cells-over-the-sort.md`). The sources S ×_u E are covariant.

This is what "an equivalence over S⃗" and "a map of the total objects over S⃗" (sheet §6) say, written out.

### 4.2 What a morphism has there (F1)

| Entry | Component |
|---|---|
| E, p | h_E : E_σ → E_τ, h_p by the formula of §2, and **the datum that E_σ → σ_X ×_{τ_X} E_τ is invertible** |
| λ, the lift data | none |
| d̂, sq, and the two parts of o_r | by the formula of §2 |
| the inverse data of o_d | none. It is part of the entry o_d (F4) |

So "h preserves El" is El_σ ≡ h_X ; El_τ, an equivalence over σ_X. Lift data and inverse data are properties (§7, §4), so a component for them would add nothing: a morphism preserves them, by the uniqueness that makes them properties.

*Typing.* The square of h_E over h_X is p_σ ; h_X ≡ (1 ◃ p_σ)⟨h⟩ ≡ h_E ; p_τ. Its first cell is (nat) at this type over the part (X, E, p), where at 1_σ it is a unit coherence with (nat-β). The square gives the map E_σ → σ_X ×_{τ_X} E_τ, and its inverse data are types. For 1_σ take 1_E and (nat-β), and for the datum the derived inverse of E → X ×_X E. That map is the base change along 1, moved along the square of 1_σ. `rocq/Design/OverSortComponents.v` has the first of these, and `rocq/Design/CartesianIdentity.v` the second.

*The induction of §2 goes on.* The telescope M(Δ) now has no variable for some entries of Δ. The proof used of M(Δ_{<e}) only that it is a telescope with the point (σ, 1_σ), and that σ and τ are structures of all of Δ_{<e}. Both hold. S(h) for a source S that mentions the lift data, such as a pullback along α, is (nat) over the part up to and with El, at (S(σ) ▸ S(τ)). Nothing asks for a component at α.

*Why El may not be cut.* Over a part of El the lift data would look like ordinary entries, with components. A morphism of the whole signature does not give them, so S(h) could not be written. This is what goes wrong in `rocq/Design/OverSort.v` (S151 (i)).

### 4.3 Values that are not covariant (F2)

In d̂ : W → E the source W is the total object of w. There are two cases (§8).

**w = t ; G,** possibly after a map, with G over Γ or El. W is S ×_N G or S ×_X E, a covariant expression, and W(h) is as in §2.

**w = U(Ψ) over S = Core(Z).** Here El may stand in contravariant places of Ψ, as in Hom_⋆(El_a, El_b), so W = U(Ψ) is not covariant and 1_W⟨h⟩ is refused. But w is preserved:
```
κ_w  :  w[σ]  ≡  S(h) ; w[τ]                 (nat) at this type, from   w[σ] ≡ S(1) ; w[σ]
W(h) :=  |κ_w| followed by the projection     S(σ) ×_{S(τ)} W(τ) → W(τ)
```
The cell at 1_σ is the base change along S(1), moved along S(1) ≡ 1, which is (nat-β). The type is in the kernel an equivalence of total objects W(σ) ≡ S(σ) ×_{S(τ)} W(τ) and a cell of type ≡ between maps W(σ) → S(σ). (nat) is used at the first and then at the second. The second mentions the first, and at 1_σ it is moved along (con-β).

The right side of the type is w[τ] after the map S(h). It is not of the form t ; G, since U(Ψ) is no family over Γ, and not literally of the form U(Ψ′) → Core(Z′).

*It is no new strength.* Let Ψ_h be Ψ[τ] with S(h) put before every leaf t ; G in it, over Core(Z[σ]) in place of Core(Z[τ]). U(Ψ_h) is a term of ⋆ over Core(Z[σ]) of the second form, so the present clause allows C′ := (w[σ] ≡ U(Ψ_h)). And U(Ψ_h) ≡ S(h) ; U(Ψ[τ]) is derived: for a last Ψ by (lift) in both directions, since a limit over a base is stable under base change, and for a first Ψ since first structures restrict along maps of groupoids (`first-structures-restrict-over-groupoids.md`), and S(h) is one. If a leaf of Ψ is itself a U(Ψ′), this is an induction on the depth. At 1_σ both sides are moved along S(1) ≡ 1. So κ_w can be had from the present clause, as (nat) at C′ followed by this cell.

Then why change the text? With C′ the type of a morphism would contain Ψ_h, which is a program on Ψ, and the derived cell. With the wider clause it contains neither. This is the choice that the sheet makes for (nat) in general ("Why (nat) is a rule"). It is also sound for the reason that the sheet gives, that h preserves El and so what is built from it: `reviews/structures-over-the-sort-check-2026-12-27.md` §1 proves w[σ] ≡ S⃗(h) ; w[τ] in this form.

*The sources of w and w′ have to be over Γ* (R-1). Let Δ := (Z : ⋆), and let h : 0 → ⊤ start at the empty object. The type C := (const 0 ≡ const ⊤), between terms of ⋆ over Core(Z), has a term at Z := 0, since Core(0) is empty. With (nat) at this C it would have one at Z := ⊤, so 0 ≡ ⊤. In κ_w the source is S(σ), which is over G.

With W(h) in place of 1_W⟨h⟩ the types of the components at d̂ and sq are as in §2. C is (W(σ) ▸ E_τ), and a cell type between maps (W(σ) ▸ X_τ). Both have their sources over G and covariant targets.

### 4.4 Full over ⋆, and formers

The source H of the entry d in "X full over ⋆" is ∀(W; a, b : W → X; g : a ; El → b ; El). Its cell g ends in the base ⋆, which the sheet allows for cones, and so H is covariant. H(h) is 1⟨h⟩, over the recorded part, which has all of El. The same holds for the source of e. Their cells o_d and o_e are as in §4.1.

(form), (lift), (unit), and (nat) at the end, are as in §3. In (lift) the component at El is the equivalence El_υ ≡ [σ]_X ; El_σ.

### 4.5 The two signatures of S151

- *X over ⋆, S := T ×_E T along the lift map α, and an entry S → Y.* S(h) is (nat) over (X, El). ✓
- *X over ⋆, Y : ⋆, m : (Y, Y ▸ Y).* h_m : ((1, 1) ◃ σ_m)⟨h⟩ ≡ (h_Y, h_Y) ◃ τ_m, by Lemma 1. ✓

### 4.6 Cells of a cone that lie in ⋆ (F7)

*Added 2026-12-28 (M-2 of `reviews/morphisms-over-a-base-reading-2026-12-28.md`). §4.4 shows that such a cone is covariant as a source. It did not treat the morphisms of the cone's own signature.*

A last signature has no carrier over ⋆. But a cell r : u → v or u ≡ v of it may stand between families over its carrier W, such as u = a ; F for an earlier a : W → N and F over N. Examples are N ↓ X with P := ⋆, and so the total object E = ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻. By §2 a morphism h : σ → τ has at r
```
h_r : (S⃗(1) ◃ σ_r)⟨h⟩  ≡  S⃗(h) ◃ τ_r            C_r := ( S⃗(h) ; u[τ]  →  S⃗(h) ; v[τ] )
```
The cell r stands at the side, after S⃗ at ◁ and before S⃗ at ▷. In any other gap it is refused (sheet §6, *Bases*). Here S⃗(h) ; F is the pullback, and S⃗(h) ◃ m the pullback of a map m of total objects, with its cell over the source. *It is a type:* pullback along S⃗(h) is a term, so C_r[σ, 1_σ] is literally the type of S⃗(1) ◃ σ_r, as in §2. *Is C_r allowed for (nat)?* Its sources are over G. But ⋆ is no covariant expression, and until F7 the clause for terms of ⋆ had only w ≡ w′. So at → it was refused, and h_r, (lift), (unit) and (nat) had no type at these cones.

> **Lemma 2.** Let w and w′ be terms of ⋆ over G, M(Δ), or such terms after a map, with sources S⃗ over G. Let C be w → w′ or w ≡ w′, or a type of cells ≡ between two elements of such a type, of any dimension. From p : C[σ, 1_σ] one derives a term p⟨h⟩ : C with p⟨1_σ⟩ ≡ p, by (nat) at the types that F2 allows. So two elements of C that are ≡ at 1_σ are ≡ at every h.

*Proof.* Let w₀ := w[σ, 1_σ], a family over S⃗ that does not vary. F2 allows w₀ ≡ w, so there is c_w := refl⟨h⟩ : w₀ ≡ w, with c_w ≡ refl at 1_σ by (nat-β). The same for w′.
- *C = (w → w′) or (w ≡ w′).* Put p⟨h⟩ := c_w⁻¹ · p · c_{w′}. At 1_σ it is ≡ p by (nat-β) and units.
- *Two elements t, t′ of such a C, with q : t ≡ t′ at 1_σ.* Put t₀ := c_w · t · c_{w′}⁻¹ and t₀′ := c_w · t′ · c_{w′}⁻¹. They are maps w₀ → w₀′ over S⃗, so maps between total objects over G (from w₀′ to w₀ at ⋆⁻), with a cell over S⃗. The type t₀ ≡ t₀′ is a cell θ between these maps and a cell that says that θ lies over S⃗. Each is a type of cells between multimaps with sources and target over G, so (nat) applies to them as it stands. The two cells are (con) on the telescope with the two entries θ and ψ, where ψ is the cell over S⃗, and the value given for ψ is moved along θ⟨1_σ⟩ ≡ θ, which is (con-β). At 1_σ they are given by q. So t₀ ≡ t₀′ at every h, and conjugating back gives t ≡ t′. At h = 1_σ this is q, by (nat-β). For ≡ in place of →, the inverse data are a property.
- *Higher cells ≡.* The same conjugation, at the type between t₀ and t₀′. ∎

*So F7 is no new strength,* and it is sound because F2 is. Directed cells of dimension 2 and higher between w and w′ do not occur: they are written as arrows over S⃗ ⊗ ⟦Dʲ⟧ (`directed-cells-over-the-sort.md`), where the lemma applies with that source.

*Why the text should have it.* Without F7 the type of h_r has to be written with c_u and c_v. Then there are moves in the type of a morphism again, and only at this one kind of entry. With F7 the formula of §2 holds at every entry of a last signature. The second half of F7, cells ≡ over C, is what determination uses (`morphisms-by-contraction.md` §8a).

*Correction, 2026-12-29 (S165): the formula above does not work at a cut entry.* The external team found this (`reviews/f7-first-part-contraction.md`). The component h_r has two parts: a cell between maps of total objects, and the cell that says that it lies over S⃗. To type the second part one uses (nat) over the signature that ends with the first part of r alone. There τ_r is only a map m of total objects, without its cell q over the source. But the pullback S⃗(h) ◃ (m, q) uses q already in its map of total objects. So the first part of h_r, as written above, is not a term over the cut signature. The team's example with B(ℤ/2) shows that this is not a matter of notation: two choices of q over one m have different pullbacks.

*Repair* (2026-12-29). Do not pull back. Write both parts of r as entries between total objects, as the cells o_d and o_r in §4.1, and use the formula of §2 for each.

*The maps W(h).* Let w be a term of ⋆ over the source S⃗, with total object W and projection p. Along h it has a map W(h) : W(σ) → W(τ). For w = t ; G, W is covariant and W(h) is 1_W⟨h⟩. For w = U(Ψ) it is |κ_w| followed by the projection (§4.3).

*A map r = (m, q) : u → v at ⋆⁺* is m : W_u → W_v with q : m ; p_v ≡ p_u.
```
h¹_r :  (W_u(1) ; m_σ)⟨h⟩  ≡  W_u(h) ; m_τ        C := maps ( W_u(σ) ▸ W_v(τ) )
h²_r :  (W_u(1) ◃ q_σ)⟨h⟩  ≡  W_u(h) ◃ q_τ        C := ( W_u(h) ; m_τ ; p_v[τ]  ≡  W_u(h) ; p_u[τ] ),  cells between maps ( W_u(σ) ▸ S⃗(τ) )
```
At ⋆⁻ the map goes from W_v to W_u, and the same is written with u and v exchanged. *A cell ≡,* θ : a ≡ a′ with its second part θ̂, between maps a = (m, q) and a′ = (m′, q′) or between such cells, has the same two lines, with θ and θ̂ in place of m and q.

> **Condition.** The total object where m ends, W_v at ⋆⁺ and W_u at ⋆⁻, is a covariant expression in the carriers of the signature. This is a premise of the entry r, as it is for the target of every other entry.

- *All of these are types at every signature and at every cut.* The sources of C are over G and its target is covariant: W_v by the condition, and S⃗ since it is a source of the signature. The first line uses m_τ and not q_τ, so it is the same in the signature that ends with the first part of r. At h = 1_σ and τ = σ, C is literally the type of W_u(1) ; m_σ, or of W_u(1) ◃ q_σ. So this is the step of §2, and 1_σ has the cells of (nat-β).
- *Ends that are terms.* C is the type of W_u(h) ◃ θ_τ, so its ends are W_u(h) ; a[τ] and W_u(h) ; a′[τ], for any terms a and a′ over the entries before θ. No component at a or a′ occurs, and nothing depends on whether they are entries. (nat) at C carries W_u(1) ◃ θ_σ from h = 1_σ to h with both of its ends. That (W_u(1) ; a_σ)⟨h⟩ ≡ W_u(h) ; a_τ holds for a term a is a consequence, by determination, and not part of the type.
- *It agrees with the square* m_σ ; W_v(h) ≡ W_u(h) ; m_τ, since p⟨h⟩ ≡ p ; T(h) (sheet §6). It also agrees with the pullback formula, at a signature that has q: a map into S⃗(h)*W_v over S⃗(σ) is a map into W_v(τ) that lies over S⃗(h).
- *Determination* is that of §2, for the first part and then for the second.

*Why the condition is right.* Only W_v = U(Ψ) over Core(Z), with a carrier in Z, can fail it. For t ; G the total object is covariant.
- *No entry of a first or last signature is lost.* A first signature has no cell between families. In a last one the source of r is the carrier or X.N, and not Core(Z). So v is t ; G, or U(Ψ) after a map to a Core(Z) with Z over Γ, and W_v is covariant. The condition refuses entries only in signatures that are neither first nor last, and these have no universal structure.
- *What it says can be written out.* For a last Ψ, a map W_u → U(Ψ) over Core(Z) is by (lift) the same as the entries of Ψ at W_u, and these can be entries of the signature, each with its own conditions. This is how the sheet treats targets that are limits. An example is in `checker/vignettes/110-any-signature.ktt` ("it can be written out"). This is so for a covariant W_u. If u is itself a U(Ψ′) that is not covariant, W_u may be the source of a cell between families and not of an ordinary entry, and then what r says is refused in both forms. For a first Ψ it is a map into a first structure, which is no entry of a first signature either.
- *Sources stay as they are.* A U(Ψ) that is not covariant may be the value of an entry (§4.3) or the source u of r, since only W(h) is used there.
- *Inside a Ψ over Core(Z)* the condition is about the carriers of Ψ. The carriers around Ψ change only by pullback along Core(h), so no component at an entry of Ψ is taken along h, and they count as fixed here. A universe that is itself given by such maps needs this (`checker/vignettes/100-universe.ktt`).

*An earlier version* did without the condition. It wrote the left side as m_σ ; W_v(h). Then the two sides of h¹_r have no common C, and the type of h¹_θ needs a cell between them at each end of θ. If an end is a term, this cell had to be defined first, by a lemma that conjugates with κ_u and κ_v in every dimension. It was read and holds (`reviews/f7-cut-repair-reading-2026-12-29.md`, second and third reading; the text is in the history of this file, commit `5c2cb1ed9`). It is not needed: it covered one kind of entry that no signature with a universal structure has. (Standard 14: the definition of the signature was wrong, not the rule too weak.)

*F7 is dropped from the sheet* (P-3, 2026-12-29). No component of a morphism uses C := w → w′ any more, and determination at these entries is shown above. A cell p⟨h⟩ at such a C is still derived, by Lemma 2, whose proof uses only F2. So nothing is lost. The clause w ≡ w′, with cells ≡ over it, stays: El and κ_w use it.

*The restriction to ≡ was not needed.* `structures-over-a-base.md` §5 had kept it because a map w[σ] → w[τ] might carry h covariantly into a contravariant place of w. But every w that is allowed here satisfies w₀ ≡ w, so no direction is left in it.

## 5. Opaque definitions

`opaque-definitions.md` §4.1 and Thm 13 of the outbox file say: (i) replacing every opaque symbol o by its body b_o sends derivable judgments to derivable ones; (ii) so a judgment that mentions no opaque symbol is derivable with definitions iff it is derivable without. `morphisms-by-contraction.md` §3 (3) says that the type of a morphism commutes with unfolding literally. **(i) fails literally if a definition drops a parameter,** if S(h) depends on which entries S mentions, as on the sheet until 2026-12-28.
- *The shortest initial part,* as the sheet had it. Let Δ = (X; a, b : ⊤ → X; e : F → X) with F := ∀(W; r : ! ; o(a, b) ≡ ! ; a), for the opaque o(x, y) := x ; 1_X. F(h) is (nat) over (X, a, b), and after unfolding it is (nat) over (X, a). These are different terms, so the types of h_e differ.
- *"Left out if S has no entry of Δ".* Let o(x) := 0 : ⊤ → ℕ and F := ∀(W; r : ! ; o(a) ≡ ! ; 0). Before unfolding F(h) is 1⟨h⟩, and after it F is over Γ and is left out.

**The definition of S(h) was at fault,** since it searched S for entries. Now the signature records with each source S the initial part Δ_S over which S is typed, or that S is over Γ (F5). A record of this kind is what chapter 1 asks for: an expression records its premises. Unfolding keeps the record, and |S| is still typed over Δ_S. So both examples unfold literally, and so do lists of definitions in which a later one is about an earlier one. Then (i) holds, and (ii) follows. If |S| lies over Γ and the record says Δ_S, then 1_S⟨h⟩ is (nat) at a type that no entry varies, which is allowed.

*What it costs.* One phrase on the sheet. The elaborator records the shortest part, so a user sees no difference. Two records for one S should give types of h_e that are equal up to derived cells, by (nat-β) and (con). That is not written out, and nothing here uses it.

*Two ways that were not taken.* The condition that every parameter occurs in the body would restrict definitions for the sake of a proof. Replacing the body b by some b̂ ≡ b that mentions every parameter changes the types that the bodies of later definitions are checked against, and they would have to be moved along b̂ ≡ b (R-4).

The condition on the sheet that a body is not a single variable stays. Contraction needs it, and so does this section: for o(X) with body X, the unfolding would turn 1_{o(X)}⟨h⟩ into h_X.

## 6. Where the sheet says it

`../spec/kernel-summary.md`: F3 in §1; F1, F4 and F5 in §6, "Structures and morphisms"; F2 in the condition on C in §6; F6 after (arrow). F7 was there from 2026-12-28 to 29. F8 in §6, "Structures and morphisms".

## 7. What this does not show

That the rules are sound, or that (nat) at the types of §4.3 is canonical: see `kernel-soundness.md` and `structures-over-the-sort-canonicity.md`. The typing of the derived rules of sheet §11. The recursion for ∂ᵢ is taken from chapter 5 and not proved again.
