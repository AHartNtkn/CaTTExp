# Canonicity for the kernel without marks

*2026-12-23, ledger S101. By "Find unbiased rules for the kernel". Object: the rules of `kernel-without-marks.md` (**N**) §1.1–1.2 as revised, and `kernel-without-marks-rules.md` (**R**) §3. This continues `kernel-soundness.md` §55.3, which sketches the argument for the earlier form of the rules. Argument level. **Checked 2026-12-23** (`reviews/canonicity-without-marks-check-2026-12-23.md`): it stands. The points of that check are applied below. It is relative to what the present canonicity proof is relative to (§7). One of those inputs, (Syn-Pair) clause 1, is open, so canonicity itself is not proved: `canonicity-without-marks-assembled.md`.*

## 0. Result

**Canonicity does not break, and most rows get shorter.** In the gluing, t ≡ u is read as a space of paths, so the rules that read invertibility need no separate lemma about marks.

| Rule | Row | New input |
|---|---|---|
| t ≡ u | §2: paths upstairs over the path that the syntactic term names | Lemma 1 (every syntactic path is a term) |
| refl | constant path | none |
| (path), all six witnesses | §3: one lemma, plus the present `inv` row of each witness. (coh≡) is the witness `coh` | none |
| (ind), comp | §4: transport. H6b is no longer a hypothesis | none |
| (ind) with a fibration type as motive or on an entry | §4: these types are properties upstairs | the present property certificates |
| fibration types, (fib), πᵢ, inst | §5: a displayed property, proved level by level | none beyond §56 of `kernel-soundness.md` |
| FULL | §6 | none |

Four further results:
1. **Canonicity at ≡ (Theorem 5).** For a pasting context Θ, every closed c : e_Θ w ≡ e_Θ w′ is ≡ to e_Θ of a coherence. So w and w′ have the same strict value. The present kernel states this only for cells with a mark.
2. **(ind) with motive ⋆ adds nothing (Proposition 4).** It can be defined as the constant object d, and if it is a rule its value is ≡ to d. So P9 of the degenerate-instances review needs no soundness row.
3. **Naturality of every term along ≡ comes from the type theory** (§4.2). Types with ≡, refl and (ind) form a path category. Today this is proved head by head, for `inv` cylinders.
4. **The gluing needs no right maps (§7.1).** The reflections in the rows for ⊗, colimits, INIT, descent and localization go.

## 1. The syntactic side

**The marking.** For a context Ξ let D be the set of cells t : a → b over Ξ for which Inv(t) = (c : a ≡ b, d : |c| ≡ t) has an element. Part I of the marked gluing asks the following of a marking (its §1). All of it is proved.

| Part I asks | Here |
|---|---|
| two inverse candidates with marked laws, themselves marked | N 3.4, 3.5 |
| closed under finite bi-inverse data | (path) at `data` |
| contains the coherences | (path) at `coh` |
| propagates through operations and tensor slots | N 3.6, 3.7 |
| invariant under replacing a cell by a joined one | N 3.8 |
| stable under substitution and strict maps | (c, d)[σ]; and (ind) for the action of a term |

So Part I applies as it stands and gives the presentation E_D: its cells at given ends are the terms, and two of them lie in one component iff a cell of D joins them. Write G = E_D(⊤, –).

> **Lemma 1.** Let t, u be parallel cells over Ξ. Then c ↦ |c| induces an equivalence from the ∞-groupoid of terms of t ≡ u (with its iterated ≡ as higher cells) to the space of paths from t to u in E_D at fixed ends.

*Proof.* By Part I, a path from t to u is represented by a cell of D from t to u, unique up to a cell of D, and so on upwards.
- *Surjective on components.* A cell s of D has (c, d) : Inv(s), so |c| ≡ s.
- *On paths.* Inv(s) is a property (N 3.2). So |·| has fibres that are properties, and c ≡ c′ → |c| ≡ |c′| is an equivalence (N 3.3 and the same argument one level up). A path from |c| to |c′| is, by the first step one dimension up, a term of |c| ≡ |c′|. ∎

*As a statement about spaces.* The levelwise statements are about one map: Φ₀ := id, Φ_{k+1}(e) := |ap_{Φ_k}(e)|. It is globular by construction, and ap and |·| respect refl and composition up to ≡, by (ind). So Φ is a map of ∞-groupoids from the terms of t ≡ u (§4.2) to the paths of E_D. By the proof above it is an isomorphism on all homotopy groups at all base points, hence an equivalence.

*Saturation.* The equivalences of E_D are exactly the cells of D. Let t be an equivalence of E_D. An equivalence in the inductive sense has a well-founded witness: an inverse g and 2-cells α, β that are equivalences at an earlier stage. All of these are represented by terms. By induction α and β are in D, so they come from ≡-cells. Then (path) at `data` puts t in D.

This is where the rule (path) is needed for canonicity. Without `data`, D would not be saturated, and there would be paths in E_D that no term names.

*At objects* the lemma reads the same, with A = ⋆ and N 3.4 for maps. *At t ≡ u over a type ≡* there are no directed cells, and the lemma is not needed: iterated paths are iterated terms by definition.

Write γ(c) for the path that c names.

## 2. The clause for t ≡ u

A glued object is a triple (S, X, s : S → GX). A glued cell t is a term t° with a cell t′ of S and an identification of s t′ with t°, at the glued ends.

> **Clause (≡).** Let t, u be parallel glued cells, or glued elements of any type. A glued element of t ≡ u is a term c : t° ≡ u° together with a path c′ from t′ to u′ in the space of displayed cells, **over γ(c)**.

- *It is a type of the gluing.* Displayed cells form a fibration over syntactic ones, so paths over a given path form a fibration over the ends.
- *It is the right one.* By Lemma 1, pairs (c, c′) are exactly the paths from t to u in the space of glued cells. So **glued ≡ is the path space of the gluing.** §55.3 calls this "the marked core of Gl".
- *Iterated ≡.* The clause applied to c ≡ c₁ gives paths between paths.
- *Multimaps* (t, u : 𝑋⃗ ▸ Z): the same, in the space of displayed multimaps.
- *Difference from now.* Today a cell is marked upstairs if it is an equivalence there, and a separate statement (H6b) turns the equivalence into a path. Here the path is the datum, and the equivalence is |c|.

**refl.** The constant path at t′, over γ(refl) = the constant path.

**|c|.** The cell underlying the path c′. |c| is defined by (ind) at the motive a → b with base 1. Its glued value by §4 is a section of that family with value 1 at the centre. "Underlying cell" is another. The space of such sections is contractible, so they agree.

## 3. (path), at every witness

> **Lemma 2.** Let t be a glued cell from a to b, and (c°, d°) : Inv(t°) a syntactic element. The space of glued elements of Inv(t) over (c°, d°) is contractible if t′ is an equivalence of S (over the equivalence t°), and empty otherwise.

*Proof.* Glued Inv(t) is the fibre over t of the map from paths to cells, in the glued space of cells from a to b. Homs of the gluing are pullbacks of complete ∞-categories, so they are complete, and that map is the inclusion of the equivalences. So the fibre is contractible or empty. The same holds in the syntax by Lemma 1. A map between contractible spaces has contractible fibres.

It remains that t is an equivalence of the gluing iff t° ∈ D and t′ is an equivalence. (⇒) The projections preserve equivalences. (⇐) The core is a right adjoint, so it preserves the pullbacks that form the homs of the gluing. So two invertible components, with the identification between them, give an invertible cell. ∎

So for each witness w, one thing has to be shown: **the displayed cell t′ is an equivalence.** Then path(t; w) and path°(t; w) are interpreted together, by the point of the fibre over (path(t°; w), path°(t°; w)). No choice is involved beyond a contractible one, and Lemma S makes it strict.

| Witness | Why t′ is an equivalence | Present row |
|---|---|---|
| `coh` | in the displayed object, as in any model, a coherence of the coherence case is sent to an equivalence, because its two sides have the same value in the pasting shape, whose spaces of cells are sets | P1 of `theorem-r-proof.md`. At a (SLOT-coh) head: `kernel-soundness.md` §57, which rests on (Syn-Pair) clause 1 |
| `cmp` | it is a comparison that the universal property states to be an equivalence, under that property's premises, solved upstairs over the syntactic one. Not covered: the units and counits of (CF-1), the arrow of (tr-lift) at k = 0, λ_c of (FIB-tr), lax legs (`reviews/kernel-without-marks-soundness-read-2026-12-23.md` §2) | P2, P3, P8, P9; the row of each former |
| `lift(i)` | the restriction functor of the row is fully faithful upstairs over the syntactic one, so it reflects equivalences. θ′ is one, by the value of i | (LIFT-inv) |
| `data(s, s′; l, r)` | the values of l and r are paths, so t′ has a left and a right inverse up to paths | bi-inverse lemma, `kernel-soundness.md` §38.7 |
| `const` | an equivalence of tensors, or the square of a constant map | (A1), (C1′), (CONN) |

At `data` nothing infinite is read, because l and r are elements of ≡ and so already paths. This is what fails in C for a tower, and there is no rule here that supplies one.

## 4. (ind) and comp

### 4.1 At a point

Let E be the telescope (b : B, c : a ≡ b), and A a type over it.
1. *E is contractible in the gluing.* By clause (≡), a glued point is a point b and a path to it from a. This is a based path space. No lemma is needed. P10a of `theorem-r-proof.md` needed H6b here.
2. *A is a family over E.* Its formers act along paths upstairs. This is (Core_J), as now.
3. *The value.* Let ê be the path from (a, refl) to (b, c), and transport the displayed d along it. This lies over the transport of d° along γ(c), which has to be compared with ind(A; d; b, c)°. Both are sections of the realized family G(A) over G(E), with value d at the centre up to comp°. G(E) is contractible, so they are joined, uniquely up to contractible choice. Move the displayed value along this join.
4. *comp.* At (a, refl) the path ê is constant, so the displayed ind is d′ up to a path over γ(comp°). By clause (≡) that is a value for comp.

Step 3 uses that p ↦ ind(A; d; p)° is a section as a map of spaces, and not only on points. That is §4.2.

### 4.2 Why syntactic terms act on paths

> **Proposition 3.** With ≡ as identity type, the contexts of the kernel form a path category in the sense of van den Berg, *Path categories and propositional identity types* ([arXiv:1604.06001](https://arxiv.org/abs/1604.06001)). So every term is a map in it, and acts on spaces of closed elements, with all higher coherence.

*Argument.* Theorem 6.5 there says that the syntactic category of a type theory with propositional identity types is a path category. Its hypotheses, against our rules:
- *Computation up to a term* is what comp is. No Σ- or Π-types are needed.
- *The elimination rule has an extra context Δ(b, c).* Our (ind) does not. It is derived (`ind-without-marks.md` Prop. 1, Rocq `ind_in`).
- *Identity types at every type.* ≡ exists at ⋆, →, ≡ and multimap types. It does not exist at the five fibration types (R §3.1). There take the type with one element as t ≡ t′. The rule it needs is that a goal over e : Q(p) follows from the goal at one element. That is N §1.1's clause for entries with a fibration structure, at c := refl.
- *Elimination into every type.* The motive ⋆ is excluded in N. Proposition 4 supplies it.

A path category is a category of fibrant objects in which every object is cofibrant. So its mapping spaces out of ⊤ exist, and fibrations give homotopy pullbacks. ∎

This replaces, on the syntactic side, the action of terms on `inv` cylinders, which was proved by recursion over the heads of A.

> **Proposition 4 (motive ⋆).** Put ind(⋆; X; b, c) := X. This satisfies (ind) and comp, with comp := refl_X. If ind at ⋆ is instead a rule with values X_{b,c}, then X_{b,c} ≡ X.

*Proof.* The type ⋆ does not depend on (b, c), and d = X is a term over Γ, so X : ⋆ is a term over Γ, b, c. For the second claim, use (ind) at the motive X_{b,c} ≡_⋆ X, which is a cell type, with base comp. ∎

For a telescope that starts with an object, (X : ⋆, A₂(X; b, c)), the base for A₂ is d₂ itself, with no move. With variables Θ(b, c) after the entry and d an object over Θ[a, refl], take d at the variables moved back along c.

### 4.3 At a cube J, and under binders

Theorem R asks for values at J-diagrams, whose syntactic part is the span translation. A type t ≡ u over Γ^J is a tuple: a ≡-cell at each vertex, and at each leg a ≡-cell between ≡-cells. Nothing directed lies over a ≡-type, so the whole translation of a ≡-term is made of ≡-cells. What is needed at a leg λ, for each new head:
- *refl:* λ·refl ≡ refl along the square of the ends, by (ind) on that square.
- *path and path°, together.* The image under λ of (path, path°) at the source, and (path, path°) at the target, are two elements of Inv of joined cells. Inv is a property, so they are joined. **The witness does not matter**, so this is one clause for all six.
- *(ind):* ind over Γ^J at the motive A^J and the telescope (b^J, c^J), as `cyl-ind-row-slot-heads.md` (R-syn) has it. (b^J, c^J) is a telescope of ≡-cells based at a^J, so it is contractible.
- *coh:* the naturality cell of a coherence along a directed leg, as now (`hr-without-a-rule.md`). Its squares are ≡-cells.

*Upstairs* the package is P10 with a simpler P10a: E(J) is a based path space by clause (≡), not by H6b. P10b is unchanged. (E) and (S) are strict. (I) holds up to κ_t, as for every head in the gluing. In 4.1 step 4 this adds the path κ to comp.

**H6b.** It was used in P10, in (S-conj), and at `inv` entries of (SLOT-coh). The second is gone. In the first and third the path is given by the clause. What was true in H6b is now Lemma 2, which is about finite data only.

## 5. The fibration types

Let Q be one of `Cocart`, `Cart`, `Dist`, `DistPres`, `CC`, and let e° be a term of Q(p°).

> **Clause (Q).** A glued element of Q(p) over e° is the property that the glued p has the structure Q. Explicitly: the displayed p′ has it, over the realization of p°.

- *It is a property.* For `Cocart` and `Cart`: adjoint data for one map are unique, and so are the marks and the hom clause, by induction on the level (`property-certificates.md` §§4.1–4.2, `kernel-soundness.md` row 54). The other three are families of elements of Inv.
- *Projections.* Let e be a glued element. The projections πᵢ(e°) are fixed terms, and values over **them** are needed. Take the glued adjoint data for p, and map them to the syntactic ones. Both spaces are contractible, so the fibre over (πᵢ(e°))ᵢ is contractible. Its point is the value of the projections. For the hom clause and the whiskering clause the value is again a property. inst(e; δ) is an instance of a ∀-clause of the property.
- So projections need not compute. On the syntactic side this uses that two families of adjoint data are joined, which is Claim 3.1 of R. It is needed for the five cell clauses only.
- *Motive or entry of (ind).* Transport of a property along a path, and a goal over a property.

**(fib).** Let 𝒞 be a certificate with templates j. Say that a glued p has Qⁿ if the clauses of Q hold down to level n. In C and in the gluing, Q is the conjunction of all Qⁿ, since the definition of a cocartesian fibration reads finitely many levels at a time (Gepner–Heine, Def. 3.2.6, as used in §56).

> **Claim.** For every template j and every glued σ : Θ_j, the root of j at σ has Q_j.

*Argument.* Follow the present stages: first `Dist` and `Cocart` and `Cart` without the whiskering clause, then `DistPres`, then the rest. In each stage prove Qⁿ for all templates and all σ at once, by induction on n.
- *Cell clauses.* The recipe's cells are terms in which 𝒞 does not occur, so they have glued values. The clauses of type ≡ or Inv have paths as values, so the entries are genuine equivalences.
- *A member in which 𝒞 does not occur* is a glued element of its type, so it has the full property.
- *A member fibᵢ(𝒞; τ)* with τ free of 𝒞. Then τ[σ] is a glued tuple, and level n − 1 is the induction hypothesis at i and τ[σ].
- *A member moved along a cell of type ≡ that is free of 𝒞.* Qⁿ⁻¹ is a property of a glued map, so it is transported along the path.
- *∀-clauses.* The variable δ ranges over glued elements. In `DistPres` the hypothesis δ : Dist(χ) is a full property from the earlier stage, not one cut at n. ∎

The value of fib_j(𝒞; σ) is this property, over the term itself. The condition that 𝒞 occurs only at the head of a member is what the third case needs: with inst applied to an instance of 𝒞, the hypothesis would be needed at a level it has not reached. That is the known counterexample.

*Compared with §39.6.* There a tower of marks had to be tested against a right map. Here every ≡-entry is a genuine equivalence by its value, and no tower concludes ≡. So the tower test is used for the structure Q only, where finite levels are enough.

## 6. The other formers

- **FULL.** Π(x) is a list of Inv(cᵢ(x)) and fibration types. The test at a displayed point z over q is that Π has a glued element at z over pr(q). By Lemma 2 and clause (Q) this is a property, and it is invariant under paths by §4. So the displayed Full is a union of components, as now. pr(q) is the point of the contractible fibre. In a diagram the test is over j/J, as now (P8).
- **Marked entries in signatures.** The rules have no entry of type ≡ (PR 2650). An entry is an arrow with a label `inv`, `ps` or `mix`, and the bound context is computed to contain the entries of Inv. So this is the present row for marked entries. A displayed algebra satisfies the condition on the displayed cell, and by Lemma 2 the Inv-entries then have a contractible space of values.
- **Labels** in μ, on A\ᵐC, and on planar contexts say where Inv-data are present. The displayed cones and labellings carry the values of these data.
- **The reading of ind in the side condition of (coh)** (R §4, not adopted). Upstairs nothing changes. Contract the ≡-entries of Δ, and the filler is then P1's over a shape whose spaces of cells are sets. So this choice does not depend on canonicity, only on the soundness of the reading.

## 7. Canonicity

> **Theorem 5 [argued].** Let Θ be a pasting context, η its generic diagram and e_Θ the substitution of η, as in C5⁺.
> 1. *(Arrows, as now.)* Every closed a : e_Θ w → e_Θ w′ is ≡ to e_Θ v, for a CaTT term v : w → w′.
> 2. *(≡.)* Every closed c : e_Θ w ≡ e_Θ w′ is ≡ to path(κ; coh)[η], for a coherence κ : w → w′ over the support of w. In particular w and w′ have the same strict value.

*Proof.* The free shape is interpreted by the triple (P, ⟦Θ⟧, e_P), where P is the pasting shape.
1. As in the present proof. The joining path in E_D is a term by Lemma 1.
2. The value of c is a path c′ in P between the charts of w and w′, over γ(c). P is gaunt, so its spaces of cells are sets. So the charts are equal and c′ is constant. The charts are the strict values. A term and its strict value have the same support, which is a pasting context, so the side condition of the coherence case holds and κ exists. path(κ; coh)[η] has a value over γ of itself, and it is constant too. So γ(c) and γ(path(κ; coh)[η]) are images of one path of P, and they are joined at fixed ends. By Lemma 1 they are joined by a term. (In other words, e_P sends a constant path of P to refl.) ∎

For w, w′ objects, w = w′ and c ≡ refl. **So in ⟦Θ⟧ the kernel proves nothing invertible beyond the coherences.** Every other closed c : a ≡ b is joined to path(|c|; data(…)) with data from (ind) (§55.3).

**What this rests on.** Nothing below is new.
- The core presentation (Part I) and the rows of the directed formers in the gluing, at their present status.
- (Syn-Pair) clause 1, or its replacement, for (SLOT-coh) (`kernel-soundness.md` §57.1). S101 does not help there and does not hurt.
- The certificates of `property-certificates.md` §§4.1–4.2 and §56 for (FIB-coind).
- N §3.

**What drops out:** H6b; transfer of `inv` and `ps` in §39.4; §39.6 for `inv`; the comparison q and the supplied comparisons of §46.3; the set-up of `mark-schemes.md` §9 for marks that are now types.

### 7.1 Right maps are not needed

In the present proof the comparison s : S → GX of a glued object is a *right* map, and several formers are followed by a reflection into right maps (Part II of the marked gluing). A map is right when a tower upstairs over equivalences has an equivalence as its root.

> **Proposition 6 [argued].** For the rules of S101, every map s may be allowed. The gluing is then the plain comma C ↓ G, and no former needs a reflection.

*Argument.* Go through the uses of the right class.

| Use | Without it |
|---|---|
| the clock (Part II §3), towers of `inv` (§39.6) | no rule concludes ≡ from a tower |
| equivalences of glued cells are detected in both components | true in any pullback of complete ∞-categories |
| ⊗ | displayed part S ⊗ T → GX ⊗ GY → G(X ⊗ Y), the usual gluing along a lax monoidal functor |
| residuals, limits, FULL | the pullbacks of the present table; they never needed a reflection |
| colimits | colim S_i → colim GX_i → G(colim X_i) |
| INIT | the initial algebra for displayed sources and targets in the slice C/G(M₀). The slice is presentable, and S′ is the plain functor |
| descent (Part III §2) | the displayed base is the colimit S₀ itself. Over S₀ the data are already "exactly a strong arrow into the restriction of P". The step that extends them along the left map S₀ → S is not needed, nor is the condition on the fibre maps d_z. Pseudo universality is the ordinary one over S₀ |
| (LOC-fib) (Part III §3) | the fibrewise localization in C with its map to the syntactic one. The factorization step goes |
| the displayed part of a (SLOT-coh) head (`kernel-soundness.md` §57 step 5), a lift of ω along s | no lift. Keep the displayed cell d(p_A)′ and paste G(ω) into the comparison square. ω is invertible, so the square stays invertible |
| the fibration structures | §5: finite levels |

What Part III §1 does on the syntactic side is unchanged. ∎

By `kernel-soundness.md` §53.2 the present kernel has no tower source of `inv` either. So the same simplification should hold for it, if (FIB-coind) is read as in §5 and not through the tower test. This also makes the pair structure on the gluing the standard one in §57.1 (W3), but (Syn-Pair) clause 1 is still needed.

## 8. After the check

Closed: Lemma 1 for spaces, the direction (⇐) of Lemma 2, saturation, the missing row of Proposition 6. The theorem number in §4.2 was compared with the text of the paper.

Added after the check, and read since (`reviews/canonicity-without-marks-check-2026-12-23.md` §6: both hold, with two remarks, which are applied here):
1. *Proposition 3 at the types that van den Berg's paper does not have.* The proof there uses contexts, substitution and the rules for identity types, and nothing about what the types are.
   - *Multimap types* have ≡, refl and (ind) like the others, so nothing changes.
   - *Fibration types.* For e, e′ : Q(p) let the identity type be the type with one element. Its elimination rule says: from d : A[e] over Γ, a term of A[e′] over Γ, e′ : Q(p), Δ. Take the clause of (ind) for entries that carry Q, with B the type of p, the base (p, e), and the conclusion at (p, e′, refl). This needs p to be an entry: a fibration type in a context is about a variable declared before it (C2 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`). This gives the term, and its comp is the one at (p, e, refl). Δ is handled by Proposition 1 of `ind-without-marks.md`, as before.
     The path object is then Q(p) × Q(p), so the reflexivity map is a weak equivalence only because Q(p) is a proposition. In the syntax that is the entry clause. Its soundness is Theorem P of `certificates-give-properties.md` (checked). A fibration type that was not a property would break Proposition 3 here.
2. A motive that mentions the label `mix` through A\ᵐC (I1′ of `reviews/ind-without-marks-check-2026-12-23.md`). The label selects, among cones, those with the entries of Inv(□_e). This condition is invariant under paths, so A(b)\ᵐC(b) is a family over the path space as in step 2 of §4.1. For the glued and cubical cases see `kernel-soundness.md` §55.3. [argued, checked]
