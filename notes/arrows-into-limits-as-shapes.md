# Arrows into a limit: the clause and one statement about shapes

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request. It follows R-1 of `reviews/kernel-summary-whole-reading-2026-12-23.md`. Argument level. Read (`reviews/arrows-into-limits-as-shapes-check-2026-12-23.md`: both directions right, A-1 and A-2 repaired, P-1 to P-5 applied). Consequences read (`reviews/arrows-into-limits-as-shapes-consequences-check-2026-12-23.md`, C-1 to C-3 applied). §§2 and 4 unread. The decision about the sheet belongs to "Make the kernel uniform in CaTT style". I = ⟦D¹⟧. f ; g is f first.*

> **Update, later on 2026-12-23:** (tensor) is now derived from the rule for the free arrow, sheet §6 (arrow), and stands in §11.
>
> **On the sheet since 2026-12-23** as (tensor), §11, stated for lists of pasting contexts and with the polygraph displayed and checked in place of computed. The clause is (lift→) and (unit→) of §11. Read three times: `reviews/arrows-into-limits-as-shapes-check-2026-12-23.md` (the equivalence, with repairs A-1 and A-2), `reviews/arrows-into-limits-as-shapes-consequences-check-2026-12-23.md`, `reviews/shape-form-metatheory-check-2026-12-23.md`. The pairs (1, j) alone carry the strength.

## 0. Result

1. **The clause of sheet §6, "Arrows into a limit", is equivalent, given the other rules, to one family of constants:**
   ```
   (pairs)   k, j ≥ 1   ⟹   Inv( c_{k,j} : ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ )
   ```
   The strength is carried by k = 1 (P-4). The other pairs follow (§3.4).
   - The direction clause ⇒ (pairs) uses the clause only at globular cones (§2).
   - The direction (pairs) ⇒ clause gives the clause at every cone, at every k, at entries of type → and ≡, and in both gap positions (§3).
2. **The restrictions that the clause states come out by themselves in the shape form** (§4). These are: no `grpd_k` datum on the carrier, a cell entry with source X, and shapes standing together. Where they fail, the derivation produces either nothing or the correct description, which in the `grpd_k` case includes Inv of the carrier component. It never produces a false one, and no exclusion is written.
3. **Comparison (§5).**
   - *Trust.* (pairs) is strictly less. Both forms need the Gray tensor of two disks, which the coherence rule's decision device already computes. Only the clause also needs the shape of the cone recognised, the type ∂(κ, r) assembled by moves along h_u and h_v, and three new term formers.
   - *Computation.* Nothing gets stuck. The values of c_{k,j} and of its inverse are a renaming of generators, and (nat) and (nat-β) at closed constants are identities.
   - *Style.* (pairs) has the form of (A1): a closed map that the kernel can write is invertible. The clause is a new kind of rule.
4. **Recommendation:** replace the clause by (pairs), and move the clause to §11 as a derived rule with the proof of §3.

## 1. The map of shapes

**The polygraph.** For k, j ≥ 0 let Q_{k,j} be the Gray tensor of the globes Dᵏ and Dʲ as a finite polygraph. Its generators are the pairs (a, b) of a cell a of Dᵏ and a cell b of Dʲ, of dimension dim a + dim b. The source and target of a generator are given by Steiner's formula for the tensor of the chain complexes. The basis is strongly loop-free, so this is a polygraph (Steiner 2004). Written as a finite context in the sense of sheet §6, "Diagrams as inputs":
- *Points:* (a, b) with a, b of dimension 0.
- *Cells:* each (a, b) in order of dimension, with boundary given by the composites and coherences of the formula.

The boundary of the one top generator (top_k, top_j) is the type of the total cell of the chain of a k-cell and a j-cell. This is the type A_T of the operation case of the coherence rule (§2, and §8 for a planar chain), at the generic substitution. The lower generators are those of the boundary ∂(k, j) := ∂Dᵏ ⊗ Dʲ ∪ Dᵏ ⊗ ∂Dʲ.

*P-2:* define Q_{k,j} by reading A_T back into the context, generator by generator in order of dimension. Then the boundary of each generator is literally a term over the earlier ones, and σ types literally.

⟦Dᵏ ⊗ Dʲ⟧ := ⟦Q_{k,j}⟧ is its first structure (sheet §6, (shape)).

**The map.** c_{k,j} := rec_σ : ⟦Q_{k,j}⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧. Here σ sends (a, b) to the cell a ⊗ b. That is the universal multimap m : (⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧) applied to the generic cells a and b, which (shape) gives. It is a coherence over the planar tree with the two vertices a and b (sheet §5, "f ∘ ⟪L, g, R⟫"). Its type is the type of (a, b) in Q_{k,j}, because the coherence rule's value for it is a ⊗ b in 𝔉, which is how Steiner's formula is computed. So σ is a structure, and c_{k,j} is a closed term: it has no arity.

## 2. The clause gives (pairs)

Fix j ≥ 1 and a generic object Z. Let Δ_j be the **globular cone** on Z:
- x⁻₀, x⁺₀ : W → Z;
- then, for 1 ≤ i < j, two cells x⁻ᵢ, x⁺ᵢ : x⁻ᵢ₋₁ → x⁺ᵢ₋₁;
- then r : x⁻_{j−1} → x⁺_{j−1}.
These are cell entries with source W, between maps W → Z, so the last entry has source X = W and the cone has no datum. By (lift) for maps and (shape), a map V → ∀Δ_j is a j-cell between maps V → Z, so ∀Δ_j ≃ [⟦Dʲ⟧, Z].

1. *Arrows into ∀Δ_j.* Take W := ⊤. This uses (A1) to identify ⊤ ⊗ I with I. Alternatively, take W to be the empty list (P-1). By (shape), an arrow f → f′ : ⊤ → ∀Δ_j is a map I → ∀Δ_j. By (lift) for maps and the line above, that is a j-cell between maps I → Z, which is a multimap (I, ⟦Dʲ⟧ ▸ Z), which is a map I ⊗ ⟦Dʲ⟧ → Z.
2. *The clause, applied j times.* At the cone Δ_j with its last entry r, the clause says that such an arrow is a pair (κ, m): an arrow κ into ∀(Δ_j minus r) and m : ∂(κ, r). The cone Δ_j minus r is again globular, with last entry x⁺_{j−1}. So the clause applies again to κ, and so on down to the points. The data collected are exactly a cell of Z for each generator of Q_{1,j}, with the types of Q_{1,j}. At each step ∂(κ, r) is A_T at the chain of an arrow and a cell of dimension i, which is the type of the generator (c, top_i). So arrows f → f′ : ⊤ → ∀Δ_j are the structures of Q_{1,j} in Z.
3. *The composite is precomposition with c_{1,j}.* The bijection of step 2 sends λ to (λ ; p, mv(λ ; υ_r)). At each generator it reads the cell of λ at the cell (c, b) of I ⊗ ⟦Dʲ⟧. That is λ ∘ c_{1,j} on generators, and by (unit) for ⟦Q_{1,j}⟧ the two are ≡.
4. *Inv.* So precomposition with c_{1,j} identifies the maps I ⊗ ⟦Dʲ⟧ → Z with the maps ⟦Q_{1,j}⟧ → Z, naturally in Z, by the terms [κ, m] and the cells of (lift) and (unit) at the clause.
   - Take Z := ⟦Q_{1,j}⟧ and the identity. This gives d : I ⊗ ⟦Dʲ⟧ → ⟦Q_{1,j}⟧ with c_{1,j} ; d ≡ 1, from the clause's (lift), the cell mv([κ, m] ; υ_r) ≡ m.
   - Take Z := I ⊗ ⟦Dʲ⟧. Then d ; c_{1,j} and 1 have the same image under precomposition with c_{1,j}, so they are ≡ by the clause's (unit).
   - (eqv) with s = s′ = d gives Inv(c_{1,j}).
5. *The mirrored case.* The clause allows κ and r both before the carrier. The same argument with the cone written in the gap before W gives Inv(c_{j,1}).

**Rules used:** (shape), (lift) and (unit) for maps (k = 0), the clause at globular cones only, (unit) at the first structure ⟦Q_{1,j}⟧, and (eqv). ∎

## 3. (pairs) gives the clause

Let Δ = (Δ₀, r) be a cone over Γ whose last entry r : u → v, of dimension j ≥ 1, is a cell between multimaps (L, X, R ▸ T) with the carrier X itself as source. Here L and R are objects over Γ. Let r's shape stand in the gap after X, as on the sheet. Put U := ∀Δ, U₀ := ∀Δ₀ and p : U → U₀.

### 3.1 Arrows (k = 1)

Let f, f′ : W → U.
1. *An arrow is a structure on a cylinder.* By (shape), an arrow f → f′ is a multimap (W, I ▸ U). By (lift) for maps on the list (W, I) (sheet §6, "Structures in multimaps", second case; for another linear source, on W ⊗ I), it is a Δ-structure on (W, I) whose two ends are f and f′. Such a structure has two parts:
   - a Δ₀-structure on (W, I), which by (lift) and (unit) at Δ₀ is an arrow κ : f ; p → f′ ; p;
   - a value at r. This is a j-cell between the multimaps (L, W, I, R ▸ T) that u and v take at the structure on (W, I). By (shape) it is a multimap (L, W, I, ⟦Dʲ⟧, R ▸ T), with I and ⟦Dʲ⟧ in adjacent gaps, whose restriction to the boundary is given.
2. *Curry.* Curry L, W and R into the residual H := (L ⊗ W)\T/R, which exists by sheet §8. The value at r becomes a map I ⊗ ⟦Dʲ⟧ → H with a given restriction to ∂(1, j).
   - The restriction to {0, 1} ⊗ ⟦Dʲ⟧ is f ; υ_r and f′ ; υ_r.
   - The restriction to I ⊗ ∂⟦Dʲ⟧ is u and v at the Δ₀-structure on (W, I). By the cells h_u and h_v of the morphism that joins that structure to κ ; υ₀, these are ≡ to κ ; u[υ₀] and κ ; v[υ₀]. These are the moves of the sheet, and they come here from the morphism program, not from a new computation.
3. *Use (pairs).* By Inv(c_{1,j}), maps I ⊗ ⟦Dʲ⟧ → H are maps ⟦Q_{1,j}⟧ → H. The boundary ∂(1, j) corresponds to the context of the lower generators. The part {0, 1} ⊗ ⟦Dʲ⟧ is ⟦Dʲ⟧ ⊔ ⟦Dʲ⟧, because – ⊗ ⟦Dʲ⟧ preserves coproducts (C-3 of the consequences check). The rest is by induction on j with c_{1,i}, i < j, and because I ⊗ – and – ⊗ ⟦Dʲ⟧ preserve pushouts (they are left adjoints, by the residuals). ⟦Q_{1,j}⟧ is ⟦∂Q_{1,j}⟧ with one cell attached, by (lift) and (unit) at a first structure whose last entry is a cell. So, relative to the given boundary, such a map is one cell of the type of the top generator. That type is A_T at the chain of κ and r, with the faces just described, which is ∂(κ, r).
4. *The terms.* [κ, m] := the lift, moved along the end cells (P-3), of the structure on (W, I) whose Δ₀-part is given by κ and whose r-part is the transport of m along c_{1,j}⁻¹.
   - [κ, m] ; p ≡ κ is (unit) at Δ₀.
   - mv([κ, m] ; υ_r) ≡ m is the cell c_{1,j}⁻¹ ; c_{1,j} ≡ 1 of Inv, after the moves of step 2.
   - The clause's (unit), [λ ; p, mv(λ ; υ_r)] ≡ λ, is (unit) for maps on (W, I) together with c_{1,j} ; c_{1,j}⁻¹ ≡ 1.

**Rules used:** (shape), (lift) and (unit) for maps on a list, currying (§8), the morphism cells h_u, the first structure ⟦Q_{1,j}⟧, and (pairs) at (1, i) for i ≤ j. Not used: (nat) at new arrows, descent, (cells), (img), (prod).

### 3.2 Both before the carrier

Let r's shape stand in the gap before X, and κ in the gap before W. The multimap is then (L, ⟦Dʲ⟧, I, W, R ▸ T), and c_{j,1} does the work of c_{1,j}. The proof is otherwise the same.

### 3.3 Entries of type ≡

Let r : u ≡ v. *Repaired after A-1 of `reviews/arrows-into-limits-as-shapes-check-2026-12-23.md`. The first version wrote ⟦Jʲ⟧ as a finite colimit of directed disks, which is wrong, because its inverse data are again of type ≡.*
- The value at r is a cell of type ≡ between two maps ⟦Q_{1,j−1}⟧ → H, by c_{1,j−1}. These two maps are the r-ends u and v at the structure on (W, I), read through c_{1,j−1}.
- A cell of type ≡ between two such maps is given generator by generator. This is the change of structure along a morphism of ⟦Q_{1,j−1}⟧-structures whose map at the carrier is h_X = 1, and whose components are the cells at the generators.
- At the generators of the boundary, the components are fixed by κ and by f ; υ_r, f′ ; υ_r. The only free generator is (c, top_{j−1}). Its component is a cell of type ≡ with the type ∂(κ, r).
- So this uses c_{1,i} for i < j only, and not (INV-fac). It agrees with `canonicity-new-kernel-assembled.md` §17.2, where the premise is a path between maps.

### 3.4 Every k

The clause at k-cells, or (higher) of §11, follows from the clause at k = 1 for entries of every dimension (`reviews/cells-of-structures-design-check-2026-12-23.md` §1.2, read). That proof uses only pushouts, I ⊗ – and – ⊗ ⟦Dʲ⟧ preserving them, and the coherence rule. The same induction shows that (pairs) at (1, j) for all j gives (pairs) at every (k, j), including (k, 1) (P-4). So k = 1 alone carries the strength. So (pairs) can be stated for all k, j ≥ 1 as one statement, and the instances with k, j ≥ 2 are redundant, as for (prod).

### 3.5 Every limit

The clause is about the last entry of a cone. Every prefix of a cone is a cone, so applying §3.1 along the telescope describes arrows into ∀Δ entry by entry. **Operation entries** need nothing: an arrow is a structure on (W, I), and its value at an operation d : (S ▸ T) is a multimap out of S(W, I). The sheet says the same ("An operation needs no such clause").

## 4. The restrictions come out by themselves

The clause states three restrictions. In the derivation of §3 none of them is assumed. Each marks a place where step 3 has nothing to apply to, and where step 1 already gives the true description.

| Restriction of the clause | In the shape form |
|---|---|
| **No `grpd_k` datum on the carrier** | *Corrected after A-2.* The datum is Inv(ev_k) of the carrier itself, so the cylinder's carrier W ⊗ I carries no Δ-structure unless it has the datum. So neither (lift) nor (unit) applies in step 1, and **the shape form derives nothing there.** That is still "the correct value or nothing", and no exclusion has to be written. The sheet's exclusion marks the same case: there the clause would be false. (The description of `cells-and-fib-soundness.md` §1.3, with Inv of the carrier component, is a separate statement. It is not derived here.) |
| **Cell entry with source X itself** | With a source S(X) = A × X or N ×_P X (P-5: \|X\| is not a linear source, so it is not a case), step 1 still holds: the value at r is a j-cell between multimaps out of S(W ⊗ I). Step 2 fails, because S(W ⊗ I) is not (something) ⊗ I ⊗ ⟦Dʲ⟧, so c_{1,j} has nothing to act on. The shape form then says what (lift) at k = 0 says, which is true, and no more. The clause had to exclude this case by hand, and the second version of the rule, which did not, was unsound (`theorem-r-proof.md` §4.13). |
| **Shapes standing together** (κ after W and r after X, or both before) | If r's shape and I are separated by an input, the multimap is (…, ⟦Dʲ⟧, …, W, I, …) or the mirror, and no c applies. The description stays the true one of step 1. |

So the shape form is **correct for every last structure without case distinctions**: it gives the correct description or nothing. The clause is its specialisation to the cases where the description simplifies. That is the strong point the coordinator asked about, and it holds.

## 5. The two forms compared

### 5.1 What the checker must trust

| | The clause | (pairs) |
|---|---|---|
| Recognition | that the cone's last entry is a cell with source X, in a compatible gap, without the datum | that a context is Q_{k,j} |
| Types to compute | ∂(κ, r) = A_T[ρ], with faces moved along h_u and h_v, which are computed from the components of υ\|Δ₀ ≡ p ; υ₀ by the morphism program, and mv in the conclusions | A_T at the generic substitution, for the generators of Q_{k,j} |
| New term formers | [κ, m] and the two cells of its (lift), and the cell of its (unit) | none: c_{k,j} is rec_σ, and Inv is an operation symbol of empty arity |

Q_{k,j} is computed by the Gray tensor of globes, which the decision device for SC already computes (sheet §2: 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘ ⊗ …)). The clause's A_T is the same computation, done at every use. So (pairs) trusts a subset of what the clause trusts.

*On the earlier objection* (design check §1.1: "writing its source needs the boundary of ⟦Dᵏ ⊗ Dʲ⟧, so an algorithm in the kernel. The rule has the checker test displayed ends"). That algorithm is already in the kernel, inside SC. The clause runs it too, at every use and together with the morphism program. The objection weighed against an algorithm that both forms need.

### 5.2 What computes

- **(nat) and (nat-β).** c_{k,j} and its Inv data are closed terms. At a term over Γ, h_u is an identity (sheet §6), so (nat) and (nat-β) add nothing at them. The derived [κ, m] is a lift [σ] of §6, and (nat), (nat-β) and (unit) hold for it as for any lift. No new case arises.
- **Canonicity, by gluing.** `canonicity-new-kernel-assembled.md` §17 already proves the clause in Gl by reducing it to Inv(c_{1,j}) in Gl (§17.2) and proving that (§17.3). With (pairs) as the rule, §17.3 is the whole row, and §17.2 becomes the derivation of §3 read in Gl. So canonicity is shorter, not longer.
- **The canonicity algorithm (values).** A value of [κ, m] under the clause is read from κ and m. Under (pairs) it is the lift of a structure whose r-part is m transported along c_{1,j}⁻¹. In C, c_{1,j} sends the generator g_{a,b} to a ⊗ b, and both sides are free on these (Steiner), so c_{1,j}⁻¹ is the inverse renaming of generators. The value of (c_{1,j}⁻¹ ; m̃) at a ⊗ b is m̃(g_{a,b}), the given datum. **Nothing gets stuck.** This was checked independently in `canonicity-algorithm.md` §7.6. *Correction to the first version of this paragraph:* the kernel does not compute the inverse by renaming generators. It computes it from cells of the kernel. At m(a, b), apply s := c⁻¹ to the inverse of the (nat-β) cell c(g_{a,b}) ≡ m(a, b) of rec_σ, then use l : c ; s ≡ 1 at g_{a,b}. So s(m(a, b)) evaluates to g_{a,b}, with a kernel witness. The outcome is the same. There are two conditions: (a) the canonical values of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ are words in m, which needs ⊗ to be generated by m; (b) at entries of type ≡, (INV-fac) is a term, not a mark.
- **Theorem R and T5.** Both already go through c_j: T-1 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md` for Gl^J, and `theorem-r-proof.md` §4.13 at the apex W ⊗ Dᵏ with Campion's ⟦Dᵏ ⊗ Dʲ⟧ ≃ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧. Under (pairs) the package is one line: a closed map between constant shapes, invertible at each vertex by Steiner and Campion. The §4.13 package becomes the derivation of §3.

### 5.3 Which reads like CaTT

CaTT has one rule, coherences over pasting contexts, and every other kernel rule here is judged by how close it stays to that.
- (pairs) adds **constants**: closed terms with an Inv type, between objects that the kernel already writes, ⟦Q⟧ and ⊗. It is the form of (A1) (I → ⊤ invertible), and like (prod), (img), (cells) and (effective) it says that a canonical map is invertible. Its content is the familiar fact that the Gray tensor of two globes is the free polygraph with one top cell.
- The clause adds a **new judgment pattern**. It has a premise whose type is computed from the shape of a cone and from the morphism program, and three new term formers. It is closer to an elimination rule of a type theory than to anything in CaTT.

### 5.4 What the shape form costs

- The clause's description of arrows is no longer primitive. Users see it as a derived rule in §11 with the same name, so the surface does not change.
- (pairs) needs Q_{k,j} to be recognised. With the convention "one statement for all k, j ≥ 1, with k = 1 carrying the strength", this is a single function of (k, j).

## 6. For the sheet, if adopted

- §6: replace "Arrows into a limit" by (pairs) among the operation symbols (§5), with the line "The strength is in k = 1. The other pairs are derived (§11)".
- §8: "Pairs of shapes (derived)" becomes the rule, stated for disks. For pasting shapes in general it remains derived, by the same induction.
- §11: add "(lift) and (unit) at arrows into a limit" with the proof of §3, and keep (higher).
- §10: the trusted base loses the computation of ∂(κ, r).
- `theorem-r-proof.md` §4.13, `kernel-soundness.md` §62.2 Row 1, `canonicity-new-kernel-assembled.md` §17 and `descent-finite-colimits.md` §2 (Lemma S is Inv(c_{k,1})) shrink as in §5.2. Their rows are being written by "Check the strict inner interchange proof".
- Both c_{1,j} and c_{k,1} are kept, as each other's mirror (§3.2). With "all k, j ≥ 1" in one statement, both are included.
