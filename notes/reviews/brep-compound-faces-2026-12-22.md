# Independent check: BREP transport at generators with compound faces

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S52(b2′). Subject: `archive/brep-compound-faces.md` §§2–4 (PR 1319). J_n(Q), T̂, P, ν as there. "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized. §§4–5 are new arguments and need a second reader.*

## 1. Verdict

| Claim | Verdict |
|---|---|
| Lemma J: J_n(Q) is strong Steiner, every Q and n | **true; proved** in §2 for every n |
| "So RC applies" to J_n(Q) | **wrong tool.** Over the Gray kernel a strong Steiner strict complex does not give coherence. The needed statement is that every *hom* of J_n(Q) is strong Steiner. **Also true, proved** in §2 for every n |
| Lemma N, step (a): the two sides have the same strict image | **false over the Gray kernel** as soon as Q has two consecutive 1-cells (§3). They agree only after interchange is made strict |
| Lemma N, the statement: ν_s exists and is `inv` | **holds** [sketch], by a different argument (§4) |
| (Nᴸ_inv) and Proposition 3.5 for every finite Θ | **hold** [sketch] (§4) |
| Do the results on modifications and higher forms extend? | **yes**, for every finite Θ, by the same argument (§5) |

Relative coherence is never needed on a general context. After the repair, ELid and FULL are used only over pasting contexts.

## 2. Lemma J and its hom version

Both proofs give an explicit total order that contains a < b whenever a ∈ (db)⁻ or b ∈ (da)⁺. Write < for such an order on the basis of Q.

**The strict complex, every n.** Order the basis of J_n(Q) by blocks:

c, then all e ⊗ p_x, then Q⁰, then the cylinder cells x̃, then Q¹.

- Q⁰ and Q¹ carry <, and the x̃ carry the reverse of <, because d x̃ contains −(dx)~.
- The e ⊗ p_x are ordered by e first. For equal e, use the reverse of < when |e| is even and < when |e| is odd.

*Check.* In d(e ⊗ p_x), the part de ⊗ p_x moves e in the right direction. The part (−1)^{|e|+1} e ⊗ p(dx) is what the second rule is for. The cells x⁰ and c occur only for |e| = 0, with signs + and −. In d x̃ = x¹ − x⁰ − (dx)~ the blocks are in the right order. So J_n(Q) is strongly loop-free.

*Unital.* J_n(Q) is the quotient of the cylinder glued to Dⁿ ⊗ Cone(Q; c) that kills e ⊗ x⁰ and e ⊗ c for |e| > 0, and identifies the copies with |e| = 0.
- The atoms of p_x in the cone are ⟨p_x⟩⁻_j = p⟨x⟩⁺_{j−1} (and c for j = 0), and ⟨p_x⟩⁺_j = ⟨x⟩⁺_j + p⟨x⟩⁻_{j−1}.
- So cells of Q⁰ occur only in positive atoms, and c only in the negative 0-atom. After the quotient nothing cancels, and the atoms of e ⊗ p_x are the images of the tensor atoms.
- The two 0-atoms are c and the last vertex of x. ∎

**The homs in the Gray kernel, every n.** Let Q be a chain of m edges with hom complexes H₁, …, H_m, so that Q(x_{i−1}, x_i) = H_i. A cell of a hom of J_n(Q) is a word in these letters:

| Letter | Dimension | Differential |
|---|---|---|
| h ∈ H_i at end 0, h¹ at end 1 | \|h\| | as in H_i |
| x̃_i | 0 | |
| h̃ | \|h\| + 1 | x̃_{i−1} h¹ − h x̃_i − (dh)~ |
| p_i | 0 | |
| p_h | \|h\| + 1 | p_{i−1} h − [\|h\| = 0] p_i − p(dh) |

Every word out of c contains exactly one letter p. So the homs out of c are Dⁿ ⊗ (the same hom at n = 0), and tensoring with Dⁿ preserves strong Steiner complexes. Only n = 0 is left.

*Order.* Compare words at the first letter where they differ, and reverse the comparison when the prefix has odd dimension. The letters that can follow a given prefix are ordered as follows:
- at the start: p_m < p_{H_m} < p_{m−1} < … < p_{H_1} < p_0, with each block p_{H_i} in the reverse order of H_i;
- at x_i: H_{i+1}, then its cylinder cells in reverse order, then x̃_i;
- at end 1: the order of H_{i+1}.

Applying d to a letter either changes that letter in the direction shown, or replaces it by a word whose first letter is smaller for a source term and larger for a target term. The prefix sign is the parity rule. So each hom is strongly loop-free.

*Unital.* Composition of homs sends basis words to basis words injectively and commutes with d, so the atoms of a word are the products of the atoms of its letters. For the letters h̃ and p_h only one disk is involved, which is `archive/reviews/brep-transport-2026-12-22.md` §2. ∎

So J_n(Q) is homwise strong Steiner, and Theorem HSS gives FULL and ELid on it, for every pasting Q and every n.

**Test.** `tools/researcher-checks/brep-compound-faces-check-2026-12-22/gray_homs.py` verifies both orders and unitality for every tree with at most 6 edges: the strict complexes for n ≤ 4, and the homs for n ≤ 2 (n = 0 only at 6 edges).

## 3. What fails in Lemma N, step (a)

Take Q = (f : x → y, g : y → z) and c₀ = f ∗ g. In the hom c → z¹ the two sides are the chains

- L₀ = p_g z̃ + p_f g z̃ + p_x f g̃ + p_x f̃ g¹,
- R₀ = p_g z̃ + p_y g̃ + p_f ỹ g¹ + p_x f̃ g¹.

They differ by the two sides of the Gray square of p_f with g̃. The note's sentence "every operation involved is strictly functorial" is true in the strict ω-category F(J_n(Q)), where that square commutes. In the Gray-enriched image it does not commute, and equal image *there* is what ELid needs. So no coherence joins L₀ and R₀, whichever Steiner property holds.

For a chain of m edges, define N on words by N(a·b) = (−1)^{|a|} P(a) C(b) + ε(a) N(b), where a is in the first hom, and P and C are the chain extensions of p and of the cylinder. Then

L − R = dN − N d,

and every term of N contains a cylinder cell. (Checked by the script on all contexts above. L = R exactly when the chain of Q has at most one edge.) So the discrepancy is always a composite of interchangers of cone cells with cylinder cells. These are `inv` because the cylinder is. The signs in N alternate, so in higher dimensions N is not in general one directed cell, and inverses are needed. This is the reason for the argument in §4.

## 4. Repair, and transport for every finite Θ [sketch]

Let Θ be any finite context, and J = J(Θ) the cone on Θ at end 0 glued to the **`inv`** cylinder. A(–) is the free algebra.

**Step 1: the cylinder contracts.** Add the pairs (h¹, h̃) in order of dimension. In the face of h̃ that contains h¹, the other factors have a cylinder cell on top: by the tables of the hom D¹ ⊗ H, the cells of degree j + 1 there are x̃ e_{j+1}, which belongs to the block of h¹, and ẽ_j. When a face e is compound, ẽ is Cyl(e). It is `inv`, since the components of the cylinder are. So each pair is added by a deformation retract, by `brep-modification-2026-12-22.md` §3. Hence ι : A(Cone(Θ; c)) → A(J) is a weak equivalence, with retraction r.

r sends h¹ to h and the cylinder to reflexivities. On a compound face, r(Cyl(s)) is a decorated head on reflexivities. It is a term over the pasting context of that head with identity image, so ELid over that **pasting** context identifies it with a coherence. No coherence on Θ or on Cone(Θ; c) is used. In particular, the 25-variable counterexample does no harm.

**Step 2: T.** Build a map φ : A(Cone(Θ; c)) → A(J) that is the end-1 copy on Θ, together with an `inv` transfor ω : r φ ~ id that is trivial on Θ and c. Go up in the dimension of h : s ⇒ t.
- The faces wanted for φ(p_h) are P_φ(s) and P_φ(t). They exist for compound s and t, since P commutes with substitution.
- Under r they become P_{rφ}(s) and P_{rφ}(t), which ω joins to P(s) and P(t) by `inv` cells.
- Transport p_h along these cells and lift the result through r, which is a weak equivalence. This gives φ(p_h) and ω_h.

So P(coh) causes no comparison problem, because the faces are the right ones from the start. For generators with variable faces, the disk formula T_k is one possible choice.

**Lemma N, recovered.** T̂(s) and P_φ(s) both go to P(s) under r, up to `inv` cells. A weak equivalence is essentially injective, so an `inv` cell ν_s joins them, compatibly with the ν's of the faces. The author's definition of T by whiskering T̂ with ν is therefore also correct.

**Step 3: (Nᴸ_inv).** Let J₁ be the cone at end 1 glued to the same cylinder. As in step 1, A(Cone(Θ; c)) → A(J₁) is a weak equivalence. By step 2, r φ ~ id, so φ is one as well. By two out of three, the map A(J₁) → A(J) that is φ on the cone and the identity on the cylinder is a weak equivalence. Both sides are cofibrant extensions of the cylinder. So for a fixed `inv` cylinder θ ⇒ θ′ in any algebra, precomposition is an equivalence from cones on θ to cones on θ′. This is T. The same argument with Tr_n(Θ; c) in place of the cone, relative to the faces of Dⁿ, gives essential surjectivity and injectivity at every level.

Proposition 3.5 then follows as in the note.

**What this costs.** φ may use the inverse data of the cylinder. The disk formula uses the cylinder forward only, so a formalization may prefer the author's form, with T̂ given by the disk formula and inverses only in ν.

## 5. Modifications and higher forms

They extend to every finite Θ, and the argument is shorter than in the globular case.

- **(F2) and all its higher forms.** `archive/reviews/brep-higher-forms-2026-12-22.md` §3 reduces them to the existence of φ as one map of algebras. That review needed Θ globular only to build φ. Step 2 builds it for every finite Θ.
- **(F1), the bracketings and the mixed cases.** A stack of `inv` cylinders over J contracts to Cone(Θ; c) as in step 1. Two composites such as T_D T_C and T_{C·D} are maps into the stack that both become the identity under the retraction, up to `inv`. A weak equivalence between cofibrant algebras, all of which are fibrant, reflects such homotopies at every level. So the comparisons exist and are coherent. This replaces ELid on the cone glued to a stack, which was available only one disk at a time.
- **Apex naturality.** x ; T(q) and T(x ; q) both become x ; q under the retraction, with the apex cell x added to the context.
- **(C2′).** The retraction r is transport along the reflexivity cylinder, and r φ ~ id is the statement.

With this, BREP has a coherent action on cylinders for **every finite diagram**, at sketch level. Not covered: (F1) and (F2) for changes of the bound context Δ.

## 6. Open items

| Item | Owner |
|---|---|
| Replace §2's test by the proofs of §2 here; replace RC by Theorem HSS; replace Lemma N step (a) by §4 | "Encode BREP at general diagrams and its inverse laws" (S52(b2′)) |
| Second reading of §§4–5 | done 2026-12-22 by "Settle what the surface may identify": passes at sketch level (`r222-full-kernel.md` §3.5, last paragraph) |
| Carry "every finite diagram" into `r222-full-kernel.md` §§3.5, 4.3 | done 2026-12-22 ("Settle what the surface may identify") |
| Agda: the square of §3 (f, g and their cylinder) is the smallest case where ν is not trivial | "Encode BREP at general diagrams and its inverse laws", proposed |
