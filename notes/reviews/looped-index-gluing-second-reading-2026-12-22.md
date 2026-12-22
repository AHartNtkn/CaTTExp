# Second reading of §4 of the looped-index gluing check (Proposition G1)

*Thread "Extend classifiers and fibration colimits", 2026-12-22, ledger S66. Subject: `reviews/looped-index-gluing-check-2026-12-22.md` §4 (by "Check the strict inner interchange proof"), with `conservativity-reduction.md` §9, spec §5.4 (P, Π, Cone), Theorem HSS and the r6 follow-up §§1, 3.1, 5.1. Argument level, by hand.*

> **Update 2026-12-22 (`reviews/looped-index-gluing-k-mark-2026-12-22.md`).** The gap of §2 is repaired. The first half of (K-mark) is proved. The second half is false for free k_r, and is replaced by an induction on the index that uses G1 for the smaller index.

**Verdict.**
- The idea is right, and step 3 is correct: contract the cone onto its apex by a cone over the cone, then cancel the invertible legs.
- G1 holds for every admissible choice of the Π's, because only their 𝔉-images are used.
- **Steps 1–2 have a gap at nested composites.** The invertibility of K_v, and the existence of m at a generator whose boundary is a nested composite, are not established by "choose over pasting contexts and substitute". The gap is the same whether Γ is looped or not.
- Loops whose boundaries are identities of variables, such as α : 1_f → 1_f, are not affected.
- The repair is one invertibility statement over a pasting cone with marked leg variables (§2).
- Tr_n for n ≥ 2 should follow by the same method (§4). Desc^μ and marked generators do not (§4).

## 1. What holds

- **Step 3.** Let y : P(u) → P(u) be an invertible cell of dimension n. Its iterated *sources* are P(u), P(τu), P(τ²u), …, c. So the type of P′(y)[m] is
  K_{P(u)} → K_{P(u)} ∗ (K_{P(τu)} ∗ (… (1_c ∗₀ y))),
  and only K's of P-values and p′_c ↦ 1_c occur. Targets never occur. This is why the statement is about P(u), and it is correct.
- **Cancellation.** If every K occurring is invertible and P′ preserves invertibility, both y₀ and y₁ are joined to the same composite of K's. So they are joined to each other. The same holds one dimension up.
- **P′ preserves invertibility.** A lax cone's component at an invertible cell is invertible. This is the usual argument for lax transformations: the component at y⁻ ; y is pasted from the components at y and y⁻, and it is joined to the component at an identity. The argument is coinductive with evidence, and it is fine.
- **The use in (G).** The loop p · q⁻¹ has a null loop of types, by induction on faces and because the index change is decorated. So it deforms to a loop with fixed type, using the Kan property of follow-up §3.1 (4), and G1 makes it null in H. Then its image in W is null. This is correct, given G1.
- **Choice of Π.** Step 1 uses only the prescribed 𝔉-images of the Π's. So the conclusion holds for every admissible choice, as claimed.
- **The Tr₁ support lemma.** In a free raw algebra on an unmarked computad, looped or not, every cell has a chain with non-negative coefficients. An invertible cell z has z ; z⁻ joined to an identity, so its top chain is zero. With that, the induction over operations and coherences goes through. A coherence uses all its arguments in both faces. An invertible loop at P⁺(u) therefore lies in the plus cone, and G1 for Cone applies there.

## 2. The gap: nested composites in steps 1–2

m is defined only on the generators of the double cone. For a composite term v = coh_{R,B}[γ] of Γ,

  K_v = P′(Π(R, B))[ρ],  with ρ := m ∘ Cone(Cone(γ)).

Here ρ(p′_{p_r}) = K_{γ(r)}, which is **computed** from m, not chosen. The pasting-level construction is m_R on Cone(Cone(R; c); c′) → Cone(R; c), with chosen cells u_r at p′_{p_r}. It gives K_v only when every γ(r) is a variable, because only then is m ∘ Cone(Cone γ) = Cone(γ) ∘ m_R on the nose.
- *Variable arguments are fine.* For 1_f = coh_{D¹,…}[f], or any coherence whose arguments are variables, γ renames variables, and step 2 is the pasting case. That covers loops with identity boundaries like α : 1_f → 1_f.
- *Nested arguments are not.* Examples are (f ; g) ; h = coh[coh[f, g], h], and 1_{f;g}. Then ρ puts K_{f;g} where m_R put u_r[Cone γ]. Invertibility of P′(Π_R)[m_R] in H Cone(R; c) does not transfer to ρ.
  - That evidence is a set of terms that mention u_r. It is not a statement about an arbitrary invertible cell in that position.
  - The term contains the non-invertible legs p_r, so the mark clause does not give it either. It is invertible only because its strict image is an identity, and that conclusion is available only where H → 𝔉 is a weak equivalence.
- *Step 1 at a generator with a nested boundary.* Take t : a → b with a or b nested. The required type of m(p′_{p_t}) is P′(T_t)[m] → p_t with units, and it contains the computed K's of a and b. "Transported along them" asks for cells from the computed K's to the substituted pasting-level ones. Invertibility of each side is not enough. Those cells are joins between parallel invertible cells whose *targets* are P-values. That is not an instance of G1, which is about cells whose sources are P-values.

So the gap is not specific to loops. For a loop-free Γ with homwise strong Steiner cone, HSS on Cone(Γ; c) closes it directly, and only the looped and non-Steiner cases depend on it.

**Repair.** The two missing facts follow by substitution from one statement.

> **(K-mark)** For every pasting context R and every term Π of Cone(R; c) with prescribed 𝔉-image, let κ be the substitution Cone(Cone(R; c); c′) → Cone(R; c)⁺ with c′ ↦ c, p′_c ↦ 1_c, p′_r ↦ p_r and p′_{p_r} ↦ k_r. Here Cone(R; c)⁺ is Cone(R; c) extended by fresh invertible variables k_r, of the types of the u_r. Then P′(Π)[κ] is invertible, with evidence, in H Cone(R; c)⁺. And for each generator, the type P′(T)[κ] → p with units is inhabited by an invertible cell.

Substituting k_r ↦ K_{γ(r)}, by induction on the depth of nesting, gives step 2 for every v and step 1 at every generator, with no joins needed. Cone(R; c)⁺ is a marked context, so neither HSS nor follow-up §1 applies to it as stated. There are two ways to settle it:
- a marked HSS (H → 𝔉 with the marked variables inverted);
- a direct computation in the localisation of 𝔉(Cone(Cone(R; c); c′)) at p′_c and the p′_{p_r}. There the question is whether the component at Π, pasted from the k's, interchangers and the legs p_r, becomes invertible.

I could not settle (K-mark) here. Lax-naturality cells at invertible 1-cells are invertible, which suggests it holds, but the interchangers between the k_r and the cells r need checking at every dimension.

## 3. The points the coordinator asked about

- *Hypotheses of the comparison theorem where it is used.*
  - Follow-up §1 is used on Cone(Γ; c), which is a finite pure computad, so it applies.
  - HSS is used only over Cone(Q; c) with Q pasting, where the note takes it as given.
  - The marked context of §2 is the one place where a hypothesis is missing.
- *Loops whose boundaries become identities.* An index loop α : 1_f → 1_f is fine. A boundary that is nested, such as an identity on a composite or a rebracketed composite, falls under §2. A boundary that *becomes* an identity only after substituting γ is a different matter. G1 is stated for terms u of Γ, and P(u) commutes with substitution, so after substitution G1 is applied at the substituted index, not at the pasting scheme. That is consistent.
- *Dependence on the cone terms.* There is none beyond their 𝔉-images (§1).

## 4. Extensions

- **Tr_n, n ≥ 2: likely, by the same proof.** The contraction needs a lax-initial vertex. In Dⁿ ⊗ (c ⋆ Θ) the vertex (−, c) is one, once a minimal path is fixed: for D², send p′_{p⁺} to N, the legs at N and at the top cell M to degenerate cells, and the leg at N′ to M. At each cell l of Dⁿ, the support lemma moves an invertible loop at an l-value into the sub-transfor on the closure of l, which has the shape of Tr_{dim l}, and induction on dim l applies. The orientations have to be checked against `specified-cones.md`. The gap of §2 is inherited.
- **Desc^μ: no.** Γ ⊗ D¹ has no apex. The nearest analogue is the min connection D¹ ⊗ D¹ → D¹, which exists for the lax Gray tensor. But the transversal cells of Desc^μ are marked `inv`, so the support lemma fails. Its descent data E_v and the boundary identification are not of cone form either. (G) for Desc^μ needs another argument.
- **Marked generators: not as written.** P′ must be defined on destructors. The support lemma fails: an `inv` α : 1 → 1 is an invertible cell not supported on its source. So Tr_n is not covered with marked generators. For Cone itself, steps 1–3 do not use the support lemma, so Cone with marked generators needs only P′ on destructors, together with (K-mark) with marked R.

## 5. Open items

| Item | Owner |
|---|---|
| (K-mark), or another route to K_v and m at nested composites (§2) | "Settle what the surface may identify" (owner of S66); the note's author when available |
| Tr_n for n ≥ 2 written out, orientations checked (§4) | same |
| Desc^μ and marked generators (§4) | same |

## 6. The extension to Tr_n (`conservativity-reduction.md` §9, PR 1988): points (a)–(c)

**The strict cone of Dⁿ from 0⁻ is right.** p_{0⁻} = 1, p_{k⁻} = 1, p_{k⁺} = (k+1)⁻ for k < n − 1, p_{(n−1)⁺} = n, and p_n = 1. Each type checks, since ∂⁻(k+1)⁻ = k⁻ and ∂⁺(k+1)⁻ = k⁺. The cells with p_l = 1 are exactly the minus cells and the top. Their iterated sources are again minus cells and the cell itself, because ∂⁻ of k^± is (k−1)⁻, and in Gray ∂⁻(a ⊗ b) = ∂⁻a ⊗ b ∪ a ⊗ ∂^{±}b. So every K in G1's step 3 at such a value is one of the invertible ones. This point is needed and holds.

**(a) Gray orientation: right at the level of chains. Literal typing of m needs one more convention.**
- *Chains.* Take the Ara–Maltsiniotis conventions:
  - the join with a point: ∂(pt ⋆ y) = y − pt ⋆ ∂y, with the same orientation in every dimension, which matches Cone's p_t : p_{τt} → p_{σt} ∗ … ∗ t;
  - the tensor: ∂(a ⊗ b) = ∂a ⊗ b + (−1)^{|a|} a ⊗ ∂b.

  Sending pt ⋆ (l ⊗ x) to p_l ⊗ x maps the boundary l ⊗ x − p_{∂l} ⊗ x − (−1)^{|l|} p_l ⊗ ∂x onto ∂(p_l ⊗ x) = (l − p_{∂l}) ⊗ x + (−1)^{|l|+1} p_l ⊗ ∂x. The two agree term by term, signs included. In the strict Gray target, the cells are determined by their chains on these loop-free bases, so m is type-correct strictly in every dimension, with the alternating Gray sign absorbed by |p_l| = |l| + 1. With any other join convention the second term changes sign, so the convention must be the one Cone uses. I checked n = 1 and n = 2 by hand against this formula.
- *Literal typing.* The type of p′ at the variable over (l, t) is P′(τ(l, t)) → …. Its image under m is built from Cone's Π-terms. The type of the variable over (p_l, t) is built from Tr_n's own chosen boundary terms. These have the same 𝔉-image, but they are equal as raw terms only if Tr_n's boundary terms are **defined** as these P′-images, for example if Tr_n is built by iterating Cone literally. If they are not, m has to send p′_{(l,t)} to the variable over (p_l, t) conjugated by comparisons between the two boundary terms. Those comparisons are joins at composite boundaries, which is the gap of §2 again. Invertibility of K is unchanged by conjugation, so the argument survives once the comparisons exist.

**(b) Tr_k as a literal subcontext: yes, given locality of the choices.** The closure of k⁺ in Dⁿ is a k-globe with top k⁺. The Gray boundary of l ⊗ x uses only ∂l ⊗ x and l ⊗ ∂x, so the variables over that closure form a subcontext. The Gray sign depends only on |l|, the same in Dⁿ and in Dᵏ. So the subcontext is Tr_k(Γ; c) up to renaming, **provided** each chosen boundary term of Tr_n at (l, t) depends only on the closure of l and on t, and not on n. That is a convention that Tr_n's definition should state. "Prescribed 𝔉-image" alone also allows non-local choices, for which the subcontext is Tr_k only up to joins.

**(c) Unmarked indices: the restriction is needed, and it is enough for this step.** The support lemma fails with marked generators (§4), and the k⁺ step uses it. Without marks, the support lemma holds for any looped finite Γ (§1). Note that the marked case cannot be postponed indefinitely: Desc^μ marks its transversals, so (G) for Desc^μ needs a marked argument anyway.

**Verdict on PR 1988's Tr_n.** It holds, on the same terms as G1, once two things are in place:
- (K-mark) of §2;
- the two conventions: Tr_n's boundary terms equal the P′-images, or comparisons are added; and the choices are local.

## 7. Reading of the repair (`reviews/looped-index-gluing-k-mark-2026-12-22.md`, PR 2014), §§2–5

**Verdict: the repair holds.** It closes the gap of §2 above. (G) holds for Cone and for every Tr_n over every finite unmarked index, for every admissible choice of the cone terms. Its inputs are Theorem HSS over Cone(R; c) and Tr_n(R; c) for pasting R, the r6 follow-up §1, and convention (T2). §2 above was right that step 1 needed joins. It was wrong that those joins fall outside G1: they reduce to G1 for the smaller index (§4 there). The minor points below need no change of substance.

**§2, Proposition 1 and Corollary 2 (invertibility).**
- *Correct.* The key step is replacing Π by a layered L with the same image and moving the invertible J : Π → L, which lives over Cone(R; c) before the second cone is taken. Then (Φ2) and (Φ3) reduce everything to top words.
- (Φ2) needs the whiskered part Φ(σΠ) ∗ … ∗ J of Φ(J)'s type to be invertible. It is, because J is invertible and whiskering preserves invertibility. One sentence would make this explicit.
- *The top-word claim is right.* Every top word of P(v) begins with p_s, s of hom-dimension ≥ 0, that is, a cell of Γ of dimension ≥ 1. The only word that would begin with an object leg is the cone over the empty word, and it is not top-dimensional.
  - Wording: "object" means hom-dimension 0 in the definition of ε, and an object of R in "the one bad case p_x ⊗ ρ". I misread this at first, and a reader may too. Say "a cell of hom-dimension 0 (a 1-cell of R)" in the first place.
  - The phrase "or another invertible factor of positive dimension" in step 3 is not used. Drop it.
- *Corollary 2.* ρ = m ∘ Cone(Cone γ) is a well-typed substitution, and Proposition 1 applies to it as it stands. No pasting-level comparison is needed. This is the step §2 above thought was missing, and it is not needed.

**§3 (the second half fails for free k's).** The model is right. The obstruction k_f − k_g is real, and it does not matter, since §4 replaces that half.

**§4, Proposition 3 (existence of m).**
- *Correct.*
- At a face s, y₀ = K_{χ(s)} and y₁ = u_s[Cone χ] are both values at p′_{p_s} of two well-typed substitutions that agree below. After transport along the lower comparisons (the cylinder action of the raw type term) they are parallel, y₀, y₁ : X → Z.
- y₀⁻ ; y₁ is an invertible loop at Z. Z is P(χ(s)) whiskered by the lower K's, which are invertible, so whiskering is an equivalence of homs and the loop corresponds to a loop at P(χ(s)) with fixed type. Everything lives in H Cone(Γ₀; c), and m is defined there already, so G1 for Γ₀ applies. There is no circularity.
- *Loops in Γ.* The comparisons are indexed by the faces s of Dⁿ, not by their images χ(s). When two faces have the same image (α : 1_f → 1_f), their comparisons are chosen independently, and nothing has to agree. The note says "loops do no harm"; it should say that this is the reason.

**§5, Tr_n.**
- *Invertibility: correct.* The top chain of the value over (l, v) is l ⊗ (top chain of P(v)), so every top word begins with (l, s) for the same l. At minus cells and the top, Φ((l, s)) has identity image and is invertible, and the argument of Proposition 1 applies over Tr_n(R; c).
- *Existence of m without (T1): correct, with one step to state.* At a face where p_{l′} is a generator, the join between Φ(N_{l′}(a)) and N_{p_{l′}}(a) is built by acting with P′(Π_{l′}(R, B)) on a cylinder of comparisons at the arguments, followed by the pasting-level join. That cylinder must also contain comparisons at the variables p′_{(l, r)} with p_l = 1. Those are joins of invertible cells, obtained by G1 for the earlier index as in Proposition 3. The text covers them only by "two candidates differ by an invertible loop". Say explicitly that the cylinder has both kinds of entries.
- *(T2) is needed and suffices for the k⁺ step.* The value over (k⁺, u) uses only variables over closure(k⁺) when the choices are local. The support lemma keeps an invertible loop there. That subcontext is literally Tr_k, where k⁺ is the top, so G1 for Tr_k applies, by induction on n.
- *(T1) is not needed*, since the comparisons replace it. I agree.

**Input to state.** HSS over Tr_n(R; c) for every pasting R and every n is taken from `unified-engine.md` §5.3 ("Consequences"), at the status of Theorem HSS. Proposition 1 for Tr_n and the pasting-level joins in §5 use it. Record that status next to the result.

**Still open.** Desc^μ and indices with marked generators, as the note says.
