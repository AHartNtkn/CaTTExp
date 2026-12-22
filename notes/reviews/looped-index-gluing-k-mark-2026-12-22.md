# The contraction cells at nested composites are invertible (repair of G1)

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request; ledger S66. It closes the gap that `reviews/looped-index-gluing-second-reading-2026-12-22.md` §2 found in Proposition G1 of `reviews/looped-index-gluing-check-2026-12-22.md` §4. Argument level, by hand. The chain formulas and the first nested cases are checked by machine. Needs a reading by someone else.*

## 0. Verdict

The reader is right that G1's steps 1–2 did not cover nested composites such as (f ; g) ; h. The proposed statement (K-mark) has two halves, and they come out differently.

1. **First half: true, for every pasting context R and every admissible Π** (§2). P′(Π)[κ] is invertible with evidence when the k_r are free invertible variables. The reason is that every top-dimensional cell of it has some k_r as a factor.
2. **Second half: false as stated** (§3). With free k's, the type at a 2-cell α : f ⇒ g has an invertible inhabitant only if k_f and k_g agree. A model separates them.
3. **What G1 needs instead of the second half is true** (§4). The k's that occur are not free. They are the K's of the smaller index, and G1 for the smaller index makes them agree with the canonical ones. So the substitution m is built by induction on the generators of Γ, together with G1.

**So G1 holds for Cone over every finite unmarked index, looped or not, for every admissible choice of the Π's**, and (G) follows for Cone and Tr₁ as in the earlier check. The same two steps carry over to Tr_n (§5).

*Inputs.* Theorem HSS over Cone(Q; c) and Tr_n(Q; c), Q pasting. No marked HSS is needed, and no HSS over a cone of a cone. The passage from G1 to (G) still uses the r6 follow-up §1.

## 1. Notation

P is the recursion of Cone(Γ; c). P′ is the one for a second apex c′ over Cone(Γ; c). For a substitution m as in G1 (c′ ↦ c, p′_c ↦ 1_c, p′_t ↦ p_t), write Φ(z) := P′(z)[m] for a term z of Cone(Γ; c), and K_v := Φ(P(v)). Dimensions are hom-dimensions: an object leg p_x has 0, and p_s has |s| + 1 for a cell s of positive dimension.

Four facts are used about Φ, for any m whose components are typed as above.
- (Φ1) Φ sends an invertible cell to an invertible cell. (Confirmed in the second reading, §1.)
- (Φ2) So if J : a → b is invertible, then Φ(a) is invertible if and only if Φ(b) is. Indeed Φ(J) goes, up to units, from Φ(b) to Φ(a) composed with J.
- (Φ3) If z = coh_{S,B}[σ], then Φ(z) = Π′(S, B)[Φσ], where Φσ sends p′_a to Φ(σ(a)) for each a in S. This is the definition of P′.
- (Φ4) A Gray cell a ⊗ b in which a is invertible and |a| ≥ 1 is invertible, and so is every whiskering and every composite of invertible cells. With marks this is (INV-fac) and (OP-inv). For cells that only have evidence, use the evidence clause of the coherence rule, or repeat the argument of (Φ1): b fixed, a ⊗ b is functorial in a up to coherence.

**Cone on words.** In 𝔉 a generator of a hom out of c is a word p_s ⊗ ρ₂ ⊗ … ⊗ ρ_m, with s in the first factor used and ρᵢ in the later ones. For a word of base cells the cone operator is

  C(ρ₁ ⊗ … ⊗ ρ_m) = p_{ρ₁} ⊗ ρ₂ ⊗ … ⊗ ρ_m + ε(ρ₁) C(ρ₂ ⊗ … ⊗ ρ_m),  ε(ρ₁) = 1 if |ρ₁| = 0, else 0,

where the final term, the cone over an empty word, is dropped. The top chain of P(v) is C of the top chain of v. **So every top word of P(v) begins with a p_s, where s is a cell and not an object.**

## 2. First half: P′(Π)[κ] is invertible

**Proposition 1.** Let R be a pasting context and v = coh_{R,B}[id] an accepted head. Let Π be any cell of Cone(R; c) of the type of P(v) with the prescribed 𝔉-image. Let Φ be built from any m′ over Cone(R; c), into any target, for which Φ(p_s) is invertible for each positive-dimensional s of R. Then Φ(Π) is invertible, with evidence.

*Proof.*
1. *Degenerate image.* If ⟦v⟧ is an identity, so is ⟦Π⟧, and Π is invertible over Cone(R; c) by HSS. Use (Φ1).
2. *Layers.* Otherwise let N be the hom-dimension of Π. The hom of 𝔉(Cone(R; c)) is free on its words, so ⟦Π⟧ is a composite along (N − 1)-cells of layers. Each layer is one top word p_s ⊗ ρ whiskered by cells of dimension < N. By HSS, choose raw terms with these images: one operation head over a wedge of globes for the word, binary heads for the whiskerings and composites, and coherences where faces have to be matched. This gives a raw term L parallel to Π with ⟦L⟧ = ⟦Π⟧, and by HSS an invertible J : Π → L over Cone(R; c).
3. By (Φ2) it is enough that Φ(L) is invertible. Go through the heads of L with (Φ3). For a head over a pasting S, the cell Π′(S, B) lives over the single cone Cone(S; c′), where HSS applies. There it is joined to a composite of layers on the words of C(top chain of S). So Φ of the head is invertible as soon as each of these words has a factor Φ(σ(a)) that is invertible, or another invertible factor of positive dimension.
   - *The word p_s ⊗ ρ.* Here |p_s| ≥ 1, so ε(p_s) = 0 and C gives the one word p′_{p_s} ⊗ ρ. It goes to Φ(p_s) ⊗ ρ, which is invertible by (Φ4).
   - *Whiskering inside a hom*, w ∗ⱼ a with |w| < |a|. The only top word is p′_a, which goes to Φ(a).
   - *Composite along an (N − 1)-cell.* The top words are p′_a and p′_b.
   - *Coherences.* They are invertible, so (Φ1) applies.
   - *Whiskering across an object* is part of the word p_s ⊗ ρ. The one bad case is a word p_x ⊗ ρ with x an object. Then ε(p_x) = 1, and C has the extra word p′_{ρ₂} ⊗ …, which goes to a leg and is not invertible. By §1 no top word of Π has this form.
4. So Φ(L) is built from invertible cells by whiskering and composition. ∎

*This is the first half of (K-mark)*: take m′ = κ, Φ(p_r) = k_r. The interchangers that the reader asked about are the words k_s ⊗ ρ. They are invertible because the k factor is, at every dimension.

**Corollary 2.** Let m be defined on Cone(Γ; c), with Φ(p_x) the unitor at each object x and Φ(p_t) invertible at each generator t of Γ. Then K_v is invertible for every term v of Γ.

*Proof.* Induction on the depth of v = coh_{R,B}[γ]. Here K_v = P′(Π(R, B))[ρ] with ρ(p′_{p_r}) = K_{γ(r)}, which is invertible by induction. Proposition 1 applies to the substitution ρ as it stands. No comparison of ρ with a pasting-level choice is needed. ∎

**Why this avoids the reader's obstacle.** The evidence is not moved from the pasting level, where it would mention u_r. The invertible cell J is moved instead. It lives over Cone(R; c), before any second cone is taken, and does not mention the k's.

## 3. The second half fails for free k's

(K-mark) also asks that for each generator r, the type P′(T_r)[κ] → p_r with units, taken with free invertible k's at the faces of r, has an invertible inhabitant. Let R = D² with α : f ⇒ g. The type asks for a cell of the form

  p_α composed with k_f → k_g composed with p_α  (up to units).

Interpret Cone(R; c)⁺ in the strict ω-category with one cell in each dimension below 3, with 3-cells the integers, and with only identities above. Send k_f to 1, k_g to 0, and p_α and everything else to 0. This is a model of the kernel with marks, since all its 3-cells are invertible. The two sides are 1 and 0, so there is no cell. ∎

So "with no joins needed" in the second reading §2 is not available. Something has to say that the K's at the two faces of a generator agree. That is the next section.

## 4. The substitution m exists, by induction together with G1

**Proposition 3.** For every finite unmarked Γ there is a substitution m as in G1, with Φ(p_x) a unitor and Φ(p_t) invertible at every generator. So G1 holds for Γ.

*Proof.* By induction on the generators of Γ in context order. Suppose m is given on Cone(Γ₀; c), and let t be the next generator, attached along its sphere in Γ₀. By Corollary 2 every K_v with v in Γ₀ is invertible. Then G1's step 3 applies to Γ₀ and gives:

> (∗) for every term v of Γ₀, the invertible loops at P(v) with fixed type form a contractible space.

If t is an object, take the unitor. Otherwise let n = dim t, and let χ : Dⁿ → Γ be the map that names t, with the terms χ(s) of Γ₀ at the proper faces s.
1. *The pasting-level cells.* Over Cone(Dⁿ; c) choose u_s at each cell s, with identity 𝔉-image and hence invertible, by HSS. The strict contraction c ⋆ c ⋆ Dⁿ → c ⋆ Dⁿ shows that the types have equal ends in 𝔉.
2. *Two systems over the proper faces.* For a face s of positive dimension there are two invertible cells with target built from P(χ(s)): the computed K_{χ(s)}, and u_s[Cone χ]. At objects both are unitors. We compare them by invertible cells, in order of dimension.
   - Suppose the faces of s are done. Transport along those comparisons, which act on the type of p′_{p_s} by the invertible cylinder action of raw terms. This makes the two cells parallel. Call them y₀, y₁ : X → Z.
   - Here Z is P(χ(s)) composed with lower K's, which are invertible. So y₀⁻ composed with y₁ is an invertible loop at Z, and after cancelling the lower K's it is an invertible loop at P(χ(s)) with fixed type.
   - By (∗) this loop is joined to the identity. So y₀ and y₁ are joined, relative to the comparisons already chosen.
3. *The new cell.* The comparisons form an invertible cylinder between the two spheres of types at t. It is constant on Cone(Γ; c), so p_t is the same at both ends. Transport u_t[Cone χ] along it, with one end free. The result is an invertible cell of the type needed for m(p′_{p_t}). ∎

*On the orientation.* The second reading says that these joins are between cells whose targets are P-values, so that G1 does not apply. But the quotient y₀⁻ ; y₁ of two parallel cells X → Z is a loop at Z, and its source is Z. So it is an instance of G1, for the smaller index Γ₀. There is no circle: (∗) for Γ₀ needs m on Γ₀ only.

*Loops in Γ do no harm.* The induction is on the list of generators. The faces of t may repeat or be nested, and may contain identities. Only terms of Γ₀ occur at them.

*Choice of the Π's.* Only the 𝔉-images of the Π and Π′ are used. So the result holds for every admissible choice, as before.

## 5. Tr_n

The extension in `conservativity-reduction.md` §9 contracts Dⁿ ⊗ (c ⋆ Γ) onto the first pole of Dⁿ. The second reading §6 confirmed its orientation, and left (K-mark) and two conventions. The two steps above carry over.

- **Invertibility.** The top chain of the value over (l, v) is Σ (l, s) ⊗ ρ, over the same words as C(v). So every top word begins with a letter (l, s) with the **same** l, and s not an object. By the proof of Proposition 1, with HSS over Tr_n(R; c), the contraction cell at (l, v) is invertible when those at the (l, s) are, that is, when p_l = 1. Those are the minus cells and the top cell.
- **Existence of m.** As in Proposition 3, by induction on t and then on l.
  - At a face where p_{l′} is a generator, the two systems have the values Φ(N_{l′}(a)) and N_{p_{l′}}(a), which are not invertible. They are joined all the same. For a = coh_{R,B}[γ], act with P′(Π_{l′}(R, B)) on the comparisons at the arguments γ(r), by induction on depth. Then use the pasting-level join, which exists because the strict contraction gives the two terms equal 𝔉-images over Tr_n(R; c).
  - Where a comparison has a prescribed boundary, two candidates differ by an invertible loop at a value of the earlier index. It is null by G1 for the earlier index, together with the support lemma at the cells k⁺.
- **The conventions.** Tr_n's boundary terms need not be *defined* as P′-images, because the comparisons just described replace that condition. Locality, meaning that the chosen term at (l, t) depends only on the closure of l and on t, is still needed for the k⁺ step. `conservativity-reduction.md` §9 adopts it as (T2). Its convention (T1), that the boundary terms are the P′-images, is harmless but no longer needed.

So (G) holds for Tr_n at every n over every finite unmarked index, given locality. This section is shorter than §§2–4 and should get its own reading.

## 6. Machine checks

- `tools/double_cone_top_cells.py`, over 40 pasting contexts (9 named, 31 random, up to dimension 4), for the cone and for Tr₁, Tr₂, Tr₃:
  - d² = 0 and the homotopy formulas for both cone operators;
  - every top word of the second cone's component at a value over (l, v) begins with a k over the same l and over a cell, not an object (441 words for the cone, 6,615 for the transfors);
  - the contraction is a chain map, including signs, at every generator word. This also machine-checks point (a) of the second reading §6 for n ≤ 3;
  - controls: words p_x ⊗ ρ do give top words without k, and free k_f, k_g leave the obstruction k_f − k_g of §3.
- `checker/vignettes/36-contraction-cell-nested.ktt` (kcheck: 32 items, 0 failed). It builds the cell at P(f ; g) from marked cells at p_f and p_g, with the first cone's c′ already sent to c. The kernel accepts it as `inv`. Its type is literally the type of a component at a cone cell, so it is fed back in, and the cell at P((f ; g) ; h) is accepted as `inv` too. With the mark on k_f removed, the inverse is refused.

These cover the formulas and the first nested cases. The arguments of §§2, 4 and 5 are by hand.

## 7. Open items

| Item | Owner |
|---|---|
| A reading of §§2–5 by someone else | to be assigned by the coordinator |
| (G) for Desc^μ, and for indices with marked generators | "Settle what the surface may identify" (owner of S66) |
