# Reading of `free-operads-and-slices.md` (S125-H3)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. I read Lemma 7 first and then ΦΨ ≡ 1, as asked, and then every other step. I checked them against today's sheet and the notes the steps cite: Theorem A of `objects-from-homs.md`, which with its Theorem A′ gives sub-objects with chosen arrows; Theorem A of `pointwise-kan-extension.md`, which the note calls Theorem R; Theorem B of `objects-from-homs.md`; and steps 1 to 3 of Proposition 2 of `opetopic-types-in-the-kernel.md`.*

## Verdict

**Theorems 1, 2 and 9, Corollary 3 and Lemmas 4 to 8 hold.** I found no break. Three points need a clause or a sentence, and all three are written into the note in the same PR:
- F-1 is in Lemma 4, step 3.
- F-2 is in Lemma 6, on objects.
- F-3 is on the inert lifts of Ψ(Y).

The caveat T-1 in §6 is stated honestly: part 1 of Theorem 9 for a variable k needs the tower as one object over ℕ. That is the next note's subject.

The construction uses only what the sheet has:
- first structures for a first signature, here function objects from the fixed finite E_j (sheet §6);
- last structures, here a pullback for Alg(P);
- Theorems A and A′ for sub-objects;
- Theorem R;
- Theorem B for realising a Segal family.

No new rule, and no universe: 𝔹 is the category of fibres of one family.

## Lemma 7, which I was asked to press

- *σ.* F^⊗ is a sub-object of Alg(P)ᵒᵖ, so σQ = Hom(Tr_–, Q) restricted to it is covariant. Freeness gives σQ(S) ≃ ∏_s Q(x_s), and the inert maps act as evaluation at the leaves, so σQ is an algebra.
- *ρσ ≡ 1.* The one-node tree of j acts by precomposition with node(j, leaves), which sends q to a_j(q). A P-algebra is only its family and its operations, with no laws, so ρσ ≡ 1 holds naturally in Q.
- *F⟨S⟩ ≃ σ(Tr_S), natural in S over F^⊗.* The inclusion F^⊗(S, K) ⊂ σ(Tr_S)(K) is a map of families over (F^⊗)ᵒᵖ × F^⊗. By Yoneda with a parameter, which is Lemma 4 together with the functoriality of S ↦ F⟨S⟩ from Theorem R, it is the same as a map F⟨–⟩ → σ(Tr_–) of functors (F^⊗)ᵒᵖ → Alg(F). So the naturality that Theorem 1's uniqueness rests on is there.
  - At y the map is (E, u, t) ↦ u_\* t. Its inverse sends a tree to its leaves with their labels. Both sides are first structures of the same signature with S as generators, so the recursion goes through.
  - I tested it with a J that has an automorphism τ swapping the inputs of a binary j, and the tree node(j, leaf s, leaf s). Both sides have the automorphism group ℤ/2: on the left τ, on the right (swap of E, τ). They agree.
- *σρ ≡ 1.* Z(S) ≃ Hom(F⟨S⟩, Z), then ρ, then F⟨S⟩ ≃ σ(Tr_S) and ρσ ≡ 1, gives Z(S) → (σρZ)(S). It is natural in S, and it is the identity at one colour. A map of F-algebras that is an equivalence on colours is an equivalence, since tuples go to products. Correct.

## Theorem 2, the last step ΦΨ ≡ 1, which I was asked to press

- R_J = Φ(F(f̂_J)) by definition. Lemma 8 makes it the free algebra on f̂_J, naturally in f̂_J in (M/X₀)ᵒᵖ, by the same parametrised Yoneda as above. Ψ(R_J) ≃ F(f̂_J) is ΨΦ ≡ 1, which comes before it.
- At one f̂ the composite Y(f̂) → Hom(R_f̂, Y) → Hom_M(F(f̂), Ψ Y) → Y(f̂) is z ↦ φ_z ↦ Ψ(φ_z)(node) = φ_z(1) = z.
  - Ψ(φ) on arrows over a one-component f is the component φ_f̂, because D of that 1-chain is F(f̂).
  - Under ΨΦN ≃ N, the node of F(f̂) goes to the element 1 of R_f̂(f̂).
  - So the composite is the Yoneda composite, an equivalence as a map of groupoids, not only on elements.
- Both sides are algebras of M/X₀ and the map is natural over M/X₀, so the one f̂ is enough. Correct.
- *ΨΦ ≡ 1.* Φ(N) ∘ D is the nerve of N^⊗ pulled back to vertices from X₀. Lifts of the chain s to N with the given vertices are tuples of operations, because arrows into a tuple are tuples. h hits every colour merely, so the uniqueness in Theorem B gives N. Correct.

## The other steps

- **Lemma 4.**
  - The factorisation of N^⊗ into inert and active maps (HA 2.1.2.4, row E12) gives the transport in W. It also shows that the fibres are groupoids: an inert map that is not invertible followed by an active one is not active.
  - Sections of A over Q are ∏_s A(c_s). The one-element objects over s form a contractible groupoid. The functor (E, u) ↦ A(c_u) is right Kan extended from them, since (E, u)/Q₁ is the discrete set E. The automorphisms of (E, u) with repeated labels act by permuting factors, and they fix (a_{u e})_e.
  - **F-1.** "So maps W → A are maps Q ↓ N^⊗ → A" needs one more clause. The comma is the free family with *category* fibres. A map from it into A, whose fibres are groupoids, inverts the fibre arrows. The reflection W_d ⊂ (Q ↓ N^⊗)_d is a localisation at the arrows it inverts, and it is compatible with transport by the same factorisation. So the maps factor uniquely through W. Written in.
- **Lemma 5.** Hom_{N^⊗}(c, d) is the part of N⟨c⟩(d) with u injective, by the factorisation. That part is a union of components, so the inclusion is monic.
  - The arrows of Alg(N) between the N⟨c⟩ that are invertible have labels that are bijections, because labels compose by substitution. So the map on objects is monic too.
  - Lemma F then applies. Correct.
- **§3.**
  - Alg(P) is a pullback, so a last structure.
  - Tr_S is the first structure of a first signature. Its universal property gives Hom(Tr_S, Z) ≃ ∏_s Z(x_s), since the fibres over the leaf values are contractible.
  - Fam(S) is a P-algebra by disjoint unions. lv composes as the union of the labels.
- **Lemma 6.**
  - *Over Fin\_\*:* Theorem R for Hom(Tr_S, U A) ≃ A(1)^S gives Tr_S ↦ Fam(S), which sends (t_k) to its labels. Lemma 5 for Com then gives the map to Fin\_\*.
  - The inert lifts are cocartesian, because Tr_{S′} is the part of Tr_S with labels in S′, by recursion on trees.
  - **F-2.** Theorem A′ gives Core(L_H) ≃ K when g : K → Core(L) is monic. Here L = Alg(P), so the claim needs the invertible arrows of *Alg(P)* between the Tr_S to be the bijections over X₀, not only the invertible chosen arrows. The note's argument proves the stronger statement, because substitution never removes nodes whether or not the labels are injective. So g is monic, and the note now says so.
- **Theorem 1.**
  - Step 1: λ_n keeps labels, because the composite Tr_S → U_n N⟨hS⟩ → Fam(S) is a P-map sending leaf(s) to {s}. The image of n_j in Com is the E_j-ary sum. So G_n lies over Fin\_\* and keeps the inert maps.
  - Step 2 uses the naturality of Lemma 7 in S over F^⊗, which holds, and the uniqueness in Theorem R.
  - The two passages are inverse, and with parameters they are equivalences of groupoids. Correct.
- **§5 and Lemma 8.**
  - The core of M/X₀ is right. An invertible arrow is a bijection J ≃ I with one-node trees, so the colours are the f̂.
  - R_J at ĝ is the trees with nodes labelled in J, with repetition. The free algebra is the same trees with each node used once and labelled by a set E over J. The recursion is the same one as for leaves.
- **Ψ(Y) is an operad.**
  - Arrows into a tuple: by the formula.
  - **F-3.** The inert lifts need two facts that the note left implicit:
    - The identities in Y(x, 1, x) come from the arrow ∅ → (x, 1, x) of M/X₀ given by the tree with no node, and Y(∅) = ⊤.
    - The composite of an inert lift with an arrow over b is computed by Y of the tree b_k over the identity nodes. In M/X₀, that tree precomposed with the nodeless arrows is the one-node tree, which is the identity of b̂_k. So, by functoriality of Y, the composite is the element over b itself.

    Without the second fact, "the components of b ∘ a are those of b" says only that the colours agree. Written in.
  - The Segal condition over ⟨n⟩ follows. Ψ is a functor.
- **Corollary 3** goes through: the total category of an M-algebra on one side, and steps 4 and 5 of Proposition 2 on the other, including completeness over M.
- **Theorem 9.**
  - A_{k+2} is the only algebra on a contractible family. Ψ(Φ(A_n)) ≡ A_n by Theorem 2, and Φ(Ψ(A_{n+1})) ≡ A_{n+1}.
  - Above k + 2 both towers are contractible, by Lemma 3 of the other note.
  - Correct for each numeral k. The caveat T-1 for a variable k is as stated.
