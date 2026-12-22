# Check of the marked-gluing response, Parts I and II

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11. Subject: `homotopy-canonicity-marked-gluing-presentation.md` (Part I) and `-relative.md` (Part II). Part III and the analysis are with "Verify the repaired inner interchange proof". By argument; nothing was run.*

## 0. Verdict

**No gap found in either part. Both hold, relative to the verified unit-condition results (rounds 4 and 5, Known (X)) and the cited literature.** I looked for a break in the presentation theorem, the factorization and the clock, and found none.

| Step | Result |
|---|---|
| I §2, ordinary cells: bounded algebras H[n], F_D H as a colimit in C | Holds |
| I §3, directed composition by coloured strings | Holds. A shorter construction gives the same result and avoids the operadic assembly (§1.2) |
| I §4, strict unit | Holds, given round 4, Response 16, which it reuses |
| I §5, reverse comparison | Holds. The semantic half is formal (§1.3) |
| II §1, the clock fails in C | Holds |
| II §2, factorization (L, R) | Holds. Reproved from the definitions (§2.1) |
| II §3, strengthened and relative clock | Holds for the kernel's clock, which acts by precomposition. A clock acting by postcomposition needs the dual packaging (§2.2) |

One correction on our side: spec §3.7 says that the clock is "sound in every model". That needs coinductive completeness. Corrected.

**Citation of Ozornova–Rovelli–Walde, §5: read in the source on 2026-12-22** (arXiv:2603.11005v2). See §2.3. Campion's monoidality of the completion was not reopened here.

## 1. Part I

### 1.1 The marking and ordinary cells

- *The hypotheses on D hold in the kernel:* finite bi-inverse introduction (inv-intro), marked chosen inverses (DES-inv), structural coherences and propagation ((COH-inv), (OP-inv)), and one marked positive factor in a tensor atom. The clock adds cells to D but is not a closure condition of the theorem.
- *H[n] is a subalgebra.* A head of output dimension m > n has an arity of dimension at most m. If the arity has dimension m, its top arguments are retained, hence marked, and the output is marked. If it is smaller, the head is structural.
- *In H[n], coinductively invertible = marked.* Above n every cell is marked. At n the cancellation cells have dimension n + 1, so they are marked, and finite introduction marks the cell. Then go down. This is the point where the finite cut turns towers into finite evidence.
- *ΦH[n] is the n-core of ΦH[m]:* at literal faces both have the same cells through n, and above n the cells of the core are the invertible ones, i.e. the marked ones.
- *The colimit.* On a pasting shape of dimension d the presheaves are constant from n = d on. So the pointwise colimit is Segal and complete, and it is the colimit in C. Since the index of the colimit grows with the dimension, a tower that never ends in marks is never inverted. This is why the theorem is true in C and false in D.

*Attempts to break it.* (a) A cell that becomes invertible only in the colimit: its inverse data have finite dimension, so they occur at a finite stage, where they are marked. (b) Two cells joined in the colimit but not by a mark: the same argument one dimension up. (c) Marks not closed under two-out-of-six: they are, since modulo marked next cells they are the isomorphisms of a category.

### 1.2 Directed composition

The bound on a composite is the sum of the bounds, because a top atom y ⊗ z of degree p + q > b + b′ has p > b or q > b′, and one marked positive factor is enough. The assembly from strings of varying length is the least explicit part of the response. **It can be replaced by one algebra.**

*Construction.* Let H^ℤ have objects (x, m) with m ∈ ℤ, and homs H^ℤ((x, m), (y, n)) = H(x, y)[n − m] for n ≥ m, and empty otherwise.
1. It is an L-algebra, by the sum bound. Identities lie in H(x, x)[0].
2. By Known (X) it has an enriched realization with the same objects and homs Φ(H(x, y)[n − m]), coherently associative. Its homs have finite height. So it is a category enriched in C, along the lax monoidal inclusion of D in C.
3. Invert the arrows id_x : (x, m) → (x, m + 1). For each m the hom from (x, m) to (y, –) in the localization is colim_n Φ(H(x, y)[n − m]) = F_D H(x, y), since the inductive tensor preserves these colimits in each variable, and shifting m does not change the colimit.
4. All (x, m) become equivalent for fixed x. So the localization has the objects of H and the homs of §2, with a coherent composition. Completing the objects gives F_D H.

Every coloured string of the response maps to H^ℤ. So this is the same composition, with all its coherences coming from one application of Known (X). It is natural in strict maps that preserve marks.

### 1.3 The reverse comparison

- *Ordinary case.* S(Y_{≤n}) → (SY)[n] has the same cells up to marked cells, at literal faces. Y_{≤n} has finite height, so it is coinductively complete, and Φ S(Y_{≤n}) ≃ Y_{≤n} by the known comparison. The colimit over n is Y.
- *Directed case, formal part.* The composition of cores core_p Y(x, y) ⊗ core_q Y(y, z) → core_{p+q} Y(x, z) needs only that a p-category tensor a q-category is a (p + q)-category. This holds on shapes, and (p + q)-categories are closed under colimits in C, since the inclusion has the core as a right adjoint. All the coherence is formal: the colimit functor on filtered objects F with F_n an n-category is strong monoidal, so its right adjoint Y ↦ (core_n Y)_n is lax monoidal. With §1.2 this replaces the diagram rectification in the response.

### 1.4 The strict unit

- *The marked representable h_Γ.* Its marks are the cells with identity value. They are forced under any labelling. If a head has an arity of full degree and identity value, then the top chain of the value is zero. Chains have nonnegative coefficients and the tensor of two nonzero positive chains is nonzero, so each top atom has a positive factor with zero chain. That factor has identity value, and induction applies. Conversely, marks of h_Γ satisfy finite introduction by gauntness. So h_Γ represents labellings, which the Yoneda step needs.
- *The extension over heads* is Response 16's, with F_D in place of the coinductive realization. On h_Γ the two agree, because above the finite dimension of the shape every cell has identity value.
- *The splitting.* M₀ → H lifts against globe boundaries, and M₀ has the inverse-image marks. So a section over a cofibrant H is strict and preserves marks.
- *For the kernel:* the closed syntax with the core remembered is computad-cofibrant, also over a context of parameters. So in E_D a closed cell is an equivalence exactly when it is in D. This is what the marked gluing needs.

## 2. Part II

### 2.1 The factorization

Let E be the walking reversal tower, and let 𝒢 be the set of the maps ΣᵏE → Dᵏ.
1. *Right orthogonality.* E → ∗ inverts all positive generators, so Map(∗, A) → Map(E, A) is a monomorphism, with image the towers all of whose entries are equivalences. So p : A → B is right orthogonal to 𝒢 iff every tower in an iterated hom of A with image in equivalences consists of equivalences. Testing the root is enough, since every subtree is a tower.
2. *𝒢^⊥ and L.* 𝒢 ⊂ L, and L is closed under colimits, pushouts and composition. If f ∈ L factors as r ∘ l, with l in the class generated by 𝒢 and r right orthogonal, then r ∈ L: lift the boundary along l, then the disk along f.
3. *L ∩ R is the equivalences.* Let r be in both. It reflects equivalences: lift a tower on r(a), starting with a, by boundary lifting; its entries map to equivalences, so a is one. Then r induces surjections on components of the cores of all iterated homs, and injections by lifting the comparison cell and reflecting it. So r is an equivalence. Hence L is generated by 𝒢.
4. *Complete domain implies right:* a tower's root is then an equivalence already.
5. *Gray stability.* ΣᵏE ⊗ Dⁿ → Dᵏ ⊗ Dⁿ is a Q-equivalence, since Q is monoidal. Its target has finite height, so it is complete, and the map is the completion of its source up to equivalence, hence in L. Colimits give all of L ⊗ X.

### 2.2 The clock

*The counterexample in C* (§1). I checked it for the review of `kernel-soundness.md` §35.6: 1₀ = u ; v, the t-tests are identities because 1 ∨ b = 1, and f is a non-identity cell in a category whose only invertible cells are identities.

*The strengthened clock.* The rule covers based cells q of degree 2. The response extends it to degree m ≥ 2 by packaging q as a 2-cell on a constant map Y : a → L, where L is the lax limit of the constant diagram at b over K = D^{m−2}.

I tried to break this at the side of the tensor. For the lax Gray tensor, a lax limit is functorial for directed 2-cells on one side only. E(a, L) is determined by E(a, L) ⊗ K → E(a, b), so it is natural for composition at a. A directed 2-cell u : s ⇒ t of endomorphisms **of b** does not act on L: that would need E(b, b) ⊗ K → K ⊗ E(b, b). So the argument works only if s and t are endomorphisms of a.
- *The kernel's rule is of this kind* (spec §3.7: s, t endomorphisms of a, acting by precomposition, x : a → b). The response uses the same convention. So s, t, u, v and the words stay where they are, only the codomain of x changes, and the step is correct.
- *The mirrored rule,* with s, t endomorphisms of b, needs the lax **colimit** of the constant diagram at a over K, which is natural in b. The prompt did not state the side.

The remaining points hold. The packaged 2-cell has identities at the proper faces of K and q at the top generator. t applied to it is inv when all its components are, which is the cone reading of (LAM-inv). The clock's word data do not mention f, so the same W works.

*The relative clock.* For a projection that is right on homs, one must see that the whole tower of w₀f upstairs lands in equivalences. The entries are w_i f, w_i A and w_i B for split pairs (A, B), and their laws. Downstairs, w(B ; A) is an equivalence by the strengthened clock at the defect d = B ; A, which is based one degree higher and has t·d invertible. w(A ; B) is one since A ; B ≃ 1. So w A and w B are equivalences, and the children are of the same form. The strengthening is really needed: the kernel's rule gives only the root.

*A small dependency.* The strengthening uses former 2 (lax limits over disks) in the base. So the clock can be glued only in a theory that has them. The kernel does.

### 2.3 The statements used from arXiv:2603.11005v2

Their "∞-category" is an object of C ("right ∞-category", Def. 4.20). Their "∞-surjective" (Defs. 3.2, 4.22) is the class L here: by Remark 5.1, lifts against ∂G_n → G_n for all n.

- **Prop. 5.29.** *Statement:* let A be any ∞-category and ℓ : A → A′ its localization at the coinductive isomorphisms of all dimensions. Then (1) ℓ is ∞-surjective, and (2) ℓ is the coinductive completion of A. There is no further hypothesis. *Use in §2.1, step 5:* a Q-equivalence F : X → Y with Y complete is the completion map of X followed by an equivalence, so it is in L. **This is what the argument needs.** Completeness of Y cannot be dropped: {0} → E is a Q-equivalence and is not ∞-surjective (Remark 5.32).
- *Its proof,* read as well: A′ is a pushout of a coproduct of the maps ΣᵈE → Σᵈ∗ along A, and ∞-surjective maps are closed under suspension, colimits and cobase change. The step that needs care is that E can replace the walking arrow in this pushout. The paper does it by induction on d, with locality of finite-dimensional ∞-categories (Lemma 5.22). I found no problem.
- **Cor. 5.5** gives the closure of L under composition, colimits, cobase change and suspension, for n = ∞ too. §2.1 uses exactly these.
- **Lemma 5.22:** a d-category is local for all ΣⁿE → Σⁿ∗. So objects of finite height are complete, as used for Dᵏ ⊗ Dⁿ.
- **Orientation.** Construction 5.35 has cancellation cells in both directions, and the response's tower directs them to identities. This does not matter. A walking coinductive isomorphism is any L-trivial cell complex with a free tautological arrow (Def. 5.14), and the notion does not depend on the choice (Lemma 5.20). The proof of L-triviality (Lemma 5.38, Cor. 5.39) starts by inverting the 2-cells, so it does not see their direction.

## 3. Consequences

- The ambient C of the review of §35.6 is confirmed, and requirement (a) of §35.3 is met by Part I.
- (INV-clock) can stay in D: it is glued relative to its syntactic instance, by Part II.
- Final acceptance of C5⁺ depends on Part III and the analysis, which are checked separately.

## 4. Open items

| Item | Owner |
|---|---|
| Fold Parts I and II into the C5⁺ write-up, with §1.2's algebra H^ℤ | "Prove the whole kernel sound" |
| Part III and the analysis file | "Verify the repaired inner interchange proof" |
