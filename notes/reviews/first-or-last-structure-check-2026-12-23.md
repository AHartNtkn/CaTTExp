# Check of the first-or-last-structure rule: naturality at last structures, (nat-β), existence

*2026-12-23. Thread "Review the conservativity reduction proof", for the coordinator and "Make the kernel uniform in CaTT style". Reads `ad-hoc-primitives.md` §2.3 (the five clauses form, lift, unit, nat, nat-β) and `rules-from-wanted-results.md` §§6–6.4. The split with "Prove SUB's binder laws": that thread reads uniformity, §6.2's proposition, and uniqueness at higher levels. This file reads soundness. Argument level.*

## 0. Verdict

1. **(nat) at last structures holds, by Theorem R's own argument.** The one new step is that last structures in the diagram models 𝒱^J are computed pointwise. They are, by §2 below. What remains is the packages for formers that are new since Theorem R: (full), the one coherence rule, and the new descent operations (§1.3).
2. **(nat-β) is enough at last structures too, not only for the circle.** The determination argument has a mirror image. It needs one more step: every `lim` target can be transposed to the carrier X or to an object over Γ, and X is linear as a source (§3).
3. **§6.3 is right, and existence has a better proof.** Colimits of structures are computed on carriers, cells included (the lemma of `linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2). A last structure is also the limit of an ω^op-tower, which needs neither presentability nor the colimits. The class covers ordinary limits and the coinductive objects named. One gap: the core's source |W| has to be admitted as linear, or Core is not an instance (§4).
4. **No counterexample from stream producers with variables** (§5).

## 1. (nat) at a last structure: is it true?

### 1.1 The argument

Theorem R (`theorem-r-proof.md` §5) interprets every term over Γ in presheaves on the cube category 𝒥. A morphism h : σ → τ of structures is a structure in 𝒱^{[1]}: its carrier is the arrow h, and its entries are the pairs (σ_d, τ_d) with h's cell. This works for every signature whose sources and targets act on maps, whatever the sign. It is the graph lemma of P5–P6. Interpreted at this structure, c is a map S(h) → T(h) in 𝒱^{[1]}, which is a square. That square is nat_c(h).

For sign +, the proof needs initial models in 𝒱^J that restrict to the end faces (P4). For sign −, the same is needed for last structures, and §2 shows it. Nothing else in the argument depends on the sign.

### 1.2 Sign − in particular

- *Limits* (targets over Γ). A last structure is a limit of the carriers' diagram, and limits in 𝒱^J are pointwise. ✓
- *Coinductive* (targets containing X): by the tower of §2, pointwise. ✓

### 1.3 With the new formers

Theorem R needs a package for each head (§4 there). The heads added since then:
- **(full), Img and Core.** In 𝒱^J, Core is pointwise. Maps |W| → Y in 𝒱^J are ends of the pointwise hom-sets, and |–| is pointwise, because it is a localisation, a colimit. Img is an initial model with `lim` targets, so it is pointwise by P4. Inv in 𝒱^J is pointwise, and monics are pointwise. So both directions of (full) hold in 𝒱^J pointwise, and their inverses assemble into natural families. *Package: argued.*
- **The one coherence rule** (contexts with cells of type ≡). P1 uses contractibility of the context. A context with ≡ cells that contracts does so pointwise. *Argued.* It should be added to P1 by its owner.
- **(DESC-lax), (DESC-span), (DESC-loc).** These have no package yet. P9 was for the old DESC. Owner: "Prove the whole kernel sound", with the descent work.

## 2. Last structures are pointwise: the tower

Let the sources be linear, that is, left adjoints in X: X ⊗ K, K ⊗ X, K × X, X ×_G K over a groupoid G, and |X|. Then each entry d : S(X) → T(X) transposes to X → S^♯T(X), where S^♯ is the right adjoint: [K, –], Π along K → G, or Core for |–|. S^♯T is a `lim` expression in X if T is. Cell entries transpose the same way through S(X) ⊗ ⟦Dᵏ⟧, and their ends are earlier entries, which gives an equaliser or inserter. So a structure is a coalgebra X → F(X) of one functor F that preserves limits, cut down by limit conditions.

The last structure is the limit of ⊤ ← F(⊤) ← F²(⊤) ← …. F preserves this limit, so the limit is an F-coalgebra, and it is the last one. That is Adámek's construction, dualised. Everything in it is a limit, so in 𝒱^J it is pointwise, and it restricts to end faces. It needs only ω^op-limits, so it also applies to models that are not presentable, such as the gluing Gl, once F is known to be pointwise there.

*Streams:* F(X) = A × X, and the tower gives A^ℕ. *Trees with label-dependent branching:* a : X → A with b : X ×_A E → X transposes to X → Σ_{a : A} [E_a, X], which is a limit in X for A a groupoid. ✓

## 3. (nat-β) determines every nat_c(h) at a last structure

*The claim of `ad-hoc-primitives.md` §2.3:* two candidates for nat_c differ by a loop δ(h) that is natural in the structure h of the arrow signature Σ^→, and (nat-β) makes δ(1_υ) trivial.

At a **last** structure, 1_υ is the last structure of Σ^→. Σ^→ is again of sign −: its sources S(X₀) are linear, and its cells have ends S(h) ; τ_d. So naturality along the morphism m : h → 1_υ, which is ([σ], [τ]), gives

    δ(h) ; T([τ])  ≡  S(m) ; δ(1_υ)  ≡  trivial.

This determines δ(h) when T is over Γ, since then T([τ]) = 1. That is the case of limits. For T containing X, whiskering by T([τ]) need not be faithful, so a further step is needed:
1. *Transpose the target.* A `lim` target T is a finite limit of X, cotensors of X by objects over Γ, and objects over Γ. A map into it is a cone, and the cotensors transpose into the sources: S → [K, X] becomes S ⊗ K → X, which is still linear. So it is enough to take T = X or T over Γ.
2. *T = X.* Add an entry w : X → V to Σ, where V is a new object of the context. The entry is allowed, since its source X is linear and its target is over Γ. Then c ; w has a target over Γ, so its nat is determined. Take V := the carrier of τ, and the structures (σ, w := h) and (τ, w := 1). h is a morphism between them, with cell h ; 1 ≡ h. Then δ_{c;w}(h) = δ_c(h) ; 1, which is trivial, so δ_c(h) is trivial.

This is the mirror image of §6.2's reduction for the first structure, which adds an entry with target S. **So (nat-β) is enough for last structures with `lim` targets.** For targets outside `lim`, such as the conatural numbers ⊤ ⊔ X, step 1 fails, and this is open. Those are outside the stated class anyway.

## 4. Is the class right? (§6.3)

- *Colimits on carriers.* Correct, and it holds for cells too: this is the lemma of `linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2 applied one entry at a time. Entries that select a full subcategory (Inv, `mix`) are closed under colimits by step 2 of that lemma. ✓
- *Ordinary limits.* Cone entries W → A, cells W ⊗ Dᵏ → A with ends among the legs, cotensors and homs (K, W ▸ A) are all linear in W. Lax limits are too. ✓ So are the varying tests with source X ×_K C over a groupoid K (shape (F)). ✓
- **Gap: the core.** Core(Y) = ∀().(e : |W| → Y) (`core-and-points-operations.md` §2C) has the source |W|. |–| is a left adjoint, so it is linear in the semantic sense, but it is not among the syntactic linear sources of §6 (⊗, ×, ×_G). Add |W|, and |W|_k for the k-cores, to the linear sources, or Core is not an instance of the rule.
- *Coinductive objects.* Streams, automata and label-dependent trees are in the class. ✓ The conatural numbers are not, since their target is not `lim`. The tower of §2 still works if ⊤ ⊔ – preserves limits of ω^op-towers in the model. That is plausible in Cat_ω, because coproducts there are disjoint and universal, but it is unchecked.
- *Both conditions at once.* (X, s : X → X) has first structure ∅ and last structure ⊤, as the note says. ✓ So the direction is part of the rule.

## 5. Trying to break (nat) at a last structure

Signature of streams over A: (X, hd : X → A, tl : X → X), with last structure Str A. Terms c over a variable structure, with free variables of Γ:
- *tl^n, for n : ⊤ → ℕ in Γ.* This is a recursion on n into X\X, so it passes through an object on which h does not act. (nat) asserts h ; tl^n ≡ tl^n ; h. That is true, by induction on n from h's cell for tl. So (nat) gives a true statement without a proof by recursion. ✓
- *hd ∘ tl^n : X → A* (target over Γ). (nat) gives c[σ] ≡ h ; c[τ]. True. ✓
- *The constant stream at a variable x : ⊤ → A,* c : X → Str A. T is over Γ and S(h) ; c = c, so this is trivially natural. ✓
- *c := [σ] followed by an operation on Str A* (swap the even and odd parts). This is natural, because h ; [τ] ≡ [σ]. ✓
- *Terms that go through Core(X), Img or the inverse of (gen)* (X → Img(ι_X)). All of these are covariantly functorial along arbitrary maps, and (full)'s inverses are transported by a morphism. No failure.
- *Terms that branch on the structure* would break (nat). Without universes there are none, as §2.3 says.
- *Context variables of mixed variance,* such as f : X → A in the context. (nat) is stated over Γ, Σ only, so these are not covered. That is correct: with such a variable the statement would need a relation between f[σ] and f[τ], and it is false without one.

No counterexample was found. The one thing that would make (nat) false is a former that is not functorial along non-invertible maps of its object arguments. Every former now in the kernel is functorial in that way: limits, initial models, Core, Img, ⊗, the homs (contravariant in one place, which the relational reading handles), and descent.

## 6. Owners

| Item | Owner |
|---|---|
| Add |W| (and |W|_k) to the linear sources | "Make the kernel uniform in CaTT style" |
| Packages in Theorem R for (full) and the one coherence rule (§1.3, argued here) | "Prove the whole kernel sound" |
| A package for the new descent operations | "Prove the whole kernel sound", with "Extend classifiers and fibration colimits" |
| (nat-β) and existence for targets outside `lim` (conatural numbers) | open, this thread |
| Uniqueness at higher levels, uniformity, §6.2's proposition | "Prove SUB's binder laws" |
