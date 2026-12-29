# Lord's parametricity axiom and this kernel

J. Lord, *The Parametricity Axiom* ([arXiv:2612.30913](https://arxiv.org/abs/2612.30913), December 2026), compared with this kernel. Related: [parametricity.md](parametricity.md) (Forms D and R), [binder-representability.md](binder-representability.md) (BREP), [one-lifting-rule.md](one-lifting-rule.md), and [cayley-and-contraction.md](cayley-and-contraction.md) on a paper that builds on this axiom.

Tags: [known] shown elsewhere in the notes; [argued] a hand argument here; [open].

## 1. The paper

For a universe U, the axiom says that every function from U to a U-small type is constant, and similarly for families of isomorphic copies of given types. Its method: to show two terms equal, find a type C all of whose maps to the target are constant, and exhibit the terms as two values of one map out of C. With C the type of factorisations A → X → B of a map f, whose ends are X = A and X = B, it proves:
- every family of maps F X → G X is natural (3.1.3);
- the product of all objects of a category is initial (3.2.1);
- there is one k-ary composition operation that preserves identities (3.3.2), hence associators with the pentagon and K₅ (3.3.4).

The axiom quantifies over functions out of a universe. The kernel has no universe, so it cannot be stated here (standard 5). The question is which consequences have universe-free forms.

## 2. What the kernel already has

- **Initial objects as large products.** The proof of 3.2.1 is the proof of Proposition B.1 in `binder-representability.md`: the leg at the generic model is the identity, by naturality of the legs, and then every map out is a leg. The kernel has the needed naturality as a rule, (BREP-cone), for legs only. [known]
- **Constancy in an object variable.** If Γ, X : ⋆ ⊢ t : W → V with W and V over Γ, then t[A/X] ≅ t[B/X] for all A and B. This is the graph lemma (`parametricity.md` §6.3) along X → ⊤. It is a statement about terms, proved by recursion on them, and needs no rule. [argued, from the graph lemma, which is a sketch]
- **Naturality** of t along a strong map of models is the same lemma. [known]

Kernel contexts have no variable standing for a function on ⋆, so no hypothesis can violate these statements. An internal rule would add nothing for terms built from the formers. The exception is §3.

## 3. The one place where a rule adds something

A user scheme's ∀-clause can be used at a variable. Such an instance has no body to recurse on, so its naturality is not derivable. This is the rule (S-∀-nat) of `conservativity-reduction.md` §9. Two problems with it are recorded in `reviews/faithfulness-modulo-unfolding-attack-2026-12-22.md`: it is unsound when an entry of the clause context carries proof-relevant evidence that the cylinder does not compare, and it gives one level where a block of rules (C1)–(C5) per dimension is needed.

**Candidate.** For δ : Π over Γ, let E_δ be the telescope (δ′ : Π, c : δ ⇝ δ′), with every cell of c inv and, for each entry marked by a proof-relevant scheme, a comparison of the two pieces of evidence over c.

```
(CYL-ind)  Γ, E_δ ⊢ A,   Γ ⊢ d : A[δ, 1]
           ⟹  Γ, E_δ ⊢ ind(d) : A,    Γ ⊢ ind(d)[δ, 1] ≅ d   inv
```

A ranges over types of cells and over cylinders of evidence. This is induction on an invertible cylinder, with a cell for its computation rule.

- **It gives (S-∀-nat).** Take A := the cylinders inst(e, δ) ⇝ inst(e, δ′) over the action of s on c, and d := the reflexive one, corrected by the unit cell of the action.
- **It gives the higher levels.** Compatibility with composition is induction on the second cylinder, and the unit law is the computation cell. For an invertible cell between cylinders c and c″, use induction once on the cell and once on c. Any other natural family with the same value at (δ, 1) is joined to ind(d) the same way. This is the paper's method, with a contractible E_δ in place of a large C. [argued in every dimension, `cylinder-induction.md` §3]
- **It explains the unsoundness.** The counterexample takes Q := ∃ Z : ⋆ with Z := ⊤ at one end and Z := μ(X) at the other. Without a comparison of evidence, Z is free in the telescope, which is then not contractible. With it, the two ends must be equivalent.
- **Elsewhere it should be admissible.** At a cell type A with ends u and v, ind(d) is d composed with the actions of u and v on c, provided every former acts on inv cylinders. That includes the condition (E-act), which is open.
- **Soundness scope.** That of (S-conj): models in which an inv cylinder is a path in the space of cells. The ∀-component must be a section over that space, so Theorem 9.5 of `mark-schemes.md` and the Agda towers need the change that the review already asks for.

So one rule could replace (S-∀-nat) and its block of coherences. Status: the target rule of `s-forall-nat-draft.md` §5. Its soundness check (`reviews/cyl-ind-check-2026-12-22.md`) finds the principle sound and asks for changes to the statement (§5.8 there). Owner: S66.

## 4. Lax cells

For c : x → z that is not invertible, the telescope (z, c) is not contractible, and the induction rule is false: with A := the cells z → x and d := 1_x, it would give a reverse of every cell. Naive lax parametricity also fails with no such rule (`parametricity.md` §0, machine-checked). The paper's axiom is about equality and has no lax form. The directed statement that survives is Form D, with its variance conditions.

## 5. Unbiased composition as a proof method

The proof of 3.3.2 moves the last arrow out of a k-ary operation: u(x₁, …, x_k) = x_k ∘ u(x₁, …, x_{k−1}, 1), by constancy over the factorisations of x_k. Then induction on k.

| | What it shows | What it needs |
|---|---|---|
| Lord 3.3.2 | a composition operation is unique if it preserves identities | naturality in every object |
| Mimram Thm 15 | a pasting type has one inhabitant | a test on the type |
| Claim D (chapter 8) | planar substitution is coherent | a test on the planar shape |

Lord's result proves uniqueness and gives no test for a checker. For composition alone, `coh` already has these cells. In chapter 8 the argument breaks at the first interchange: two arrows in different slots of a Gray tensor can be moved out in either order, and the results differ by the interchanger, which is not invertible. So it is no substitute for Claim D. The author also says it seems not to help with coherence of monoidal structures. [argued]

## 6. Verdict

The kernel already has the paper's main consequences, by (BREP-cone) and by the graph lemma. The new thing to take from it is the method: state one constancy principle over a contractible telescope and derive the coherences. (CYL-ind) is that principle here.
