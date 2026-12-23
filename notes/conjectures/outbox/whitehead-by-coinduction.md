# Whitehead by coinduction on maps

**Design recommendation for assumption 10.** State detection by coinduction on maps. Regard p : E → B as a family of problems indexed by B, with solutions in E. Every problem must admit a solution locally. Asking for a lift of an arrow, or comparing two solutions, must again give a problem in the family. Then p is an equivalence.

There is a precise bound on the change. Over the other rules, the proposed rule is equivalent to **cube detection together with Whitehead for groupoids**. The equivalence goes both ways internally, at argument level. The companion *Finite families and the two implications* gives the constructions and proofs. This is a proposal for the theory, with no claim of a formalization.

## The rule

Write I for the free directed arrow. For p : E → B take two maps already available from limits and the fixed residual.

```text
A p  :=  E/I → B/I                     apply p to an arrow
D p  :=  E → E ×_B E                   the relative diagonal
```

Maps W → E/I are maps W ⊗ I → E. A lift along A p is an arrow with its image specified up to identification. Its endpoints are part of the lift. The target of D p has points (e, e′, h) with h : p(e) ≡ p(e′). A lift along D p compares e and e′ over that particular h. For groupoids A p is equivalent to p, and the fibre of D p is the space of identifications between two lifts.

Write q ≼ p when a **displayed cartesian square** exhibits q as a base change of p. For q : U → V the data are a : U → E, b : V → B, a cell p a ≡ b q, and Inv of the induced map U → V ×_B E. All compositions here are in function order.

```text
                     Cover(Core(p))     A p ≼ p     D p ≼ p
(detection)          ──────────────────────────────────────
                                     Inv(p)
```

For a map g : G → H of groupoids, Cover(g) means that the projection of the relative propositional truncation of g to H is invertible. Equivalently, every fibre is merely inhabited. The truncation is the first object M over H receiving G over H with a cell pr₁ ≡ pr₂ on M ×_H M lying over the pullback's comparison. This gives a right inverse to the diagonal, which already has a left inverse by projection. It makes M → H monic. This uses only a first structure and finite limits.

The conclusion Inv(p) is the usual pair c : E ≡ B and d : |c| ≡ p. The checker receives the cover and both squares, including their comparison proofs. It does no search for a family, runs no recursion on dimensions and checks no circular derivation. Each conclusion component has one fixed finite arity. There is no computation rule.

## Why a square back to p?

Base change means substituting parameters in a problem. All base changes of p inherit the cover, since Core preserves pullbacks and covers of groupoids are stable under base change. They also inherit the two closure properties. A preserves pullbacks by adjunction and D commutes with base change by pullback pasting. So a single pair of squares handles every finite succession of either kind of question.

A map f under study need not itself have these squares. A family of maps can be presented by its total map p. For instance the family beginning with f and continuing with its successive diagonals has D p as the restriction of p along the successor. Pulling Inv(p) back to the first member gives Inv(f). This is the usual use of coinduction, exhibiting a family closed under the observations. No object of all maps is involved.

## What this buys

**Groupoids.** Given f : X → Y, assume π₀ f is an isomorphism and πₙ f is an isomorphism over the generic x : X, simultaneously for all positive n. The maps on groups are those induced by f. These hypotheses pass to D f. In degree zero the key fact is that for (x,x′,h) one can first get a path x ≡ x′ locally by injectivity on components, then correct its image to h locally by surjectivity on loops. The diagonal has a retraction, so injectivity on components is automatic. Apply this calculation to the iterated loop maps for the higher degrees. All iterated diagonals are therefore covers. Their total map satisfies the rule, since its arrow test is automatic for groupoids. This proves Whitehead without choosing representatives or assuming convergence of a tower.

**Arbitrary objects.** If f induces an equivalence on the groupoids of maps out of all Gray cubes, so do A f and D f. For A this shifts the cube dimension by one. For D it takes a diagonal of an equivalence. Apply the rule to the family indexed by finite words in A and D. This gives cube detection. In particular the usual criterion by full faithfulness and essential surjectivity still follows.

**The directed analogue.** A map of arbitrary objects is invertible exactly when, on each groupoid of cubes, it induces isomorphisms on components and all the based homotopy groups. Apply Whitehead to the total groupoid over the discrete cube dimensions, then cube detection. The same statement holds for disks by the existing comparison between disks and cubes. Testing only Core(f) would miss the inclusion of the two endpoints into I.

## Why this change is substantive

In the model of categories in parametrised spectra, the groupoid (point, E) for a nonzero spectrum E has terminal finite truncations but is nonterminal. Cube detection holds there. The new rule fails there on the **total map of the successive diagonals** of (point, E) → 1. Conversely the model with extra marks on directed cells has ordinary spaces for groupoids and fails cube detection. Both obstructions matter. No change of notation or a different proof by induction on the natural numbers can suffice.

The economy is in the mathematical statement. Both directions use the same notion of substitution, the same cover and the same conclusion. No homotopy group, sphere, dimension index, convergence assertion or special case for groupoids occurs in the rule. Its two cartesian squares cost more explicit evidence than the premise Inv(Cube(f)). The library can construct them uniformly. The two implications show exactly what is paid for in logical strength. In particular this is a genuine additional commitment about the models, even with the same number of named rules.

## Design checks

- **Mere existence matters.** Requiring a section of each cover silently asks for coherent choices. Already a section of a groupoid map to its target supplies considerably more than surjectivity on components. With a section of the diagonal as well, the groupoid conclusion would follow immediately.
- **Both tests matter.** Without A, every monomorphism surjective on cores would pass. The endpoint inclusion into I is one, and its diagonal is a base change along the map picking the first endpoint. Without D, the two-point groupoid over the point passes because A is trivial on groupoids.
- **Keep directed arrows and identifications distinct.** D uses the kernel's existing ≡. No infinite diagram of directed inverses is promoted to an identification. The argument works in the inductive reference model.
- **Mirror.** The presentation chooses the gap of E/I. Its mirror follows from the very same pair of theorems, since cube detection is independent of side and the groupoid theorem uses only identifications. There is no need for a second primitive. No commutation of the two directed suspensions is assumed.

The main implementation question concerns the evaluator. A semantic cover supplies no chosen inverse on points. The companion distinguishes a gluing argument for the rule from a terminating procedure for returning a representative of an inverse image. I would require the latter check before adopting the rule in a checker that promises such evaluation.
