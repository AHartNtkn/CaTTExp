# Conservativity of the semistrict surface for 𝒦, reduced to one coherence statement

*Thread "Settle what the surface may identify" (SID), 2026-12-22. Ledger S66(c). Status: **sketch; first version checked and refuted as stated (box below); rewritten 2026-12-22 after the check, the rewrite is unchecked**. Builds on `r222-full-kernel.md` §§3.5, 4.2, 4.3, 4.8, 4.9 and on the spec after PRs 1650, 1731 and 1763 (η, naturality in W and the (cone) cells for Φ ≠ X_i are derived; the Fib data are half-adjoint; DESC's datum over v is one boundary identification).*

> **Checked 2026-12-22 (`reviews/conservativity-reduction-check-2026-12-22.md`): (GC) and Proposition L are false as stated, so Theorem R says nothing as it stands. Conservativity is not refuted.**
> - *(GC)* fails over (X, C, f : X → C, α : 1_f → 1_f): the self-braiding ℓ of α (`r222-full-kernel.md` §4.6) and the identity are parallel in 𝒞(u, u) and are not joined. With an `inv` α, the unary composite of α and the identity already do.
> - *Proposition L* fails for the word α ; α. Its steps 1–2 fail for (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β, even for cylinders that come from ≈-steps.
> - *Theorem R* needs only a chosen contractible family 𝒮 ⊆ 𝒞 closed under the constructions used, (GC\*) of the check's §4. For the labels L* this is condition 3 of `r222-full-kernel.md` §4.5 on pure terms, which is open.
> - *§2's list* lacks contexts whose boundary terms contain heads, bodies, computed shapes, and changes of the model argument σ.
> - *U1 and U2* hold for homwise strong Steiner Θ, by ELid (§5 of the check). This replaces the corollary of §3.

## 1. The theorem, restated with a chosen family

Write T for CaTT_G with marks, (DES) and the kernel's formers 𝒦, and T_≈ for T with conversion along ≈ (A, U, D₀ and clause (ii), closed under all formers, bodies and context parameters).

**(GC\*) (the check's §4).** For all ≈-related pure u, u′ over each finite context Θ, there is a set 𝒮(u, u′) of `inv` cylinders from u to u′ built from coherences, with the following properties.
- It is non-empty and contractible in every dimension.
- It contains the reflexivities.
- It is closed under composition, inverses and substitution, and under the naturality cells of coherences at cylinders in 𝒮.
Θ may have `inv`-marked variables. The candidate is the set of cells with identity label for L* (`r222-full-kernel.md` §4.6), for which (GC\*) is condition 3 of §4.5 on pure terms. Two natural choices fail: "identity 𝔉-image" contains ℓ, and "≈ 1" misses d(a) → d(b).

**Theorem R (conditional, sketch).** If (GC\*) holds and the abstraction step (A) of §3 holds, then T_≈ is conservative over T for 𝒦, in every finite context and degree.

*Proof outline.* Induct on T_≈-derivations. Translate each judgment into a T-judgment with comparison cylinders, taken in 𝒮 or built from 𝒮 by actions and lifts, from each raw expression to its translation. The cases:
- pure steps: R222;
- congruence inside a former: its coherent action. That is DES and FULL/SUB by lifts; BREP at θ or the body by §3.5; at Θ by §4.8; at Δ by §3.6 (general Φ, PR 1777); at the model argument σ by the cone cells (D below); DESC at γ and Γ by §4.9;
- chosen cells (lifts, (cone_Φ), half-adjoint data): unique up to derivable cells, by r6 (b);
- conversion: transport along a comparison;
- mark premises: a translated `inv` cell carries evidence by conjugation. The kernel's (DES) accepts linv(e) (spec), so evidence suffices.

When one expression is reached along two routes, the two comparisons must be joined, and so must the joins. §2 lists every place where this happens. Each reduces to (GC\*) in some context, after step (A). ∎ (sketch)

## 2. Where (GC\*) is used

| | Place | Context in which it is needed |
|---|---|---|
| U1 | §4.8: the choice of weak identity σ : Θ ⇝ Θ′ | BREP's diagram context Θ′ |
| U2 | §4.9: the choice of σ : Γ ⇝ Γ′ | DESC's index context Γ′ |
| U3 | Conversion: a raw type reached along two chains of ≈ steps | the ambient context, after (A) |
| U4 | Congruence: two cylinders on the same arguments, compared through an action's (C4) | the ambient context, after (A) |
| U5 | Changes of Δ: cylinders on the boundary terms of Δ | Δ, with its sorts as variables |
| **A** | Ambient contexts whose boundary terms contain heads (for instance a variable of type rec_σ ; g → k) | §3 |
| **B** | Bodies: Λ's body over Γ, Δ; FULL's over Γ, x; FULL's premise over Γ, w | the extended context, after (A) |
| **C** | Computed shapes: at Θ ≈ Θ′ the leg types change from P(u) to P(u′), which are pure but not ≈-related | P applied to a join Ξ over Θ. Needed: P(Ξ) ∈ 𝒮 for P's image, i.e. 𝒮 closed under P. The same for Tr_n and for the terms of Desc^μ on Q ⊗ D¹ |
| **D** | The model argument: π_σ, β_σ, cone_h at σ ≈ σ′ | the action is cone_m for the strong morphism m given by the cylinder. Coherence comes from the derived composite law. No (GC\*) beyond U4 |

## 3. Step (A): abstracting heads

Let Γ be an ambient context whose boundary terms contain head subterms. Form Γ⁺ as follows.
1. Replace each head subterm h[σ] that occurs in a boundary term, outermost first, by a fresh variable v_{h[σ]} of the translated type.
2. For each pair h[σ] ≈ h[σ′] that the derivation uses, add the action cylinder h̃[C] : v_{h[σ]} ⇝ v_{h[σ′]} as `inv`-marked cylinder variables, where C ∈ 𝒮 is the comparison of the arguments.

Then a loop in Γ that mixes coherences and action cells becomes a loop of pure terms over Γ⁺, whose variables include the action cells. Two action cells between the same two variables arise from two comparisons C, C′ of the arguments. They are joined by h̃ applied to the join of C and C′ in 𝒮, by (C4). Composites of action cells are joined to the action at the composite by (C3).

**Claim (A), sketch.** If 𝒮 exists over Γ⁺ for every such Γ, then every pair of U3, U4 and B over Γ is joined. The step that needs care is (DES): its action is a composite of lifts and not one cell. It enters Γ⁺ as that composite, and the composite is in 𝒮 because 𝒮 is closed under composition and contains the cells that (DES) produces. Here one uses that a lift with its comparison is unique (r6 (b)), so any two choices are joined by cells that can be added to 𝒮. The order of the reductions is the one in `r222-further-steps-check-2026-12-22.md` §2. *Not written out:* that adding the action cylinders as `inv` variables keeps (GC\*) available. Γ⁺ has `inv` variables, which is exactly where the check's counterexample 2 (d(α)) shows that the unrestricted family fails.

## 4. Where (GC\*) is known

- **Linearisable words, step-generated comparisons (sketch).** Let w = σ_w(w̄), with w̄ well typed over a pasting context Δ_w (the earlier "Proposition L", corrected). The comparisons generated by A, U and D₀ steps at positions of w are σ_w-instances of steps of w̄, because the written identities of w are written identities of w̄. Over Δ_w any two parallel cells with identity image are joined by a coherence. So the step-generated family is contractible. The check's example (α ▹ 1_f) ; (1_f ◃ β) is **not** linearisable: the shared boundary would force b ; 1 = 1 ; c. α ; α is linearisable, and its step family is trivial, since there are no redexes. ℓ is not step-generated.
- **Homwise strong Steiner Θ (the check's §5).** For Θ that passes the HSS test, ELid(Θ) joins any two cells of 𝒞(u, u′) with equal image, in every dimension (Theorem HSS, `unified-engine.md`). So 𝒮 := 𝒞 works there. This covers U1 and U2 for spans, squares, simplices and their composites. **The HSS test forces an acyclic endpoint graph**, so Θ may have no loop f : x → x, and no cell on identities.

## 5. A smaller surface that could be proved outright

**Definition (S♭).** Allow conversion along ≈ only in judgments whose ambient context Γ⁺ (after (A)), whose bodies (B), and whose BREP and DESC context parameters (U1, U2, U5) are all homwise strong Steiner.

**Conservativity of S♭ (route).** Use Theorem R with 𝒮 := 𝒞, which is legitimate there by §4's second item. That leaves (A) restricted to HSS contexts, and C, for which P of an HSS context's join is a join on the cone shape. Cone shapes over HSS Θ are homwise strong Steiner (§3.4 of r222 for pasting Θ; to extend). So S♭ is provable *if* adding action cylinders keeps the HSS property, which has to be checked. I have not shown it.

**What a user loses (examples).**
1. *Any endomorphism with structure.* A monoid object has μ : M × M → M and a unit cell λ : μ ∘ (η × 1) ⇒ 1_M. After (A), μ ∘ (η × 1) is a loop on M, so Γ⁺ has a cyclic endpoint graph and is not HSS. So no rebracketing is automatic in any proof about monoids, monads (μ : TT ⇒ T on T : x → x), comonads or endo-adjunctions.
2. *Eckmann–Hilton and all scalar reasoning.* Contexts with α : 1_x → 1_x are excluded. These are exactly where the braiding ℓ lives, so this loss is forced for any provable surface that uses HSS.
3. *Fixed points and recursion.* rec into X with s : X → X, as for ℕ, gives a loop X → X.
4. *Still covered:* diagrams on acyclic shapes, cones and limits over them, descent over acyclic index contexts, the pasting-context work in the vignettes, and products and pullbacks of non-endo maps.

**Assessment.** S♭ is safe, and it can plausibly be proved with known tools. But item 1 rules out the algebraic structures that motivate semistrictness in the first place: monads, monoids and rewriting with endomorphisms. A user would notice at once, because ≈ would fail exactly when they write μ ∘ (μ × 1). So S♭ is worth proving as a floor, not as the surface. A larger provable surface needs (GC\*) on contexts with 1-cell loops but no scalars. The check notes that dimension-1 loops are harmless ("homs discrete up to equivalence"). The natural next class is contexts whose cells of dimension ≥ 2 have no identity in their boundaries, with loops allowed. HSS's acyclicity is a convenience of its proof there, not an obstruction. Whether Theorem HSS's proof extends to that class is the next question.

## 6. What is left

- (GC\*) in general: condition 3 for L* on pure terms. This is Rice's open question for a Gray kernel with D₀, and r6 asks it.
- Step (A) with `inv` action variables (§3).
- C: closure of 𝒮 under P, Tr_n and the Desc^μ terms.
- S♭: that HSS survives (A), and that cone shapes over HSS Θ are HSS.
- The class "loops allowed, no identities in the boundaries of cells of dimension ≥ 2": does Theorem HSS extend to it? That would recover monoids and monads written without explicit unit cells on identities. The unit cells λ : μ ∘ (η × 1) ⇒ 1_M still have an identity target, so not even monoids are fully recovered. The honest conclusion is that a provable surface large enough for algebra needs (GC\*) with identities in boundaries, which is the open case.

*Owner:* SID.
