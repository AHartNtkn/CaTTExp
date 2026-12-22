# Collapse test of the prompt semistrict-surface-heads-r6 (2026-12-22)

By the thread "Check the strict inner interchange proof", which had not worked on this line. Subject: `../conjectures/outbox/semistrict-surface-heads-r6.md` as of PR 1676. Everything below is by reading and by argument. Nothing was run.

**Verdict on the version tested: NOT READY.** The rules do not collapse and agree on two presentations. But both halves of Q1 have a cheap negative answer (§§3, 4), and DESC uses an object that the signature cannot form (§5). The edits of §6 are in the prompt. The author of the prompt has still to confirm them.

## 1. The three collapses: none found

- *A point of 0.* An operation into a sort has a pure target, so X := ⊤ interprets it. An `inv` operation also has a pure source, so it becomes a map ⊤ → ⊤. So every Δ has a model, marks included, and an initial one. DESC cannot supply it: at a marked v the cell κ_v is `inv`, at an unmarked v the datum is a map out of B_v ×_{γ(x)} E_x, and the boundary carries one identification.
- *A filler between parallel cells.* FULL and SUB lift a cell only over a given cell of L. Λ on cells needs a transfor. DESC on cells needs θ. None gives a cell with a boundary for which no cell was supplied.
- *An `inv` mark on an arbitrary cell.* FULL and SUB conclude `inv` only for maps that factor through ι, whose introduction asks for the same `inv`. In SUB, the restriction to domain ⊤ below the cofinite part is there and is needed. (mark) copies marks of Δ, and Δ has no object marks, so the case of `spec-mark-repairs-2026-12-22.md` (D3) cannot be stated.
- *Combined.* I tried BREP carriers as L in FULL and SUB, FULL and SUB objects as fibres and bases in DESC, and SUB at S with a gap as the source of an operation (not allowed, since it is not limit-type). No collapse.

## 2. Two presentations of one colimit: they agree

- *D¹.* One presentation only: a map E_x → E_y.
- *D², over ⊤.* The walking 2-cell gives E_v : D¹ × E_x → E_y. The lax colimit of 1 : D¹ → D¹, with ends collapsed, gives a map D¹ × F → D¹ × G over D¹, i.e. D¹ × F → G.
- *D³, over ⊤.* In the same way D² × F → G, with one identification on ∂D² × F.
- *Maps and higher cells.* In each case a cocartesian θ has `inv` comparisons along the unmarked variables, and both presentations give pseudo squares over the top cell.
- *A base B that is not a point, mixed marks.* Γ = (x, y, f, g, α : f ⇒ g), with γ(x) = B, γ(y) = C.
  - f and α marked, g unmarked: S = C. The datum is E_y with E_x ≅ γ(f)*E_y, and κ_α `inv` makes E_g the transport of E_f. So the datum is E_y, as for the one-object presentation.
  - f marked, g and α unmarked: the datum is E_y with a map E_α : (B ⊗ D¹) ×_B E_x → E_y whose restriction to the first end is the pullback comparison. The one-arrow presentation along γ(α) : B ⊗ D¹ → C, with its first end made invertible, gives the same.
  - only α marked: E_f is any map and E_g is its transport, which is the datum for Γ′ = (x, y, f).
- The spec's §9.2 has the same rule, so the answer is the same there.

## 3. A pair of chosen comparisons without a triangle: Λ natural in W

The prompt says "Λ is natural in W", witnessed by `inv` cells in every dimension. It relates the (cone) cells to β, but not these. So there are two `inv` cells g ; Λc ⇒ Λ(g ; c):
- the chosen one, n_{g,c};
- the derived one, d_{g,c}, which is Λ on cells at β(c) whiskered by g, followed by β(g ; c)⁻ˡ. Its triangle with β is Λ's comparison.

Nothing joins n to d, so statement (b) of Q1 and the last sentences of item 9 are false for the rules as written.

**The twist.** Suppose that for each W there is an automorphism ζ_W of the identity on maps W → ∀Δ.Φ, natural in the maps and the cells between them. Replace n_{g,c} by n_{g,c} followed by the difference of ζ_{W′} at g ; Λc and g ; ζ_W at Λc. This is the change of n by a coboundary. So its laws for composites, identities and cells of W are kept in every dimension, and Λ, β, Λ on cells and (cone) are untouched. As in the r5 answer, the twist may be made on one substitution component of the index (Δ, Φ) only.

**The counterexample to Q1** (relative to the interpretation of item 8, as in r5 §2):
- Δ = (X, p : ⊤ → X, s : p ⇒ p `inv`), so μΔ is the free groupoid on a loop, S¹.
- Φ_b is the diagram of one marked arrow θ_b : X → X, with θ₀ = 1_X and θ₁ = 1_X ; 1_X. Here X is bound, so no ambient substitution turns one body into the other, and Φ₀ ≈ Φ₁ lie in different components. Both L_b := ∀Δ.Φ_b are equivalent to S¹.
- ζ_W is the generating automorphism of 1_{S¹} when W is contractible, and trivial otherwise. This is a function of the value of W, so it is stable under substitution.
- c_b is the cone at p, W = ⊤, and g : ⊤ ⊔ ⊤ → ⊤. Put ω_b := n⁻ˡ ; d, a loop on Λ(g ; c_b).
- Twist on the component of Φ₀. Then ω₀ is nontrivial and ω₁ is trivial. Let J : L₀ → L₁ be Λ of the transported cone. The type of cells from J(ω₀), conjugated by the comparison of J with the two Λ's, to ω₁ is a T-type. It is inhabited in T_≈, because ω₀ ≈ ω₁ and the comparisons there are lifts that T_≈ joins to identities. It has no inhabitant in the twisted reading. The limit U(P, Q) of r5 §1 lowers it to dimension 1.

The mechanism is that of r5, so this would have been a second degenerate answer.

**The kernel.** Spec §9.3 had the same wording. The note `../binder-representability.md` §2 step 5 asks for compatibility with β, which the spec's short form dropped. Agda's `Binder/BrepCoh` has `natW` with `natWB` (compatibility with β), and also `natWG` and `natWI` (composites and identities) as further primitives. Those are derivable from `natWB`, so they give the same doubling one dimension up. **Repair:** (C1) is not a clause. It is derived by Λ on cells, as η is.

**The other pairs.**

| Pair | Related? |
|---|---|
| t⁻ˡ, t⁻ʳ with λ, ρ | yes: a left and a right inverse, each with one law. Contractible |
| FULL, SUB: ε and η, lifts and their comparisons | yes: η is a lift, and two lifts of one cell are joined by a lift |
| BREP: β and η | yes, but the prompt wrote the leg π_gen where the leg at the variable model is meant (§5) |
| BREP: (cone) and β | yes: (C2), for all terms c, fixes (cone)_h. Twisting it by an automorphism of the leg fails at the operations of Δ. The compatibility of (C2) with (C3) was only implicit, and is now stated |
| BREP: Λ natural in W, and β | **no** (above) |
| Π and the Tr_n terms | yes: same boundary and same image, so joined by coherences |
| Fib: ℓ^♮, η, ε^♮, τ | yes: half-adjoint. But the lifts were asked for "for all x, y : T → E", which reads as a separate choice for each T. The generic pair is enough |
| k-cells of Fib: components on the lifts | yes: they are the mates. The prompt did not say so |
| DESC: glue with R_μ(gp e) ≅ e, and the lifts v | yes: v is a lift with its comparison, and an `inv` θ meets the cocartesian condition |
| k-groupoidal datum s with ι ∘ s ≅ 1 | yes: maps into Sub are lifted with their cells |

## 4. The general half of Q1 is false by the prompt's own examples

"Is conservativity implied by (a)–(d)?" No:
- the generic head h of item 3 has a formation rule only. (a) and (c) hold (its type is ⋆, a template), and (b) and (d) are vacuous. Item 3 says that conservativity fails for it;
- the pair B, H of item 4 satisfies (a)–(d) as well, since H's result type commutes with substitution.

So the property that excludes both was missing. Now (c) allows computed shapes only on pure diagram terms, and (e) asks for coherent actions. For 𝒦 itself (e) is known only in part (item 6), so the prompt no longer says that 𝒦 has all the properties.

**Other cheap attempts on Q1 for 𝒦, which did not succeed.**
- *Written forms of marks.* In T_≈ a term may be `inv` by its written form while its translation in T has only evidence. That is not a loss: a cell t with evidence gives a point of Full([D¹, Y]; x. λ(x)) by the evidence clause of FULL, and the cell read back from that point is `inv` and joined to t. The same works on homs. So where an `inv` argument is needed literally, as for a marked variable of Δ, T has one.
- *SUB below the cofinite part.* w ◃ (γ ▹ ι) is not of the form α ▹ ι with α over ⊤, while (w ◃ γ) ▹ ι is, and the two are ≈. The first has evidence, by conjugation, so the previous point applies.
- *Different chosen Π at (f ; g) ; k and f ; (g ; k).* The legs of the two limits have different types at a higher variable. The extra cells this gives in T_≈ are composites of coherences with equal boundary and image, which T also has.
- *Unary composites.* They are not words, so a mark rule does not see them in either theory.

## 5. Differences from the spec, and gaps in the statement

1. *π_gen.* The prompt defines the generic model as the model on the objects ∀Δ.X_i, and then uses its leg in the rules for Λ on cells and η. Λ needs a cone over Γ, Δ, so the leg at the variable model is meant (spec: π_{X,Δ}).
2. *[D¹, E]^♮.* It is described by its maps W × D¹ → E, but 𝒦 has no rule that forms it. It is not a partially lax limit (`spec-collapse-audit-2026-12-22.md` §2). In the kernel it is the marked residual of chapter 8. So the premises of DESC could not be written in 𝒦.
3. *Cotensors by an arbitrary fixed object K* are not finite limits, although the prompt lists cotensors as instances of BREP. Restricted to finite contexts K, lax.
4. *The Fib data are infinite*, one block for each dimension, and the prompt did not say how a rule takes them as a premise.
5. *≈ on contexts.* Item 6 speaks of changes of Δ, Θ and γ, but ≈ was defined on terms and types only.
6. (BREP-mark) agrees with the spec after the repair of (O-init), since the prompt has neither object marks nor sorts over a base. The descent wording agrees with spec §9.2 (one boundary identification, κ_v, the cocartesian condition at partial μ). Gap marks, `ps`, `grpd_k` on sorts, (LOC-fib), (DESC-tr) and chapter 8 are left out of 𝒦. That makes 𝒦 smaller than the kernel and is not an error.

The prompt has no repository paths and nothing foreign to the problem.

## 6. Edits made

In the prompt: §3's naturality is derived; the coherence of the legs is stated as one coherent cone; π_X replaces π_gen; a former for [D¹, E]^♮ with one lifting rule; the generic pair for the hom data, the finite blocks, and the mates; lax cotensors by finite contexts; ≈ on context parameters; (c) sharpened and (e) added in Q1; item 9 names the naturality case.

In the spec: §9.3 and the kernel summary, (C1) derived, and the compatibility of (C2) with (C3) said explicitly. Ledger S83.

The question after these edits is not answered by any of the attempts above. It is the question intended: 𝒦 with no free comparison, and in general signatures with coherent actions.

## 7. Re-test of the reworked lead question (PR 1707)

The author made Q1 the theorem for "lifting-presented" signatures, with 𝒦 as Q2. By argument. **No cheap counterexample found**, and three defects of statement, now edited:

1. *𝒦 did not satisfy (a).* It said that every comparison is the comparison of a lifting rule. The (cone) cells and the half-adjoint data are not. (a) now allows further `inv` cells, and (b) asks that they be unique.
2. *(b) named "the intended semantics"*, which a general signature does not have. It is now a condition inside T: two families of terms that satisfy the rule on the same inputs are joined by derivable cells. This is also the stronger condition that `../chosen-cells.md` §1 finds necessary: Λ's naturality passed the semantic one.
3. *"Each property is needed"* was shown only for (e). Item 4 also breaks (a) as it was worded, since its actions are heads, and item 9 also breaks (e). The remark now says what each item breaks.

The (cone) clause now matches the spec as repaired in `../chosen-cells.md` §3.1–3.2.

Attempts on the new Q1:
- *Lifts without the next dimension.* A lift ᾱ with a comparison and no lift one dimension up could be twisted by an automorphism that R kills. This breaks (b).
- *A mark rule that matches a pattern which inserted comparisons destroy*, with no FULL in the signature to turn evidence into a mark. The action joins the cell to one that has the mark, and its conjugate by `inv` cells is `inv` by the coherence clause. So a literally marked cell is available.
- *Introductions of one type at two ≈-related inputs.* The action joins them, coherently.
