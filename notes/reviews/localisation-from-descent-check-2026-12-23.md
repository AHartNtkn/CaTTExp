# Check of (LOC-fib) from descent for cartesian fibrations

*2026-12-23, by "Review the Rocq port", at the coordinator's request. Object: `notes/localisation-from-descent.md` §§1–4 (ledger E32). By hand, argument level.*

## 1. Verdict

**The derivation is correct, with four repairs (R1–R4). None changes the result.** All four conclusions of (LOC-fib) follow over every base from descent at the other variance, (FIB-tr), limits and certificates. There is no circle if the cartesian descent rules are rules. So (LOC-fib) can leave the kernel at both variances.

| | Where | Repair |
|---|---|---|
| R1 | §2 (a), (c): "by τ that is an arrow of w" | τ speaks of families over the marked comma, and Lemma B needs one over the lax comma. One use of (tr-lift) over ⊤ closes the gap (§4) |
| R2 | §4, table | Lemma B also uses (DESC₀) and (DESC₁) at v = −. The table names only (DESC-univ) (§5) |
| R3 | Lemma A | The certificate needs `dist` templates as well as the two named, and the statement on maps is needed over a change of base (§3) |
| R4 | Lemma A, (CF-1) | τ_ℓ needs a cell of arrows, not only ω ≅ 1. Improvement (I) of `k-core-inputs.md` gives it (§2) |

## 2. Lemma A: the lift and (CF-1)

I recomputed every arrow of TE and TTE with φ : n ∘ v ⇒ v′ ∘ pm.
- *λ is a map on the whole comma.* The arrows (1_e, v, 1) form a 2-cell ηπ ⇒ 1 of TE, by precomposing [I, X] with a connection I ⊗ I → I. λ is α of it. On (p ↓ X)^♮ the pseudo connection I × I → I gives λ as a map (p ↓ X)^♮ × I → E. So ℓ^♮ lands in the marked cotensor by construction, and nothing has to be detected.
- *(M).* A 2-cell (m, nv, φ) ⇒ (m, v′ ∘ pm, 1) of TE with first part 1 has second part ν with ν = φ. Right.
- *s(χ)λ ≅ χ and s(gλ) ≅ g ω.* (χ, 1, 1) ∘ (1, v, 1) = η(χ), and (gλ, 1, 1) = η(g) ∘ (λ, 1, 1) for g vertical. Right.
- *ω is `inv`.* The arrow ((1_e, v, 1), 1) of TTE is well formed. Tα sends it to (λ, 1, 1), and μ sends it to an identity. a is `inv`, so its interchange with this arrow is `inv`, also as a family over TE. Then (INV-fac). Right.
- *ω ≅ 1.* s(ωλ) ≅ ω ω by the second formula, and ≅ s(λ) = ω by ωλ ≅ λ. Right.
- *Without a the claim fails.* υ alone gives only an idempotent ω. So the second cell is needed, and no equation between the two is.

**R4.** The clause asks for τ_ℓ : ε^♮ℓ^♮ ∘ ℓ^♮η ≅ 1 between cells of [I, E]^♮. Its component at (e, v) is the pair (1, ω) with the filler ωλ ≅ λ. The cell ω ≅ 1 found above is not shown to respect that filler. It does not have to be. The pair is `inv` because both its parts are, and Improvement (I) of `k-core-inputs.md` then changes ε^♮ by an `inv` cell so that the triangle holds. "χ is distinguished iff s(χ) is `inv`" is not affected. The same applies to the hom clause at every level.

## 3. Lemma A: homs, whiskering, maps, and the certificate

- *β is a map on the whole comma (the author's item 2).* Let W be the comma K ↓ H over the pair object. (h, 1, γ) is a map W ⊗ I → TE. Its part in E is h, and its part in [I, X] is W ⊗ (I ⊗ I) → W ⊗ D² → X, from γ. At an arrow of W the naturality cell is the given cell between nh and h′m, and the condition on it is the one that defines arrows of W. So nothing is chosen pointwise. β is α of this map, composed with λ at (x, b).
- *Unit.* β(h, 1) = s(h) ∘ λ_{(x, ph)} ≅ h. *Associativity.* Both factorisations of (h, 1, γδ) and (h₁, 1, δ) are right, and only ω ≅ 1 is used.
- *(CF-wh).* Both paths compose to (kh, b₂b, γ₂ * γ). The two orders of γ₂ * γ differ by an interchange cell that is `inv`, since composition on homs is a map out of a cartesian product.
- *Relative form.* At T = ⊤, (FIB-tr) gives the transport. At a pair object, β is defined on the fibrewise comma, and the proof above uses only fibrewise commas. So the recursion stays in the template.

*The grammar (the author's item 1).* The hom clause has the member `inst 2 σ`. σ contains the maps H and β, and complete evidence that the unit and associativity cells of β are `inv`. That evidence comes from υ, a, (M) and ω by (OP-inv) and (INV-fac), and contains no instance. (FIB-coind) allows any terms and any complete evidence in σ. So templates with data are covered, and new `inv` cells for the recursive call are too.

**R3.** The two templates conclude `cocart` and `cart`. That is stage 1 only, in the sense of `former-certificates.md` §9. (CF-wh) and "f is preserving" conclude `dist`, so they need templates of the later stages, read from any stage-1 evidence:

> *Template (each variance).* p : E → X and p′ : E′ → X′ with transports, f : E → E′ over b : X → X′ with an `inv` cell f ∘ α ≅ α′ ∘ Tf over X′, any stage-1 evidence d, d′, and a family θ with dist_d(θ). Conclusion: dist_{d′}(f θ).

- *Component:* s(fχ) ≅ f s(χ), and 9.1 there.
- *Naturality:* N_{fθ} is the image of N_θ under f on homs. That map commutes with the β's by the computation in the note, so the member is the dual instance.
- (CF-wh) is the case where f is whiskering, over K × K′ → K″, with the product transport on its source. So a change of base b is needed, and the note's statement "over X" is too narrow for its own use. (d) and Corollary C only need b = 1.

(b) compares the evidence that G came with and the evidence that Lemma A gives. That is (EI), §9.2 there.

## 4. Lemma B and the four conclusions

*Lemma B (item 3).* (F ∘ pr) ↓ a over W × I is I × (F ↓ a), a limit comparison. ν makes the map W × I → C constant. The map W × ⟦J⟧ → C is then constant too, because maps out of W × ⟦J⟧ and their cells are determined on W × I. So the pieces are q ↓ a, P × I and P × ⟦J⟧ with P := qw₀ ↓ a. The restricted structure maps are the marked arrows (w(z), 1, 1). Lemma B uses ν and not τ, and it does not use that q is `cocart`.

*TTL.* The note applies "Lemma B at the map TL → C". Read literally, this gives the comma q_L ↓ (TL → C), which is not TTL. Two readings are right: a := the source map [I, C] → C, which gives TTL = q_L ↓ a, or G replaced by TG → C with the marked arrows of Lemma B. The second needs Lemma B without `cocart`, which holds.

**R1 (item 4).** Let t : P × I → G be the transport of w(z) along v, with P the lax comma. The construction of α_L needs the cell u t to be `inv` as a cell between maps P → L. τ gives this over P^♮ := W ×_C [I, C]^♮. P^♮ and P have the same points and not the same arrows, and (tr-ps) compares transports only along pseudo cells, so it does not extend τ to P. The step holds as follows.
1. At a point z, v of P the cell u t is `inv`: the point lies in P^♮, and there t is an arrow of w by τ.
2. u t is a map P × I → L, so its naturality cells are `inv`.
3. So u t is `dist` for L → ⊤ (`former-certificates.md` §7.1), and (tr-cc) over ⊤ makes it `inv`.

Step 3 is the assumption that the spec records under (tr-lift): a cell that is `inv` at points with `inv` naturality is `inv`. The same argument serves ψ in (c), in Loc(a*G). There the arrow of a*G is w_X at the point of X ×_C W that τ and ν give. So the derivation uses (tr-lift) over ⊤, and the note should say so. If τ were stated over the lax comma, this would not be needed. By the steps above that form follows for the use made of it.

*(a).* α_L, υ_L and a_L extend because maps out of a localisation, with their cells of every dimension, are those that invert the marked arrows. This holds at C as target too, so all three lie over C. For a_L both sides restrict to uαTα and uαμ on TTG.

*(b), (d).* Right, with R3 and (EI).

*(c).* κψ and (l, d, v) ↦ (α_L(l, v), d) both restrict to (uα(e, v), d) on q ↓ a. At v = 1 this gives κκ′ ≅ 1. On a*G, κ′κ is u_a(α(e, 1), d) ≅ u_a(e, d). Right. No property of a is used.

*Corollary C.* Right, and the 3-cells over E₀ exist by (tr-lift) at k = 1, since both sides fill the same lift. "L is the pushout in Fib(C)" also needs cells. A cell θ of maps out of L is `cc` if its restrictions to the E_i are, because its mixed cells with λ are cells between maps out of TL, and those are `inv` when their restrictions are. The same on homs uses β in place of λ. The corollary contradicts the general sentence of `universe-classifiers-higher.md` §12.4 ("does not preserve pushouts"). The sentence is wrong for diagrams in Fib(C), whose maps are preserving. In the model, unstraightening is a lax colimit, so it commutes with colimits of functors.

*Degenerate cases.* C = ⊤: TE = E and the claim is empty. W = ∅: L = G, and Lemma B is trivial. a = c : ⊤ → C gives G_c[W_c⁻¹], as Theorem LOC says. The two tests of the note are right, and the second one fails at R1's step 1, as it should.

## 5. Circularity

**R2.** (DESC-univ) at v = − compares colim[e] with glue(e) for descent data e. Lemma B starts from a given fibration E = q_L ↓ a over L, so it also needs glue(R(E)) ≅ E. That is (DESC₀) and (DESC_{k+1}) at v = − on `inv` θ, k ≤ 1. The map E → glue(R(E)) cannot be had from (DESC-univ) alone, since that would need the claim that E is the colimit.

| Used | Status |
|---|---|
| (DESC₀), (DESC₁), (DESC₂) at v = −, on `inv` θ | rules, in rule set B at both signs |
| (DESC-univ) at v = − | must be a rule |
| `kernel-duality.md` §4.2, items "Universality" and "Maps at μ = all" | both derive a cartesian rule through (LOC-fib). **Neither may be quoted once (LOC-fib) is out** |

The second item is the one to watch. A reader who drops (DESC_{k+1}) at v = − as derivable, on the strength of §4.2, closes the circle again.

*Soundness of (DESC-univ) at v = − does not use (LOC-fib).* The total dual is an automorphism of the model and keeps pseudo colimits, so this is the statement at v = +, which is cited (`kernel-soundness.md` §5). (FIB-tr) and Lemma 1 of `k-core-inputs.md` do not use (LOC-fib) either.

*Can (DESC-univ) at − be derived in another way?* Not found. It would give one rule at one sign. The note says the same.

## 6. What this changes, and who does it

| Item | Owner |
|---|---|
| R1–R4 in the note. (LOC-fib) out of the spec and the sheet at both variances, with its evidence head. (DESC-univ) at v = − recorded as a rule. `kernel-duality.md` §4.2, `truncation-from-homs.md` §8.4 item 2, row 4 of `kernel-shortcuts.md` §2 and §12.4 of `universe-classifiers-higher.md` get a pointer | "Rewrite the kernel summary sheet" |
| Rows for (LOC-fib) in `kernel-soundness.md` become a derived lemma | "Prove the whole kernel sound" |

Nothing is left open here.
