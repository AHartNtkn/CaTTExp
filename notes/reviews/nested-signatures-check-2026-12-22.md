# Check of nested signatures and of `grpd_k` on operations

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `signatures-by-construction-2026-12-22.md` §7 (PR 1536), clauses (PAR) and (M3′) in spec §9.3. By argument. Nothing was run.*

## 0. Verdict

**Both clauses are sound.** Two wordings are made precise in the spec, and the reading of (M3′) needs a loop check to stay decidable.

| Point | Verdict |
|---|---|
| Step 2: f*N is a model, cell entries included | **Holds** (§1) |
| Step 3: initial objects give a left adjoint | **Holds** |
| Step 4: accessibility | **Holds** |
| Targets whose points or arrows mention a sort of Δ | Allowed and sound. The spec did not say clearly whether they are allowed (§1) |
| μΔ′ is right-strong under (PW) | **Holds** for Δ, Δ′ together (§2) |
| (M3′) | **Sound.** The mark check can loop if read naively (§3) |
| Other rules that recurse on sources | §4 |

## 1. Restriction along f

Write P for the model of Δ and N for the carriers of Δ′. For f : P → P′ in Mod(Δ), define f*N entry by entry. The induction hypothesis is that (f, 1) : (P, f*N) → (P′, N) is a strong model morphism on the entries already treated.

- **Targets.** A target T′ is built without a sort of Δ, but the points x, y in Hom_F(x, y) and the arrows of a limit diagram are *terms*, and these may use operations of Δ. For example j : X → L in Δ′, x₀ : ⊤ → X in Δ, and a cell with target Hom_L(x₀ ; j, x₀ ; j). At f*N the point is x₀_P ; f ; j_N ≅ x₀_{P′} ; j_N. So (f, 1) induces an *equivalence* T′(f*N) ≃ T′(N), not an equality. This is by induction on T′ from the hypothesis. The definition of d_{f*N} is S′(f, 1) ; d_N followed by the inverse of this equivalence.
- **Cell entries**, the step I was asked to attack. The boundaries u, v are terms over the earlier entries, natural along (f, 1) by Theorem R. So u_{f*N} ; T′(f, 1) ≅ S′(f, 1) ; u_N, and the same for v. Then r_{f*N} is S′(f, 1) ▹ r_N conjugated by these two cells. It does not matter that an operation in u has a sort of Δ in its source. That operation of f*N was defined by the same precomposition, and its square with (f, 1) is part of the hypothesis. For k ≥ 2 the boundary spheres are natural in the same way. (f, 1) is then strong at the new entry, by construction.
- **Base parts.** d♭ is a term over Γ, Δ and may use P through S′. It is natural in P by Theorem R, so the companion of d_{f*N} is the restriction of that of d_N. As an entry of (Δ, Δ′) over Γ its base part is d♭[t_Δ], and marks are stable under that substitution.
- **Marks.** (M1) by naturality of the epimorphism. For (M2) and (M3′) the source has no sort of Δ, so S′(f, 1) is an equivalence, as for targets, and the mark is conjugated. Object marks are on unchanged carriers.
- **Cartesian.** Over g : Q → P, the structure on a map h : K → N over g ; f is a family of cells between d_K ; T′(h) and S′(g, h) ; S′(f, 1) ; d_N. That is the structure on h as a map into f*N over g.

**The left adjoint.** Map_E((M, μΔ′(M)), (P′, N)) is a union over f : M → P′ of the spaces Map(μΔ′(M), f*N) in the fibre over M, each contractible. So it is Map(M, P′), and M ↦ (M, μΔ′(M)) is left adjoint to π. Both categories are presentable and the carriers E → 𝒱 are accessible. The argument is right.

**Are the restrictions enough?** The other places where P can enter are terms, which are covered, and nested μΔ″, which are covered by `acc`. The result is in `acc` only, so it never enters the source of an `inv` or `grpd_k` operation. That is needed, since μΔ′ does not preserve limits.

## 2. Right strength

*Claim checked:* if Δ, Δ′ together satisfy (PW), then there is a map μΔ′(M^k) → [⟦Dᵏ⟧, μΔ′(M)], compatible with the ends.

- (M, μΔ′(M)) is a model of (Δ, Δ′), so under (PW) the pointwise model exists on ([⟦Dᵏ⟧, M], [⟦Dᵏ⟧, μΔ′(M)]). Its Δ-part is M^k. So [⟦Dᵏ⟧, μΔ′(M)] is a Δ′-model over M^k, and `rec` gives the map.
- Evaluation at an end is a model morphism over ev : M^k → M. By uniqueness, the composite of the map with it is μΔ′(ev). The same uniqueness gives compatibility with the constants M → M^k, which the argument for a fixed base uses.
- (PW) must be read for the *joint* context: an operation of Δ′ whose source mentions a sort of Δ counts. For c : X ⊗ F → L with X in Δ it fails, and rightly so. The spec says "Δ, Δ′ together", which is this.
- List(X) satisfies it: sources ⊤ and X × L, target L.

## 3. `grpd_k` on an operation

The closure proof is right. The three closure rules are sound: an equivalence reflects invertibility, a source with only invertible cells satisfies the reading trivially, and the reading composes. Two remarks:
- **Structure maps.** When a sort X over B carries `grpd_k`, its structure map p_X should satisfy the judgment "p grpd_k". The rule listed only maps declared with the mark. Added in the spec.
- **Decidability.** The reading says that u is `inv` as soon as u ▹ p is. For sorts over fixed bases the search ends, because a base is declared before its sort. For operations it need not: with p : X → X marked `grpd_k`, a naive check asks about u ▹ p, then u ▹ p ▹ p, and so on. In the bare judgment u ▹ p is `inv` only because u is, or because of the object it lands in. So the check is a reachability question on the finite graph of declared maps, and visiting each object once decides it. Where u ▹ p is invertible by data, the certificate should name p, in the evidence layer: `rel(p; e)`, with e evidence for u ▹ p. The spec now has the loop check. The evidence form is a proposal.

## 4. Rules that recurse on sources

Adding a former to `acc` adds a case to every argument that recurses on S. I looked at the ones I know.

| Place | Effect |
|---|---|
| (T-init), (O-init-g), spec §9.1 | **No unsoundness.** Both list their sources, and μΔ′ with a sort inside is not on the lists. "Parameters" there must mean fixed objects. So rose trees over a set are not known to be a set by these clauses. A clause for nested sources would be new |
| INIT from BREP (Proposition B.1) | Uses S on model morphisms and cells. For μΔ′ the action is `rec` into f*N, with laws from uniqueness. Available, but not written |
| Gluing, `kernel-soundness.md` §34.7 | S′ is defined by recursion on S with Gl's own formers. The new case is Gl's μΔ′, and its accessibility is (PAR) in the slice over GM. The argument of §1 applies there, but it is not written |
| Span translation | Its INIT clause applies to μΔ′, with parameter spans for the sorts of Δ. Lemma P's source induction needs the case |

## 5. Open items

| Item | Owner |
|---|---|
| Nested case in the gluing (§34.7) and in the span translation (Lemma P) (§4) | "Prove the whole kernel sound" |
| Nested case in B.1; a truncation clause for nested sources; the evidence form `rel(p; e)` (§§3–4) | "Check the strict inner interchange proof" |
| Loop check for (M3′), and (PAR), in the Agda encoding of signatures | "Build one integrated Agda kernel" |
