# The globe test (GLT) as a kernel rule

2026-12-22, "Prove the whole kernel sound", at the coordinator's request, after `reviews/invertibility-cores-r6-cut-one-check-2026-12-22.md` §4. Argument level. **Independently checked 2026-12-22: PASS, no substantive repair** (`reviews/globe-tests-check-2026-12-22.md`; its four wording points W1–W4 go in with the rules, and its correction about (P) is applied in §§4–5). **In spec §3.9** (PR 2069), with the simple instance (GLB-Σ) and C5⁺ rows 49–50. Ledger E27.

(GLT) (`truncation-from-homs.md` §2): a map W ⊗ D¹ → Z collapses if it collapses along every U ⊗ Dᵏ → W, with U a groupoid. Read as a 1-cell α between maps W → Z, "collapses" means "invertible". So (GLT) is (INV-pt) (spec §3.3, which handles the points) plus a **mixed-cell half**: α is pseudo if it is pseudo along every groupoid-parametrised globe.

## 1. Soundness, and the bound

**Criterion.** This is Theorem 2.2′ of `invertibility-markings.md`, in its full form, as for (INV-pt). In reading (B), α ps means that α's adjunct inverts c ⊗ τ for every cell c of W of dimension ≥ 1.
- A j-cell c of W is a globe c : Dʲ → W with parameter U = ⊤.
- c ⊗ τ is the image of the top mixed cell of Dʲ ⊗ D¹ under c ⊗ D¹.
- So "(c ; α) is pseudo at the top cell of Dʲ" for every globe c gives α ps.
- In Cat_ω the parameter ⊤ is enough. Groupoid parameters U are needed only in internal models Cat_ω(𝒳), where cells are generalised elements with groupoidal parameters, and in the decorated structures, where invertibility is that of the underlying ω-category.
- The test is sound in all three, by the same criterion as (INV-pt).

**Bound.**
- *Unbounded W.* No finite list of k works: a non-invertible mixed cell can sit above any fixed dimension.
- *W `grpd_m`.* The globes with j ≤ m suffice. For j > m, c is `inv`, and c ⊗ α is `inv` by (INV-fac). This is the bounded case of `truncation-from-homs.md` §2.1.
- *In general.* A single premise over the internal family of globes 𝔻 → ℕ, with n : ⊤ → ℕ generic, replaces the list of all k (§2).

## 2. A finite premise: the globe restriction of a generic-parameter intro

Two existing intros have a generic object parameter X : ⋆:
- (MIX-intro), spec §8.1, with a : (X, ⟦D¹⟧ ▸ A), b : (⟦D¹⟧, Y ▸ W);
- (GRPD-intro), spec §3.9, a generic hom-dimension-k cell of 𝒦(X, C).

(GLT)'s mixed half is (MIX-intro) for t : (W, ⟦D¹⟧ ▸ Z) with **X restricted to U ⊗ 𝔻_n**. The most general form restricts the generic parameter in both intros at once:

```
(GLB)  In the premise of (MIX-intro) or (GRPD-intro), the generic X : ⋆ (and Y : ⋆) may be replaced by
       U ⊗ 𝔻_n with U : ⋆ grpd_1 and n : ⊤ → ℕ generic, where 𝔻 → ℕ is the internal family of globes.
```

It comes with the **relative** form of (GRPD-intro), which is new even without the restriction:

```
(GRPD-intro-rel)  p : S → T;  Γ, X : ⋆, α a generic hom-dimension-k cell of 𝒦(X, S) with (α ▹ p) inv
                  ⊢ inverse data for α      ⟹   p grpd_k (relatively)
```

**Soundness of (GRPD-intro-rel).** It is a substitution into the reading of relative `grpd_k` in spec §9.3, "a cell u of S of level ≥ k is `inv` as soon as u ▹ p is", as (GRPD-intro) is for the absolute mark.

**Soundness of (GLB).**
- For (MIX-intro), it is §1.
- For (GRPD-intro) and (GRPD-intro-rel), through the collapse q′ : Dʲ ⊗ Dᵏ → Dʲ⁺ᵏ that is degenerate on the lower cells of Dʲ (the check, §2; the other collapse proves only the core-relative mark), the restricted premise gives reflection at every ⊤-parametrised globe, that is, at every cell of S. For a family u over Γ with u ▹ p `inv`:
  - each x ⊗ u, for x a cell of Γ, is a cell of S whose image x ⊗ (u ▹ p) is `inv`, and so it is `inv`;
  - so u is `inv` by the criterion.
- The premise is one judgment, so the rule is finitary.

**Meeting the premise** needs reasoning uniform in n. The mark judgment has no induction on n, but these premises are **terms** (the inverse data w), and terms at generic n can be built by ℕ-recursion. So the premise can be met, and the rule involves no backward search on marks.

## 3. Collapse and C5⁺

- **Lax cells.** θ̂ (identity components, naturality α in D²; `Descent/FibTrPointwiseCC`) fails the restricted (MIX-intro) premise at n := 0, with a and b the identities (X := 𝔻_n tests the (n+1)-globes). So nothing lax becomes pseudo.
- **Pointwise-only premises.** The restriction keeps positive-dimensional globes, so it is not the pointwise (tr-cc) collapse.
- **Parameter.** At U := ⊤ and each numeral n, the restricted premise is an instance of the unrestricted one. So (GLB) only weakens premises, and it is sound exactly when globes are dense for invertibility, which §1 shows.
- **C5⁺ (whole-kernel canonicity).** The new rows follow row 43, (MIX-intro), and the (GRPD-intro) row. They need two more things:
  - (i) the glued 𝔻 → ℕ, built by INIT, so displayed by INIT's displayed initiality;
  - (ii) the criterion in the gluing. A displayed j-cell lies over a closed syntactic j-cell, which is a syntactic globe 𝔻_j → W, so the glued generic globe reaches it.
  - The glued object variable U is read as (MIX-intro)'s X is.
  - This is a sketch and needs the check.

## 4. What cut one uses, and a narrower route

Cut one uses (GLT) once, in `-absorption` §5. The step is:
- g : W ⊗ I → T, a 1-cell between maps over a generic W, with t ∘ g collapsed in Y;
- conclude that g collapses.

The proof there first shows **t reflects invertibility of the principal cell of every groupoid-parametrised positive globe of T**, and then applies the mixed test (its item 3) and the point test (item 6).

In the kernel, the first statement *is* the relative mark t grpd_1, read through §1's criterion. With that mark, the relative (OBJ-k) clause (evidence rel(t; e), spec §3.7) gives g `inv` at once, because t ∘ g is `inv`. This step needs neither (INV-pt) nor (GLT).

So the narrower route is to derive **t grpd_1 (relatively)** for t : T = Q(X) → Y.
- The current clauses (spec §9.3: declared maps, structure maps of marked sorts, `inv` maps, sources `grpd_k`, composites) do not reach a map out of a colimit.
- (GRPD-intro-rel) with the globe restriction (GLB) reaches it from a term. That term is the reflection proof of `-absorption` §5, built uniformly in n:
  - change the first pole to q x, using the 0-globe in the initial evaluation;
  - identify the hom by (1);
  - use that restriction to equivalence arrows is mono.
- With an unrestricted generic X the premise is not available, because choosing x from the points of T uses the groupoid parameter.

**Point-presented objects do not help here.** (INV-pt) is admissible at point-presented W by (LIFT-inv), but cut one's W is generic. At W = U ⊗ Dᵏ with U a groupoid, the mixed cells with a positive U-factor are `inv` by (INV-fac), and the rest reduce to the presented Dᵏ. So the *restricted* test is derivable for each fixed k. The content of (GLT) is the passage to generic W, which is a density statement.

## 5. Recommendation

Propose (GLB) together with (GRPD-intro-rel), not a separate (GLT) rule. This covers (GLT)'s mixed half through (MIX-intro), and cut one's actual need through the relative mark, with one finite premise each.
- The independent check of §§1–3 is done. It also sketches §4's reflection proof uniformly in n, by a case split. Still open: agreement with "Get the groupoid core by comprehension" that §4's reflection proof can be written as a kernel term.
- Cut one then needs no (GLT). It still uses (INV-pt), which is in the kernel, in the final reduction (the check, §6).
- A form without 𝔻 → ℕ, with X := U and X := U ⊗ ΣA for generic A, is sound and enough for cut one (the check, §§5–6).
