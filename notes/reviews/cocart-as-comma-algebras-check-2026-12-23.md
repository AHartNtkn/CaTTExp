# Check of `cocart-as-comma-algebras.md`

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. By hand, argument level. It covers dimensions 1 and 2 (PR 2830) and §3, every dimension (PR 2846). The example for maps is run by `tools/cocart-algebras/maps_example.py`. Gepner–Heine (**GH**, arXiv:2607.18418) was read in the body, for the statements used.*

## 0. Verdict

**The main statement holds in every dimension, relative to GH's adjunction:** p is a cocartesian fibration in the full sense iff there is α over X with αη ≅ 1 and αTα ≅ αμ. The hom clause does come from α, with the variance of the sheet. The two steps marked [sketch] can be completed (§2), and §3's induction step is simpler than written (§5).

**But the proposed data are not a property.** The map α is unique, and so is the pair (α, a) with a : αη ≅ 1. The second isomorphism σ : αTα ≅ αμ is **not** unique. So the context (E, p, α, a, σ) has too many elements, and Fib(X) cannot be defined by it (§1).

**Repair: replace σ by a condition.** Ask that one explicit cell, α·ρ, is invertible. This is a property, it is what the proof uses, and the same formula gives the condition on maps (§3).

| # | Point | Verdict |
|---|---|---|
| §1 | dimension 1 | right |
| §2.1, §2.2 | setting; no adjunction α ⊣ η | right |
| §2.3 (i) | cocartesian lifts of 1-cells | right; "α(ρ) ≅ 1" needs an argument (C1) |
| §2.3 (ii) | cartesian lifts of 2-cells, variance | right; the sketched uniqueness is completed (C2) |
| §2.3 (iii) | whiskering | right |
| §2.4 | a fibration gives an algebra | right; one step uses (iii) as well (C3) |
| §2.5 | uniqueness | right for (α, a); **wrong for the full data** (F1) |
| §2.6 | maps | right; **the example is wrong** and is repaired (F2) |
| §3 | every dimension | right after two repairs (§5); the uniqueness claim for the full data is again F1 |

## 1. F1: σ is not unique

Take X = ⊤. Then p ↓ X = E, T is the identity, and η = μ = 1. An algebra is α : E → E with a : α ≅ 1 and σ : αα ≅ α. The pair (α, a) is contractible data. Given it, σ is any natural automorphism of 1_E.

Let E be the groupoid with one object and automorphism group ℤ. Its identity functor has ℤ many automorphisms. So **over a point, E carries ℤ many structures (α, a, σ)**, pairwise not joined by an isomorphism of structures over 1_E. Being a fibration over a point is no condition at all.

*What this breaks.* Fib(⊤) should be the collection of all objects. With σ in the context it is not. Gluing over a colimit then fails for the same reason, and FULL, which takes properties only, may not take this type. "Existence is enough", §2.5, is right as a statement that σ exists, and wrong as a statement about data.

*A unit law would also repair it:* a further cell joining σ at (e, 1, 1) to the isomorphism that a gives. I believe that this makes the data a property in every dimension, since T²E is free on E. §3 is simpler.

## 2. The steps of dimension 2

Write ρ : 1 ⇒ ηα for the cell with components ρ_{(e,f)} = (ℓ_f, 1, 1) : (e, f) → (f_!e, 1). It is Tα applied to δ : Tη ⇒ ηT, corrected by a. It is only a lax cell: at s = (u, g, φ) its naturality cell is (κ_s, 1), where κ_s : α(s)ℓ_f ⇒ ℓ_{f′}u lies over φ.

**C1: α(ρ_{(e,f)}).** Since μδ = 1, the isomorphism σ shows only that θ := a ∘ α(ρ_{(e,f)}) : f_!e → f_!e is *invertible*. Its comparison with 1 involves σ and a. Invertible is enough:
- For v over h, naturality of a gives vθ ≅ a α(vℓ_f, h, 1). So v is determined by vℓ_f.
- With v = 1 and v = θ, and θℓ_f ≅ ℓ_f by existence, θθ ≅ θ. So θ ≅ 1 after all.

**C2: uniqueness in (ii).** Let ω″ : w ⇒ ũ lie over χ, with κω″ = ω.
- (κ, 1) : η(ũ) ⇒ (u, h, ψ) is a 2-cell of p ↓ X, because its condition reads pκ = ψ.
- (κ, 1) ∘ η(ω″) = (ω, χ). Applying α: ω′ = ε ∘ ω″, with ε := α(κ, 1) : ũ ⇒ ũ.
- With ω″ = 1: κε = κ. With ω″ = ε: εε = ε.
- *ε is invertible.* The naturality cell of δ at s is δ_s = ((1_u, φ), 1), and μ(δ_s) is an identity. So αTα(δ_s) is invertible, by σ. For s = (u, h, ψ) between units, Tα(δ_s) is (κ, 1) up to a.
- An invertible idempotent is an identity, so ε = 1 and ω″ = ω′.

This is where αTα ≅ αμ is needed at 2-cells. The note says that it is used in one place only, on objects. It is used twice.

**C3: 2-cells in §2.4.** The factorization over a non-identity γ : g ⇒ g′ needs (i) for 2-cells over γ. The note states (i) over each fixed h. It follows from (i), (ii) and (iii): take the cartesian lift of γ, whisker it by ℓ_f, and use (iii).

**Variance.** The 1-cells η(e) → η(e″) of p ↓ X are triples (u, h, ψ : h ⇒ pu). The lift is taken at the target of ψ, so the hom maps are cartesian. That is the sheet's (CF-hom), and the (0,1)-fibrations of Abellán–Haugseng–Martini (Def. 2.4.5: cocartesian 1-cells, cartesian 2-cells). Their Theorem D gives E ×_X Ar^oplax(X) as the free one. I read these through an automatic summary of the paper and not line by line. I did not find a statement about algebras there, in the part that I saw.

## 3. The repair

In both proofs σ is used only through the invertibility of θ and ε. Together they say that **the cell α·ρ : α ⇒ αηα is invertible as a cell**, components and naturality cells included.

> **Proposition.** In dimensions 1 and 2, p is a cocartesian fibration in the full sense iff there are α : p ↓ X → E over X and a : αη ≅ 1 such that α·ρ is invertible. The data (α, a, Inv(α·ρ)) are a property of p.

*Proof.* (⇐) §2.3 of the note with C1 and C2. (⇒) §2.4 of the note gives σ, hence invertibility by C1 and C2. *Property:* an isomorphism c between two pairs (α, a), (α′, a′) is determined by c ∘ ℓ = ℓ′, and it exists by §2.5. Invertibility of a cell is a property. ∎

*Over X, spelled out (added later).* In the kernel, α comes with o : pα ≡ cod, and a with t : p·a ≡ o·η. Without t the data are again not a property: for p = 1 on a groupoid with one object and group ℤ, a can be any of ℤ many cells.

In the kernel this is a map α, one cell a, the two cells o and t that put them over X, and one Inv, a finite context. ρ is built from α, a and the connection square [⟦D¹⟧, X] → [⟦D¹⟧ ⊗ ⟦D¹⟧, X] (the lower face constant). μ and T²E are not needed.

**Maps, by the same formula.** For h : E → E′ over X, the comparison of §2.6 is
```
c_h  :=  α′ · Th · ρ  :  α′ ∘ Th  ⇒  α′ ∘ Th ∘ η ∘ α  ≅  h ∘ α
```
and h preserves transport iff Inv(c_h). For h = 1 this is the condition above. So one condition replaces DistPres, and it is a property.

**In every dimension** the same data work:
- *Fibration ⇒ data.* α := the counit of GH's adjunction. It is a map of fibrations, so α·ρ is invertible by the statement on maps.
- *Data ⇒ fibration.* Step 1 of §5 uses only the invertibility of θ. For the homs: the naturality cells of ρ at pairs (ηe, ηe′) are the cells ρ of the hom map, with the opposite variance. So Inv(α·ρ) passes to every hom, and one recurses. I computed this for 1-cells and 2-cells (§2, C2). For higher cells it says that the connection square restricts on homs to the connection of the next level, which I have not written out.
- *Property.* α preserves cocartesian cells: ℓ_{gf} = α(1, g, 1) ∘ ℓ_f, and cocartesian 1-cells cancel; on homs by recursion. So (α, a) is a point of a fibre of the equivalence Fun^cocart(Env E, E) ≃ Fun(E, E) over X (GH, Theorem 4.5.6), and that fibre is contractible.

## 4. F2: the example for maps

The note takes E′₁ to be the monoid {1, e} with no 2-cells, τ′ = e, and h sending φ to "1". **That h does not exist.** 2-cells (f, m) ⇒ (g, n) over φ are 2-cells m ⇒ n e in E′₁. With h(f) = (f, 1) and h(g) = (g, 1), a 2-cell 1 ⇒ e is needed.

*Repair.* Let E′₁ have endomorphisms 1 and e with e idempotent and **a non-invertible 2-cell 1 ⇒ e** (the poset 1 < e, with maximum as composition). Then E′ is a (0,1)-fibration, h exists, and it preserves the cocartesian 1-cells. The cartesian lift of φ at (g, 1) has source (f, e), so h does not preserve it. Both statements are run by the script.

The conclusion of §2.6 stands: invertibility at objects is strictly weaker. In dimension 2 the difference shows only if the fibres of E′ have non-invertible 2-cells, since the comparison is a 2-cell of a fibre.

## 5. Every dimension (§3 of the note)

### The author's four questions

1. **Orientation: it matches.** GH define Fun^oplax(C, –) as right adjoint to (–) ⊠ C (Notation 2.2.33). The kernel's [⟦D¹⟧, X] classifies maps Δ ⊗ D¹ → X, so it is Fun^oplax(D¹, X) (`conventions.md` §3). GH's free cocartesian fibration is Fun^oplax(D¹, X) ×_X E with projection at 1 (Definition 4.5.1), which is p ↓ X. Its homs are the comma of g f ⇒ f′ u (Corollary 2.3.24), the square of the note's §2.1.
   *The variance alternates*, as the note now says. GH's cocartesian fibrations are the `co` duals of the ones with lifts at the source in all dimensions (Definitions 3.2.6 and 3.2.9), and `co` reverses the even dimensions. So lifts are at the source for 1-cells, at the target for 2-cells, and so on. The spec has the same: the clause `cart` in §9.2 has cocartesian hom maps.
2. **Associativity on homs: no uniqueness is needed.** σ restricts to it directly. The 1-cells ((e, 1), 1) → ((e′, 1), 1) of T²E are the data (u, ψ : h ⇒ pu, ψ′ : h′ ⇒ h). That is the twofold comma of the hom map. On it, αTα and αμ restrict to α_{e,e′} ∘ T′α_{e,e′} and α_{e,e′} ∘ μ′. So σ at these cells *is* the isomorphism of step 2, natural in all higher cells. The argument in the note joins the two sides object by object, which would not be enough.
3. **(∞,∞) and (∞,ω).** GH's ∞-categories are complete Θ-Segal spaces (§2.2, Lemma 5.1.1). As I read it, this is the inductive notion, the one that Loubaton calls (∞,ω)-categories, so there is nothing to pass between. The coinductive model is a full subcategory closed under limits. It contains p ↓ X when it contains E and X, and the notion of fibration does not change. So the adjunction restricts to it.
4. **The two theorems.**
   - *Theorem 5.1.17* is right as cited, and its body states the cocartesian case directly. The statement that is used is Theorem 4.5.6 with Corollary 4.5.9.
   - *Theorem 4.4.3* is the wrong citation. In the introduction, 1.7.1 lists the hom-wise characterization as (3). The body of 4.4.3 is about oriented simplices only. **The hom-wise characterization is Proposition 3.2.12**, for the source variance, and Definition 3.2.9 carries it to the cocartesian case. It asks for compatibility with whiskering on both sides, and the note's step 3 treats one. The other is the same: α(s ∘ ηk) ≅ α(s) k.

### The steps

- *(a) ⇒ (b):* right.
- *(b) ⇒ (a), step 1:* right in every dimension, with C1. The maps v ↦ (vℓ_f, pv) and (u, h) ↦ a α(u, h, 1) are maps of ∞-categories. One composite is the identity, the other is composition with the invertible θ.
- *Step 2:* right, by item 2 above. The recursion goes down one level at a time and every clause sits at a finite level, so it covers all levels at once.
- *Step 3:* right. For "pseudo-morphism ⇒ preserves cocartesian cells", any isomorphism hα ≅ α′Th will do: it carries the canonical c_h to h·(α·ρ), which is invertible.
- *Uniqueness:* α = U(β) is right, more simply because σ makes α a pseudo-morphism from the free algebra. The conclusion holds for (α, a) and not for σ (F1).

## 6. Open

| Item | Owner |
|---|---|
| Write F1, F2, C1–C3 and §5 (items 2 and 4) into the note | its author, "Check kernel derivations and research answers" |
| Use (α, a, Inv(α·ρ)) and Inv(c_h) in the definition of Fib(X) | "Settle the kernel mark judgment" |
| §3 in dimensions above 2: the connection square restricted to homs | "Check kernel derivations and research answers" |
| GH is a preprint. I read the statements and not all the proofs. The proof of Theorem 4.5.6 uses their Theorem 4.3.14 and Proposition 4.5.4 | — |
| A reading of §3 here, which is my own argument | requested from the coordinator |
