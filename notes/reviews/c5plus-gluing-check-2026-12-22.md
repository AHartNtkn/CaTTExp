# Independent check: C5⁺ by gluing (`kernel-soundness.md` §§24–26)

*2026-12-22, thread "Check the strict inner interchange proof", ledger E11 and C5. Subject: PRs 1430, 1433, 1435. Asked: §25 input 1, §26.1's "G preserves cocartesian fibrations", §26.3 step 1, coverage of every former in `spec/kernel-summary.md`, and whether the argument proves too much. The gluing is over G := 𝓕̂(⊤, –), with 𝓕 the closed kernel as an L-model and 𝓕̂ the oriented category it presents. "Sketch" means named steps checked for consistency.*

## 0. Verdict

**The method is right, but C5⁺ is not yet at the stated level, "sketch with every piece written". One input is false as stated, one is not available from the current rules, and two steps need new arguments, given here.** After these, one gap remains: the coherence of the slot laws (§1.2). I know of no counterexample to C5⁺.

| Question | Verdict |
|---|---|
| §25 input 1, 𝓕̂ Gray-monoidal biclosed *as an oriented category* | **False as stated**, already for 𝒱 itself (§1.1). What the gluing needs is weaker: a biclosed monoidal ∞-category with a strong monoidal functor from the shapes. **That is not established either**, because the kernel has no coherence rules for `nest`, `unit`, `swap` (§1.2). **Open** |
| §25 input 2, G lax monoidal | Right conclusion, given §1.2, but by the nerve and not from input 1 (§1.3) |
| §26.1, G preserves cocartesian fibrations | **Passes**, with a more precise reason (§2) |
| §26.3 step 1, injective replacement | **Not justified, and not needed.** Replaced by a strict pullback over the syntax (§3) |
| §26.2, BREP-β | One step missing: the relational β must agree with the syntactic β. Supplied (§4) |
| INIT with sources A\X, X/A, [A, X] | The formula (μ_𝒱 → G μ_𝓕) is wrong there. "Initial over a base" is right (§5) |
| Coverage | Every other former is covered (§6) |
| Proves too much? | **No.** The one-constant extension is stopped at the right place (§7) |

## 1. The monoidal row

### 1.1 Input 1 is false as stated

The input asks for an oriented functor 𝓕̂ ⊠ 𝓕̂ → 𝓕̂, and for maps 𝓕̂(A, X) ⊗ 𝓕̂(B, Y) → 𝓕̂(A ⊗ B, X ⊗ Y). The Gray tensor is not braided. So the product 𝓕̂ ⊠ 𝓕̂ of categories enriched in (∞Cat, ⊗) is not defined, and the map on homs would have to move a time slot past B: from A ⊗ D → X and B ⊗ E → Y it must build a map out of A ⊗ B ⊗ D ⊗ E.

*Counterexample.* Take A = ⊤, X = D¹ and B = Y = D¹. Evaluate at the generic 1-cell of 𝓕̂(⊤, D¹) and at 1_B. The result is a 1-cell of 𝓕̂(B, D¹ ⊗ B), i.e. a map B ⊗ D¹ → D¹ ⊗ B, equal to i ⊗ 1_B at each end i. That is the swap of the lax square, which reverses its generating 2-cell. It does not exist (`multimap-interpretation-2026-12-22.md` §5). It fails in 𝒱, and so in 𝓕̂: by Theorem K, such a closed cell over ⟦D¹⟧ would be interpreted in 𝒱.

This is spec §8.4 again: A ⊗ – acts on lax cells, and – ⊗ B on oplax ones.

*What is true and enough.* The underlying ∞-category 𝓕₀ of 𝓕̂ is to be biclosed monoidal, with a strong monoidal functor ⟦–⟧ from the category P of shapes (the probe-pair row and A1). The homs are recovered from it by Map(Θ, 𝓕̂(A, X)) ≃ Map(A ⊗ ⟦Θ⟧, X). That is the setting of Theorem S40(a)′.

### 1.2 The coherence is not in the kernel

§25 says that the monoidal structure of 𝓕̂ is "Theorem K's ⊗ row applied to the syntactic model". That does not work. In 𝒱 the slot laws are interpreted by a structure that is already coherent. In 𝓕̂ the structure has to come from the rules, and these give only:
- the slot action ⟪L, f, R⟫, and its action on cells;
- `nest`, `unit`, `swap`, each as a cell in both directions.

They do not say that the two directions are inverse, that `nest` satisfies the pentagon, that `nest` and `swap` agree, or that any of them is compatible with composition of cells. `BrepMMSlot`'s header and S40(e1) list all of this as open. S40(e1) has so far been called a matter of derivability and not of soundness. That is right for Theorem K, and **it is not right for C5⁺**.

*Where the gluing uses it.* `nest` must be interpreted in Gl by a cell lying over the syntactic `nest`. The 𝒱-component is the structure cell of 𝒱. The square relating the two exists only if the maps μ : GX ⊗ GY → G(X ⊗ Y) carry one to the other. The naturality cell of μ in f is itself `nest`. So the square for `nest` at a composite is an equation between `nest` cells, i.e. one of the missing coherences.

*Could the coherence be derived?* Partly, which is why I do not claim that C5⁺ fails.
- Let λ(f, g) be the loop "`nest` and back". By β on cells with sorts X and Z and entries g : ⟪L₂, S, R₂⟫ → X and h : ⟪L₁, X, R₁⟫ → Z, the loop at (f, g) is the image of the loop at the generic g. A second use, with S as a sort, reduces f in the same way.
- So λ is determined by automorphisms a_A of identities. The body g ▹ a_X over Δ = (X, g : B → X) shows that a is natural in A. At A = ⊤ it is trivial.
- Hence λ is trivial at every point ⊤ → A, and similar reductions should reach the disks. For a general A this gives no filler, since the kernel has no density rule.

The gluing uses μ only on global cells. So a proof along these lines, for all the coherences and at all levels, may suffice. It has to be written.

*Two ways to close this.*
1. **Add the coherence as rules.** State the slot laws as a coherent planar multicategory, in the form of BREP's (C1)–(C4): `inv` marks on `nest`, `unit`, `swap`, compatibility with cells and composition, and one filler rule for parallel composites of slot laws. This is sound, since 𝒱's structure satisfies it, and it is in CaTT's style. I recommend it: it also gives S40(e1).
2. **Derive what μ needs**, as above.

The outbox prompt is not affected, because it assumes a biclosed monoidal structure as such.

### 1.3 Input 2 and the glued tensor

Given a coherent monoidal 𝓕₀ with strong monoidal ⟦–⟧, G is the restricted Yoneda functor X ↦ (Θ ↦ Map(⟦Θ⟧, X)). It is lax monoidal with all coherences, by Day convolution and reflection (`one-sort-closed-structure.md` §7.3, part 3 item 1, with the pure probes as base). On cells it sends a : ⟦Dᵏ⟧ → X and b : ⟦Dˡ⟧ → Y to a ⊗ b on ⟦Dᵏ ⊗ Dˡ⟧, and no slot has to be moved, since A = B = ⊤. The formulas for ⊗, \ and / in Gl are then right, by §7.3's items 2 and 3. So the shapes are still needed. "No probe base is needed" should be dropped.

## 2. G preserves cocartesian fibrations: passes

"CF-L holds at every apex, in particular ⊤" is not quite the reason, because CF-1 is an adjunction and not a lifting property at one apex. The argument:
- G is an oriented functor. It preserves limits, and G(X/⟦Θ⟧) ≃ GX/Θ and G(⟦Θ⟧\X) ≃ Θ\GX, because the slot of ⊤ can stand on either side. So G carries the marked cotensor and the comma of p to those of G(p).
- Oriented functors preserve internal adjunctions, with their units, counits and invertible cells. So CF-1's ℓ^♮ gives CF-1 for G(p).
- For the hom maps, a point of GE is a closed term up to equivalence (the derived unit), and G(Hom_E(e, e′)) ≃ Hom_{GE}(e, e′). So CF-hom goes through at every pair of objects, and coinductively up the tower. CF-wh is a property of whiskers at such points.
- So G(p) satisfies CF-L in 𝒱, which is GH's notion (spec §9.2). A cocartesian map is one that commutes with ℓ^♮ by an invertible cell, and this is preserved.

The rest of §26.1 is right. A CF-L structure on a map of Gl is a pair of structures compatible along e, and that says that e is cocartesian. DESC₁ is used only at the cocartesian e, so the restriction to cocartesian θ is respected. For DESC-tr, the target S ×_{GX} G(E_𝓕) is again an n-truncated family over the groupoid S, so DESC-tr in 𝒱 extends e over ‖S‖.

## 3. Strictness: use a pullback over the syntax

**The step as written.** "A trivial cofibration, which is a monomorphism" mixes two categories. Y is an object of 𝒜_or (simplicial presheaves with fillers), and u : 𝓕 → S_L(Y) is a map of L-models, namely the unit of the adjunction with S_L. It is in W_L because 𝓕 is cofibrant. It is not a cofibration of one model structure, and injectivity is a statement about R_L. It can fail: Theorem L lets R_L choose the filler f for the unary composite of f, and then u identifies the two cells.

**The repair: no injectivity, and no formers on S_L(Y_𝓕).** Let π : Y_Gl → Y_𝓕 be a fibration in 𝒜_or that presents Gl → 𝓕̂. Put

  **M := 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl)**, the strict pullback of L-models along u and S_L(π).

1. M is an L-model with strict substitution, and pr : M → 𝓕 is strict. A point of M over a context Γ is a closed substitution γ into Γ with a lift of u(γ).
2. Interpret a former at such data as (the syntactic former applied to the syntactic inputs, a solution in Y_Gl lying over u of it). This is well defined, because the syntactic inputs are part of the data.
3. A solution over the given one exists when the map of solution spaces Sol_Gl → Sol_𝓕̂ is a trivial fibration, i.e. when both are contractible as packages and π is a fibration.
4. The recursion gives ⟦t⟧(γ, lift) = (t[γ], …), so pr ∘ ⟦–⟧ is the tautological interpretation on the nose. No initiality of the syntax is needed.

*Shapes.* BREP-β needs cube shapes J, and there is no syntactic component at J ≠ pt. Let a J-point be a J-point of Y_Gl whose vertices carry syntactic lifts. Choices are made by induction on the non-degenerate root as in §21 item 3, relative to the vertices, where the syntactic output is prescribed.

**The criterion this exposes.** Step 3 needs more than "the former has the right universal property". It needs that **the syntactic output is a point of the contractible package**, with all its coherence. This is what each row of §6 has to check. It is where `nest` fails for now, where β needs an argument (§4), and where a bare constant is refused (§7).

*Marks.* 𝓕̂ may have equivalences that the kernel cannot mark, since `inv` is not saturated (summary §11.3). In M this is harmless: the mark on the syntactic component is read as *derivable*, and on the 𝒱-component as invertible. But the statement "limits of 𝓕 are limits of 𝓕̂" fails for marked cones whose cells are invertible and not derivably so. Use the pullback formula lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ), which does not need it, and do not simplify it to lim Sᵢ. Likewise the conclusion "a derivable invertible cell" in §26.4 means invertible by a tower of derivable cells. It does not mean `inv` with finite evidence.

## 4. BREP-β: the relational cell must be the syntactic one

Theorem R in the glued diagram categories produces *a* β cell. Its syntactic component is the relational naturality ν_σ(c) of the body along rec_σ, built by recursion on c. M needs a cell over the syntactic head β_σ(c). Neither §26.2 nor §26.3 compares the two. They cannot be compared by "contractibility of β", because β at one body and one model is a cell in a torsor.

**Lemma [new, sketch].** The two agree, derivably: β_σ(c) and ν_σ(c) differ only by the choice of Λc.
*Proof.*
1. Apply the relational construction over the open context Γ, Δ, at the variable model. It gives a cell κ : π_{X,Δ} ∘ c[μΔ] ⇒ c between bodies over Γ, Δ. By the derived unit for the L-model of terms over Γ, Δ, κ may be taken to be a kernel term.
2. Substituting σ gives κ[σ] ≅ ν_σ(c), since substitution preserves the formers and the relational cell is built from their packages. At σ = μΔ it is an identity up to a coherence cell, because rec_μ ≅ 1.
3. β on cells at κ (the spec's (higher) clause) gives β_σ(c) ∗ (π_σ ∘ Λκ) ≅ κ[σ] ∗ β_σ(π_{X,Δ} ∘ c[μΔ]).
4. The body on the right factors through the leg at the variable model, so the β–η triangle in (C1) determines β there: it is the cone cell of rec_σ.
5. So β_σ(c) ≅ ν_σ(c) after transport along the invertible cell Λκ : Λ(π ∘ c[μΔ]) ⇒ Λc. This transport does not depend on σ, so it is a change of Λc. ∎

So choose Λc's glued component first, transported along Λκ, and take β's from Theorem R. The same holds at higher bodies, with (C4). This uses β on cells and the triangle essentially. A kernel with β on maps only would not support the argument. **This lemma needs a second reader.**

The other half of §26.2 is right: Gl^J is the gluing of 𝒱^J along G^J, and faces and constants act componentwise. One precision: 𝓕̂ is not presentable. So the initial models of 𝓕̂^J with parameters that vary along J come from the kernel's own INIT over a base, and not from presentability.

## 5. INIT in Gl

§25 and the previous review take the glued initial model to be (μ_𝒱 → G μ_𝓕), using a comparison S(GX) → G(SX). For a source with a residual or cotensor, S(X) = A\X with A a parameter, the comparison does not exist: it would be S_A\GX → G(A\X), while the natural maps are G(A\X) → GA\GX → S_A\GX. Sources of this kind are admitted (spec §9.3, "cotensors by fixed objects").

*Repair.* Fix the syntactic μ_𝓕 and take the initial *displayed* algebra over it. On 𝒱/G(μ_𝓕), let S̃(U) be the 𝒱-component of the glued source at (U, μ_𝓕), mapped to G(S μ_𝓕) → G(T μ_𝓕), and T̃ likewise.
- 𝒱/G(μ_𝓕) is presentable, S̃ is accessible, and T̃ preserves limits over the base. So an initial algebra U → G(μ_𝓕) exists.
- For a glued model (A, X), pull A back along G(rec) : G(μ_𝓕) → GX. This is a displayed algebra, since the glued T preserves this base change, and the glued S acts on the projection. Initiality gives the 𝒱-component of rec, uniquely.

This is "INIT over a base", which §23.2 had. When all sources commute with G up to a comparison, in particular for X-free sources, U is μ_𝒱. So ⟦Θ⟧ is still (Free_∞(Θ), ⟦Θ⟧, e_Θ), and §26.4 is not affected.

## 6. Coverage

Each row asks: does the glued former exist, and is the syntactic output a point of the contractible package?

| Kernel summary | Glued former | Status |
|---|---|---|
| §§1–2 variables, substitution, coh | M is an L-model; fillers in Y_Gl lie over those of Y_𝓕 | holds (§3) |
| ⋆ and object variables | closed objects X with S → GX | holds |
| §4 `inv`, (DES), (DES-inv) | invertible in 𝒱 and derivably marked. The syntactic tower of projections is a point of the contractible tower over the 𝒱 side | holds, for the tower as one package |
| (COH), (LAM-inv), head marks | sound in 𝒱, derivable in 𝓕 | holds |
| `ps`, schemes, evidence layer | componentwise; evidence is made of terms, interpreted in M | holds |
| `grpd_k`, `linv_p`, `trunc n` | telescopes over SUB and lim | from those rows |
| §5 `trinit`, `trpd` | a filler in a truncated object. Filler spaces are contractible on both sides, by truncation at all higher levels | holds |
| `colim`, cocones, `couni`; ⟦Γ⟧ | INIT with X-free sources | holds |
| `glue`, `gp`, DESC_k fillers, -univ, -tr | §2 | holds |
| sealed definitions | their bodies; unfolding | holds |
| §6 BREP form, leg, cone, intro, η, (higher), mark | package given by (C1)–(C4) | holds, relative to (C1)–(C4) at every level (S52(b)) |
| BREP-β | Theorem R, with §4's lemma | sketch, new |
| lim, every marking | pullback formula of §3; `uni` in horn form is the package | holds |
| INIT | §5 | sketch, corrected |
| FULL | 𝒱-component Full(S_L) ×_{GL} G(Full_𝓕), with c tested in M. FULL-uni: a point of S_W with its closed term is a glued point w, so the premise applies | holds |
| SUB, SUB-tail | Sub(S_L) ×_{GL} G(Sub_𝓕). Generic cells are tested at glued disks (Dʲ, ⟦Dʲ⟧) | holds |
| §8 multimaps, `act`, `nest`, `unit`, `swap`, ⟪L, α, R⟫ | §1 | **open: coherence of the slot laws** |
| ⊗, I, \, /, corollas, rows, cuts | gluing along a lax monoidal functor | holds, given the previous row |
| A1 | the glued unit is (D⁰, ⊤), which is terminal | holds |
| C1′ | maps out of (S × T, X × Y) are maps out of the tensor that invert mixed cells in both components; G(X × Y) ≃ GX × GY | holds, given the monoidal row |
| \ᵐ | Fun(S, T) ×_{Fun(S, GY)} G(X\ᵐY) | holds, given the monoidal row |
| (a′) | both sides have 𝒱-component S_C/Dⁿ, since G(C/⟦Dⁿ⟧) ≃ GC/Dⁿ | holds |
| gap marks, (MIX-intro) | mark required in both components. A test cell a : Dᵖ ⊗ D¹ → S_A lifts to a glued one with syntactic part ⟦Dᵖ⟧ ⊗ ⟦D¹⟧ → A, so the witness w applies | holds, given the monoidal row |

In the FULL and SUB rows the pullback with G(Full_𝓕) is needed. "Components, with the mark in both" is right only in that form, since a point of S_L must come with a lift to the syntactic sub-object.

## 7. Does it prove too much?

- **One constant k : ⊤ → ⟦D¹⟧** (review of 2026-12-22, §7). The interpretation of k in M must be a point x ∈ D¹ with e_Θ(x) ≃ k in G⟦D¹⟧. There is none, so M does not model the extended kernel, and the argument stops. In terms of §3, k's solution space in 𝒱 is the two-point set, which is not contractible. So the argument uses that every kernel former is a universal package. This is also why §1.2 matters: a former without its coherences is, for this argument, partly a constant.
- **The hypothesis x : (⟦D⁰⟧ ▸ ⟦D⁰⟧\⟦D¹⟧)** of `one-sort-closed-structure.md` §7.1(B). It is refused in the same way. The glued residual at ⟦D¹⟧ has 𝒱-component D⁰\D¹ = D¹.
- **Corrected S40.1.** No conflict. For Θ = D² ∨₀ D² the reverse interchanger is a cell of ⟦Θ⟧ and a CaTT term over Θ. The conclusion gives CaTT terms, i.e. substitutions of the suspended contexts, and not L-terms over Θ. For several inputs one first uses the probe-pair row. The glued ⟦Δ⟧ ⊗ ⟦Δ′⟧ is (Δ ⊗ Δ′, ⟦Δ ⊗ Δ′⟧), so the maps are those of the Gray tensor, as S40.1 says.
- **§26.4.** Right. The ends are fixed by working in relative form at each level, and fullness of e_Θ at given ends uses (U) and the square of the glued map.

## 8. Status and what to change

**C5⁺: sketch, reduced to one open input, the coherence of the slot laws.** For the kernel without chapter 8's multimaps the argument is complete at sketch level, relative to Theorem K, (C1)–(C4) at every level, and §4's lemma.

| Item | Owner |
|---|---|
| Coherence of `nest`, `unit`, `swap` and ⟪L, α, R⟫: add it as rules (recommended), or derive what μ needs (§1.2). Also needed for S40(e1) | "Settle chapter 8's multimap judgment" (S40), with "Prove the whole kernel sound" as consumer |
| Replace §25 input 1 by the statement in §1.1, and input 2 by the nerve argument | "Prove the whole kernel sound" (E11) |
| Replace §26.3 by the pullback M (§3); add §4's lemma to §26.2; correct INIT (§5); correct §26.4's status line and "derivable invertible cell" | same thread |
| Second reader for §§3–5 | requested from the coordinator |
