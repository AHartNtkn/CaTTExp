# The polarity of each former, for (nat)'s covariance test

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. This prepares the check of the sheet's polarity rule (`kernel-combination-attack.md` §10.2) once "Make the kernel uniform in CaTT style" has put it in. For each former that can occur in the target T of C, it lists the semantic variance in a parameter B (Cat_ω, along an arbitrary map h : B → B′) and the variance that the four syntactic cases give. Argument level. Sheet §§6, 9 on main after PR 3497.*

## 0. Result

- **The four cases give the semantic variance everywhere they give an answer.** No former is accepted as covariant when it is not.
- **B as the base of a based sort must be refused, not treated as covariant.** There is no uniform semantic answer. A map μ_B → μ_{B′} needs μ_{B′} pulled back to B, and that is a model only when the entries are stable under pullback, which is not a syntactic property. Refusal is safe.
- **The one cost:** Img(g), taken at a varying codomain L := B, is semantically covariant but is refused, because L is its base. Item 15 of `kernel-combination-attack.md` §10.1 is corrected for this. Nothing needs Img(h ∘ g) as the target of a contraction. Its functoriality is a derived map, from (FULL-uni).

**Sheet text checked (PR 3515).** The sheet states: carriers in sources only of first entries, in targets only of last entries, never in a base, at every depth, and everything else refused. That is the table with the double flips refused too. It is stricter and safe. Every row marked + above is accepted, and every row marked − or refused is refused. Double flips such as (B\C)\D are covariant but refused, and nothing needs them.

## 1. The table

The four cases are:
- **T:** B in a target of an entry of μΔ′ or ∀Δ′ keeps its polarity.
- **S-μ:** B in a source of an operation of a first Δ′ keeps it.
- **S-∀:** B in a source of an entry of a last Δ′ flips it.
- **base:** B as the base of a based sort is refused.

They are applied recursively through nested expressions. B occurring with both polarities counts as mixed, which is refused.

| Former in T | Where B occurs | Syntactic | Semantic (along any h : B → B′) | Agree |
|---|---|---|---|---|
| B itself; an object over Γ | — | +; none | +; constant | ✓ |
| ×, ⊗, ⊔, pushouts, pullbacks (as μ or ∀ over Γ-data) | targets, or sources of μ-operations | + | + | ✓ |
| List(B) = μ(Y, nil, cons : B × Y → Y) | S-μ | + | + (B-algebra on List(B′) by cons′ ∘ (h × 1), then initiality) | ✓ |
| ‖B‖_n = μ(X : ⋆^{≤n}, B → X) | S-μ. The trunc datum is on the carrier X only | + | + | ✓ |
| cotensor [⟦Dᵏ⟧, B] = ∀(e : (⟦Dᵏ⟧, W ▸ B)) | T | + | + | ✓ |
| residuals A\B, B/A, function sets A\ᵐB | T | + | + | ✓ |
| B\C, C/B, B\ᵐC | S-∀ | − | − (precomposition) | ✓ |
| Core(B) = ∀(X; ι : X → B; c : src ≡ tgt, \|c\| ≡ ev) | T. The `grpd_1` datum is on X, not on B | + | + (a map induces a map of cores) | ✓ |
| k-core, `grpd_k` on a sort over B (vertical cells C_kX ×_{C_kB} C_{k−1}B) | base, and B in the source of a datum entry | refused | not covariant: a relative groupoid over B need not be one over B′ after composing with h | ✓ (refused) |
| R-cot⁺ [q, C] = ∀(p : X → P, e : N ×_P X → C) with N := B | S-∀ (N in a linear source) | − | − (precomposition along maps over P) | ✓ |
| the same with C := B | T | + | + | ✓ |
| ∀ nested in a μ-source: List(B\C) | S-∀ inside S-μ | − | − | ✓ |
| μ nested in a ∀-source: [List B, C] | S-μ inside S-∀ | − | − | ✓ |
| B\B, or B both ways | both | mixed, refused | dinatural only | ✓ (refused) |
| comma p ↓ X for p : B → X built from τ (in Fib data) | T, with p a term over Δ^σ in an end | + | + in (B, p) over X, since a morphism of τ carries p | ✓ |
| Img(g) = μ(X over L; j : G → X over g; d, d′, …) with L := B | base, and S-μ in d's source | refused | + (eso/ff lifting gives Img(g) → Img(h ∘ g)) | refused but covariant: **safe, conservative** |
| a based sort over B in general | base | refused | none in general (needs pullback-stable entries) | ✓ (refused) |

## 2. Terms inside T

T may contain terms, such as the p of a comma, or the maps of a pullback or pushout. If these are built from τ, h and data over Γ, they are carried along a morphism by its own components. So they need no polarity of their own, and the table's polarity is that of the expressions around them. A term of type (B ▸ X) that is not built from τ cannot occur over Δ^σ.

## 3. To check on the sheet

When the rule is in:
- the four cases, and that refusal is the default for anything not listed;
- that "mixed" is refused;
- that the recursion goes through nested expressions and is not applied only at the outer former;
- that no other former is listed as covariant by name. If one is, it is checked against §1.
