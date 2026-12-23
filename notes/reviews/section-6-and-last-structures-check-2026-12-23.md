# Check: §6 of the sheet in its final form, and the existence of last structures

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request. Read: `spec/kernel-summary.md` §6 as of PR 3133 and 3139, `spec/09-ordinary-math.md` §9.3, `rocq/Core/Structures.v` on the branch of "Prove SUB's binder laws" (commit 78a2ec86, not merged), and the row "The last structure as a tower" of `kernel-soundness.md` S.4. Level: paper argument.*

## Verdict

- **§6: the rule is right, and I found no false instance.** One clause leaves the type of a morphism undefined for some signatures (A1). Three sentences need more precision (A2–A4), and one reading of a definition is too narrow (A5). Replacement text is in §2.
- **The pasting: the program is right, but it is not one instance of the coherence rule.** It is a composite with one instance for each argument (§1). That sentence was mine.
- **Rocq agrees with the sheet on its fragment,** apart from a convention at objects over Γ (A4). The fragment has no cell entries, so the clause on composites is not in it yet, and there is nothing to compare there (§3).
- **The tower is not a proof for every allowed target. Accessibility is, and it covers first and last structures by one lemma** (§4). The soundness row is changed to it.

## 1. The type of a morphism at composites

Let u = f₁ ; … ; f_n over the earlier entries, with each f_i moved by κ_i : f_i[σ] ; h_i ≡ h_{i−1} ; f_i[τ]. The cell h_u goes from (f₁ ; … ; f_n)[σ] ; h_n to h_0 ; (f₁ ; … ; f_n)[τ].

**One instance for each position.** At position i the generic context has the maps f₁, …, f_{i−1}, f_i, h_i, q, f′_{i+1}, …, f′_n and the cell κ : f_i ; h_i ≡ q. Here q is a variable that does not occur in f_i or h_i, so the coherence rule contracts along κ. What is left is a path. The instance goes from the composite with f_i ; h_i to the composite with q in its place, and q is then substituted by h_{i−1} ; f_i[τ]. The brackets on the two sides are chosen so that consecutive instances have equal ends. The composite of the n instances, from i = n down to 1, is h_u.

**Why one instance is not enough.** In it, κ_i and κ_{i+1} would both be present. The end q_{i+1} of κ_{i+1} is h_i ; f′_{i+1}, and κ_i needs h_i as a variable of its own. If q_{i+1} is a variable, its relation to h_i is lost. If it is a composite, there is nothing to contract along.

**At a coherence of higher dimension** the same recursion works, one position at a time, with the lower ends moved by mv. For a composite of 2-cells r₁ · r₂ the middle end can be named by one variable, and one instance suffices. For a multimap u, the steps at the inputs are done for each input of the tree.

## 2. Points on the text

**A1 (definedness).** "At a composite or a coherence it is the pasting of the cells of the arguments." The terms u and v are *any* terms, so a composite may pass through an object that is not covariant in the carriers. *Example:* Δ = (X, s : X → X, r : ev ∘ (X, ⌜s⌝) → 1_X), with ⌜s⌝ : ⊤ → X\X the name of s. The arguments of the composite are ev and ⌜s⌝. There is no h_{X\X}, so neither has a cell h_u. The composite itself is a term X → X, so nat_u(h) has a type. The clause has to apply only when every object argument of the composite is a covariant expression. Otherwise the last clause applies. This is decidable, since covariance is a grammar.

**A2 (based signatures).** For a first Δ with base t, the universal property is that of the slice over t. (form) has to give !_υ as well, and the term [σ] is over Γ, Δ and !, while (nat) asks for a context that is exactly Γ, Δ. Without this, uniqueness of [σ] by (nat) at [X] is not an instance for a based Δ. The repair is a remark, since Δ together with the entries of ! is again a signature: maps p_X : X → t_X, a cell of type ≡ for each operation, and one level up for each cell. Its morphisms are the morphisms over t.

**A3 ((nat-β) at a nested T).** "The coherence cell c[σ] ; T(1) ≡ S(1) ; c[σ]" is an instance of the coherence rule only where T(1) is literally an identity. For T = ∀Δ′ or μΔ′, T(1_σ) is a lift, and one needs a cell 1_T : T(1_σ) ≡ 1. It exists by recursion on T: the legs e_i ; T_i(1) are moved to e_i by the 1_{T_i}, the cells inside T by (nat-β) for the smaller terms u in them, and then (unit) for Δ′ gives the identity. `ad-hoc-primitives.md` §2.3 says this in one line. The sheet and the spec do not, so their (nat-β) has no definite right side at such a T.

**A4 (objects over Γ).** The sheet puts T(h) := 1 at an object over Γ. Then h_u at a term u over Γ has the type u ; 1 ≡ 1 ; u, which is a unit coherence and not an identity. Rocq leaves the factor out instead (`hat` gives no map at a constant). Rocq's convention is the better one. The Θ-legs and cones have no superfluous units, and the identity clause is literally right.

**A5 (`lim`).** "An expression is `lim` if μΔ′ is not used in it." Core(X) = ∀(e : |W| → X) uses |W|, which is a μ, so it is excluded as a target of a first signature. It preserves limits, and it should be allowed. The condition is about the carriers of Δ: none of them occurs inside a μΔ′.

**Everything else in the section passes.** I checked these against the grammar and the model:
- the instances in the table;
- the two forms of entries of a linear source, and that a constant summand such as A ⊔ X is excluded;
- the example that shows why t is needed;
- mv, and the type of h_r;
- Img, with t = (L, g, the projection) as its base;
- the groupoid datum as an inversion.

### Replacement text

> *T(h)* is the action of T on h: h_X at a carrier, and at μΔ′ or ∀Δ′ the lift [–] of the structure of Δ′ moved along h. At an object over Γ it is absent, and nothing is composed there. […]
>
> *h_u* […] It is h_d at an entry d, and an identity at a term over Γ. At a composite or a coherence whose object arguments are all covariant expressions, it is the composite of the cells of the arguments, put in one after the other, each by one coherence that contracts along it. In every other case it is nat_u(h), below.
>
> An expression is **`lim`** if no carrier of Δ occurs in it inside a μΔ′.
>
> For a first Δ with base t, the entries of ! belong to the structure: υ includes !_υ, and in (nat) the context may be Γ, Δ, !.
>
> (nat-β) nat_c(1_σ) ≡ the cell c[σ] ; T(1) ≡ S(1) ; c[σ] made from T(1) ≡ 1 and S(1) ≡ 1, which hold by recursion on T and S, with (unit) at μΔ′ and ∀Δ′.

## 3. The Rocq file

- *Fragment:* carriers, and operations S → T with one source, where S and T are carriers or objects over Γ. First: the target is a carrier. Last: the source is a carrier. These are correct restrictions of the sheet's classes. Refusing a target over Γ for a first signature is right as long as t is not encoded.
- *The type of a morphism:* `mcell` is f ; T(h) ≡ S(h) ; g, with the factor omitted at a constant. `mor_entry` moves an operation by h_d. (lift), (unit), (nat) and (nat-β) have the types of the sheet. For the direction, (lift) at *first* goes from υ to the variable structure and at *last* the other way. ✓
- *Not encoded:* cell entries, so h_u only occurs at variables and constants. For the composite clause, use §1 (one instance for each position) and the test of A1.

## 4. Last structures: accessibility in place of the tower

**The three points of S.4 on the tower.**
1. *Transposition.* Right: A ⊗ – and – ⊗ A have the two residuals as right adjoints, A × – the exponential, N ×_P – the dependent product along N → P (it exists because fibrations are exponentiable, Gepner–Heine arXiv:2608.02592 Thm 4.7.3), and |–| has Core.
2. *Cell entries.* Right: a cell between two maps S(X) → T(X) is a lift along [⟦D¹⟧, T(X)] → T(X) × T(X), or along the diagonal for ≡. This is an inserter or an equifier in the category of structures.
3. *The tower.* **It fails in general.** F has to preserve the limit of ⊤ ← F⊤ ← F²⊤ ← …. This holds for `lim` targets. It holds for ⊤ ⊔ X too, since in presheaves of spaces coproducts commute with connected limits, and connected representables keep this in C. It fails for nested first structures. For T(X) the free semilattice on X, truncated to a set, the tower is the final sequence of the finite powerset functor. That sequence does not stop at ω. It stops at ω + ω (Worrell, *On the final sequence of a finitary set functor*, Theoret. Comput. Sci. 338, 2005).

**The replacement.** It covers both directions and does not use the tower.

> **Lemma.** Let Δ be a signature over Γ in a presentable model 𝒱 (C, D, or 𝒱^J), and Str(Δ) the category of structures and morphisms, over t if Δ is based.
> (a) Str(Δ) is accessible, and so is its functor to the carriers.
> (b) If Δ is last, Str(Δ) has colimits, computed on carriers. If Δ is first, it has limits, computed on carriers over t.
> So in both cases Str(Δ) is presentable, and it has an initial and a terminal object. The one asked for by the direction interprets (form), (lift) and (unit).

*Proof.* Build Str(Δ) one entry at a time. A carrier multiplies by 𝒱. An operation adds an inserter of S = S₁ ⊗ … ⊗ S_n and T, and a cell adds an inserter or an equifier along S with target [⟦D¹⟧, T] or T.
- *(a).* Accessible categories are closed under these (HTT 5.4.6.6 and 5.4.7; Adámek–Rosický 2.72), if S and T are accessible functors on the category built so far. For T by recursion:
  - Carriers, constants, ⊗ and × with a constant are accessible.
  - For μΔ′ let 𝓔 be the category built so far, and Str′ → 𝓔 the category of pairs (P, a structure of Δ′ at P). The carriers of Δ are only in sources of Δ′, so structures pull back along P → P′. The projection preserves limits, and Str′ is accessible by the same construction. Then P ↦ (P, μΔ′(P)) is the left adjoint of the projection. Its carrier is accessible, as a composite of accessible functors.
  - For ∀Δ′ the carriers are only in targets, so structures push forward, and P ↦ (P, ∀Δ′(P)) is a right adjoint of the projection. This uses the lemma's (a) and (b) for Δ′ over 𝓔. A right adjoint between accessible categories is accessible (Adámek–Rosický 2.23; HTT 5.4.7.7).
- *(b), last.* Exactly one S_i depends on the carriers, and it is linear, so S preserves colimits. For a diagram (X_i, s_i) with colimit X, a structure on X that agrees with the s_i is a compatible family S(X_i) → T(X_i) → T(X). There is exactly one, because S(X) = colim S(X_i). For cells it is the same, with the ends given on the earlier part. *Only the functoriality of T is used.* This removes the condition of `linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2 that the target preserves colimits.
- *(b), first.* T is `lim`, so it preserves limits over its value at t, and the dual argument applies with only the functoriality of S.
- An accessible category with all limits, or with all colimits, is presentable (Adámek–Rosický 2.47). ∎

*The models.* C is presentable. D is the category of objects local for the maps Σⁿ E → Σⁿ ⊤ (ORW arXiv:2603.11005, Lemma 5.23), a small set, so it is presentable. Its ⊗ is Q(– ⊗ –), which preserves colimits in each variable by Q0′. 𝒱^J is presentable. For the gluing Gl, "Review the conservativity reduction proof" runs the same argument in the slice C/G(U_syn) (`canonicity-new-kernel-assembled.md` §§10.4 and 10.6). I agree with its step for nested structures, which is the one above.

*Restriction to faces.* Theorem R needs that restriction in 𝒱^J preserves last structures. That does not use the tower either: `theorem-r-proof.md`, the proof after P4 (extension by ∅).

## 5. A remark on §61.3 item 5

The new item 5 of `kernel-soundness.md` says that [W, Z] is complete because "a coinductive equivalence is one at each component". This is the step with the gap described in `kernel-soundness-61-check-2026-12-23.md` §3. The conclusion holds for every W by the proof there, with the paragraph "Every exponent K". The reference is added in place.

## 6. Owners

| Item | Owner |
|---|---|
| A1–A5 on the sheet and in `spec/09-ordinary-math.md` §9.3 | "Rewrite the kernel summary sheet" |
| §1 and A1 in the Rocq program | "Prove SUB's binder laws" |
| §4: applied to S.2 and S.4 | done here; "Prove the whole kernel sound" is told |
