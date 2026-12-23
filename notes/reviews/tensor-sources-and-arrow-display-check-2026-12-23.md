# Check of two additions to the sheet: sources that are tensors, and the displayed ∂ᵢ

*2026-12-23, thread "Find what was smuggled into the kernel", at the coordinator's request. It checks A-1 and A-2 of `decidability-new-kernel.md` §4.10, as they stand on `spec/kernel-summary.md` §6 after PR 3641. Argument level.*

**Verdict.** Both hold, and neither is a new assumption. A-1 is a convention for writing entries. A-2 displays a type, as a coherence does. The sheet now states A-1 for X.N too, and says why it adds nothing.

## 1. A source that is a tensor (A-1)

**It is a convention.** The written entry is replaced by an entry with the source list (K⃗, Y, K⃗′), and the table of places is applied to that entry. So a signature written with the convention is a signature that the table already allows. Nothing new can be formed, and soundness is that of the table.

**The two forms say the same.** Let m : (K⃗, Y, K⃗′ ▸ K⃗ ⊗ Y ⊗ K⃗′) be the universal multimap.
- *Maps.* f ↦ m ; f is invertible up to ≡, by (lift) and (unit) for the tensor.
- *Cells u → v.* By (shape), a cell between maps S → T is a multimap (S, I ▸ T), so by the residual a map S → T/I. This is the case of maps, with T/I for T. Higher cells are the same with ⟦Dᵏ⟧ for I.
- *Cells u ≡ v.* By (eqv) and the case of →, applied to the cell and its inverse data.

So the last cell of Core(Y) gives can ; k′ ≡ 1 on X ⊗ I, as (core-grpd) uses it. The cell c′ of Fib(G, G′) has ends of type (W, T E ▸ E′), with T E over Γ, and is allowed in the same way.

**It lets in no source that the table refuses for a reason.**

| Source | After the convention | Result |
|---|---|---|
| X ⊗ I, K ⊗ X ⊗ K′ | (X, I), (K, X, K′) | allowed. K ⊗ – ⊗ K′ preserves colimits, which is the reason for the table |
| X ⊗ X | two carriers; the convention asks that the K's are fixed | refused, as (X, X) is (ch. 9 §9.3, the example with a and b) |
| X ⊗ K, with K containing a carrier of a signature around Δ | K is not fixed | refused |
| (N ×_P X) ⊗ K | (X.N, K) | allowed by the table, but the sentence spoke of a carrier only. **Now it says X.N too** |

**Why only tensors.** One may ask for the full dual of "Targets that are limits": a source μΔ′ stands for the entries that a map out of it consists of. This is also safe, if the table is applied to the result. It gives X ⊔ X → T as two entries. It refuses X ⊔ K → T, since K → T does not start from the carrier, and that is right: a point of T is not something that can be glued. No signature in use needs more than the tensor, whose only entry is the universal multimap. So the sheet keeps the short form.

## 2. The displayed ∂ᵢ (A-2)

**It is needed.** The cell [p, q, r][i] ≡ r is moved along [p, q, r][0] ≡ p and [p, q, r][1] ≡ q. To move along them, one needs the type of r as a family in p and q. The type of r at the given p and q does not determine that family when p also occurs in s or t. So without the display the type of the cell is not a function of the term.

**It is well formed.** ∂ᵢ is a type over s, t and variables p : s[0] → t[0], q : s[1] → t[1]. At j = 1 it is s[i] ; q → p ; t[i]. The cells s[i] and t[i] carry their own displayed types, one dimension lower, so the recursion ends at j = 0, where the type is p → q and nothing is displayed.

**It is sound for every type that SC accepts.** Let c be generic. SC accepts c[i] : ∂ᵢ(s, t; c[0], c[1]) as an operation only if the source and target have the full support of the two halves of the boundary of Dʲ ⊗ I. So c[i] is the top cell of Dʲ ⊗ I up to coherences at its two ends. Dʲ ⊗ I is its boundary with that one cell added, and the boundary is free on s, t, p and q. So a cell c is p, q and one cell of type ∂ᵢ, for each accepted ∂ᵢ.

**The choice adds nothing.** Two accepted types differ by coherences at the two ends, and r moves along them. So the two terms [p, q, r] are joined. This is the same situation as with the displayed types of coherences.

**The correction of [c[0], c[1], c[i]] ≡ c (A-3) is right.** With κ₀ and κ₁ equal to refl, contraction puts mv(c[i]; refl, refl) for r. So the coherence mv(m; refl, refl) ≡ m is used once.

## 3. Changes made

On the sheet: "Sources that are tensors" is a paragraph of its own (it stood in the middle of the paragraph on targets, before a sentence about them), it covers X.N, and it says that the table is applied to the entry after the replacement. In chapter 9 §9.3, one sentence with the convention. Nothing is left open.
