# Check of §8 of `morphisms-by-contraction.md`: composition of morphisms

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. The text is as merged in PR 3511. Read against `spec/kernel-summary.md` §§4, 6, 11 and `ad-hoc-primitives.md` §2.3 (Lemma U). Asked above all: does a step use a statement at the same entry before it is proved? Argument level.*

## Verdict

**It holds, and there is no circle.** f ; g is a morphism, p⟨f ; g⟩ ≡ (p⟨f⟩)′⟨g⟩, S(f ; g) ≡ S(f) ; S(g) and f ; 1 ≡ f. The text lists the steps in an order that is not the order of the induction, and one sentence about it is wrong (O-1). Four more precisions, none of which changes a statement. All five are written into the note.

## The order of the induction

Write X_{<e} for statement X on the entries before e, and X_e for its part at e.

| Step | Proves | Uses |
|---|---|---|
| 1 | (c)_{<e}, for S over Δ_{<e} | (a)_{<e}, (c′)_{<e} |
| 2 | (b)_{<e}, for C over Δ_{<e}^σ | (a)_{<e}, (c′)_{<e} |
| 3 | (a)_e | (b)_{<e}, (c)_{<e}, f_e, g_e |
| 4 | (c′)_e | **(a)_e**, and (b)_{<e}, (c)_{<e} at g = 1_τ |

Steps 1 and 2 are independent of each other. At a carrier, (a) is a definition and (c′) is a unit. So every arrow in the table goes down, and the length of Δ decreases.

**Why the types allow it.** The type of (f ; g)_e mentions ⟨f ; g⟩ and S⃗(f ; g) over Δ_{<e} only, and S⃗ is an expression over Δ_{<e}. Its right end is S⃗(f ; g) ; ρ_e, where ρ_e is an entry of the generic structure. So (a)_e can be stated once (a)_{<e} is there.

## Each step

- **C_f is a legal type.** C_f[ρ, g] = C[ρ, f ; g] has the sources of C, which are over the context, and the target T[ρ, f ; g], covariant in the carriers of ρ. Its terms mention g through f ; g, which the rule allows. ✓
- **(b).** At g = 1_τ the left side is literally p⟨f ; 1_τ⟩, and the second tool along f ≡ f ; 1_τ makes it (p⟨f⟩)′. The right side is (p⟨f⟩)′ by (nat-β). Both sides have the type C[ρ, f ; g], so the outer mv is not needed (O-3). ✓
- **(c).** S(f) ; S(g) has the type (S(A) ▸ S(C)), C the carriers of ρ, with S(A) over the context. At 1_τ: S(1_τ) ≡ 1 is (nat-β). At a carrier (c) is an equality of expressions. ✓
- **(a), lines 1 and 2.** (b) at p := S⃗(1) ; σ_e, then f_e under a congruence. ✓
- **(a), line 3.** The left side runs between S⃗(f ; g) ; u[ρ] and S⃗(f ; g) ; v[ρ], and the right side is moved there along (c). At g = 1_τ the left side is S⃗(f) ; τ_e, moved along S⃗(f) ≡ S⃗(f ; 1). The right side is S⃗(f) ; S⃗(1) ; τ_e, moved along (c) at 1_τ. The two agree because (c) at 1_τ **is** the cell that step 1 chose, S(f ; 1) ≡ S(f) ≡ S(f) ; S(1), by (nat-β). The two moves along S(f) ≡ S(f ; 1) cancel, and what is left is the naturality of the cell S(1) ≡ 1, a coherence that contracts along it (O-4). ✓
- **(a), lines 4 and 5.** g_e, and the move along (c) whiskered with ρ_e. ✓
- **(c′)_e.** At g = 1_τ, lines 1, 3, 4 and 5 are the cells chosen by (nat-β), and g_e is the cell of 1_τ at e, which is (nat-β) by definition. Line 2 is f_e itself. (nat-β) is natural in the term p, by contraction of the cell between two p's. So the chain is f_e moved along (c′)_{<e}, which is what (c′)_e asks. ✓
- **Cell entries with composite ends.** u and v occur only as u[ρ] and v[ρ], and nothing in the steps above looks inside them. ✓ Entries of any dimension are the same, with more ends.
- **Entries of ! and linear sources.** The entries of ! are entries of Δ. At S = N ×_P X, S(h) is 1⟨h⟩ with a target that mentions the entry B → P. Both are covered as they stand. ✓

**The second tool.** ℓ : f ≡ f′ is a list of pairs (y, c : w ≡ y): f′_X with ℓ_X, and f′_e with ℓ_e, whose left end is f_e moved along ℓ_{<e}. The target of ℓ is the same τ. By the remark in Lemma U the claim at (f, refl) gives it at (f′, ℓ). (coh′) is stated for types of multimaps too, so this covers a C of multimaps, also when its target mentions h. ✓

## Precisions

- **O-1, the order.** Step 1 proves (c′) at e by the chain of step 3, so (c′)_e comes after (a)_e. "Every step uses the statements only for the entries before e" is not right for it. The table above is the order.
- **O-2, the last stage.** (b) is stated for C over Δ_{<e}. The consequences need it, and (c), for the whole of Δ. Steps 1 and 2 are done once more after the last entry.
- **O-3, what mv is.** mv_ℓ is transport by (coh′) in the type C[τ, –]. If the target of C mentions h, it moves the target as well, not only the ends. The outer mv in (b) can go.
- **O-4, line 3.** That (c) at 1_τ is the chosen cell has to be said. With an arbitrary cell of type (c) the line could fail by a loop. This is where (nat-β) is used a second time.
- **O-5, "the two cells agree at 1_σ"** in the first consequence. f is fixed and the second morphism varies, so it is at 1_τ. That consequence is determination over Δ^τ with (c) for S⃗ and T, and it does not need (b).

## Consequences

- *nat_c of a composite:* right, with O-5.
- *Change of structure:* right. For first structures [σ] ; h : υ → τ is a morphism and uniqueness applies. For last ones it is h ; [τ] : σ → υ.
- *Lemma U:* right. Its composites k(h) ; k(h′)⁻¹ are composites of cells between morphisms, that is, moves along pairs. They need the second tool only.

No associativity of ; is claimed. It follows in the same way (determination over the last variable morphism, with (c′)), if someone needs it.
