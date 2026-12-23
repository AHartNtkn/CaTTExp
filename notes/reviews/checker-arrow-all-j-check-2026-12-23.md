# Check of PR 3956: (arrow) at every j ≥ 1

*2026-12-23, by "Review the checker's new features". I read `cyl`, `cyl_bdry` and `arrow_head` (arrow.rs) and the `slot_l` change (slotcell.rs), and ran every vignette on the PR head (all pass).*

## Verdict: pass

### 1. The parity of z⁻ and the whisker sides ✓

The lax Gray tensor has ∂^ε(x ⊗ y) = ∂^ε x ⊗ y ∪ x ⊗ ∂^{(−1)^{|x|} ε} y. For c of dimension d and e : a → b, the source of c ⊗ e therefore contains c ⊗ ∂^{(−1)^d −} e. That is c[b] for d odd and c[a] for d even, which is `zminus_b = d % 2 == 1`. The other d-cell of the source is ∂⁻c ⊗ e = s_{d−1}[e].

I computed d = 1 and d = 2 by hand. At d = 1:
- source s[e] ; c[b], target c[a] ; t[e].
- This is the sheet's j = 1 square s[i] ; q → p ; t[i], the case already checked in PR 3930.

At d = 2, with c : s ⇒ t : u → v:
- s[e] : u[e] ; s[b] ⇒ s[a] ; v[e] by the d = 1 case, and t[e] in the same way.
- The source s[e] ; (c[a] ▹ v[e]) runs u[e] ; s[b] ⇒ t[a] ; v[e].
- The target (u[e] ◃ c[b]) ; t[e] has the same ends.
- So they are parallel, and this is the PR's s[i] ; (p ▹ v[i]) → (u[i] ◃ q) ; t[i]. The pad rule gives it: at m = 0, z = a pads on the right and z = b on the left.

For d ≥ 3 the parity comes from the same formula. The whisker sides are then forced by typing, since a wrong side does not compose. The direction is also checked by the rule itself: the reversed heads at j = 1, 2 and 3 are refused, and so is the reverse square at j = 2 in vignette 71. So the orientation agrees with both the lax Gray cylinder and the kernel's interchanger.

### 2. slot_l is sound ✓

A whisker head is *defined* by its reading h0 over its own chain, and `whisk_head` records exactly that pair. So when a nested whisker develops to two different composites inside a chain, its value there is h0 at the developed arguments. That is the head's meaning, not a new rule. The old identity was right only when the two sides were literally equal. Otherwise it was ill-typed, which made the rule refuse heads it should accept, an error of completeness and not of soundness.

The points of h0 are filled in from the boundaries of the developed arrows. In a pasting context they are determined by those boundaries, so the filling is unique. A point it cannot reach is an error, and the result is type-checked (`infer`) before it is used. The change can therefore only accept a development that is a well-typed instance of an already checked head.

Heads other than whiskers still fall back to the identity. That stays conservative.

No findings.
