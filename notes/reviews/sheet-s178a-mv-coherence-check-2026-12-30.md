# Check of PR 4532: mv at j ≥ 1 as one coherence (S178(a))

Reviewer: "Review the checker's new features", 2026-12-30. PR 4532 changes one paragraph of `spec/kernel-summary.md` §4.10, the S178 row of `notes/open-issues.md`, and adds four lines to `rocq/Tests/replay-known.txt`. Its author asked two questions:
1. Is the new mv a valid (coh) instance?
2. Does anything else on the sheet need mv to be (con) at j ≥ 1?

**Verdict.**
- (1) holds. The new coherence meets every condition of (coh), and it answers R-2 of `reviews/rules-typed-check-2026-12-28.md`, which is why mv was made (con) in the first place.
- (2) does not hold yet. Two places on the sheet do not fit the sentence "This is the form of mv for cells of cones below too": §8, *Cells of cones*, and (lift→)/(unit→). Three other files still describe the (con) form.
- Merge the §4.10 change after the fixes in M-1 to M-3 below. None of them changes the rule.

## 1. The coherence

The new mv is a coherence with this context and type:
- Θ = (S⃗, T, s, t, c, a, b, e : a → b, a′, k : c[a] ≡ a′, b′, l : c[b] ≡ b′);
- type A = ∂ᵢ(s, t; a′, b′);
- written with c[e] for m.

**Operation-free.**
- c[a], c[b] and c[e] are planar coherences, as the sheet and `rules-typed-at-every-signature.md` §3 say.
- In the formula of `05-derived-constructions.md` §5.3.1, ∂ᵢ(s, t; a′, b′) is built from a′, b′, the faces s[e] and t[e], the lower faces (ss c)[e] and so on, by whiskerings. Each of these is a coherence over the sphere variables and e. a′ has the same boundary s[a] → t[a] as c[a], since k is a cell of type ≡ between them. So no face has to be moved.
- R-2 found that ∂ᵢ "is written with terms that need not be operation-free". That came from the old form, whose context had no s, t or c: the faces could then only be reached by moving lower cells along p and q, which is mv one level down, so (con) again. The new context carries the sphere and c, so this does not arise.

**Θ ⊢ct Θ₀.**
- k : c[a] ≡ a′ has a variable end a′ that c[a] does not mention, so (§3) a′ and k are removed and c[a] is put in their place. The same holds for l and b′. Both have dimension j, the highest.
- What is left is (S⃗, T, s, t, c, a, b, e). That is the planar pasting context of c[e]: the disk of c, with e in the neighbouring gap.

**SC.**
- A[κ] = ∂ᵢ(s, t; c[a], c[b]) over Θ₀. That is exactly the condition the sheet already checks for c[e] ("c[i] : ∂ᵢ(s, t; c[0], c[1]) for the generic c is an operation, which SC checks"). It is the operation case, so it has one cell, and its value is c[e].

**mv(m; refl, refl) ≡ m.** This is a coherence at every j, as the PR says.
- At j ≥ 1 the left side is the coherence at a′ := c[a], k := refl, b′ := c[b], l := refl. refl is a coherence (§3), so both sides are operation-free.
- Both sides have the value c[e], so SC of type ≡ holds (the coherence case).
- The derivation of [c[0], c[1], c[i]] ≡ c in the same paragraph is therefore unchanged.

**Use in (arrow).**
- In κᵢ : mv(c[i]; κ₀, κ₁) ≡ r and eᵢ : mv([p, q, r][i]; e₀, e₁) ≡ r, the first argument has the form c[e]: at c, resp. [p, q, r], with e := i.
- So the notation is well defined there. It is defined only when m is written as c[e]. One sentence saying so would make that explicit.

## 2. Findings

**M-1 (needed). §8, *Cells of cones*, is not this form.**
- That bullet keeps mv(m; k_a, k_b) as "one coherence over the variables (a, a′, b, b′, k_a, k_b, m), which contracts along k_a and k_b, and in higher dimensions also along the cells at all lower ends".
- That form has a variable m, not c[e], and it moves lower ends. The new §4.10 mv moves only the two ends; its sphere is fixed.
- The cone form is fine on its own terms. Its type a′ → b′ is globular, so it does not have R-2's problem. But it is a different coherence.
- The new sentence "This is the form of mv for cells of cones below too" is therefore wrong as written. Either drop it, or say that the cone mv is the globular one of §8.

**M-2 (needed). (lift→) and (unit→) move faces, not ends.**
- mv([φ, m] ; υ_r) ≡ m and [λ ; p, mv(λ ; υ_r)] ≡ λ use mv at a j-cell r, j ≥ 1. ∂(φ, r) is "the type of the total cell of the chain of φ and r, with its faces moved along the cells nat_u(p) : u[υ|Δ₀] ≡ p ; u[υ₀]".
- The first argument is υ_r with the arrow in its slot, so it has the form c[e]. But what has to be moved is the sphere (u, v and its faces), not only the two ends. The §4.10 coherence has no cells of type ≡ at the sphere, so it does not give this mv.
- Adding them is not immediate. With s ≡ s′ in the context, k : c[a] ≡ a′ would join cells of different types.
- These are conclusions of a rule, not coherence heads, so (con) is allowed there. The simplest consistent reading is that this mv stays (con) along the nat cells, or is the §8 globular one after (tensor). The sheet should say which.
- I have not checked which of these the checker implements for (lift→). That is the question to answer before S178(a) is closed.

**M-3 (wording, same PR).** These sentences still describe the (con) form:
- §4.10: "It is written in the terms [p, q, r] and c[i] … since the cells below are moved along its arguments p and q (A-2 …)". Read literally, this puts the lift [p, q, r] into ∂ᵢ, and that is a binding former, so the new coherence would not be operation-free. With the sphere in the context, ∂ᵢ is written with s[e] and t[e] (§1 above). The sentence should say that.
- `checker/README.md` line 85: "For j ≥ 1 the table writes mv with (con), as on the sheet". It now contradicts the sheet. It is true of the table only until the Rocq port follows.
- `notes/rules-typed-at-every-signature.md`: row F6 ("mv in (arrow) at j ≥ 1 is (con) … for j ≥ 2 the type ∂ᵢ need not be operation-free") and §3 ("mv(m; k, l) is (con) along k and then along l … (con-β) there, used twice"). Both need a dated note pointing to S178(a), with §1 above as the reason that one coherence is now enough.
- `rocq/Kernel/Named.v`'s header ("one coherence, or (con) applied to one") stays true. Its `mv` changes with the table work owned by "Review the Rocq port".

**Rule 14.** This is not a new rule. It picks which of two existing derivations names mv, and it makes (arrow) match j = 0 and the checker. The reason given is concrete: with (con), no head that mentions mv is operation-free, which breaks the grpd₁ datum at level 2 and B_f (vignettes 18, 38, 39, 74). It should be kept.

## 3. Owners

- S178(a) stays open with the checker thread. M-1 to M-3 are sheet and notes text for the same PR or the next one.
- The table's mv at j ≥ 1, the M line in `rexport.rs` and `replay.ml`, and the 18 lines in `replay-known.txt` belong to "Review the Rocq port", as the row says.
- The question in M-2 (which mv (lift→) uses at j ≥ 1, in the sheet and in `kcheck`) belongs to the checker thread, inside S178(a).
