# Second look at §4 of `one-pasting-rule.md` (the unit case)

*2026-12-23, "Settle chapter 8's multimap judgment". §4 changed after its first reading (`reviews/one-pasting-context-check-2026-12-23.md`). Commit 42028657 added clause (b), that the empty context pastes to ( ▸ ⊤), with its coherence tt₀; it filled a gap this thread had found. Then b0b65b07 recorded the decision to keep (A1) an operation, which makes §4 the alternative. This note reads §4 as it stands on main.*

**Verdict: §4 holds as the alternative.** The derivation of (A1) from the unit case is correct. Every step is a coherence of §1, a uniqueness of §6, or (ind). There is one wording point. §4 is not adopted, so nothing in the kernel depends on it.

**The steps.**
- x⁺ : (⊤ ▸ I) is the operation case over the one-vertex tree (C, x : ( ▸ C)) at C := I, at the type (⊤ ▸ C). By (a), the ⊤ input is deleted before the word is read. ✓
- x⁺ ; ! ≡ 1_⊤ by uniqueness into ⊤. ✓
- ! ; x⁺ ≡ 1_I by (unit) for I = μ(X, x : ( ▸ X)), once x ; (! ; x⁺) ≡ x. Associativity gives x ; (! ; x⁺) ≡ x⁺ ∘ (! ∘ x). That is a coherence over the three-vertex chain with the middle edge replaced by ⊤, and an instance of a coherence under substitution is a term. ✓
- p := ! ∘ x ≡ tt₀ by uniqueness into ⊤, so x⁺ ∘ p ≡ x⁺ ∘ tt₀ by (ind). ✓
- x⁺ ∘ tt₀ ≡ x is one coherence over (C, x). The composite's tree (X, g, f) at X := ⊤, g := tt₀, f := x⁺ keeps both vertices, as §8.1 asks of nested trees. g's value is the empty tree at ⊤, and f's value is the vertex x with its ⊤ input deleted. So grafting deletes the edge, and the value is the vertex x. The right side is x. Both sides use C and x. ✓
- (b) is needed: with lim's own point in place of tt₀, the left side would contain a former that is not a coherence, and it would not be a term of the pattern. ✓

**Wording.** "⊤ may not be the target of an entry of T" holds automatically. The edges of a planar pasting context are object variables (§8.1), so ⊤ occurs in no entry. Only A₀'s input list can contain it, which is what (a) speaks of. The sentence can say so.

Ledger: S40's "a second look at §4" is done.
