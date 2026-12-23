# Check of `surface-faithfulness.md` §3.1 as rewritten, and of `drafts/spec-00-surface-signatures.md`

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read at main 945667bb9: the note, the draft, `reviews/surface-faithfulness-new-kernel-check-2026-12-23.md`, sheet §§2, 4, 6, chapter 2 (example (a)), `archive/sheet-section-6-first-or-last.md`. Argument level.*

## 0. Verdict

| Point | Verdict |
|---|---|
| Lemma 3 (a): every arrow above the dimension of the directed entries is \|d\| | **False.** The directed interchanger is a counterexample (§1) |
| Lemma 3 (b): an arrow invertible by a tower is \|d\| | not proved, since it descends from (a). It is not needed |
| Fullness in place of "p and q have equal values" | **Does not suffice.** SC asks for equal values. They are equal, for a reason that can be given (§2) |
| Induction on nesting depth | **Does not decrease** in step 1. A structural induction works (§3) |
| Theorem F≡ | **Stands,** with Lemma 3 replaced by Lemma 3′ of §2 |
| Draft: what is identified inside signature entries is sound | **Yes** for (A) and (U), under its condition, which chapter 9 now meets |
| Draft: the exception is needed | **With the present chapter 9, yes for (D₀).** For (ii) only where (D₀) is behind the coherence. **With the first-or-last rule and (nat), no: it disappears** (§4) |

## 1. Lemma 3 (a) is false

Let D = (x, y, z, f, f′ : x → y, g, g′ : y → z, α : f ⇒ f′, β : g ⇒ g′). Its directed entries have dimension ≤ 2. The interchanger
```
χ : (f ◁ β) ; (α ▷ g′)  →  (α ▷ g) ; (f′ ◁ β)
```
is an arrow of dimension 3. Chapter 2, example (a): no term has the reverse type. If χ ≡ |d|, then d⁻¹ would give one. So χ is not |d|.

*Where the proof goes wrong.* Step 2 says "composition case: dim Δ₀ = k". In this kernel a composition over Δ₀ has the dimension of the total cell of 𝔉(Δ₀), and that is a cell of a Gray tensor. For ΣΘ₁ ∨ … ∨ ΣΘₙ it is 1 + Σ dim Θᵢ, which can exceed dim Δ₀.

*No bound helps.* Over D = (x, f : x → x, α : f ⇒ f) the n-fold tensor of α with itself is a directed cell of dimension n + 1, for every n. So there is no dimension above which everything is invertible, and (b) cannot be proved by going down from one.

The check that introduced the lemma has the same error (its Lemma 2). So "read twice" in the input table does not cover it.

## 2. The repair: arrows with an identity value

What the note needs is less than (b). The joins that (P) gives have a known value: a join of two lifts of v is a lift of 1_v. So its value is an identity.

> **Lemma 3′ [argued].** Let D be a finite directed computad and z an arrow of HD whose value in V_∞D is an identity. Then z ≡ |d| for some d of type ≡.

*The value that is used.* (A), (U), (D₀) and (ii) hold in the free strict Gray-enriched category 𝔉(D). So z has an identity value there too. Two facts about 𝔉(D), for D a computad:
- its homs are free on the products of generators, so a cell is an identity iff it contains no generator of its own dimension;
- so x ⊗ y is an identity iff x or y is one, and a composite is an identity iff all its factors are.

*Proof.* By induction on the term z, a plain coherence coh_{Δ₀, p → q}[σ] over a pasting context. (A directed entry does not have an identity value.)
1. *Coherence case of SC:* p ≡ q is accepted over Δ₀ as well. So there is c : p ≡ q, and z ≡ |c[σ]| is a coherence.
2. *Composition case.* Let Δ₀ = ΣΘ₁ ∨ … ∨ ΣΘₙ. The value of z is the total cell of Δ₀ with the values of σ put in. It contains, for each choice of a top cell tᵢ in every Θᵢ, the tensor of the values σ(t₁), …, σ(tₙ). All these are identities. So there is an i such that σ(t) has an identity value for **every** top cell t of Θᵢ. (If each Θᵢ had a top cell with a value that is not an identity, their tensor would not be one.)
3. By induction σ(t) ≡ |d_t| for these t. Let Δ′ be Δ₀ with the top cells of Θᵢ replaced by cells of type ≡. It contracts, each along its target, to a pasting context Δ″.
4. *p and q have equal values over Δ″.* The total cell of Δ₀ goes to an identity, since in each of its tensors the factor from Θᵢ does. Its source and target, which are the values of p and q, therefore agree.
5. *Both are full.* What p omits from Δ₀ are cells of the target side. After the contraction each of them is identified with a cell that p contains.
6. So p ≡ q is a coherence over Δ′, by the coherence case. So is coh_{Δ₀, p → q}[|c_t|] ≡ |c|, since both sides have an identity value. Substitute, and move along σ(t) ≡ |d_t|. ∎

*Example.* For χ(α, β) with σ(α) = 1_f, step 2 finds i = 1. Contracting α gives a coherence f ◁ β ≡ f ◁ β, up to units. For χ(α, β) with α and β generators no i exists, as it should be.

**On fullness (the first repaired step).** The note says that "fullness is what SC asks, so no statement about values is used". On the sheet the coherence case asks for ⟦p⟧ = ⟦q⟧ **and** all variables. Fullness is enough in plain CaTT. In this kernel it is not: the two sides of χ are full and parallel, and p ≡ q must be refused. So the statement about values is needed, and it is step 4.

**Where to use it.** Replace Lemma 3 (b) by Lemma 3′ in Proposition 3 step 1, in the collapse lemma, and in Lemma N. In each of these places the arrow comes from (P) with an identity value. So Theorem F≡ stands.

**Proposition 3, step 3.** The conclusion is right. The reason given for "the composition case cannot occur", that ≈ keeps the variables, should be replaced: u₀ ≈ v₀ implies ⟦u₀⟧ = ⟦v₀⟧, since the laws hold in 𝔉. That is the coherence case directly. It is also what makes coh_{Θ, u₀ ≡ v₀} ≡ κ_Θ acceptable.

## 3. The induction on nesting depth

The claim is that the entries of ρ[σ], after (coh-β), have smaller depth than z. They need not.
- *Example with nothing contracted.* Let Δ = Θ₀ = (x, g : x → x), let ρ send an entry to a term of depth m in g, and let σ(g) have depth n. Then ρ[σ] has an entry of depth m + n, and z has depth 1 + max(m, n).
- With contracted entries it is worse, since κ puts terms into terms.

*Two ways out.*
1. **Lemma 3′ does not meet the problem.** HD in (P) has the plain coherences only. Their pasting context is the pattern itself, and the entries of σ are subterms of z.
2. If a version for all terms of T is wanted, prove it for t[γ], by induction on t, for every γ whose entries satisfy the claim. For t = coh_{Δ, A; Θ, A₀, ρ}[σ], the entries of σ[γ] satisfy it by induction. The entries of ρ are displayed in t, so they are smaller than t, and the claim for them holds at the substitution that σ[γ] gives on Γ₀. No measure of depth is used.

## 4. The draft on signatures

**Soundness of what is identified.** (A) and (U) in an entry are sound.
- The type of the cell at r is mv(σ_r ▹ T(h); ν_u, ν_v) ≡ S(h) ◃ τ_r. The word r is written with occurs only through the arguments, so ≈ passes by congruence. Chapter 9 now fixes mv as this generic coherence, so the condition of §1 is met.
- ν of a word is the word of the cells of h, and (A), (U) for mixed whiskers give ν_u ≈ ν_{u′}.
- The change of the former along a cell of signatures exists, and a loop of such changes acts trivially. A loop of ≈-steps is joined to refl over Δ by the collapse lemma, before anything is substituted.

**Is the exception needed?** Three points.
1. *(D₀), with ν computed by recursion:* yes. f ◃ (α ∗ β) gives one interchanger with h_f and the split form gives two, and ≈ does not relate them. But §1, point 8 of the main note says that they "must not be identified (§0)". §0 forbids something else, making an interchanger trivial. That one interchanger with a composite agrees with the composite of two is true up to a cell. Whether it could be strict is not known. "Are not identified" is what is shown.
2. *(ii) is broader than needed.* The draft says that the naturality of a coherence is not ≈ 1 by any clause. The naturality of an associator or a unitor compares two pastings of the same cells h_f, h_g, h_k that differ by (A) and (U). It can be taken as a composite of plain coherences and mixed whiskers between ≈ words, and then (ii) makes it trivial. Only a coherence that uses (D₀) has the problem of point 1. So the exception can be narrowed to (D₀), and to (ii) at coherences whose ends differ by a step (D₀), if chapter 9 fixes ν at a coherence in this way.
3. **With the first-or-last rule the exception disappears.** There ν_u is not computed by recursion. It is the cell of (nat), a former with u as an argument (`archive/sheet-section-6-first-or-last.md`, "Signatures and structures"). ≈ is a congruence for every former, so u ≈ u′ gives nat_u(h) ≈ nat_{u′}(h), for (D₀) and (ii) too.
   - *Faithful:* the row for this former is "a change of the body along ≡". Existence is (nat) one level up. A loop acts trivially because it is already trivial over Σ, by the collapse lemma.
   - *Nothing forbidden follows.* The composites with one and with two interchangers are both ≡ to the (nat) cell, by the lemma that (nat-β) determines it (`rules-from-wanted-results.md` §6.2). They do not become ≈.
   - *What it costs.* The naturality of a composite is then ≡, and no longer ≈, to the composite of h's cells. A user who proves that a map preserves an entry r will write the latter. The elaborator should insert the comparison once at each entry. It depends on the entry as written and on h, and not on the proof. This is the device of §1.2 for legs of a limit.

So I would not put §4 of the draft into the spec now. The rule for universal objects is about to change, and then the bullet **Exceptions** can be removed for signatures.

The insertion of the re-indexing (§3 of the draft) is right for the present chapter 9: the term exists, both forms are known at a mismatch, and the choice is contractible.

## 5. For the author

| # | Change | Where |
|---|---|---|
| 1 | Replace Lemma 3 by Lemma 3′ | §3.1.2, and its uses in Proposition 3 step 1, the collapse lemma, Lemma N, and rows 2, 3, 9 of §4 |
| 2 | The reason for the coherence case in Proposition 3 step 3 | §3.1.3 |
| 3 | "must not be identified" → "are not identified" | §1, point 8 |
| 4 | Write the row for (nat) in §3.2, and drop the exception, when the first-or-last rule enters the spec. Add the inserted comparison at an entry | §§1, 3.2; the draft |

Lemma 3′ is new and needs a reader. The weakest steps are the two facts about 𝔉(D) for a computad with loops and compound boundaries, and step 5.
