# Test cases for a coherence rule over contexts with ≡-cells

*2026-12-23, thread "Derive groupoid marks from the core", for "Rebuild invertible cells in CaTT style". There are five terms on rocq/Equiv, all built with (ind), in `rocq/Equiv/Grpd.v` (PR 2736) and `rocq/Equiv/Derived.v`. For each I ask whether it could be a single coherence. Argument level, not checked by machine.*

Notation: Inv(t) := (c : a ≡ b, w : |c| ≡ t) for t : a → b.

## The five cases

| Case | Context (beyond the cells' boundaries) | Goal |
|---|---|---|
| **cancel** | φ : a → b, ψ : b → z, Inv(φ ; ψ) = (c₁, w₁), Inv(ψ) = (c₂, w₂) | Inv(φ) |
| **whisker** | s : P → Q, φ : f ⇒ g with f, g : Q → R, Inv(φ) = (c, w) | Inv(s ◁ φ) |
| **along** | e : x ≡ x′, a family F of cells built from coherences, Inv(F x) = (c₀, w₀) | Inv(F x′) |
| **Lemma R** (k = 1) | s : C₁ → C, d : C → C₁, r : C₁ → C, ζ : d ; r ≡ 1_C, c : s ; d ≡ 1_{C₁} | s ≡ r |
| **use_1** (a ⇒ b) | the cotensor stand-ins r, t, u : r ⇒ t, d, ζr, ζt, βu, each β with its Inv, and the datum s, ε, c, w | Inv(u) |

## 1. No case is a coherence over a pasting context

Every case has an ≡ entry whose ends are not variables:
- |c| ≡ t, in each Inv;
- s ; d ≡ 1 and d ; r ≡ 1, in the datum and the cotensor.

A pasting context has no such entry, even if some of its cells are ≡ instead of →. So under the condition "a pasting context in which some cells are ≡", none of the five is a single coherence. Each stays a composite, of coherences and of the hypotheses. For whisker, for example: the inverse s ◁ φ⁻, then (s ◁ φ⁻) ; (s ◁ φ) ≡ s ◁ (φ⁻ ; φ) by one coherence, then ≡ s ◁ 1 by ap of the inverse law, then ≡ 1 by one coherence. Even then the first step needs φ⁻ : g ⇒ f in the context next to φ, and that context is not pasting either.

## 2. Under a contractibility condition, all five would be coherences, but the condition is not syntactic

Take the more liberal condition: the context, with its ≡-cells inverted, presents a contractible ω-category (every two parallel cells are joined). Then:
- **cancel.** Given ψ invertible, (– ; ψ) is an equivalence, so the fibre of φ ↦ φ ; ψ over |c₁| is contractible. The context is equivalent to two free ≡-cells, so it is contractible.
- **whisker, along.** These are contractible for the same reason: each Inv pair (c, w) is a singleton over its cell.
- **Lemma R.** d with a retraction (r, ζ) and a section (s, c) is **bi-invertible** data. In HoTT that type is a proposition (HoTT book §4.3), so this context is contractible.
- **use_1.** d is an equivalence, so whiskering by d is an equivalence on homs (Lemma A⁺, `object-mark-certificates.md` §1). Then u is determined by d ◁ u, and βu with its Inv is a singleton over d ◁ u. So this context is contractible too. But showing it takes Lemma A⁺. A checker cannot see it.

**The separating pair.** Replace Lemma R's context by **quasi-inverse** data: d, s, with both s ; d ≡ 1 and d ; s ≡ 1 and no further cell. That context is **not** contractible. qinv is not a proposition (HoTT book §4.1), and the two composites d ; s ; d ⇒ d are different cells. So a rule over contexts with ≡ entries at composite ends must accept the bi-invertible context and refuse the quasi-inverse one. A rule that accepts both proves two non-equal cells equal.

## 3. What this suggests

- A syntactic condition that is decidable like pasting is **too strict** for these five. Allowing ≡-cells only between variables does not cover any of them.
- A condition that admits them must decide something like contractibility of a localized presentation. It must tell bi-invertible from quasi-inverse data, and for use_1 it needs an argument of the strength of Lemma A⁺.
- One middle ground: keep (ind) or its replacement for transport, and allow single coherences over contexts that are pasting after each Inv pair (c, w) is contracted to its cell. This handles whisker and the coherence steps inside cancel and along, but not the steps that use hypotheses with composite ends (Lemma R, use_1).

The Rocq terms in PR 2736 stay as the reference. Each of them type-checks, so whatever replaces (ind) must at least derive these five.

## 4. Under the rule adopted in PR 2896 (spec ch. 3 §§3.2–3.3, sheet §4)

*Added 2026-12-23, same thread. Argument level.*

The adopted rule is the middle ground of §3. A coherence is allowed over a context whose ≡ entries contract: an entry c : u ≡ y has a variable end y that u does not mention. The rule is (coh′), with (coh-β) as its comparison, and (ind) is one instance of (coh′). For the five cases:

| Case | Its hypotheses contract? | Under the adopted rule |
|---|---|---|
| **whisker** | yes. w : \|c\| ≡ φ contracts φ, then c : f ≡ g contracts g. What is left is the pasting context (P, Q, s, R, f) | **one coherence** for the cell s ; f ≡ s ; g, and one for its datum. The two inductions of `Grpd.v`'s `wl_*` are each one (coh′) |
| **along** | yes. e : x ≡ x′ contracts x′, and the pair (c₀, w₀) contracts | **one coherence**, if F is built from coherences |
| **cancel** | no. Inv(ψ) contracts, but w₁ : \|c₁\| ≡ φ ; ψ has no variable end | a **composite**: Inv_comp, the associator, ap of the inverse law, and the unitor, as in `Grpd.v` |
| **Lemma R** | no. ζ : d ; r ≡ 1 and c : s ; d ≡ 1 have no variable end | a **composite** of five steps, as in `Grpd.v` |
| **use_1** (a ⇒ b) | no. The datum ε_C : d ∘ s ≡ 1 and the β-cells have composite ends | a **composite**, as in `Grpd.v`. Its two inductions (whisker, along) become single coherences |

The quasi-inverse context of §2 does not contract either, so the adopted rule refuses it, as it must. The terms of `rocq/Equiv/Grpd.v` carry over to the new rule unchanged in structure: each `ind` and `ind_comp` is an instance of (coh′) and (coh-β).
