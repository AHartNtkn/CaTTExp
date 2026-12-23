# Check of §§3–4 of `conjectures/answered/kernel-assumptions-2026-12-23.md` (commit 795d9dc2): (nat) at fewer types

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Independent reading. I read §§3–4 against the sheet of that day: (nat) by contraction, (unit) by contraction, (A1), and the polarity rule of `reviews/polarity-of-formers-2026-12-23.md`. Argument level.*

## Verdict

**§3 holds. §4 holds, and its order of dependencies is well founded. The last subsection's syntax question can be settled, and the answer is negative for the sheet's judgment form:** the bare-carrier line cannot be dropped by that route without a new recognised former and a special case in the type of a morphism, which is the morphism program again. That costs more than the line it removes. So the basis to adopt, if any, is §4 as stated, with both lines.

| Point pressed | Verdict |
|---|---|
| §3, the reduction to the identity of T(0) and outermost ≡ | holds |
| §3, the boundary moves at type →: no loop | holds. The base cells at the two ends of a face are both ε whiskered, so the conjugation is removed by one interchange coherence. Higher faces are handled by transporting back along the path of prefixes (§1 below) |
| §4, is the order well founded, given that the lift into P(0) uses (nat) in its type? | **yes** (§2). The measure is the length of the signature prefix. The lift into P(0) is a morphism of the one-entry signature (X, r), and its type uses only the bare-carrier line, through §3 with F := 1. Nothing at P is used to type P |
| §4, the polarity of P(b) | **accepted, and right** (§3). X occurs once, as the linear source, and T(b) occurs in a target, which keeps its polarity. The dependence on b is in terms, which the test does not read. P is semantically covariant along strong morphisms |
| §4, read₀(s) ≡ p | holds. It is the bare-carrier line at the ≡-type u(f) ≡ p, substituted at f := s |
| The last subsection: can the bare-carrier line go? | **settled negatively** for the present judgment form (§4). A positive answer needs a new syntactic former for E_X |

## 1. §3

- *Multimaps.* p⟨h⟩ := p ; F_b, with (nat-β) given by ε and the unitor. ✓ This is the Yoneda value p ; T(h).
- *A directed cell p : u₀ → v₀ between maps.*
  1. Postcompose with F_b.
  2. Compare u₀ ; F_b ≡ u(b) and v₀ ; F_b ≡ v(b) by the ≡ line, with base cells u₀ ◃ ε and v₀ ◃ ε followed by unitors.
  3. Conjugate.

  At 0 the result is (u₀ ◃ ε)⁻¹ · (p ; F₀) · (v₀ ◃ ε) up to unitors, which is ≡ p by the interchange of p with ε. That interchange is a coherence contracting ε. If the two base cells were chosen independently, the result would be p conjugated by a loop at u₀ or v₀, as the note says. The construction prevents this by choosing both base cells from the same ε. ✓
- *Higher faces.* The ≡-type for face i + 1 is typed over the extended comparisons of faces ≤ i. At 0 these are their (nat-β) values, which are ≡ to the step-1 comparisons but not literally equal to them. Step 2 transports the step-1 comparison back along the path of prefixes, so the base cell has exactly the type at 0. The round trip of transport is ≡ the identity by a coherence, so no loop enters. ✓
- *Use in the type of h_e.* Only instances over the signature strictly before e are used, with S⃗(1) literal. ✓

## 2. §4: the order is well founded

Define by induction on n, the length of the prefix Δ_{<e}:
- (i) the type of h_e;
- (ii) ⟨–⟩ at every cell type over Γ, Δ_{<n}^σ.

Fix n. For a ≡-type C(b) over Δ_{<n}^σ with fixed inputs S⃗ and target T(b):
- *P(b) = ∀(X, r : C↑(b, X))* is a term over Δ_{<n}^σ. Its formation needs only the types of the entries of Δ_{<n}, which are (i) at stages < n.
- *F_b at P* is line 1, a primitive instance. Its type P(0) → P(b) mentions h, whose components are typed at stages < n.
- *s : ⊤ → P(0)* is the lift of the (X, r)-structure E_⊤(p) on ⊤. It is a morphism of the signature (X, r). Its component at r has the type (S⃗(1) ; r₀)⟨f⟩ ≡ S⃗(f) ; π₀, which is ⟨–⟩ over the **bare carrier** X with:
  - source structure ⊤;
  - inputs (⊤, S⃗) over Γ;
  - target T(0), fixed, since σ is fixed.

  If r is directed this uses §3 with F := 1 (constant target), and the bare-carrier ≡ line for the boundary. It never uses P.
- *read_b(v)* uses π_b and the disk move E, with no morphism type.

So stage n uses stages < n, line 1, and the bare-carrier line, and the bare-carrier line is primitive. **The measure decreases.** The occurrence of naturality in the type of the lift is at the bare carrier, which is the base case, and not at Δ.

Two precisions:
- *The convention "use the direct expansion for every such prefix, never P again"* is needed. Without it, the lift at (X, r) could itself be expanded through a P built over (X), and so on without end. As a rule on the displayed generic index, it is stable under substitution, because substitution in Γ neither adds nor removes the carrier X.
- *"For maps into a fixed target use the given map unchanged with refl"* recognises that T does not mention b. That is a syntactic property, stable under substitution, so it is safe.

## 3. §4: P(b) and its polarity

- *Grammar.* P(b) is a last Δ′ = (X, r) with one linear source X. The other inputs S⃗ are over Γ. T(b) is a covariant expression in the carriers B of Δ, in a target. By the polarity rule (case T), B keeps its polarity there, so P is accepted as covariant. The ends of r, E_X(u(b)) and E_X(v(b)), are terms over X and b, which the test does not read ("the terms inside Δ′ are any terms"). ✓
- *Semantics.* P(b) represents W ↦ {cells r : (W, S⃗ ▸ T(b)) between E_W(u(b)) and E_W(v(b))}. A strong map g in the coslice acts by T(g) ∘ r, conjugated by the naturality cells of the ends along g. Those cells are of type ≡, because the morphisms are pseudo. So P is a functor on the coslice. Step 2 of `reviews/morphisms-by-contraction-soundness-2026-12-23.md` needs exactly this, so line 1 at P is sound. ✓
- *Existence.* P(b) is a last structure with linear source X and an accessible target, so it exists in C, D, 𝒱^J and Gl^J by the existing rows. ✓
- *E_X.* d comes from (shape) at k = 0, j from (A1), and !_X is the lift into ⊤, which is a term over X. The restriction along a point z uses z ; !_X ≡ ∗, by (unit) of ⊤. ✓

## 4. The last subsection: can the bare-carrier line go?

The proposal: define the comparison at r for an arbitrary source structure (A, r_A) directly, by moving r_A along the path b(f) from !_A to f ; !_X. That path comes from terminality, which is now (unit) by contraction at ⊤. Semantically this is right.

**Syntactically it fails, for this reason.** The type of the r-component of a morphism is given uniformly, as (S⃗(1) ; r_A)⟨f⟩ ≡ S⃗(f) ; r_X. Its inhabitant has to be an instance of some rule.
- To use b(f) instead, the kernel would have to give that component a different type, or a different inhabitant, exactly when the ends of r have the form E_X(…).
- That recognition is not stable under substitution unless E is a former of its own. Example: let w be a variable of Γ of type (⊤, S⃗ ▸ T), and take a cell entry with end u := w(!_X, –). This is a generic term, so its morphism type is the ⟨–⟩-type. After substituting w := d(j, –), the end is E_X-shaped. If E_X-shaped ends get the b(f)-type, one term then has two types, which is the note's worry, and it is real.
- With E as a former, recognition is stable, since substitution sends E_X(disk) to E_X(disk′) and never creates an E. But then the type of a morphism has a special clause for the signatures (X, r : E-shaped). That is a piece of the morphism program, which the contraction form removed.

**Nor can the line be removed by applying §4's packaging to itself.** For a bare-carrier ≡-type, the packaging gives Q(X, f) = ∀(W, r : D↑). The lift into Q needs ⟨–⟩ at Q's entry, over the bare carrier W, with a fixed target. That is the same line again. So the bare-carrier line is the fixed point of the reduction.

Semantically the bare-carrier line is directed path induction for maps out of A, with a motive that is a ≡-type with a fixed target: a term of fixed type over a generic map out of A is constant up to ≡. (unit) by contraction does not give it, because it fixes τ and varies the morphism, while this line varies τ = (X, f). I have no model that separates it from the other rules with line 1. So its independence is open. This is now the one precise question left in this direction, and it could go to the outbox.

**Recommendation.** Keep §4 with both lines, or stop at §3 if the size of the morphism types matters more. Do not pursue the last subsection in the sheet's present judgment form.

## Items

| Item | Owner |
|---|---|
| The two precisions of §2, and the answer of §4, in the note | "Make the kernel uniform in CaTT style", which owns it |
| Whether the bare-carrier line is independent of the other rules together with line 1 (no separating model known) | the same thread, as a possible outbox question |
