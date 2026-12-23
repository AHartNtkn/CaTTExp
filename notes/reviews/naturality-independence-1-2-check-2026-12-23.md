# Check of `naturality-independence.md` §§1 and 2

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request (S109). Read against `spec/kernel-summary.md` of the same evening. By hand, argument level. (act), K⁻, F_b, ε, "simple" are the note's words.*

## 0. Verdict

1. **§1 is right for the rules it names,** an earlier form of the kernel, with a restriction on signatures. The same model proves more: it separates (nat) for an unknown term from **the whole present sheet with (nat) for all other terms** (§1.2). That statement has a clear meaning, so the last remark of §1 can go.
2. One example in §1 has its two cases exchanged (§1.1, M-4). It is easily repaired.
3. **What the model does not show:** that some wanted result needs (nat). In the kernel every operation symbol that a user can add has a body (§1.3).
4. **§2 is right:** (act), with the clause for simple entries, gives all of (nat) and (nat-β). There is a shorter proof, one step for all types, with no recursion on dimension and without step 4 of Proposition 1 (§2.2).
5. **The sheet should keep (nat).** (act) is a case of (nat) and has the same strength. It needs one more clause in the definition of a morphism, and it loses the common form with (coh′) and (unit) (§3).

## 1. The model

### 1.1 Its claims

| | Claim | Finding |
|---|---|---|
| M-1 | A context is the space of its instances, and a term is a section | ✓ Substitution is precomposition. The dependent types that occur are types of cells between given ends, and equal expressions have equal values |
| M-2 | u : (X : ⋆ ⊢ u(X) : ( ▸ ℕ)), 1 at ⊤ and 0 elsewhere, is a term | ✓ It is constant on components of the space of objects. It need not commute with maps that are not invertible |
| M-3 | The rules hold instance by instance, and the choice over Γ exists since the solutions form a contractible space | ✓ (form) included: the pairs (U, υ) with the universal property are a contractible space. In (unit), C is any type, also one with u(…) in it. The space of all h is contractible, so p extends. In (coh′) the pair (y, c) is a path, and u respects paths. For (eqv), (prod), (img), (cells) and (effective) the conclusion is a property of the premises. A β rule only fixes the value at one point of a contractible space |
| M-4 | If u could be applied to carriers in signatures, (form) would fail | The conclusion holds. **The example has its cases exchanged.** With v := x at three points and y otherwise, the entry has to be r : v ≡ **x**. Then three-point sets carry any x, y, and all others need x ≡ y. The argument is then right: a first structure would have x ≢ y, so three points, and its third point could be sent anywhere |
| M-5 | (nat) fails at C := (u(⊤) ≡ u(X)) | ✓ C has no sources and the target ℕ is over Γ, so C is allowed on the sheet. It also refutes (act), at T := ∀(W; a : W → ⊤; r : a ; u(⊤) ≡ a ; u(X)) |

*The older recursive type of morphisms.* This is the weak point of the formulation. The recursion was never a complete definition: for ends that go through a non-covariant object, such as X\X, the earlier sheet used (nat) itself. So K⁻ either allows fewer signatures than the sheet, or is not defined.

### 1.2 The statement for the present sheet

Let **K⁺** be the present sheet, with every rule and with the type of h_e as it stands, and with one side condition on (nat), and on the ends of the entries of a signature: *an operation symbol without a known body is not applied to anything that mentions the varying part.* This part is B, τ, h in (nat), and the entries of Δ in a signature. At objects over Γ the symbol may be used. The condition is stable under substitution in Γ, and a term without unknown symbols is not affected at all.

> **Proposition.** The model of §1 is a model of K⁺ with the symbol u, and (nat) for u fails in it.

*Proof.* The varying part is read in the reference model as on the sheet. An unknown symbol in it occurs only at fixed arguments, so it is a constant there, and the soundness of (nat), (nat-β) and of first and last structures is that of the sheet, at each instance of Γ. The other rules are M-3. The failure is M-5. ∎

So (nat) for an unknown term does not follow from all the other rules **together with (nat) for all known terms**. This is the form of independence to quote.

### 1.3 What it means

- A user cannot add a symbol without a body (sheet §10). Context variables are single objects and cells, so they give no unknown *construction* u(X) either. An unknown u is an opaque definition, seen from outside.
- Each opaque definition has a body. If §3 of the note holds, its naturality can be proved from the body and exported as a further opaque definition, as the sheet already does for its invertibility. The row "a construction for an arbitrary model commutes with maps of models" speaks of given constructions, so it does not need the rule for unknown ones.
- What does need the rule is a **signature with an opaque term in the ends of its entries**. The type of a morphism has to be written there without looking inside the term, and M-4 shows that such signatures have no first structures unless the term is natural.

So the reason to have (nat) is that signatures and morphisms can be stated for all terms, at once and without a program. "It is an assumption that the other rules do not give" is true, but only for terms whose bodies are hidden.

## 2. One line is enough

### 2.1 The steps

- *Simple entries* ✓. The formula of §2.1 is well typed: with h_a : σ_a ≡ h_W ; τ_a, both sides are cells σ_a ; t ≡ h_W ; τ_{a′} ; t′. **"Simple" is stable under substitution.** The end is a binary composite whose first argument is an entry of Δ and whose second does not mention Δ. A substitution in Γ changes neither fact, in either direction. This does answer the objection in `kernel-assumptions-3-4-check-2026-12-23.md` §4. The recognition asked for there was of a lift !_X, and here the map to ⊤ is an entry.
- *Proposition 1* ✓. In step 4, l ▹ F₀ ≡ e · l · e⁻¹ holds as stated. *One precision:* after currying, F_b belongs to the residual H(b) and not to T(b). So either prove the statement in the curried form throughout, or do not call it T's.
- *§2.3, cells* has a gap. "(act) at this object agrees with postcomposition by F_b, by Proposition 1 at c, whose type has lower dimension": c is a cell of the same dimension as the ends u, v, and the comparison is an ≡-type whose ends are cells, which is the case being proved. The next section does not need it.

### 2.2 A shorter proof, for all types at once

Let C(b) be any type allowed in (nat). Curry its fixed inputs away and use (prod) at n = 0, so that its ends are cells between maps ⊤ → H(b).
- If C is a type of multimaps, put p⟨h⟩ := p ; F_b.
- If C(b) is x(b) → y(b) or x(b) ≡ y(b), for maps or cells x, y of any dimension, put
```
E(b) := ∀( W;   a : W → ⊤;   r : a ◃ x(b) → a ◃ y(b) )              or with ≡
```
Its ends are simple: the same entry a stands before two terms over Γ, b. E is covariant, since b varies only in H(b), in a target, and in terms. So (act) applies to E, with the terms x(b), y(b) in it as they are.

> **Proposition 2.** Let s : ⊤ → E(0) be the lift of (⊤, 1, p). Restrict r along s ; E⟨h⟩, and move the ends along the cell s ; E⟨h⟩ ; a ≡ 1 given by (unit) at ⊤. This is p⟨h⟩ : C(b), and p⟨1_σ⟩ ≡ p.

*Proof.* The type is right by construction. At b = 0 the cell ε : E⟨1⟩ ≡ 1 joins r along s ; E⟨1⟩ to r along s. By §2.1 the morphism s : (⊤, 1, p) → υ has a component at a, κ : 1 ≡ s ; a, and a component at r, which says that r along s, moved along κ, is p. It remains that the two ways to move the ends agree. They are two cells of type ≡ between maps ⊤ → ⊤. *Any two such cells α, β : f ≡ g are joined:* (unit) gives kf : f ≡ ! for every f. By contraction of α, kf ≡ α · kg, so α ≡ kf · kg⁻¹, and the same for β. ∎

- There is no recursion on dimension, no Proposition 1, and no comparison between E⟨h⟩ and F.
- The value at 0 is known, so step 4 is not needed. What the researcher's note used the bare-carrier line for, that the point s is read back as p, is here the type of the lift, written out for simple entries.
- *Order.* E and ⊤ have simple ends, so no ⟨h⟩ occurs in their morphisms. For all other signatures the type of h_e is the one on the sheet, with ⟨h⟩ as notation for the expression above.
- For this, "simple" has to include a ◃ x with x a cell, both ends with the same a. The formula is then: σ_r, moved along h_a, is h_W ◃ τ_r.

## 3. Should the sheet state (act)?

| | (nat), (nat-β) | (act) |
|---|---|---|
| Rules | two lines | two lines, T⟨h⟩ and T⟨1_σ⟩ ≡ 1. They are the case C := (T(σ) → T(τ)), p := 1 |
| Strength | | the same, by §2.2 |
| Type of a morphism | one formula for every entry | that formula, as notation for a longer term, and a second one for simple entries. The clause cannot be removed: without it, r in E(b) would need ⟨h⟩, which needs E for that entry, and so on |
| Form | the same as (coh′), (coh-β) and (unit), (unit-β): a type C, a contraction, a value at the centre, and a cell that says so | unlike the others |
| What a term carries | C, σ, τ, h, p | a covariant T, σ, τ, h. The condition is only on T, but a use at a cell type has the signature E in it |
| Wanted results | | none gained and none lost |

- **By standard 14:** beside (nat), (act) would be a case of an existing rule. In its place it gives no result that (nat) does not give. It does not make the count of assumptions smaller. (nat) and (nat-β) are replaced by two statements of the same two kinds.
- *Is it weaker in substance?* Not really. T is allowed to have terms that mention τ and h in the ends of its entries. For T a carrier, or a limit whose ends are natural, T⟨h⟩ can be made with (lift). What (act) assumes is the rest, and that is that the terms inside T are natural. Both forms say the same thing: every term is natural.

**So I agree with the author: no change.** The reduction is still better than the note says, since the terms stay small and nothing is proved by recursion. It is worth having in two places: as the explanation of (nat) in one sentence, *covariant objects act along maps*, and for a proof of soundness, which has to treat only one type.

## 4. Items

| Item | Owner |
|---|---|
| M-4, the statement of §1.2, and §2.2 | written into the note with this review |
| The statement of §1.2 and the proof of §2.2 need a reader | **read** 2026-12-23 by "Find what was smuggled into the kernel". §2.2 holds as it stands. §1.2 holds with the side condition put as: in the varying part, the symbol occurs only inside subterms over Γ |
| §3 of the note, the recursion on terms | written out in `naturality-from-bodies.md`, to be read |
