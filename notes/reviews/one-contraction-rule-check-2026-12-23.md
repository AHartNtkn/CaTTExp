# Check: one contraction rule (`one-contraction-rule.md` §§3 and 4)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. The author is "Make the kernel uniform in CaTT style". Read: the note, against §§2, 4 and 6 of the sheet as they stand. By hand, argument level.*

*While this was being read, (con) was set aside (`one-contraction-rule.md` §§7, 8). §4 here is the part that still matters: the two false extensions, which explain the condition of (nat) on the present sheet. The rest is a record of what (con) would have given.*

## Verdict

**(con) gives (coh′), (nat) and (unit), each with its β, at full strength. Its side condition excludes both false extensions.** The converse is proved for (con) itself. It is **not** proved for the new (coh), which accepts more terms than today's patterns (K-1). That would have to be settled if (con) is ever taken up again. Three smaller points are wording (K-2 to K-4).

| Question | Answer |
|---|---|
| (nat), (nat-β) | literal, with Φ empty |
| (unit), (unit-β), with both input cases | literal, with Φ empty |
| (coh′), (coh-β), ends that are composites | yes (§1) |
| … ends that contain other contracted cells | yes, in either order (§1) |
| … several cells of type ≡ at once | yes, one step for each (§1) |
| (con) at (≡) from today's rules | yes, with two details written out (§2) |
| the new (coh) from today's (coh′) | **not shown** (K-1) |
| false extension 1, false extension 2 | both refused (§4) |

## 1. (coh′) from (con) and (coh)

**One step.** Let c : u ≡ y be an entry to contract. (con) needs y and c next to each other, and u before them. This can always be arranged. Every former passes all faces of its arguments, so if u used a variable whose type mentions y, u would mention y itself, and that is excluded. So u and B can be listed before y, and all that depends on y goes into Φ. The case c : y ≡ u is in the table.

**Composite ends.** Θ := (x, y, z, f : x → y, g : y → z, h : x → z, c : f ; g ≡ h). The step is E = (h, c) and δ = (f ; g, refl). What is left is (x, y, z, f, g), with f ; g for h in the type.

**Ends that contain contracted cells.** Θ := (…, d : f ≡ f′, r, c : v ; |d| ≡ r).
- *c first:* E = (r, c), and d is in Γ. Then E = (f′, d), with nothing left that mentions r.
- *d first:* E = (f′, d), with r and c in Φ. In Φ[δ] the entry is c : v ; |refl| ≡ r, which is contracted next.

Both are allowed. The two results are joined by (con) at the type of a ≡.

**A cell between two contracted cells.** Θ := (x, y, c : x ≡ y, c′ : x ≡ y, m : c ≡ c′). The step at m removes c′, although c′ is itself of type ≡. The step at c follows. Today's sheet needs a clause for which end to remove. With (con) the term says it.

**A groupoid pasting context.** Θ := (x, y, z, c : x ≡ y, d : y ≡ z, e : x ≡ z, m : c · d ≡ e).
- The steps are (e, m), (z, d), (y, c), and Θ₀ = (x).
- c · d is con along d of c. At c := refl, d := refl its value is the value of c there, an identity. So SC is asked over one point, in the coherence case, and it holds for every type that (coh′) accepts.
- The same works in every dimension, since the highest cells go first and each step is one instance of (≡).

**The general rule.** Translate coh_{Θ,A₀} to the iterated con of a (coh). The translation commutes with substitution, because (con) is stable in Γ and (coh) in its arguments. So A[κ] = A₀[ρ] is kept as an equation of expressions, and coh_{Δ,A;C;Θ,A₀,ρ} is the iterated con along C of the translated coh_{Θ,A₀}[ρ]. Entries of type ≡ that are not in C stay in Γ₀ and are used through ρ, as today.

**(coh-β).** The iterated term is con₁(con₂(… q)). (con-β) at step 1 joins its value at δ₁ to con₂(… q), over Γ, Φ[δ₁]. Then δ₂ is put in, and so on. The composite has the ends that (coh-β) asks for.

## 2. (con) at (≡) from (coh′) and (coh-β)

*Step 1 holds.* The type (i_X⃗ ; t(e) ; j_Z ≡ t(δ)) is over (y, c) with Γ before it, so (coh′) applies along {c}. The cells of (coh-β) for i_X and j_Z go into ρ. That is allowed, because ρ may contain anything. For the higher ends, the pattern has an entry m with a cell μ : m ≡ (the unit coherence at the α_k, β). Here a contracted cell has a composite end that contains other contracted cells, and the highest-first contraction leaves r alone, as claimed.

*Step 2 holds, with two details.*
- *The order.* "The last one first" reads from the goal backwards. For φ₁, and φ₂ over φ₁: the outer step replaces φ₂ along w₂ : mv_{w₁}(fwd φ₂₀) ≡ φ₂, and the inner step replaces φ₁ along w₁. At w₁ = refl the argument is mv_refl(fwd φ₂₀) and not fwd φ₂₀, so one unit move is needed between the two.
- *The β.* At δ one has to join p[φ₀], moved along η : φ₀ ≡ φ, to p[φ], where φ₀ = back_δ(φ) contains φ. So η cannot be contracted as it stands. Take first a variable φ′ with η′ : φ ≡ φ′, contract η′, and then put φ′ := φ₀ and η′ := η⁻¹. With several entries do this for each.
- An entry X : ⋆ of Φ does not depend on E and goes into Γ.

## 3. The four points

**K-1. The new (coh) is stronger than today's, as written.** §4 of the note says that only (con) at (≡) is new. But (coh) now accepts terms t, u that contain con_{E,Φ,C}(p), for **any** operation-free p. Today a pattern contains only coherences over patterns. The derivation of §2 does not cover the difference: it writes con(p) with cells of (coh-β), and those are not allowed inside a pattern.
- *It is sound in Cat_ω.* Over a pasting context Θ₀ every operation-free term names a cell of the free object on Θ₀. That object is gaunt, and a term of type ≡ names an identity in it. con(p) at an instance names what p names there. So SC compares the right values.
- *It is decidable.* The value is computed with an environment: the entries of E and Φ get the values of the instance. The types fit, since y and u have the same value.
- *What is missing* is Theorem R and canonicity for such a (coh), or its derivation from today's rules. The note lists the first two. The third is the open question of its §4, last paragraph, in the other direction.
- *An exact alternative.* Allow in (coh) only heads con_{Θ}[σ] over a closed context Θ, which are iterated con of a (coh) over Θ₀ at the identity. These are today's coherences over Θ ⊢ct Θ₀, one for one. Then the two systems have the same strength by §§1 and 2, and nothing new has to be proved. The price is one sentence that says what such a head is, so a part of ⊢ct comes back. The composite c · d has to be written as con along d and c of refl, and not as con along d of c, when it stands inside a (coh).
- *Recommendation:* the free form if its rows for Theorem R and canonicity go through, and the closed form otherwise.

**K-2. The covariance clause is a little wider than (nat).** It excludes the free carriers "and every variable whose type depends on them". An entry d : (K ▸ K′) of Δ with K, K′ over Γ gives a variable τ_d : (K ▸ K′) whose type does not mention B. So τ_d could stand in Φ, or inside an object that is a source of C. Today all sources are over Γ. This is not false, because h_d joins τ_d to σ_d, but it is an extension that no argument covers and that nothing needs. *Repair:* for (mor), **Φ and the sources of C are over Γ.** That is shorter, and it is what §3 uses when it moves Φ into Γ.

**K-3. The conclusion has to be stated at an instance.** con binds E and Φ, so the raw term is con_{E,Φ,C}(p)[e, φ⃗], like p⟨h⟩ and p⦃h⦄. Otherwise the term is not closed under substitution for E and Φ.

**K-4. The variable condition of SC.** Var of con_{E,Φ,C}(p)[e, φ⃗] should be said: the variables of the instance and of the ambient terms, as for coh[σ]. If p does not use some φ this counts more variables than its value has. That is harmless, since the coherence case is sound by the equality of values alone.

## 4. The side condition and the two false extensions

**1. Conditions checked at once.** E = (B, h : A → B), E′ = (B′, h′ : B\D → B′), C = (⊤ ▸ B′).
- *The example is right.* At the point C is a map A → D, which exists for A empty. At D := A, B := ⊤, h′ := 1 it would be a point of ⊤\A = A.
- *Refused.* Step by step, C is covariant in B′, but the step at E then has the type (⊤ ▸ B\D), where B stands in a source inside the residual. The other reading, with E′ as Φ for E, fails because E′ mentions B. No other list of steps ends at C, since E′ depends on E.

**2. Any later entries.** E = (B, h : A → B), Φ = (y : ⊤ → B), C = (⊤ ▸ ∀(a : W → A, r : a ; h ≡ ! ; y)).
- *The example is right.* At B = A, h = 1 the pair (y, refl) is a point. For A empty and B := ⊤ there is none.
- *Refused.* Φ mentions B. The target alone would pass, since B stands there only in the target of r, so the clause on Φ is really needed.
- *Moving y into the signature does not bring it back.* For Δ = (X, y : ⊤ → X) the structure σ has a point y₀ of A with h_y : y₀ ; h ≡ y. The conclusion is then true. For A empty there is no σ.
- *Moving y into C does not either.* With B as a source of C the clause on sources refuses it.

**Can the cases without a condition be used to get around it?** No. In (≡) and (lift) no map is contracted whose target varies: in (≡) y is joined to u by a cell of type ≡, and in (lift) τ is fixed. In the model E is contractible over Γ in both, also when Γ contains the entries of an earlier (mor). So each step is sound over its own context, and a list of steps is a list of sound rules.

**The remark on contravariant Φ holds.** For φ : B → D, the signature Δ with φ : (X ▸ D) has D over Γ as its target. So the cell needed for φ₀ := h ; φ is an instance of "p⟨h⟩ ≡ p if the target is over Γ".

**For the present sheet.** (nat) has no later entries, all its sources are over Γ, and its target is covariant in one step. So it has exactly the condition that the two examples ask for. In the grammar of covariant expressions, example 1 is refused because in B\D = ∀(e : (B, W ▸ D)) the carrier B stands in a source of an entry of a last signature. In example 2, y would have to be over Γ or an entry of Δ.

## 5. What is left

Nothing for the present sheet. K-1 to K-4 apply only if (con) is taken up again, and they are noted at the places in `one-contraction-rule.md`.
