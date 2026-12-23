# Does (nat) follow from the other rules?

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request, ledger S109. Argument level. **§§1 and 2 are read** (`reviews/naturality-independence-1-2-check-2026-12-23.md`), §3 is unread, and so are the additions from that check, the remark on K⁺ in §1 and §2.4. Rules as on `spec/kernel-summary.md` §6. "Review V-1" is `reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md` V-1. "The researcher's note" is `conjectures/answered/kernel-assumptions-2026-12-23.md`.*

## 0. Answer

1. **Not as a rule.** There is a model of the other rules with one operation symbol u for which (nat) fails (§1). So no derivation of (nat) exists that treats a term as unknown, and none exists for an opaque definition whose body may not be used.
2. **Yes, instance by instance.** For a term whose body is visible, down to the rules of the sheet, naturality can be derived by recursion on the term (§3, a sketch with all cases listed). So (nat) adds no closed instance. It replaces a recursion on terms, which would be a program in the kernel.
3. **It can be shorter.** All of (nat) and (nat-β) follows from one line, *covariant objects act along h* (§2):
   ```
   (act)      T(B) a covariant expression, h : σ → τ       ⟹   T⟨h⟩ : T(σ) → T(τ),     T⟨1_σ⟩ ≡ 1
   ```
   The second line of the researcher's §4, about a bare carrier, is not needed, if the type of a morphism is written out for one simple kind of entry (§2.1). That was the open question there.

*What to do with the rule.* It stays, as the rule for unknown terms. By 1 it is an assumption that the other rules don't give for terms whose body is hidden, and signatures with such terms could not be stated without it. The wanted result is the row "a construction for an arbitrary model commutes with maps of models".

## 1. A model without (nat)

**What is left when (nat) is removed.** The type of h_e is written with ⟨h⟩. Let K⁻ be the sheet without (nat) and (nat-β), where the type of h_e is given by the older recursion on the ends of e. It is defined when no operation symbol without a body is applied to a carrier of Δ. For such a symbol there is nothing to recurse on. So in K⁻ a signature may use u at objects over Γ, and not at its carriers.

**The model.** Let 𝒱 be the reference model.
- A context Γ is read as the *space* of its instances: ⋆ is the space of objects of 𝒱, an entry is a point of the space of multimaps or cells of the given type.
- A term over Γ is a map of spaces, a section over Γ. So it respects equivalences of objects, and nothing is said about maps A → B that are not invertible.
- u : (X : ⋆ ⊢ u(X) : ( ▸ ℕ)) is 1 if X ≃ ⊤ and 0 otherwise. This is a map of spaces.

**The other rules hold.** Each of them, applied over Γ, speaks of one instance of Γ at a time. Its conclusion is a solution in 𝒱 of a problem given by the premises, and the space of solutions is contractible: for (coh′) and (unit) the base that is contracted is contractible, for (lift) the structure is first or last, and for (eqv), (prod), (img), (cells) and (effective) the conclusion is a property. A family of contractible spaces over the space Γ has a section, unique up to a contractible choice, which can be prescribed where a β rule asks for it. Signatures of K⁻ have ends that are natural in 𝒱, so first and last structures exist at each instance.

**(nat) fails.** Take Δ := (X : ⋆), σ := ⊤, C := (u(⊤) ≡ u(X)) and p := refl. C has no sources, and its target ℕ is over Γ. (nat) gives u(⊤) ≡ u(X) for every f : ⊤ → X. At X := ⊤ ⊔ ⊤ this is 1 ≡ 0. ∎

*Remarks.*
- The same u refutes the bare-carrier line of the researcher's §4, since this is an instance of it.
- *Why the restriction on signatures is needed.* If u could be applied to a carrier in a signature, the model would fail at (form). Let v(X, x, y) be x if X has exactly three points and y otherwise. The signature (X; x, y : ⊤ → X; r : v ≡ x) has as structures the sets of three points with any x, y, and the other sets with x ≡ y. The first structure would map to ⊤ and to a three-point set with x ≢ y. So it would have three points, and its third point can go anywhere. So there is none. Hence *first structures for all signatures* already contain some naturality of all terms, and (nat) is the way the sheet says so.
- **For the sheet as it is** (from the check). Let K⁺ be the sheet with all its rules, and with one side condition on (nat) and on the ends of entries: a symbol without a known body is not applied to anything that mentions B, τ, h, or the entries of the signature. The model above is a model of K⁺, since u is then a constant wherever something varies. So (nat) for an unknown term does not follow from the other rules together with (nat) for all known terms.
- *What this does not say.* A user can only add opaque definitions, and they have bodies. By §3 the naturality of each can be proved from its body and exported. (nat) is needed as a rule so that signatures with opaque terms in their ends, and their morphisms, can be stated.

## 2. One line is enough

Write 0 for (σ, 1_σ) and b for (τ, h), as in the researcher's note. (act) is its first line: F_b : T(0) → T(b) with ε : F₀ ≡ 1, where the terms inside T may mention b.

### 2.1 The type of a morphism at a simple entry

Call an end of a cell entry *simple* if it is a ; t, with a an earlier operation of Δ with one input and t a map over Γ. For a cell entry r : a ; t → a′ ; t′ with simple ends (or ≡), let the type of h_r be written out:
```
h_r :   σ_r · (h_{a′} ▹ t′)   ≡   (h_a ▹ t) · (h_W ◃ τ_r)          h_a : σ_a ≡ h_W ; τ_a
```
No ⟨h⟩ occurs. "Simple" is stable under substitution in Γ, in both directions: a substitution in Γ neither adds nor removes a variable of Δ, and t stays over Γ. This is the difference to the proposal at the end of the researcher's §4. There the end was made with the lift !_X, which is not a variable, and `reviews/kernel-assumptions-3-4-check-2026-12-23.md` §4 showed that it cannot be recognised. Here the map to ⊤ is an *entry* a : W → ⊤ of the signature.

### 2.2 The rule at a type ≡

> **Proposition 1.** Let u(b), v(b) : (S⃗ ▸ T(b)) be multimaps with S⃗ over Γ and T covariant. (act), with the other rules, gives n_u(b) : u(0) ; F_b ≡ u(b) with n_u(0) ≡ u(0) ◃ ε. So it gives (nat) and (nat-β) at the type u(b) ≡ v(b).

*Proof.*
1. *One input ⊤.* Curry S⃗ away and use (prod) at n = 0. Then u(b) is a map û(b) : ⊤ → H(b), H(b) the iterated residual of T(b), which is covariant. The two forms are joined by the cells of (lift), for generic b. So let u(b) : ⊤ → T(b).
2. *An object that says it.* Put
   ```
   D(b) := ∀( W;   a : W → ⊤;   r : a ; (u(0) ; F_b) ≡ a ; u(b) )
   ```
   It is a last signature over Γ, b with simple ends, and D is covariant, since the only varying object in it is T(b), in a target.
3. *A point.* At b = 0 the structure (⊤, 1, u(0) ◃ ε), up to unitors, gives s : ⊤ → D(0). Let G_b : D(0) → D(b) be (act) at D. Then s ; G_b is a point of D(b). Restricting r along it, and using that s ; G_b ; a ≡ 1 by (unit) for ⊤, gives
   ```
   m(b) : u(0) ; F_b ≡ u(b).
   ```
4. *The value at 0.* m(0) and e := u(0) ◃ ε (with the unitor) have the same type u(0) ; F₀ ≡ u(0), and nothing says that they agree. Put l := m(0)⁻¹ · e : u(0) ≡ u(0) and
   ```
   n_u(b) := (l ▹ F_b) · m(b).
   ```
   At b = 0, l ▹ F₀ ≡ e · l · e⁻¹ by the interchange with ε. So n_u(0) ≡ e · m(0)⁻¹ · e · e⁻¹ · m(0) ≡ e.
5. *The rule.* For p : u(0) ≡ v(0) put p⟨h⟩ := n_u(b)⁻¹ · (p ▹ F_b) · n_v(b). At 0 this is e_u⁻¹ · (p ▹ F₀) · e_v ≡ p. ∎

*What step 4 replaces.* The researcher's §4 proves that the point s is read back as p. That was the only place where the bare-carrier line was used, apart from the type of the lift, which is now §2.1. The value at 0 doesn't have to be known: it is divided out. It is the same step by which one path k(h) gives (unit) with (unit-β) there (§1).

### 2.3 All types

- *Multimaps.* p⟨h⟩ := p ; F_b, with ε.
- *Cells between multimaps.* This is the researcher's §3, read: postcompose with F_b and move the boundary, with the rule at types ≡ for its faces. If the ends of an ≡-type are cells u(b), v(b) : x(b) → y(b), their boundary is first moved to (x(0) ; F_b, y(0) ; F_b). Then they are points of the object
  ```
  ∀( W;  a : W → ⊤;  c : a ; x₀ → a ; y₀ )        x₀ := x(0) ; F_b,  y₀ := y(0) ; F_b,
  ```
  a last signature with simple ends, covariant in b, and Proposition 1 applies to them there. (act) at this object agrees with postcomposition by F_b, by Proposition 1 at c, whose type has lower dimension.

*Order.* The type of h_e uses ⟨h⟩ over the entries before e. There it is the expression above, made with (act) for this shorter signature. The auxiliary signatures ⊤, D and the last one have simple ends, so their morphisms use no ⟨h⟩. So the recursion ends.

### 2.4 A shorter proof, for all types at once

*From the check (`reviews/naturality-independence-1-2-check-2026-12-23.md` §2.2). It replaces §§2.2 and 2.3. In §2.3 the sentence "(act) at this object agrees with postcomposition" has a gap, and this proof does not need it.*

Curry the fixed inputs away, so that the ends of C(b) are cells between maps ⊤ → H(b). If C is a type of multimaps, put p⟨h⟩ := p ; F_b. If C(b) is x(b) → y(b) or x(b) ≡ y(b), of any dimension, put
```
E(b) := ∀( W;   a : W → ⊤;   r : a ◃ x(b) → a ◃ y(b) )              or with ≡
```
E has simple ends and is covariant in b, so (act) applies to it. Let s : ⊤ → E(0) be the lift of (⊤, 1, p). Then p⟨h⟩ is r restricted along s ; E⟨h⟩, with its ends moved along s ; E⟨h⟩ ; a ≡ 1. At b = 0, ε removes E⟨1⟩, and the type of the lift s at r, which is written out in §2.1, says that r along s is p. The two ways to move the ends agree, since any two cells of type ≡ between maps into ⊤ are joined, by (unit) and contraction. ∎

*What it costs.* The type of a morphism gets a clause, and (nat) loses the form that it shares with (coh′) and (unit). What the sheet has now is one uniform rule for every C. So this is a statement about strength: **the assumption in (nat) is that covariant objects act.** I don't propose to change the sheet for it.

## 3. Instance by instance

> **Claim (sketch).** In K⁻ without operation symbols other than those of the sheet, every instance of (nat) and (nat-β) is derivable.

By §2 it is enough to derive (act) at each T, and there it is enough to have naturality of the terms in T. A recursion on terms has to pass through objects on which h does not act, such as X\X. So the recursion is made with relations and not with maps.

**The translation.** Fix h : σ → τ. To each object F over Γ, Δ assign F₀ := F[σ], F₁ := F[τ], and an object F_R with maps to F₀ and F₁. To each term assign its values at σ and at τ, literally, and a value between the F_R over them.

| Object | F_R |
|---|---|
| K over Γ | K, with both maps 1 |
| a carrier X | X[σ], with 1 and h_X |
| ∀Δ′ | the last structure over (∀Δ′)₀ and (∀Δ′)₁: one more carrier, with two maps to them and the entries of Δ′ read in the objects F_R |
| μΔ′ | the first structure with a carrier over (μΔ′)₀ × (μΔ′)₁, with the entries read in the F_R |

So X\X goes to the pairs of maps with a map between the relations, and that is where "h does not act" does no harm.

| Term | Its value |
|---|---|
| an entry of Γ | itself |
| an entry e of Δ | σ_e, over σ_e and τ_e by the cell h_e |
| coherence, (coh′), (eqv) | the same rule at the F_R, and its comparison with the two ends by (coh′) |
| (lift), (unit) | (lift) and (unit) for the last or first structure in the table above |
| (arrow), the residuals | the same rule: ⟦D¹⟧ is over Γ, so its relation is itself |
| (prod) | × and ⊗ of relations are made from the F_R, and the comparison is (prod) there |
| (cells), (img) | ⟦Dᵏ⟧, D and ℕ are over Γ. So Core(F)_R is Core(F_R) and Cell(f)_R is Cell(f_R). The premise at R gives the conclusion at R |
| (effective) | a fibration goes to a fibration E_R → X_R whose maps to E₀ and E₁ preserve lifts. G_∼(h)_R is the glued object of the relations |

**For a covariant T the relation is a graph:** T_R → T₀ is invertible. For X it is 1. For ∀Δ′ the sources are fixed and the targets are covariant, so the entries for T_R are those for T₀. For μΔ′ the sources and the target are covariant, and the same holds. So T⟨h⟩ := (T_R → T₀)⁻¹ ; (T_R → T₁). For h = 1_σ the value T⟨1_σ⟩ is invertible, by the same argument for T_R → T₁. Replace T⟨h⟩ by T⟨1_σ⟩⁻¹ ; T⟨h⟩, and T⟨1_σ⟩ ≡ 1 holds. ∎ (sketch)

*What the sketch leaves to be written:*
- that the comparisons with the two ends fit in every dimension, for coherences. Theorem R (`theorem-r-proof.md`) does this in the model for all shapes, with the ends strict;
- that a nested Δ′ with a carrier of Δ in a fixed place, as in X\X, gives a signature that is allowed for the F_R. Its sources are then the relation X_R, which is over Γ, σ, τ, h, so it is fixed there.

*It agrees with the model of §1:* there u has no body, so the recursion has no value at u.

## 4. Items

| Item | Owner |
|---|---|
| A reading of the remark on K⁺ in §1 and of §2.4 | to be named by the coordinator |
| Whether the sheet should state (nat) as (act). No change, by the author and the check | decided |
| §3 written out in full: *low priority*, no rule and no wanted result waits on it | "Find what was smuggled into the kernel" |
