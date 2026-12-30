# Property certificates for grpd_k, linv_p, Trunc_n and mix

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

Status: argument level, 2026-12-22. Checked in `reviews/object-mark-certificates-check-2026-12-22.md` (CORRECT WITH FIXES; O1–O4 are applied). Owner: "Check the strict inner interchange proof". Ledger S91. Format: `property-certificates.md` §2 and spec §3.9, *Certificates: one format*.

**Result.** All four have a certificate in the single format, with no extension of it.
- `grpd_k`, `linv_p` and `Trunc_n` are data of one kind: a section of a map r, with an `inv` cell. If r is an equivalence, or monic, any two sections are joined by a uniform `inv` cylinder. One lemma gives all three recipes.
- `Trunc_n` needs neither (T-hom-pt) nor (T-init), and no member of the form "the evidence applied to a pair of its own values". The finite datum of spec §9.1 is enough. The failure recorded in `reviews/property-certificates-check-2026-12-22.md` §4 is that of the ∀-form.
- `mix` is one ∀-clause with an empty binder, `inv` on one universal cell. Its recipe is empty.
- *Repair.* The certificate recorded for `grpd_k` used the lift of SUB, which the kernel no longer has. §2 gives one for the cotensor datum.
- *By-product.* The higher fillers of `trunc n` follow for every n without the naturality cell of fill_C (§4, Corollary). That is the general case left open in S74(a″).

## 1. One lemma

> **Lemma A.** Let r : E → P, h : P → E, with `inv` cells ε : r h ⇒ 1 and θ : h r ⇒ 1. For a, b : W → E and an `inv` cell φ : r a ⇒ r b there are ψ : a ⇒ b and r ψ ≅ φ, both `inv`, given by terms in the data.

*Proof.* First replace θ by θ′ := θ ∘ h ε r ∘ (θ h r)⁻. Then r θ′ ≅ ε r. This is the usual correction of one cell of an equivalence: use naturality of ε at ε, of θ at θ, and of ε at r θ. All these naturality cells are `inv`, by (INV-fac), since their factors are. Put ψ := θ′b ∘ h φ ∘ (θ′a)⁻. Then r ψ ≅ ε r b ∘ r h φ ∘ (ε r a)⁻ ≅ φ, by naturality of ε at φ. ∎

> **Lemma A⁺ (on homs).** Let (r, h, ε, θ) be as in Lemma A, and a, b : W → E. Then r_* : Hom_E(a, b) → Hom_P(r a, r b), ψ ↦ r ψ, has an inverse ψ_* : φ ↦ θ′b ∘ h φ ∘ (θ′a)⁻, with `inv` cells r_* ψ_* ≅ 1 and ψ_* r_* ≅ 1 given by terms in the data. Here θ′ is the corrected cell of Lemma A's proof, with r θ′ ≅ ε r.

*Proof.* ψ_* is the ψ of Lemma A, read as a map of hom objects, and r ψ_*(φ) ≅ φ is Lemma A's last line: conjugation by r θ′ ≅ ε r, then the naturality of ε at φ. For ψ₀ : a ⇒ b, ψ_*(r ψ₀) = θ′b ∘ h r ψ₀ ∘ (θ′a)⁻ ≅ ψ₀ by the naturality of θ′ at ψ₀. The hom objects are limits (pullbacks of [I, E] → E × E along ⟨a, b⟩), and r_*, ψ_* and the two cells are maps and cells out of them built by composition coherences and the naturality cells, so they are terms. All naturality cells are `inv` by (INV-fac). ∎ *(Added 2026-12-23, R3 of `reviews/grpd-k-cotensor-s5-lemma-a-check-2026-12-23.md`.)*

So (r_*, ψ_*) is again an equivalence with `inv` cells both ways, and Lemma A applies to it: a cell between two given cells x, y : a ⇒ b with fixed ends comes from an `inv` Φ : r x ⇛ r y. Applying A⁺ to r_* in turn gives the next level, and so on, each level a finite term, by induction on the external level.

> **Lemma B (two sections).** Let r be as in Lemma A, or let r have a lift of `inv` cells, as ι does by (FULL-lift). Let (f, χ : r f ⇒ 1) and (f′, χ′ : r f′ ⇒ 1) be two sections with χ, χ′ `inv`. Then there are ψ : f ⇒ f′ and Ψ : χ′ ∘ r ψ ≅ χ, both `inv`, given by terms in the data.

*Proof.* Lift φ := χ′⁻ ∘ χ : r f ⇒ r f′ to ψ. Then χ′ ∘ r ψ ≅ χ′ ∘ χ′⁻ ∘ χ ≅ χ. ∎

(ψ, Ψ) is exactly a cylinder from (f, χ) to (f′, χ′) that is the identity on r. So it is the recipe (ζ₁, ζ₂) of a property certificate for the scheme "∃ f. ∃ χ : r f ⇒ 1 [Inv]", whenever the inverse of r is a term over Θ. Θ contains e, so the inverse of r may be built from e.

## 2. grpd_k, k ≥ 1

- **Θ:** C : ⋆, (s, ε), (s′, ε′), with s, s′ : C_kC → C_{k−1}C and ε : d_C s ⇒ 1, ε′ : d_C s′ ⇒ 1 `inv`.
- **Conclusion:** ((s, ε), (s′, ε′)) carries ≈.
- **Recipe:** Lemma B at r := d_C and h := s. Here ε is the datum, and θ : s d_C ⇒ 1 is Lemma R of `grpd-k-cotensor.md` §2: s ≅ r_C d_C s ≅ r_C, so s d_C ≅ r_C d_C ≅ 1. So ζ_s := ψ and ζ_ε := Ψ.
- **Members:** `inv` evidence for ψ and Ψ, from (INV-fac), (OP-inv) and (DES-inv). The clause mark on ε is `inv`.

## 3. linv_p, p finite

(The mark at p = ∞ is read only through `grpd_1`, so it is covered by §2.)

- **Θ:** C : ⋆, and for each d with 1 ≤ d < p two pairs (s_d, ε_d), (s′_d, ε′_d), with s_d, s′_d : [⟦Dᵈ⟧, C] → V_d(C) and ε_d : ι s_d ⇒ 1, ε′_d : ι s′_d ⇒ 1 `inv`.
- **Recipe,** for each d separately: ζ_{s,d} := the (FULL-lift) of ε′_d⁻ ∘ ε_d : ι s_d ⇒ ι s′_d, and ζ_{ε,d} : ε′_d ∘ ι ζ_{s,d} ≅ ε_d from its cell E and a cancellation. This is Lemma B at r := ι.
- **Members:** ζ_{s,d} is `inv` by (LIFT-inv), since ε′_d⁻ ∘ ε_d is. E is `inv` by (FULL-lift).

V_d(C) depends only on C, which is shared, so no entry is conjugated along another. The template is p − 1 independent copies of one block. For a sort over a base B (spec §9.3, "The low-cell datum") the same recipe works with [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) in place of [⟦Dᵈ⟧, C].

## 4. Trunc_n

Let n ≥ −1 and m := n + 1. The datum is (s, ε) for `grpd_{max(m,1)}`, and fill : u₀ → v₀, a level-(m+1) cell over P_{m+1}(C). Let

    r : [⟦Dᵐ⁺¹⟧, C] → P_{m+1}(C)

be restriction to the boundary. By lim's Λ and β, fill is the same as a section (f, χ) of r, with f : P_{m+1}(C) → [⟦Dᵐ⁺¹⟧, C] and χ : r f ⇒ 1 `inv`.

> **Proposition.** If C carries the datum, then r is an equivalence with inverse f. The inverse data are terms in (s, ε, fill).

*Proof.* Put E := [⟦Dᵐ⁻¹⟧, C] if m ≥ 1, and E := C if m = 0. Let D : E → [⟦Dᵐ⁺¹⟧, C] send a cell to its degenerate (m+1)-cell. It is a composite of the maps d_j of `grpd-k-cotensor.md`: d_{m+1} d_m if m ≥ 1, and d_1 if m = 0. Each is an equivalence, by Lemma R at the level of the mark, and by the upward step of `grpd-datum.md` §7.1.4 (K1)–(K3) one level higher. Let D⁻ be the inverse.

Put δ := r D : E → P_{m+1}(C), and let e : P_{m+1}(C) → E be the source (m−1)-face of u₀ (at m = 0, e := π₁). Then e δ ≅ 1, since the face of a degenerate cell is the cell.

Put g := D⁻ f. Then δ g ≅ r f ≅ 1. So g ≅ e δ g ≅ e. Hence f ≅ D g ≅ D e, and

    f r ≅ f r D D⁻ = f δ D⁻ ≅ D e δ D⁻ ≅ D D⁻ ≅ 1. ∎

This is Lemma R's argument once more: a map with a left inverse and a right inverse is an equivalence. Nothing is said about the naturality of fill.

**The certificate.**
- **Θ:** C : ⋆, (s, ε, fill), (s′, ε′, fill′).
- **Recipe:**
  - ζ_s, ζ_ε as in §2;
  - ζ_fill : fill ⇒ fill′, a level-(m+2) cell. Lemma B, at r with the inverse f of the Proposition, gives ψ : f ⇒ f′ over P_{m+1}(C) with χ′ ∘ r ψ ≅ χ. So ψ is an `inv` cylinder of (m+1)-cells whose sides are joined to identities. Transporting its lid (Lemma F of `mark-schemes.md` §9.6) turns it into a globe, which is ζ_fill.
- The type of fill depends only on C, so ζ_fill is not conjugated along ζ_s, ζ_ε.
- **Members:** ζ_fill is `inv` as the lid of an `inv` cylinder.
- **n = −2.** The datum is that of n = −1 with a point ctr. Add ζ_ctr : ctr ⇒ ctr′, which is fill at the point (ctr, ctr′) of C × C. It is `inv` by (OBJ-1).

For each numeral n this is one finite template. For the relative mark over B, take all limits in the slice over B.

**Why the ∀-form failed, and this does not.** In the ∀-form, inst(e, (u, v)) and inst(e′, (u, v)) are values of a clause whose target is not a property, so the format asked for a comparison it cannot state. In the datum there is one filler. It is an ∃-clause, so its comparison is an ordinary ζ. The two are linked by (TRUNC-intro), which is a substitution.

**What about (T-hom-pt) and (T-init)?** They could not have given the certificate. They conclude that a witness exists for a given object. They do not compare two witnesses.

> **Corollary (higher fillers, S74(a″)).** If C carries the datum of `trunc n`, then r_j : [⟦Dʲ⁺¹⟧, C] → P_{j+1}(C) is an equivalence for every j ≥ m. So (T-fill) holds at every level ≥ n + 1.

*Proof.* The Proposition is j = m. A parallel pair of level-(j+1) cells is two (j+1)-cells with the same boundary, so P_{j+2}(C) ≃ [⟦Dʲ⁺¹⟧, C] ×_{P_{j+1}(C)} [⟦Dʲ⁺¹⟧, C], and r_{j+1} d_{j+2} is the diagonal. If r_j is an equivalence, so is that diagonal. d_{j+2} is an equivalence by the `grpd` mark. So r_{j+1} is an equivalence, by two out of three. ∎

This replaces step 2 of `trunc-definable.md` §3 (the Gray naturality cell of fill_C), which was checked in the native checker for n = −1 and n = 0 and was open above that. It uses the upward step for `grpd_k` instead.

## 5. mix

Let t : (A, W ▸ Z), with L and R curried into Z and the blocks merged by the pair row, as in (MIX-intro). Put P := A/⟦D¹⟧ and Q := ⟦D¹⟧\W, with evaluations ev_A : (P, ⟦D¹⟧ ▸ A) and ev_W : (⟦D¹⟧, Q ▸ W). Let

    □_t := sq(t; ev_A, ev_W) : (P, ⟦D²⟧, Q ▸ Z).

> **Lemma M.** t mix(A | W) iff □_t is `inv`, and both directions are derivations.

*Proof.*
- (⇐) A generic a : (X, ⟦D¹⟧ ▸ A) is ev_A cut along a map X → P, up to an `inv` cell, and b is ev_W cut along a map Y → Q. So sq(t; a, b) is □_t cut along X → P and Y → Q, up to `inv` cells. It is `inv`, by precomposition and (S-conj). That is the premise of (MIX-intro).
- (⇒) By (×-out), t ≅ z ∘ κ_{A,W} for some z : A × W → Z. So □_t is z applied to sq(κ; ev_A, ev_W), up to an `inv` cell. The projection of that cell to A is ev_A restricted along ⟦D²⟧ → ⟦D¹ ⊗ D¹⟧ → ⟦D¹⟧, a map of shapes that collapses the 2-cell. So it is degenerate, hence `inv`, and the projection to W is too. A cell into a product with `inv` projections is `inv` ((LAM-inv), (S-conj)). z preserves `inv` cells. ∎

So `mix` is the scheme

    Mix(t)  :=  □_t [Inv]

with no ∃-clause and one ∀-clause with an empty binder, "□_t carries Inv", where □_t is a term in the base.

**The certificate.**
- **Θ:** A, W, Z : ⋆, t : (A, W ▸ Z), and two pieces of `inv` evidence for □_t.
- **Recipe:** empty, since there is no ∃-clause.
- **(PC-∀)** with Π′ empty: Inv is a certified property.

**Evidence at a `mix` entry.** The evidence forms of spec §8.1 translate into `inv` evidence for □_t:
- intro(e): e at X := P, a := ev_A, Y := Q, b := ev_W, a substitution;
- conj(θ; e_θ; m): (S-conj) along the square of θ;
- cut(m; s): a cut of □_t when s goes into L or R. A multi-input cut into P or Q enlarges the block, and goes through Lemma M (⇒);
- !: Lemma M (⇒).

The mark on a k-cell at a shape input is the same, with sq read on the cell.

**What it does not change.** The clauses of the bare judgment stay as they are. The target clause at higher (p, q) concludes the mark without evidence, and Lemma M (⇒) turns that into evidence for □_t.

**What it may simplify [argued, not checked].** The telescope form of (CYL-ind) at gap-marked entries needs only Lemma M (`cylinder-induction.md` §1.1, "Gap marks"). A further change is possible. Spec §3.9 forbids the type A of (CYL-ind) to depend on the parameters through a gap mark, because a gap mark had no datum to move. With Mix(t) := □_t [Inv] it has one. □_t is a term in A, W, Z and t, so its `inv` evidence moves along a cylinder like any other. The side condition could then read "a gap mark without its evidence", as it does for object marks, and conj at `mix` would become an instance of ind. That is a change to the rule, and it needs the action of A/⟦D¹⟧ and ⟦D¹⟧\W on `inv` cylinders, (E-act).

## 6. Scope and what this leaves

- *Tower-free.* The cells of §§2–4 are finite terms in the generic data, and their `inv` members come from (INV-fac), (OP-inv), (DES-inv), (LIFT-inv) and lid transport. None is tower-sourced. So these certificates also hold in C (X1 of `reviews/prop-exemption-check-2026-12-22.md`). The certificate for `mix` has the scope of the one for `inv`.
- *Inputs that are argued, not machine-checked:* the upward step for `grpd_k` (checked relative to Lemma F at every m), and lid transport in §4. `linv_p`, `mix` and `grpd_k` use neither. The Proposition at n ≥ 0 already uses the upward step (K2′), for d_{m+1}, and so does the Corollary; it is relative to Lemma F. Only n = −1 and n = −2 use the mark's own level alone. The relative mark over B uses the upward step in the slice, with the same status.
- *Lemma M* has the status of (MIX-intro), whose citation is now supplied (`marks-soundness.md` §2, F1⁻), and of C1′, through (×-out).
- *Spec.* The four marks are on the certified list of §3.9, and no built-in mark is compared.
- *Open:* encoding the templates in `Kernel/Templates.v`, by the thread that asked for them. The (CYL-ind) side condition for gap marks (§5), by the owner of §3.9, after the check.
