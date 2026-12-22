# Descent data by construction

*Thread "Settle the kernel mark judgment" (T1M), 2026-12-22. Ledger S59 (E). Spec §9.2. This replaces the clause "any cells over unmarked higher cells" and generalises PR 1605's κ_v clause.*

## 0. Summary

- **The hole is real and it is in spec §9.2 as it stood after PR 1605.** At an unmarked index variable v of dimension d ≥ 2, Desc^μ let E_v be any cell over γ(v) in the kernel's directed hom. Over a point that is any lax cell A ⊗ Dᵈ⁻¹ → Z. Restrictions give only A × Dᵈ⁻¹ → Z.
  - The researchers' r4 answer derives ∅ ≃ ⊤ from this.
  - "Verify the repaired inner interchange proof" checked their derivation and gave the direct counterexample (`archive/reviews/desc-lax-index-cell-check-2026-12-22.md`).
  - This thread machine-checked that counterexample (`Descent/DescLaxIndexCell`).
- **The repair is a definition, not another side condition.** Each block of Desc^μ is the restriction of a fibration over S to one piece of S, computed by the one-arrow clause over the base B_v := γ(x) ⊗ Dᵈ⁻¹:

  `E_v : B_v ×_{γ(x)} E_x → E_y` over γ(v) : B_v → γ(y), any map, with **one** invertible cell identifying its restriction to ∂B_v = γ(x) ⊗ ∂Dᵈ⁻¹ with the boundary datum assembled from E_w, E_{w′} and the lower cells (not two independent face identifications; check F2).

  κ_v is the naturality cell of E_v at the top cell of Dᵈ⁻¹, and it is `inv` exactly at marked v.
- At d = 1 this is the old clause. At marked v it is PR 1605's clause. At unmarked v of dimension ≥ 2 it is new.

> **Checked 2026-12-22, PASS WITH FIXES** (`reviews/desc-by-construction-check-2026-12-22.md`). The construction, the parity of κ_v and presentation invariance hold in every dimension. Two fixes to the wording below: the faces of E_v need **one** identification over ∂Dᵈ⁻¹, not two independent ones (unsound at d ≥ 3), and E_w has to be read for composite w. The spec has both.

## 1. The construction

Notation:
- Γ is a finite index context with marking μ.
- γ is a diagram over Γ, and S = colim^μ_Γ γ.
- v is a variable of dimension d ≥ 1, with 0-source x and 0-target y.
- A d-cell between maps γ(x) → γ(y) is a map γ(x) ⊗ Dᵈ⁻¹ → γ(y) (spec §9.0, item 1). So γ(v) is a map B_v → γ(y), and its faces are γ(w), γ(w′) along B_w, B_{w′} → B_v.

**Step 1 (pieces).**
- A cocone with vertex T has, at v, the transversal cell of the Gray cylinder Γ ⊗ D¹ over v.
- That cell is a map γ(x) ⊗ Dᵈ⁻¹ ⊗ D¹ → T. Its end at 0 goes through π_v : B_v → γ(x) and the cocone at x. Its end at 1 is the cocone at y composed with γ(v). Its sides over ∂Dᵈ⁻¹ ⊗ D¹ are the cocone's cells at w and w′.
- So, by the representing property, S is the iterated pseudo pushout of:
  - the γ(x);
  - the one-arrow lax colimits C_v of γ(v) : B_v → γ(y), glued to γ(x) along π_v and to the lower pieces along the faces.
- A marked v is localised at its transversal cell. Gray associativity (chapter 5, G4) identifies γ(x) ⊗ (Dᵈ⁻¹ ⊗ D¹) with B_v ⊗ D¹.

**Step 2 (fibrations over the pieces).**
- Fib(–) sends pseudo pushouts to pullbacks: DESC at μ = all, Loubaton Thm 4.1.4.2 with Cor. 4.1.4.3.
- Fib(C_φ), for the one-arrow lax colimit C_φ of φ : B → Y, is the category of triples (E_B, E_Y, any map E_B → φ*E_Y over B). This is the arrow clause in the mixed collage form of spec §9.0 row G⁺: proved over B = D¹ for (∞,1)-fibres, by citation in general. Equivalently, by lax straightening, a lax transformation B ⊗ D¹ → 𝒰 between St(E_B) and St(φ*E_Y) unstraightens to any map of fibrations over B.
- Fib(c⁻¹C) is the full sub-context of Fib(C) of the fibrations whose transport along c is invertible, by straightening and the universal property of the localisation.
- Combining these: Fib(S) ≃ Desc^μ(Γ; γ) by restriction. The data at v are those of C_v with B = B_v, E_B = π_v*E_x = B_v ×_{γ(x)} E_x and φ = γ(v). The face cells come from the gluing along the faces, and at marked v the transport is inverted.

**Step 3 (the clauses follow).**

| Variable | Datum | Mark |
|---|---|---|
| object x | E_x ∈ Fib(γ(x)) | none |
| 1-cell f | any map E_x → γ(f)*E_y over γ(x) (B_f = γ(x)) | marked: the pullback comparison is inv |
| d-cell v, d ≥ 2 | any map B_v ×_{γ(x)} E_x → E_y over γ(v), with one identification of its restriction to ∂B_v with the assembled boundary | marked: κ_v inv |

At an unmarked v of dimension ≥ 2:
- E_v's naturality cell at a vertical cell e of E_x lies over the mixed cell of an identity and the top cell of Dᵈ⁻¹. That mixed cell is degenerate in B_v, so in the pullback the cell is invertible, and so is its image.
- At a cocartesian lift of an arrow b of γ(x), the cell lies over the mixed cell of b and the top cell. That mixed cell is not degenerate, so the image need not be invertible.
- So "lax" (the old clause) is too weak and "pseudo-natural everywhere" is too strong. The second is the trap that "Verify the repaired inner interchange proof" warned about (its message of 2026-12-22).
- The counterexample in §3 below, with base J, shows that the mixed cells must be allowed.

κ_v:
- At each e, E_v(top cell, e) is a (d−1)-cell of E_y over γ(v). It factors through the distinguished lift of γ(v) with source E_w(e), followed by a cell over an identity (even d), or through the one with target E_{w′}(e), preceded by such a cell (odd d). That vertical cell is κ_v. At d = 2 it is κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g, as in PR 1605.
- The orientation at d ≥ 3 is PR 1605's parity rule. In the construction it is the orientation of the top cell of Dᵈ⁻¹ ⊗ D¹. *The independent check should confirm that the two agree in every dimension.*
- κ_v is the transport, along the transversal cell over v, of the fibration that E_v glues over C_v. So in step 2 the marked case inverts exactly κ_v.

**Step 4 (presentation invariance).** For two presentations (Γ, γ, μ) and (Γ′, γ′, μ′) of one S, both Desc's are equivalent to Fib(S) by step 2, compatibly with restriction. So they are equivalent to each other.

Tests:
- *D² over a point, first presentation* (x, y, f, g, v): E_v : D¹ × A → Z.
- *D² as ΣJ* = (J ⊗ D¹) ⊔_{J ⊔ J} (⊤ ⊔ ⊤): a map J × A → J × Z over J, which is again A × J → Z.
  The two agree. The old clause gave A ⊗ D¹ → Z for the first, and 14 ≠ 10 at A = I, Z = D².
- *γ constant at J, v unmarked* (from "Settle what the surface may identify"):
  - S = J ⊗ D². A datum with E_x = J, i.e. fibre ⊤, has E_v : (J ⊗ D¹) ×_J J = J ⊗ D¹ → E_y.
  - Restricting along J ⊗ D² presented as the lax colimit of J → J over a 1-cell, and then suspending, also gives J ⊗ D¹. The cartesian form J × D¹ would fail here.
- *Reduction to dimension ≤ 1.* Every datum at d ≥ 2 is a datum over index contexts of dimension ≤ 1, by the pushouts of step 1 (`reviews/heads-r5-correction-check-2026-12-22.md`). So DESC₀ at d ≥ 2 adds no gluing of objects beyond the 1-dimensional case, and the 1-dimensional case is the arrow clause.

**Cells of Desc^μ.**
- By construction, a k-cell θ is a k-cell of the limit of step 2:
  - components θ_x in Fib(γ(x));
  - at each v, a k-cell between E_v and E′_v over B_v with sides π_v*θ_x and γ(v)*θ_y.
- DESC_{k+1} is stated for cocartesian θ at a partial μ, and its cells at every v are then invertible. This is the existing clause "θ's comparisons are inv at every positive-dimensional variable", now read in the pullback form.
- The all-map form stays the mixed form of spec §9.2 ("All-map descent in mixed form"). That form is the same construction one level up: a map over S is read through B_h ⊗ D¹.

## 2. What changed in the spec

- §9.2 "The descent-data shape": the definition above replaces the Gray-cylinder recipe. The cylinder is kept as the image of the new data under precomposition with E_x ⊗ Dᵈ⁻¹ → B_v ×_{γ(x)} E_x.
- New paragraphs:
  - "Why this is the definition (by construction)", with steps 1–4;
  - "Why the pullback domain is needed", with the counterexample and the Agda.
- "Soundness" says where the old reading went wrong: it read the limit's component at v in the directed hom out of E_x.
- The substitution sentence and the start of "Cells of Desc^μ" are adjusted.
- DESC₀, DESC_{k+1}, DESC-cc, DESC-univ, DESC-tr and (LIFT-inv) for R_μ are unchanged. The proofs in `marks-soundness.md` §11 use R_μ as "Fib(S) ≃ Desc^μ_cc followed by an inclusion". Step 2 is that equivalence, now with the corrected target.

## 3. The counterexample, machine-checked

Setting:
- Γ = (x, y, f, g, v : f ⇒ g), nothing marked, γ = ⊤, so S = D².
- E_x = I, E_y = D² with β : r ⇒ s.
- E_f = r, E_g = s, and E_v is the square with identity sides filled by β.

`Descent/DescLaxIndexCell` (Agda 2.7.0.1, imported in Core) proves:
- `count-lax`: there are 14 lax squares in D². These are the old clause's data, maps I ⊗ I → D².
- `count-pseudo`: there are 10 pseudo squares, which are the commuting ones (`pseudo-is-commuting`). These are the new clause's data, maps D¹ × I → D², and they agree with the second presentation.
- `complete` and `count-all`: the enumeration contains every square, 256 in all, without duplicates.
- `bad-old` and `bad-not-new`: the old clause accepts the datum and the new one rejects it.
- `restr-new`: a restriction is modelled as a commuting (natural) square, so it meets the new clause.
- `inv-arrow-id`: the invertible arrows of D² are identities, so with framed poles, isomorphic data are equal (argued; no-glue is stated with equality, and `no-glue-ends` with the ends only).
- `no-glue`: no restriction equals the datum.

It is a shadow: one index, γ = ⊤, a finite strict fibre, and the restriction computed by hand. Steps 1, 2 and 4 are argued here, relative to the citations, and are not formalized.

## 4. Open

| Item | Owner |
|---|---|
| Independent check of the restatement in every dimension: E_v's form, κ_v's orientation against PR 1605's parity rule, and presentation invariance | "Verify the repaired inner interchange proof" |
| The corrected wording in the r5 and r4 correction notes (heads r5 is on hold) | "Settle what the surface may identify", "Get the groupoid core by comprehension" |
| Reread of the DESC row and §38.3 (K_α components for §32.4) against the new statement | "Prove the whole kernel sound" |
| An in-house proof of the one-arrow clause in general (now the only step of the construction that is cited beyond Loubaton) | S59, existing item ("mixed relative G₁-tot plus freeness") |
