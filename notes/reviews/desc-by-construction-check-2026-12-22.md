# Check of descent data by construction (PR 1639)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S59 (E). Subject: `notes/desc-by-construction.md`, spec §9.2 from "The descent-data shape" to "Soundness", the new marked cotensor and the triangle cells of Fib(X), and `kernel-soundness.md` §38.10. By argument, relative to the citations the spec names. Two small strict examples in §5 were checked by script.*

## 0. Verdict

**The construction is right in every dimension, over every base, and does not depend on the presentation. The wording of the rule needs three fixes; two of them (F2, F3) are needed for soundness.** F1 and F2 are applied to the spec with this check. F3 was repaired independently by PR 1644 while this check was being written; §5 proves the two claims that repair rests on.

| Question | Verdict |
|---|---|
| (a) S is an iterated pushout of the C_v | **Holds** in every dimension (§1), with composite boundaries (F1) |
| E_v's form | **Right** (§1) |
| Faces of E_v | **F2: unsound as worded at d ≥ 3.** The identifications on the two faces have to agree on their common boundary (§2) |
| (b) κ_v's orientation | **Agrees with PR 1605's parity rule in every dimension** (§3) |
| (c) Independence of the presentation | **Holds,** given steps 1 and 2. J ⊗ D² computed by hand in a presentation by points (§4) |
| Maps and higher cells, mixed markings | **Hold** (§4) |
| Marked cotensor defined by W × ⟦D¹⟧ → E | **Right** (§5) |
| Triangle cells τ_ℓ, τ_r in Fib(X) (PR 1639) | **F3: unsound with both as free data.** PR 1644 keeps τ_ℓ only, and that is **right** (§5) |
| `kernel-soundness.md` §38.10 | **Conclusion right, two reasons wrong** (§6) |

## 1. Step 1: the pieces, and E_v

Work by induction over the variables of Γ, in order of dimension.

- *One cell at a time.* D^{d−1} ⊗ D¹ has one generator of dimension d, and it is its boundary with one d-cell attached. Collapsing D^{d−1} ⊗ {0} to a point sends that boundary to the boundary of a d-cell between the two cocone pastes. So attaching γ(x) ⊗ (D^{d−1} ⊗ D¹) along γ(x) ⊗ ∂(D^{d−1} ⊗ D¹) is the same as attaching γ(x) ⊗ Dᵈ along γ(x) ⊗ ∂Dᵈ, which is what a cocone cell at v adds. Here − ⊗ − preserves pushouts in each variable. This holds for every d ≥ 1 and every γ(x).
- *The gluing.* The overlap is all of γ(x) ⊗ ∂(D^{d−1} ⊗ D¹): the end at 0 through π_v, the end at 1 through γ(v), and the side ∂D^{d−1} ⊗ D¹. The side is **one** object. It is not two independent faces (see F2).
- *Marked v.* Inverting the cocone cell means inverting it as a cell of maps out of γ(x), that is, at the objects of γ(x) and at the mixed cells of every b in γ(x). κ_v is a cell of maps out of E_x, so "κ_v inv" includes its components at cocartesian lifts of b. The two conditions agree.
- *E_v.* The arrow clause over C_v gives any map π_v*E_x → γ(v)*E_y over B_v. The order of the tensor is right: γ(x) ⊗ D^{d−1} ⊗ D¹ is the order W ⊗ D¹ of the lax cocone convention.

**F1 (composite boundaries).** The boundary v : w ⇒ w′ of a variable is in general a pair of *composites*, for example v : f ; g ⇒ h. The definition speaks of E_w as if w were a variable. E_w has to be defined for composites: composition for objects-level composites, and pasting over γ(x) ⊗ P for a pasting shape P, pulled back along the co-composition D^{d−2} → P. All of these are maps of the same pullback form, so nothing else changes.

## 2. F2: the faces must agree on their common boundary

The text asks for "invertible cells identifying its restrictions along B_w, B_{w′} → B_v with E_w and E_{w′}". For d ≥ 3 the two faces meet in the boundary over D^{d−3} ⊔ D^{d−3} (their common 0-source and 0-target in D^{d−1}, and so on). Two independent cells need not agree there.

*Counterexample at d = 3.* Γ is the walking 3-cell (x, y, f, g, α, β : f ⇒ g, v : α ⇛ β), nothing marked, and γ = ⊤, so S = D³.
- E_x = ⊤ and E_y = BG with G = ℤ/2, φ its generator.
- E_f = E_g = the point, E_α = the arrow 1, E_β = the arrow φ.
- E_v : D² → BG is constant at the arrow 1.
- On the face α take the identity. On the face β, an invertible cell from the arrow 1 to the arrow φ, as maps D¹ → BG, is a commuting square. The square with ends 1 and φ will do.

Every clause as worded holds. DESC₀ would give a fibration over D³ whose restriction is isomorphic to this datum. The restriction has a 2-cell between its transports along α and β, so the two are equal arrows of BG. An isomorphism of data changes E_α and E_β by the same pair (a, b) of automorphisms at f and g: 1 ↦ b a⁻¹ and φ ↦ b φ a⁻¹. These are never equal. So the datum is the restriction of nothing.

The fibres here are groupoids. So this is not the old hole, and "groupoid fibres are safe" does not cover it.

*Fix.* Let ∂B_v := γ(x) ⊗ ∂D^{d−1}, and let E_{∂v} : ∂B_v ×_{γ(x)} E_x → E_y be the map assembled from E_w, E_{w′} **and the identifications already given at lower dimension**. (It exists because pulling back along E_x → γ(x) preserves the pseudo pushouts that build ∂D^{d−1}.) Ask for **one** invertible cell E_v|_{∂B_v} ≅ E_{∂v}. At d = 2 the boundary is two points and nothing changes.

## 3. κ_v and the parity rule

*Transport sits where the construction puts it.* With the standard sign convention, which gives maps out of Γ ⊗ D¹ as lax transformations (spec chapter 5), let s be the top cell of D^{d−1} with source s⁻ and target s⁺, and t the cell of D¹. Then

  ∂(s ⊗ t) = (s⁺ − s⁻) ⊗ t + (−1)^{d−1} (s ⊗ 1 − s ⊗ 0).

The end s ⊗ 0 is degenerate in C_v. The end s ⊗ 1 is γ(v), whose transport is γ(v)_!.
- *d even:* γ(v) joins the **source**, so the cell runs from (s⁻ ⊗ t) with γ(v) to s⁺ ⊗ t. At d = 2 this is γ(α)_! ∘ Ē_f ⇒ Ē_g.
- *d odd:* γ(v) joins the **target**: s⁻ ⊗ t to (s⁺ ⊗ t) with γ(v). At d = 3 this is κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f).

In both cases κ_v runs from the w side to the w′ side.

*The lift structure agrees.* A cocartesian fibration has cartesian homs, whose homs are cocartesian again. A k-cell of E_y is lifted at its source for odd k and at its target for even k. E_v on the top cell is a (d−1)-cell of E_y. So the distinguished lift comes first for even d and last for odd d, which is PR 1605's rule. At d = 3 I also expanded it: the cartesian lift of γ(v) at E_β(e) = ℓ_b ; κ_β is ℓ_a ; γ(v)_! ; κ_β, and factoring E_α(e) = ℓ_a ; κ_α through it gives exactly the formula.

So (b) holds for all d.

## 4. Presentation, maps, cells, mixed markings

- *Independence.* Given steps 1 and 2, both sides are Fib(S), compatibly with restriction. So this is formal, relative to the arrow clause over a general base, which stays a citation.
- *J ⊗ D² by hand.* Take E_x = J (fibre ⊤ over each point of J), and E_y the collage of h : Z₀ → Z₁.
  - *Presentation 1:* γ constant at J, v unmarked. E_v is a map J ⊗ D¹ → E_y over J: arrows z₀ → z₀′ in Z₀ and z₁ → z₁′ in Z₁, arrows h z₀ → z₁ and h z₀′ → z₁′, and a **lax** square in Z₁ between them.
  - *Presentation 2:* γ = ⊤ over all cells of J ⊗ D², with its 3-cell j ⊗ v. The 2-cells v₀, v₁ give the two arrows, j ⊗ f and j ⊗ g the two crossing arrows, and j ⊗ v a 2-cell in Z₁ between the two composites. This is the same lax square, not a commuting one.
  - The boundary of j ⊗ v is a pair of composites. So presentation 2 needs F1.
- *Unmarked and marked together.* If v is marked and w unmarked, S drops v and w′, and the pair (E_{w′}, E_v) must be determined by E_w. It is: E_v sends the top cell and its mixed cells to distinguished ones, so it is the extension of E_w by transport, unique up to a contractible choice. This uses κ_v inv also at cocartesian lifts (§1).
- *Maps at a partial μ.* A cocartesian θ with invertible squares at every v, faces included as in F2, is a cone into the arrow category of 𝒰, so it glues.
- *Maps at μ = all.* Any θ over S glues, since base change preserves the colimit and a map out of the total space is a compatible family.
- *Higher cells.* For a parameter K, a cell of Fib(S) of shape K is a cocartesian map into the relative cotensor V_K E′ (the verified lax straightening answer, Response 2, (4)–(6)), and V_K commutes with base change. So this reduces to maps, relative to the boundary of K. The side condition is the mixed test at every distinguished cell, as the spec says.

## 5. The marked cotensor and the triangle cells

- *Marked cotensor.* Its points are all arrows of E and its maps from W are maps W × ⟦D¹⟧ → E, i.e. arrows whose naturality squares are pseudo. (p ↓ X)^♮ as the pseudo pullback E ×_X [⟦D¹⟧, X]^♮ has the matching description. The earlier description, a limit over the constant diagram with the generating cell marked, inverts the arrow itself, so the correction was needed.
- **F3. Two free triangles make DESC₀ unsound** (the text of PR 1639). Over a fixed r, the pairs (τ_ℓ, τ_r) form a torsor under the automorphisms of the identity 2-cell of ℓ^♮, and the swallowtail is an invariant of the pair under isomorphism.
  - Take a fibre A = B²G with G abelian and not trivial. Over a point this group is π₂ of the automorphisms of A at 1, which is G. So the triangles have a class c ∈ G.
  - Let S = ⟦D¹⟧ (one unmarked arrow f, γ = ⊤), E_x = E_y = A and E_f = 1, with class c ≠ 0 at x and 0 at y. Nothing in Desc^μ relates E_f to the triangles.
  - A fibration over S has one class for each connected component of (p ↓ S)^♮. The points (e, 1_x) and (f_!e, 1_y) are connected through (e, f). So its restrictions to x and y have the same class, and the datum is the restriction of nothing.

  This confirms, inside DESC, the concern of `comparison-triangles.md` §5 (b).
- **PR 1644's repair: keep τ_ℓ, derive τ_r. Right, but for a reason special to CF-1.** Write u := r^♮ε^♮ ∘ ηr^♮ : r^♮ → r^♮.
  - *What τ_ℓ gives in general.* u ∘ u ≅ u, by naturality of η and ε and one use of τ_ℓ. So τ_r exists if and only if u is invertible, that is, if and only if r^♮ε^♮ is.
  - *It can fail for a general r.* B has one object with an idempotent e. C has objects b, c, End(b) = {1, e}, Hom(b, c) = {m}, End(c) = {1}. ℓ picks b, r(m) = e, ε_b = 1, ε_c = m. Then η = 1 and εℓ = 1, but rε_c = e ≠ 1, and Hom(ℓ∗, c) has one element while Hom(∗, rc) has two. (Checked by script. The mirror statement also fails: with B = ⊤ and one object with an idempotent t as counit, τ_r holds and τ_ℓ does not.)
  - *It holds for CF-1.* Write ε_f = (a_f, b_f) for the two components at an arrow f, and k := ℓ^♮(e, 1). The connections of ⟦D¹⟧ (both are maps ⟦D¹⟧ × ⟦D¹⟧ → ⟦D¹⟧, so they live in the marked cotensor) give natural squares (1, f) : 1_e → f and (f, 1) : f → 1_{e′}.
    1. *k is invertible.* Up to η, r^♮ sends the square (1, k) : 1 → k to an invertible cell, since pk is invertible. ε_k is invertible by τ_ℓ. So naturality of ε at this square makes (1, k) ∘ ε_1 invertible: a_1 and k b_1 are invertible. The square ε_1 itself says b_1 k ≅ a_1. So k has inverses on both sides, and b_1 is invertible.
    2. *a_f is invertible.* Naturality at (1, f), first component. The first component of ℓ^♮r^♮(1, f) is invertible by η. So a_f is invertible because a_1 is.
    3. *p b_f is invertible.* Naturality at (f, 1), second component, after p, in the same way from b_1.

    r^♮ε_f has the components a_f and p b_f, and a cell of a pseudo pullback is invertible when its components are. So r^♮ε^♮ is invertible, u is an invertible idempotent, and u ≅ 1. Everything is natural in the parameter W. CF-hom has the same form, dualised.
  - *Contractible.* Over a fixed r^♮, (ℓ^♮, η) is a universal arrow, so contractible. Given it, ε corresponds to u, and τ_ℓ to an identification uℓ^♮ ≅ 1. Because r^♮ε^♮ is invertible and u is natural at ε^♮, u is recovered from uℓ^♮: restriction along ℓ^♮ is an equivalence from the self-maps of r^♮ to those of r^♮ℓ^♮. So the pairs (u, uℓ^♮ ≅ 1) form a contractible space, and the example above does not arise.

  So the spec's two sentences, "τ_r is derived" and "half-adjoint data are contractible", are correct as statements about CF-1. They are not facts about adjunctions in general, and the spec says so.
- **Second reading of `comparison-triangles-check-2026-12-22.md` §4 (PR 1647): CORRECT.** That proof was written at the same time as the one above, by another thread, and neither used the other. I checked each step.
  - *Step 1* is naturality of η at η_a and then r applied to θ_a. Cancelling η_a uses that η is `inv`.
  - *Step 2* holds because a map out of (x, 1) in the comma is a source component with a contractible choice of the rest. Naturality of ρ needs only the marked naturality cells of η and ε^♮.
  - *Step 3* uses the two connection squares. They are pseudo, so they are cells of the marked cotensor. A cell of the comma is `inv` when both components are.
  - *Step 4* is right: GF ≅ 1 by τ_ℓ and FG an equivalence make F an equivalence, so FG ≅ 1, and its value at 1 is τ_r.
  - *The counterexample* is the one above up to naming, and *the contractibility argument* agrees with the one above, with "r is a localisation" in place of the inverse formula.
  - *At a parameter W* the identity arrows and connections are maps W × ⟦D¹⟧ (× ⟦D¹⟧) → E, so nothing changes. The dual statement for CF-hom uses the identity arrows of the fibred homs, which exist in the same way.

## 6. `kernel-soundness.md` §38.10

The conclusion holds: §32.4 and §38.3 keep their conclusions, and route (B) needs no mark at an unmarked v. Corrections to the reasons:
- *κ_v is at the top cell of Dᵈ⁻¹,* not on a restriction to ∂.
- *The transport part.* The two points are joined by an inv cell, and ℓ^♮ is a map, so (OP-inv) gives the claim. Pseudo-naturality at vertical cells plays no role, and an inv cell of the pullback need not be vertical. κ_v's mark was not used for this step before either.
- *New lines in (B2).* There are two after all, both at existing kinds of entry: the invertible cell E_v|_{∂B_v} ≅ E_{∂v}, and the triangle cell τ_ℓ. Both are declared marks of the data, so their translations are marked by the clause for declared marks.
- *The triangle cell* is inv because Fib(X) declares it so. The reason given, that ℓ^♮ ⊣ r^♮ is an equivalence at the cones, is not right: ε^♮ is not inv.

## 7. Open

| Item | Owner |
|---|---|
| F2 in the correction notes sent or filed for heads r5, and in cores round 5 | "Settle what the surface may identify", "Get the groupoid core by comprehension" |
| Machine-check the d = 3 example (finite: BG with G = ℤ/2) and the derivation of τ_r (standard 9) | "Settle the kernel mark judgment" |
| §38.10's reasons | "Prove the whole kernel sound" |
| The arrow clause over a general base, in-house | S59, as already listed |
