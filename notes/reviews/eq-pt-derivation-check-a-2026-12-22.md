# Check of the derivation of (EQ-pt) from the other rules (first of two independent checks)

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. Checked: `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md` (caec206f), called "the note", against spec §§3.3, 3.9, 6.8–6.10, 8.1 and 9.2 on main. Ledger S90. By hand, argument level. A second check is being made by "Check the strict inner interchange proof". The two have not been compared.*

**Verdict: CORRECT, with precisions E1–E7.** For arbitrary W, a fully faithful v : J → W through which a generic point lifts is invertible, by the remaining rules. I found no use of (EQ-pt), of (INV-pt), or of anything derived from them. So (EQ-pt) is a lemma of the kernel without it. E1 and E2 supply two certificates that the note uses and the spec does not list. Neither is a new kind of rule. No step has been written as a kernel term.

## 1. The idea, and why it gets past my own reduction

`eq-pt-derivability.md`, Theorem 1, says that everything (EQ-pt) adds is (CF-1) for v. The note does not prove (CF-1) for v directly. It proves it for m : M := A ×_W J → A, where A lies over the interval I and its fibre over 0 is a groupoid.

- *Setting.* Let α : B × I → A be the universal pseudo arrow from a lifted start x to any target y, and let c : B → I be the colour of y.
- *The cut.* Over c = 1 the target lifts, so α lifts there by full faithfulness. Glue that lift to x along time 0. This gives a map z : B → M with m z ≅ (b ↦ α(b, c(b))).
- *The comparison with y.* It is (b, t) ↦ α(b, max(c(b), t)). At c(b) = 1 it is constant. At c(b) = 0 it is an arrow of the groupoid A₀. So it is invertible at every point, and since it is a map out of a product B × I, that is enough.

So y lifts on all of B, and r_m is invertible.

**Does it work at lax crossing cells and for general B? Yes.**
- B is a limit whose cells of every dimension may be non-invertible, and may go from B₀ to B₁. The only fact about B that is used is formula (4), which I checked for general B (§4 below).
- Take a crossing cell b → b′ of B, with b over 0 and b′ over 1. Then z sends it to x(b) → x(b′) → y(b′). The first arrow is the source component of the cell, which lies in M by the definition of B. The second is the lift over B₁. So the lax crossing cells of A are never lifted from nothing: B contains only those whose source part already lifts.
- α must be pseudo, a map out of B × I. For a map out of B ⊗ I, "invertible at points" would not give "invertible". This is where (CF-1), with its marked cotensor, is the right target.

The lift of k on A₀ is a hypothesis of the note's §3, but the argument never uses it.

## 2. Step by step

| Step | What it uses | Result |
|---|---|---|
| §1.1, a product arrow B × I → Y that is `inv` at a generic point is `inv` | (tr-mark), (tr-lift), (tr-cc) over the identity of ⊤; Y → ⊤ `cocart` | right, with E1 and E2 |
| §1.2, full faithfulness: base change, monic, reflects `inv`, pseudo arrows | (FF) as an equivalence of objects, so with any parameter; (MIX-intro) | right. (FF) alone gives monic. The point premise is not needed for that |
| §1.2, lifts over a groupoid parameter | (G-abs) at k = 0, for U ×_W J → U | right |
| §1.3, tests at the two ends of I | FULL at points of I; marks at points only | right. The clause of FULL at maps, which would need (INV-pt), is not used |
| §2, detection | (GLB-Σ) in (MIX-intro); §1.1; lax DESC₀; DESC₁ | right (§3 below) |
| §3, (SEG) | §1, formula (4) | right (§1 above) |
| §4, any W by suspension | DESC₀ over ΣW, (tr-map), formulas (2), (3), (G-abs) | right, with E5 and E6 |
| §5, formulas (2)–(4) | cartesian DESC over I, (tr-lift) at v = −, FULL at points, §1.1 | right (§4 below), with E1 |

## 3. Detection (the note's §2)

Let m : M → A be fully faithful and cocartesian, with point lifts, and P := (A ⊗ I) ⊔_{M ⊗ I} M.
- *The mixed test.* With (GLB-Σ) the left parameter is U or U ⊗ ΣC, with U a groupoid and C arbitrary. A map U ⊗ ΣC → A lifts: its poles lift over U, and it is a cylinder on U ⊗ C with collapsed ends, so (FF) with parameter U ⊗ C applies. Then a map X ⊗ I → A lifts by (FF) again. Over M the second interval is collapsed, so the generating 2-cell of the tested square is degenerate. So A ⊗ I → P factors through A × I.
- *Points.* At a generic point of A the arrow is the collapsed one. By §1.1 the two inclusions a₀, a₁ : A → P are joined by an `inv` cell.
- *Gluing.* Over A ⊗ I take the fibrations m and 1_A with transition m. Over M ⊗ I this is the constant family on 1_M, because M ×_A M → M is an equivalence (m is monic). So it glues over P. Pulling back along a₀ ≅ a₁ gives m ≅ 1_A over A.

This is independent of the detection lemma that my Theorem 1 cites. It uses the lax clause of descent, so it agrees with r6's countable structure, where only pseudo descent holds.

## 4. The interval formulas and the suspension step

- **(2)** Maps B → Y^◁ over I are maps B₁ → Y. Y^◁ is the cartesian family with transition Y → ⊤. Maps from B are preserving maps from the free cartesian family I ↓ c, whose fibres are B and B₁. By DESC₁ such a map is a map B₁ → Y. Right.
- **(3)** (B ⋆ I)₁ ≅ D ⊔_{C×{1}} (C ⋆ I). A lift of h into Y^◁ is a lift of h₁ together with a vertical arrow into its transport, by (tr-lift) at v = −. The vertical arrow object has fibres ⊤ and [I, Y]_⋆, so (2) applies again. Right for ⊗ as well as ×. The ⊗ form is what gives full faithfulness of i in §4.
- **(4)** T_c ≅ B ⊔_{B₁×{0}} (B₁ × I).
  - *By homs, as a semantic check.* From (b, 0) to (b′, 1) the pushout has the coend over B₁ of Hom_B(b, –) and Hom_{B₁}(–, b′). That is Hom_B(b, b′), as in T_c. No condition on B is needed.
  - *The derivation.* T_c is a retract of B × I by t ↦ min(c(b), t). Maps out of it are maps into V := Full(I × [I, Y]^♮; ρ_d f inv) over I. The round trip on V is ρ, `inv` at points by FULL-mark, and `inv` as a family by §1.1. V is cartesian over I, with fibres Y and [I, Y]^♮ and the source as its transition. The lift of f to d is R_d f. The unique factorisation of a : g → f is g ≅ R_d g → R_d f → f, by naturality of ρ_d on a product square. DESC then gives exactly the maps out of the pushout, seam included.
  - The attachment at time 0, which the note asks reviewers to look at, is right. The transition V₁ → V₀ is evaluation at the source.
- **Suspension.** P → ΣW has fibres ⊤ and W and transport 1_W along φ : W ⊗ I → ΣW. E ⊂ P has fibres ⊤ and J.
  - *(CF-1) for E → ΣW.* The target l of a lifted arrow must land in E. That is a lift to J of k : A → W, with A the part of the comma whose target is t, coloured by the **source**.
  - *A₁.* Both ends lie over t. The pole is fully faithful, so A₁ ≅ J and k is v there.
  - *A₀* is the object of pseudo arrows from s to t. It is a groupoid (E6).
  - So (SEG) gives the lift of k. The remaining data restrict along fully faithful maps.
  - *Conclusion.* Transport in E along the lax cell φ is a map a : W → J, and (tr-map) for i : E → P gives v a ≅ 1_W. v is monic, so a v ≅ 1_J.

## 5. Two crossing objects by hand

Let A lie over I with both fibres ⊤ and crossing hom Q, and let J = ΣQ, so M = J. This is the case where my own attempt stopped.
- The points of B are 1_s, the points q of Core(Q), and 1_t, with colours 0, 1, 1.
- u : T_c → M sends (1_s, 0) and (q, 0) to s, and sends (q, 1), (1_t, 0) and (1_t, 1) to t.
- So z sends 1_s to s, and q and 1_t to t. On Hom(1_s, q) = ⊤ it is q. On Hom(q, 1_t) = ⊤ it is the identity of t. On Hom(1_s, 1_t) = Q it is the identity of Q. These respect the composite 1_s → q → 1_t = q.
- *Q = I, the walking arrow.* Core(Q) has two points q₀, q₁, with no arrow between them in B, since squares in B are pseudo. The non-invertible 2-cell between q₀ and q₁ occurs only in Hom(1_s, 1_t), and there z is the identity.
- *Q the walking retraction* (r i = 1, e = i r). Its groupoid of points is again two points, and the same table applies. e acts only in Hom(1_s, 1_t).
- The comparison m z ⇒ y is an identity at all these points.

So r_m is invertible in both cases. In `eq-pt-derivability.md` §2 I left open that the triangles at the points q might fit together differently. They do not, because z restricted to B₁ is built from the lifted arrows.

## 6. Precisions

- **E1 (a certificate the spec does not list).** The note uses that Y → ⊤ is `cocart`, and that maps to a base whose arrows are invertible relative to a parameter T are `cocart` and `cart` over T: the higher levels of V, Y^◁ and Y → ⊤. Spec §9.2 lists only maps between `grpd_1` objects. `k-core-inputs.md` (Theorem 7, Step 4) already states the case over ⊤. The template is: p : E → X over T, with X relatively `grpd_1` over T.
  - The relative comma (p ↓ X)^♮ is E up to an equivalence, so r^♮ is the source, and ℓ^♮ is the identity arrows.
  - The unit is `inv`. The counit at f is the square from 1 to f given by min, which is a map out of a product, so its naturality cells are `inv`.
  - A cell is distinguished iff it is `inv`, so (CF-wh) is (INV-fac).
  - The hom maps are instances of the dual template, because homs of X are again relatively `grpd_1`, by Lemma G of `former-certificates.md`.
- **E2 (dist for `inv` families).** In §1.1 the naturality cells are `inv` as families, and (tr-cc) wants them to be `dist` at every level. That is the entailment inv ⊑ dist for such fibrations. It is a certificate, because restrictions and naturality cells of an `inv` family are `inv`. The derived (tr-ps) uses the same fact.
- **E3.** "m is an equivalence over its base, so it is `cocart`" needs the template for equivalences: the identity is `cocart` and (S-conj) moves it.
- **E4.** The lift of k on A₀ is not needed in §3.
- **E5.** (tr-map) for i : E → P needs i to carry `cc`. It does: the lifts of E are those of P, so a cell of E is distinguished iff its image is, at every level.
- **E6 (A₀ is a groupoid).** The note cites `collage-rule.md` §8, Lemma 3, which uses no (EQ-pt). A direct argument:
  - Let H := Hom_{ΣW}(s, t), the lax fixed-end hom, and let Q be the pseudo one. Q → H is monic, by (C1′).
  - An arrow of Q, over any parameter X, has an `inv` mixed cell with the generator of I. That cell is the arrow read in H, so the arrow is `inv` in H.
  - So in H it is joined to a degenerate arrow. Since Q → H is monic, the same holds in Q.
- **E7 (scope).** (tr-cc), DESC and (MIX-intro) read `inv` premises, so in C the lemma holds for the kernel without the tower sources, as the rule did. If the evidence for a premise contains a corecursive member, condition F4 of the rule becomes the general guardedness condition on certificates. It should be restated for the lemma.

## 7. Circularity

I went through each cited result.
- *(GLB-Σ)* is primitive in (MIX-intro). *(G-abs)*, FULL, DESC and (FIB-tr) are primitive.
- *Not used:* the inner-gap (OBJ-k) at k ≥ 3 and the k-cores, both of which come from (EQ-pt); FULL's clause at maps; `eq-pt-derivability.md` Theorem 1, which the note proves again.
- *Groupoid parameters* are used at k = 1 only: X ⊗ I ≅ X × I by the source clause of the gap mark, and (OBJ-1).
- `collage-rule.md` §4, Proposition 2 (monic) and §8 (the core) do not use (EQ-pt).

*Test against known structures.* Modules over (ℤ, ≤), where (EQ-pt) fails, have no two-variable ⊗ and no DESC over ΣA (`eq-pt-independence-check-2026-12-22.md` §7). The note uses both. r6's countable structure lacks lax descent, which §§2 and 4 use. So neither contradicts the derivation.

## 8. Consequences, if the second check agrees

- (EQ-pt) leaves the list of rules, with its evidence head eqpt, and becomes a lemma. Everything derived from it stays: (INV-pt), the k-cores T_k, density (D)^k at finite k, (OBJ-k) in inner gaps, invertibility at maps on Full.
- (INV-pt) for a 1-cell with a product mark is already §1.1, a short derivation.
- `kernel-soundness.md`: row 53, the row (EQ-pt) of §46.2, and the (EQ-pt) part of P12 in `theorem-r-proof.md` are no longer needed as cases. The caveat "it may make the kernel stronger" in spec §3.3 goes. So does the disclaimer about "the kernel without (EQ-pt)" in §§50–51.
- r6's main question about (EF) is answered positively from its items 1–8, as the note says. r6's density at unbounded W is not.
- E1's certificate should be listed in spec §9.2 and in `former-certificates.md`.

| Item | Owner |
|---|---|
| Second check | "Check the strict inner interchange proof" |
| E1 and E2 as certificates | this thread |
| Removing the rule from the spec and the sheet, after both checks | the coordinator to assign ("Get the groupoid core by comprehension" wrote the current text) |
| Encoding the derivation in Rocq | the coordinator to assign |
