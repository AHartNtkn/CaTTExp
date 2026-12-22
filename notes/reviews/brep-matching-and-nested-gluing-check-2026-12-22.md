# Check of three sketches in the gluing: BREP's matching cell, marks on based sorts, nested sources

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `kernel-soundness.md` §36.2, the follow-up on §34.10 at its end, and §34.11. By argument. Nothing was run; one Agda interface was read (`Binder/BrepCoh.agda`).*

## 0. Verdict

**All three conclusions hold, but §36.2's proof does not prove its claim.** A proof is given in §1. It is shorter than the matching lemma it replaces, because in route (B) the relational cell is a term.

| Sketch | Verdict |
|---|---|
| §36.2, matching ν_σ(c) with β_σ(c) in D | **Claim right after restating it. Proof invalid, replaced (§1).** The rest of BREP's package needs one line in the spec: the cells of (C1)–(C4) are `inv` (§1.4) |
| §34.10 follow-up, `mix` and `ps` on based sorts | **Conclusion right, reason wrong** (§2) |
| §34.11 item 1, nested sources in the gluing | **Holds.** The accessibility argument is replaced, and marked cells are added (§3) |
| §34.11 item 2, Lemma P | **Holds**, by a cleaner argument: Lemma P for the joint signature (§4) |
| §34.11 item 3, `grpd_k` on operations | **Gap in the unmarked gluing.** The test must be relative to the syntactic member. In the marked gluing it is right as written (§5) |

## 1. §36.2

### 1.1 What is wrong

1. **The last step proves nothing.** It says that ν and β differ by a pasting of cells of D, so they are joined by a cell of D. But *any* two parallel cells of D differ by a cell of D, namely β ∘ ν⁻¹. What is needed is a cell ν ≅ β one dimension up. Parallel `inv` cells need not have one: over (X, b, l : b ⇒ b `inv`) the cells l and 1_b are both in D, and nothing joins them.
2. **The claim is not well typed.** ν_σ(c) starts at π_σ ∘ c[μΔ] and β_σ(c) at π_σ ∘ Λc. They can be compared only after a transport c[μΔ] ≅ Λc. The transport must not depend on σ, or it cannot be absorbed in the choice of Λc.
3. **Two cells are called κ.** In the matching lemma, κ is the relational cell of the *body* at the variable model, a cell over Γ, Δ. Piece 1 is instead κ_W, which compares W with its constant interpretation. That is a cell over Γ and not a cell of bodies, so "Λκ" has no meaning for it. The κ that is needed is in D by (B2), not by (B3).
4. **B.1 is cited the wrong way round.** Proposition B.1 derives INIT from BREP. β_σ(c) is a primitive cell of the rule and is not a pasting of anything. Its link with ν can only come from BREP's higher clauses: β on cells, and (C1).
5. In piece 3, η is taken "at σ". It is η_f for f : W → ∀Δ.X, and σ does not occur in it. That is what makes the transport independent of σ.

### 1.2 The statement

Take Φ = X. Put L := ∀Δ.X and f := c[μΔ] : W → L. Write π_X for the leg at the variable model and Gr(–) for graph points. Let ν_σ(c) : π_σ ∘ f ≅ c[σ] be route (B)'s cell: the leg cells of c^Λ at Gr(rec_σ), conjugated by κ_W and by the comparison κ_γ for Γ (§32.1).

**Proposition.** There are a cell θ_c : Λc ≅ f in D, over Γ, and for every σ a cell in D

  ψ_σ : β_σ(c) ≅ ν_σ(c) ∘ (π_σ · θ_c).

They commute strictly with substitution, and ψ_σ = ψ[σ] for one term ψ over Γ, Δ.

### 1.3 Proof

1. *κ.* Let κ := ν(c) at the variable model, that is, c^Λ at Gr(π_X), a term over Γ, Δ. So κ : π_X ∘ f ⇒ c. It is `inv`, bare or by evidence: Gr(π_X) is evidenced by (B5), transition cells of terms are in D by (B2), and κ_W, κ_γ are in D by (B3).
2. *κ[σ] = ν_σ(c), literally.* The translation is uniform in the variables, so it commutes strictly with substitution (§32.1), and Gr(π_X)[σ] = Gr(π_σ), because legs, β cells and cone cells are formers applied to the model. κ_W and κ_γ are over Γ, so σ does not touch them. (The second reading's §3.2 compared two interpretations by induction on c. That is not needed here, because ν is syntactic.)
3. *Λκ* : Λ(π_X ∘ f) ⇒ Λc is `inv` by (LAM-inv), whose premise accepts evidence. Put θ_c := η_f ∘ (Λκ)⁻¹.
4. *β at the cell body κ* is a cell β_X(c) ∘ (π_X · Λκ) ≅ κ ∘ β_X(π_X ∘ f). It is `inv` by the head-mark clause.
5. *The β–η triangle* is a cell β_X(π_X ∘ f) ≅ π_X · η_f. It is `inv`, see §1.4, where it is also shown how to avoid it.
6. Pasting 4 and 5 and cancelling Λκ against its inverse, with (DES)'s cells, gives ψ : β_X(c) ≅ κ ∘ (π_X · θ_c). It is a composite of `inv` cells with whiskers, so it is in D by (OP-inv).
7. Put ψ_σ := ψ[σ]. Then β_X(c)[σ] = β_σ(c), and (π_X · θ_c)[σ] = π_σ · θ_c, since θ_c is over Γ. ∎

Three extensions:
- *Φ ≠ X.* As in the second reading, §3.3: q := Λ(Φ(π_X)) : Φ(μΔ) → ∀Δ.Φ, with β cell ρ; take f := q ∘ c[μΔ] and κ′ := κ ∘ (ρ · c[μΔ]). q is an equivalence *in D*. Its inverse is the leg g at the generic model. g ∘ q ≅ Φ(π_{η_L}) ≅ 1 by β and the cell π_{η_L} ≅ 1. q ∘ g ≅ 1 by naturality of Λ, the cone rule under Λ, and η. All of these are marked.
- *Higher bodies.* The same with W ⊗ Dᵏ for W, relative to the boundary, by (C4).
- *Other cube shapes.* Gl^J needs the match at every J-model. That is the translation ψ^J, which is in D by (B2). Its ν is c^{Λ×J}, with the span of the graph translated first, so §14.2's J × Λ should be read in that order.

*Order of construction.* There is no circle. κ, θ_c and ψ are terms and need only route (B). The glued Λc is then c(μ_Gl) transported along θ_c. This is a path of D, so the marked gluing allows it. The glued β is the glued ν, corrected by ψ.

The other cells of the package (η, natW, cone) must be matched too. The second reading's §3.4 does this from the naturality of natW, the triangle and the uniqueness of model cells. Every cell it uses is one of those in §1.4 or a J2 cell, so these matches are in D as well.

### 1.4 The marks this needs

Step 5, and the matches for η, natW and cone, use the coherence cells of (C1)–(C4) with their marks. Spec §9.3 gave marks to β, η and cone only. The Agda interface already has the general form: `tri`, `natW`, its laws N1–N5, `coneY` and the others are covered by `cohInv?`, which marks every comparison and law. The clause is sound, since in 𝒱 all these cells are invertible. **I added the line to the spec.** 

*Step 5 without the triangle.* Put g := Λ(π_X ∘ f) and t_h := (π_X · η_h) ∘ β_X(π_X ∘ h)⁻¹ for h = f, g. These are automorphisms of π_X ∘ h in D. Let α := β_X(π_X ∘ f), a cell π_X ∘ g ⇒ π_X ∘ f, and α′ := t_f⁻¹ ∘ α ∘ t_g. Put η′ := η_f ∘ Λα′ ∘ η_g⁻¹ : g ⇒ f. β on cells at α′ gives π_X · η′ ≅ t_f ∘ α′ ∘ t_g⁻¹ ≅ α. So η′ satisfies the triangle, and it is in D. The proposition therefore needs only β, η, Λ on cells and β on cells, all of which were already marked. The other cells of the package do need the new line.

Route (B) must translate these heads too. Proposition B.4 lists β, η and cone, "the same rules at the apex". For the coherence cells the clause is the same, over the span-model context, but B.4 does not say so.

### 1.5 Attempts to break it

- *A loop in W or L.* Changing β_σ(c) by an automorphism that is natural in σ amounts to changing Λc by an automorphism over Γ. θ_c absorbs exactly that, so it gives no counterexample.
- *An automorphism that depends on σ,* for example l_σ for the body b in the signature of the loop. It is an instance of a cell α : c ⇒ c over Γ, Δ. By β on cells, π_σ · Λα is conjugate to α[σ]. So replacing β_σ(c) by α[σ] ∘ β_σ(c) amounts to changing θ_c by Λα, which is again over Γ. It is absorbed as well.
- *β without β on cells.* This is where the claim would break. β could then be changed at one body and not at the bodies isomorphic to it, and nothing would relate it to ν. A kernel with β on maps only does not support the claim.
- *A body with an inner binder.* Its translation uses BREP's rules over the span-model context and not the matching, so no induction on c is hidden in step 1.
- *Tower-only cells.* None enter: each cell above is a term with a derived mark.

**What remains for BREP-β:** the marked gluing itself, and route (B) for the formers that §36.2 lists.

## 2. The §34.10 follow-up

"Both conditions are replete, so they are closed under limits" is not a valid step. Repleteness is invariance under equivalence. The class of objects with at most one connected component is replete in spaces and is not closed under pullbacks. "Contain the identities" is also not the condition that is needed.

*The argument.* It is (M1) of `signatures-by-construction-2026-12-22.md` §1, in the slice.
- The mark says that the entry factors through an epimorphism i_S : S₁ → S₂, natural in S: the tensor to the product in the marked gap for `mix`, and the localisation at the mixed cells for `ps`. So the displayed mark is a property, and limits of displayed algebras inherit it, provided the terminal one has it.
- *The terminal one has it.* Its carriers are U = GM ×_{GB} P_B, and T′(U) ≃ G(T M) ×_{G(T♭)} T♭′(P_B).
  - The second component is the displayed base part. It carries the mark because the base part is marked by a derivation, and the gluing interprets derivations.
  - The first is G(d_M) after S′(U) → G(S M). For `ps`, a mixed cell of S′(U) goes to a closed mixed cell of S M, and d_M sends it to a derivably `inv` cell, by (PS-fac). For `mix`, C1′ gives a term on the product, and G preserves products, so G(d_M) after the comparison ⊗G → G⊗ factors through ⊗ → ×.
  - The two factorisations agree over G(T♭), because i_S is an epimorphism.

`conj` is not needed for this. It is one of the ways in which the derivation of the base part may be given.

## 3. §34.11 item 1

The definition is right: S′(U) is the initial displayed Δ′-algebra over μΔ′(M), with parameters U. It comes with a map to G(S M), where S M = μΔ′(M). "Mapped into 𝒱/GM's source slot" should say that.

- *Functoriality in U.* U → U′ over GM restricts algebras by precomposition with S″(U) → S″(U′), entry by entry. At a cell entry the boundary is natural by the previous entries (`nested-signatures-check-2026-12-22.md` §1).
- *Change of base.* §34.7 also needs S′_{M₀}(f*U) → S′_M(U) over G(S f), for f : M₀ → M. It is displayed recursion for Δ′ over μΔ′(f), into the restriction along f. The sketch omits it.
- *Accessibility.* "Filtered colimits commute with initial algebras" holds only for finitary signatures. In general use (PAR)'s own argument: displayed (Δ, Δ′)-algebras project to displayed Δ-algebras by a cartesian fibration, and U ↦ (U, S′(U)) is a left adjoint. So S′ is a left adjoint followed by an accessible carrier functor.
- *Marks.* An *operation* with a nested source cannot be marked `inv` or `grpd_k`. A *cell* with a nested source can be `inv` or `ps`, and a multimap with a nested source can be `mix`. These are (M1) marks. They need only that S′ is a functor with a map to G(S M), so §2's argument covers them.

## 4. §34.11 item 2

The conclusion is right. "The laws come from uniqueness" leaves out why the graph is a model of Δ′ at all. A direct argument:

1. μΔ′(h) : μΔ′(σ) → μΔ′(τ) is by construction a strong morphism over h. So (h, μΔ′(h)) is a strong morphism of models of the joint signature (Δ_{<i}, Δ′), where Δ_{<i} are the entries of Δ before the one being treated.
2. By induction on the nesting depth, and along the telescope, Lemma P holds for that signature. So Gr(h, μΔ′(h)) is a span model of it. Boundaries of cell entries are natural by Theorem R, applied to subterms.
3. `rec` in the span category gives S(Gr h) → Gr(S h) over the ends. That is the comparison. Its leg cells are J1's and J2's, hence in D.
4. An operation d of Δ with source S then acts on Gr h by this comparison followed by h's structure cell at d.

In 𝒱 the comparison is an equivalence, because on these spans the initial algebra is computed pointwise. Lemma P does not need that. (PW) is not used.

## 5. §34.11 item 3

**The problem.** The sketch asks that the 𝒱-component of p be right orthogonal to Dᵐ → Dᵐ⁻¹, m ≥ k. For the existence step the terminal displayed algebra must satisfy this, and there the 𝒱-component is G(p_M). The rule for p_M reads: u is `inv` as soon as u ▹ p is *derivably* `inv`. If u ▹ p is invertible in 𝓕̂ only by an infinite tower, the rule says nothing about u. So G(p_M) need not be right orthogonal. This is the obstruction of §35.1 again. I have no explicit u.

**Repair.** Ask it relative to the syntactic member: the map

  S′(U) → G(S M) ×_{G(T M)} T′(U)

is right orthogonal to Dᵐ → Dᵐ⁻¹ for m ≥ k.
- *Terminal algebra.* For unbased sorts the map is an equivalence. For based sorts it is a pullback of the same map for the displayed base part.
- *Limits.* Right orthogonal maps are closed under limits of arrows, and S′ and T′ preserve limits in the slice, as S and T are `lim`.
- *It gives the rule.* Let u be a glued cell of level ≥ k with u ▹ p `inv`. Its syntactic member is `inv` by the rule. So its image in the pullback is invertible, and orthogonality gives that u is.
- *Closure rules.* An `inv` p satisfies it. Composites do, by pasting pullbacks. If S is `grpd_k`, then S′(U) → G(S M) reflects invertibility at these levels, hence so does the map to the pullback.

The same reading is needed for a `grpd_k` mark on a based sort in §34.10, third bullet: test X′ → GX ×_{GB} P_B and not X′ → P_B. The terminal algebra there satisfies it trivially.

In the marked gluing (§35.3) the original test is also right, because only derivably `inv` cells are equivalences there, and so G(p_M) is right orthogonal by the rule itself.

## 6. Open items

| Item | Owner |
|---|---|
| Fold §§1–5 into the text of `kernel-soundness.md`; state in route (B) that the (C1)–(C4) heads translate (§1.4) | "Prove the whole kernel sound" |
| The marked gluing (§35.3), where §1 is used | with the researchers; "Prove the whole kernel sound" |
