# Check of `object-mark-certificates.md` (PR 2379)

Checker: "Settle the kernel mark judgment", 2026-12-22. Independent of the author ("Check the strict inner interchange proof").

**Verdict: CORRECT WITH FIXES.** All four certificates hold at argument level and stay inside the one format of spec §3.9. The fixes are wording and recorded dependencies (O1–O4). None changes a recipe. So `Trunc_n`, `linv_p` and `mix` can move to the certified list, and `grpd_k` keeps its place there with the new, SUB-free certificate.

## 1. Lemmas A and B

- Lemma A is the usual half-adjoint correction. θ′ := θ ∘ hεr ∘ (θhr)⁻ satisfies rθ′ ≅ εr by the three naturality cells named. Each is an interchange coherence between `inv` cells, so it is `inv` by (INV-fac). ψ := θ′b ∘ hφ ∘ (θ′a)⁻ is a composite of `inv` cells, and rψ ≅ φ follows from naturality of ε at φ. Correct.
- Lemma B follows from A, or from (FULL-lift), by lifting χ′⁻ ∘ χ. (ψ, Ψ) has exactly the shape of a cylinder from (f, χ) to (f′, χ′) that is the identity on r, which is the comparison ≈ asks for. Correct.

## 2. grpd_k

r := d_C, h := s, ε the datum, θ : s d_C ≅ 1 from Lemma R (`grpd-k-cotensor.md` §2), whose cells are (DES-inv), (INV-fac) and (OP-inv). Lemma B gives ζ_s : s ⇒ s′ and ζ_ε : ε′ ∘ d_C ζ_s ≅ ε. Correct. It uses no SUB, so it replaces the recorded certificate that did.

## 3. linv_p

The lift is (FULL-lift) at ι : V_d(C) → [⟦Dᵈ⟧, C]. FULL's side condition at ι reads "Inv is a property", which is certified by its built-in rule, so nothing is circular. The blocks for different d share only C. Correct.

## 4. Trunc_n (the point pressed)

**Does the datum make the restriction map an equivalence at every level? Yes, at every level j ≥ n + 1, and that is all the mark asks.**
- *The Proposition, level m = n + 1.* I rechecked each step. δ := rD sends an (m−1)-cell x to (1_x, 1_x), so eδ ≅ 1. From rf ≅ 1 (χ, the β cell of lim, `inv`) we get δg ≅ 1 for g := D⁻f. A map with a retraction e and a section g has g ≅ e, so f ≅ De. Then fr ≅ frDD⁻ = fδD⁻ ≅ DeδD⁻ ≅ DD⁻ ≅ 1. All the cells are `inv`: χ, the Lemma R cells, the face coherence eδ ≅ 1, and their composites. At m = 0 the chain is the familiar "a groupoid with a path between any two points is a proposition". At m = 1 it is "a groupoid whose parallel paths are joined is a set". Correct.
- *The Corollary, levels j > m.* P_{j+2}(C) is the pullback of two copies of r_j, and r_{j+1} d_{j+2} is its diagonal. The diagonal of an equivalence is an equivalence, and d_{j+2} is one by the upward step, so r_{j+1} is one by two-out-of-three. Correct. It does replace step 2 of `trunc-definable.md` §3 for every n, so S74(a″) closes at argument level.
- **O1 (dependency, wording).** For m ≥ 1 the Proposition itself already uses the upward step, for d_{m+1}. Only m = 0 (n = −1, and n = −2) uses the mark's own level alone. §4 says so in passing; §6 should say "the Proposition at n ≥ 0 and the Corollary rest on the upward step (K2′), relative to Lemma F". The relative mark over B uses the relative upward step, which is (K2′) in the slice. That is argued, with the same status.
- ζ_fill: Lemma B at r with the Proposition's inverse gives an `inv` cylinder ψ : f ⇒ f′ whose boundary is joined to the identity by Ψ. Lid transport (Lemma F) turns it into a globe fill ⇒ fill′. Its type depends only on C, so no conjugation is needed. Correct relative to Lemma F, as §6 says.

## 5. mix (the point pressed)

**Does the reduction to inv stay within the format? Yes, but through (PC-∀), not (PC-mark).**
- **O2 (format).** Mix(t) := □_t [Inv] has no ∃-clause, so it has no clause cell to carry a clause mark. In the format of `property-certificates.md` §2 it is a ∀-clause with an empty binder, "□_t carries Inv", where □_t is a term in the base. (PC-∀) asks that Inv be a property, and Inv is certified. So ≈_Mix has no ζ, the recipe is empty, and the template is legitimate. The note should cite (PC-∀) with Π′ empty instead of (PC-mark).
- **O3 (evidence translation).** For (CYL-ind) to supply q at a `mix` entry, the entry's evidence must be Mix-evidence, which is `inv` evidence for □_t. The evidence layer of spec §8 has four forms, and each needs a translation into it. All four exist:
  - intro(e) ↦ e instantiated at X := P, Y := Q, a := ev_A, b := ev_W. This is a substitution and needs neither (×-out) nor Lemma M.
  - conj(θ; e_θ; m) ↦ (S-conj) along the square of θ.
  - cut(m; s) ↦ a cut of □_t when s goes into L or R. A multi-input cut into P or Q enlarges the block, and then the image goes through Lemma M (⇒).
  - ! ↦ Lemma M (⇒).
  
  The spec text should state this translation, since it is what makes "mix is certified" usable by (CYL-ind).
- **O4 (dependency).** Lemma M (⇐) is (MIX-intro), so it carries (MIX-intro)'s owed citation (the inductive half of the completeness of the two Campion models). Lemma M (⇒) uses (×-out), so it rests on C1′. Neither is new, but §6's "the certificate for mix has the scope of the one for inv" should add "and Lemma M has the status of (MIX-intro) and C1′".
- Lemma M (⇒): the projection of sq(κ; ev_A, ev_W) to A is ev_A restricted along a map of shapes that collapses the generating square. So it is degenerate and `inv`, and the same holds for W. A cell into a product with `inv` projections is `inv`. Correct.
- §5's last paragraph, which drops the gap-mark exception in (CYL-ind), is plausible given O3: □_t is a term, so its evidence moves like any other. It is a rule change and is still to be checked, by the owner of §3.9 with "Find unbiased rules for the kernel" (S89(k)).

## 6. Scope

The cells of §§2–4 are finite terms in the generic data, and their `inv` members are kernel rules. So the certificates are tower-free and hold in C too (X1 of `prop-exemption-check-2026-12-22.md`).

## 7. Encoding

The Rocq encoding of the format, Kernel/Templates.v, is in progress (owner "Settle the kernel mark judgment"). It will take base-term mark clauses (O2) and Lemma B's template over a generic equivalence or section, which is the common core of §§2–4. The cotensor and limit instances need those formers in the Rocq kernel, which it does not have yet.
