# Which rules of the kernel are really primitive

*2026-12-23, ledger E32. By "Check the strict inner interchange proof", at the coordinator's request. It takes `spec/kernel-summary.md` as it stands, and assumes the reductions now being read: (LOC-fib) derived, and marks replaced by the type t ≡ u (S101). It builds on `reviews/kernel-smuggling-review-2026-12-22.md` and `kernel-shortcuts.md`. By hand, argument level. **§§2–4 checked** in `reviews/primitive-rules-s2-4-check-2026-12-23.md`: correct, with P1–P3 applied; the last part of §4 (sheaf models) and the first part of §5 are checked in `reviews/primitive-rules-s4-end-s5-check-2026-12-23.md`, with S1–S3 applied. §§5.1–5.4 are checked in `reviews/full-mark-2026-12-23.md` §5, with its precisions applied. §1 and §5.5 are unchecked.*

**New here:**
1. **(GLB) on the left parameter is derivable** (§2), from (tr-lift), (G-abs) and one certificate. If (CONN) is kept, no form of (GLB) is left in the kernel.
2. **(A1) follows from (a′)**, and (a′) from (A1) with (CEN) (§3). So one of the two goes: (a′).
3. **(G-abs) does not follow from the rules without (tr-lift) at general χ:** a model separates them (§4). With that rule the question stays open.

## 1. The list

*The list for the present sheet, clause by clause, is `why-primitive.md` (E34).* *Derivable* means that a derivation is sketched. *Independent* means that a model is named. *Unknown* means neither.

| Rule | Status | Reason, or what is missing |
|---|---|---|
| structural rules, (coh) | the theory | |
| ≡, \|·\|, (ind), (inv), (coh≡) | independent as a group | some primitive notion of invertible cell is needed: `kernel-without-marks.md`, Theorem 2.1 |
| `ps`, gap marks, (MIX-intro) with generic X and Y, (closure), `conj` | definitions, given ≡ | t mix := the square at the universal arrows is invertible. Then (MIX-intro) is a substitution |
| **(GLB)**, left parameter | **derivable** | §2 |
| (GLB), right parameter, or **(CONN)** | one of the two is enough | (GLB) right gives (CONN), `connection-marks.md`. §2 does not dualize, since no duality of the kernel reverses ⊗ |
| BREP | independent | bare CaTT models have no limits. `(BREP-cone)` for Φ not a sort is definitional |
| conditions on positive contexts, on filler tables | conditions, not assumptions | |
| **(G-abs)** | independent of the rules without the row below; otherwise unknown | §4 |
| FULL | unknown, partly reduced | §5 |
| `cocart`, `cart` with (CF-1), (CF-hom), (CF-wh) | definitions | |
| (FIB-coind) | unknown | it replaces every certificate. What is needed is one coinduction principle for `dist` and `cocart` |
| (tr-lift) at every distinguished χ | independent of the three clauses and of transport over ⊤ | `kernel-shortcuts.md` §4. It also fails in the model of §4 below |
| (FIB-tr) with (tr-mark) | independent of (CF-1), (CF-hom), (CF-wh), limits and colimits | modules over (ℤ, ≤), `detection-rules.md` §3. It could move into the definition of `cocart`, at the price of assuming (EQ-pt) |
| (tr-lift) at λ_c | goes with (FIB-tr) | the universal property of the same cell |
| (DESC₀) | independent of BREP | there are models of INIT in which descent fails (smuggling review, §4 there) |
| (DESC_{k+1}) | unknown given (DESC₀), (DESC-univ) | at μ = all it follows from (DESC-univ), for index dimension ≤ 1 (`dj-over-l.md` §9.6) |
| (DESC-univ) | reduced | from (DESC_{k+1}) for all maps, if C2(⟦D¹⟧) is derived in the kernel (`reviews/lemma-l-all-dimensions-check-2026-12-23.md`, P4) |
| rules at v = − | unknown | `kernel-duality.md`. D is a symmetry of the rules, but that a rule at v = − follows from v = + is not known |
| multimaps, planar substitution, (SLOT-coh) | independent | Theorem N of `chapter8-brep.md`: no unary statement gives A\C |
| (SLOT-coh⊗) | removable | with Claim H (S96) |
| **(A1)** | independent, unless (a′) is primitive | §3 |
| (a′) | derivable, from (CEN) and (A1) | `residual-beta-gap.md` §3.4, §3 below |
| (C1′) | unknown | it says that × is a localisation of ⊗. C2 over a point is the same statement. Its first case, W = ⟦D¹⟧, is the smallest open one |

## 2. (GLB) on the left parameter

> **Claim.** Let θ : f ⇒ g be an n-cell between maps W → Z, W arbitrary. Suppose that θ ▹ a is `inv` for a generic a : ⊤ → W, and for a generic a : ΣA → W with A : ⋆ generic. Then θ is `inv`, by evidence.

This gives the left half of (GLB). For t : (A, W′ ▸ Z), take θ := the square of t at the universal arrow of A and a generic arrow of W′, curried on the right, so that it is a family over [I, A] in the last gap. The two premises are X := ⊤ and X := ΣA. No groupoid parameter U is needed.

*The translation in full.* (MIX-intro) has its square over X ⊗ D² ⊗ Y. The parameter Y and the arrow b stay generic, and Y is curried into the target. A generic X ⊗ I → A is a map X → [I, A], so X := ⊤ and X := ΣA′ are the two premises. With a premise at X := U the source clause gives the same, so (GLB-Σ) as stated implies both. The mark that comes out is read through (×-out) as before.

*Dimension n ≥ 2.* (tr-cc) speaks of 2-cells between maps. So precompose θ with the collapse D¹ ⊗ Dⁿ⁻¹ → Dⁿ. This gives a 2-cell between maps W → [⟦Dⁿ⁻¹⟧, Z]. It is `inv` iff θ is, by (LIFT-inv) for the cotensor, and it satisfies the premises if θ does. Below, n = 1 in this sense.

*Why it is not immediate.* Over fixed points x, y of W, the second premise gives everything at once: take A := Hom_W(x, y). The difficulty is that the ends move with the parameter (`detection-rules.md`: "for moving ends one meets the same question one level up"). The tower of `dist` answers this. After one step it tests naturality only along cells that are vertical over the pair of ends, so the ends stop moving.

**The template.** Context: p : E → X `cocart` over a base; T, V, q : V → T, with p's data over T; θ a family over V, over an identity in X; U := Core(T), with ι : U → T; and θ restricted to V ×_T U is `inv`. Conclusion: θ is `dist` over T.
- *Component.* A point v of V gives the point q v of T, which lifts to U. So v lifts to V ×_T U, and θ_v is `inv`. An `inv` arrow is distinguished (`former-certificates.md` §8.1).
- *Naturality.* N_θ is a family over V₁ := [I, V]_T, the arrows of V that are vertical over T. The restriction of N_θ to V₁ ×_T U is the naturality cell of θ|_{V ×_T U}, which is `inv` by (INV-fac). So the member is an instance of the dual template. ∎

**Proof of the claim.**
1. Regard θ as a cell between (1, f) and (1, g) : W → W × Z, over the identity of W, for the fibration pr : W × Z → W. This is a base change of Z → ⊤. The factor W is there so that "vertical" at the next level includes "with fixed ends in W".
2. *θ is `dist`: components.* They are `inv`, by the premise at ⊤.
3. *θ is `dist`: naturality.* N_θ is a family over W₁ := [I, W], in the hom fibration of pr, over T := (W × Z) ×(W × Z). The template applies if N_θ is `inv` on W₁ ×_T U, U := Core(T).
   - At a generic point u of U, with ends x, y in W, the fibre maps to Hom_W(x, y) =: A. The family there is the restriction of the naturality cell of θ ▹ a at a : ΣA → W. It is `inv` by the second premise.
   - U is `grpd_1`. The inverse and the two cancellations are sections over W₁ ×_T U of objects of cells. (G-abs) assembles them from their values at u.
4. So θ is `dist`. The identity of f is `dist` as well. By (tr-cc) over 1_W the filler v with v ∘ 1 ≅ θ is `inv`. So θ is `inv`. ∎

**No circle, as far as I see.** Used: (tr-lift), (G-abs), (FIB-coind), Core with its datum and the lift of points, `former-certificates.md` §8, base change, and the certificate for Z → ⊤. That last one uses the minimum connection, so it needs (CONN). (EQ-pt), (INV-pt), (OBJ-gap) and (GLB) are not used.

**What it changes.** (EQ-pt) uses (GLB) on the left only. So there are two ways to finish:

| Keep | Drop | Remark |
|---|---|---|
| **(CONN)** | (GLB) on both sides | two closed marks, and no premise with restricted parameters. The better one |
| (GLB) on the right | (CONN), (GLB) on the left | `connection-marks.md`. But step 1 here needs the minimum connection, so the order must be: right (GLB), connections, then this claim |

**Step 3 without (G-abs)** (`g-abs-uses.md` §5, Corollary 3, checked in `reviews/g-abs-uses-s5-s7-check-2026-12-23.md`; this is the form in use): FULL turns the premise at a generic pair of points into an object, and the template then needs no family over Core(T).

**Decision: keep (CONN) and drop (GLB) on both sides** (recommended by the check, and I agree). `connection-marks.md` stays as a theorem: right (GLB-Σ) implies the two marks. No rule changes because of it. Both cannot go by these arguments, since step 1 needs the mark of min, and its other source, the target clause at (1, 1), comes after (EQ-pt).

**(EQ-pt) no longer uses (GLB)** (2026-12-23, `eq-pt-derivation.md` Step 4).

**Uses of the left form that the claim covers:** (GRPD-intro-rel) (E27); `grpd-k-cotensor.md` item G (iv); `k-core-closure.md` K1, whose citation of (SUB-uni) is stale, since SUB is no longer a rule.

**Open (Q):** is the mark of min derivable without (CONN) and without (GLB)? A disproof needs a model. *Answer proposed 2026-12-23:* yes, `derive-connections.md` (unchecked).

**What to check hardest.**
1. The verticality in the template: that the hom fibrations of p over T have as their test cells exactly the cells of V over identities of T.
2. Step 3: that the evidence at u, of `inv` for a family over the fibre, is data of the form that (G-abs) accepts.
3. That Core(T) and its datum do not use (MIX-intro) with restricted parameters. `collage-rule.md` §8 uses (MIX-intro) in (SUB-uni) only.

## 3. (A1) from (a′)

Write 𝟙 for the BREP unit μ(X, x : ( ▸ X)), with u : ( ▸ 𝟙), and tt : ( ▸ ⊤) is the image of u under 𝟙 → ⊤. Suppose that κ₁ : C/⟦D¹⟧ → [⟦D¹⟧, C] is `inv`, where the legs over the two objects evaluate at the points 0 ∘ tt, 1 ∘ tt : ( ▸ ⟦D¹⟧).
1. Take C := 𝟙. The degenerate arrow 𝟙 → [⟦D¹⟧, 𝟙] lifts through κ₁. It gives c : (𝟙, ⟦D¹⟧ ▸ 𝟙) with c ∘ (1, 0 ∘ tt) ≅ 1_𝟙.
2. Put r := c ∘ (1, 0) : (𝟙, ⊤ ▸ 𝟙) and s := r ∘ (u, 1_⊤) : ⊤ → 𝟙. Then s ∘ tt ≅ c ∘ (u, 0 ∘ tt) ≅ u.
3. 𝟙 → ⊤ → 𝟙 sends u to u, so it is ≅ 1_𝟙, by the uniqueness of the initial model 𝟙. ⊤ → 𝟙 → ⊤ is ≅ 1, since ⊤ is terminal. ∎

So (A1) is not a separate assumption beside (a′). In words: if arrows between maps are maps out of a cylinder, then an input ⊤ can be discarded, and so ⊤ is the unit.

**Which one stays: (A1).** The derivation of (a′) from (CEN) uses (A1). It builds the inverse of κ_n from a map ⟦Dⁿ⟧ → L\C, by INIT. The data of ⟦Dⁿ⟧ are points ⊤ → X, so INIT asks for (L, ⊤ ▸ C) where a map (L ▸ C) is given. That is the unit row at ⊤. So with (CEN), (a′) goes and (A1) stays, and one cannot remove both this way.

*(A1) alone is a real assumption.* Take families of ω-categories indexed by a non-trivial discrete monoid M, with the Day convolution of the Gray tensor. The unit is concentrated at the neutral element, and ⊤ is not. With shapes built on the unit, the closed structure and its coherences hold, and (A1) fails.

## 4. A model that separates (G-abs)

*The model.* ω-categories in condensed ∞-groupoids, that is, sheaves of ω-categories on profinite sets. A context is read as the space of its **global** data. So a term in g : ⊤ → G is a family over the discrete space of points of G, and need not be continuous. (`eq-pt-independence.md` §3 already says that reading points globally breaks (G-abs). The question here is what else breaks.)

- *(G-abs) fails.* Let G be an infinite profinite set, and P := G × {0, 1}. A discontinuous choice of 0 or 1 at each point g is a term in the context g. No map G → P gives it.
- *BREP, (DESC₀), (FIB-tr) and chapter 8* are statements about all objects W and not about points. They hold as in any category of ω-categories in an ∞-topos, with constant shapes ⟦Dᵏ⟧.
- *FULL holds.* Given a set S of points of L, let F(K) ⊆ L(K), for K profinite, consist of the sections all of whose values at points of K lie in S. This is a sheaf, and a map W → L factors through it iff it does so on points.
- *(tr-lift) at a general χ fails too.* `dist` tests components at points. Let Gᵈ be the discrete set of points of G, and let Z be G ⊗ I with Gᵈ ⊗ I collapsed to Gᵈ. The arrow over G in Z is `inv` at every point, and it has no naturality to test, since G is a groupoid. It is not `inv`.
- *(EQ-pt) fails:* Gᵈ → G is monic, so fully faithful, and points lift.

So neither (G-abs) nor point detection follows from the other rules. **Open:** a model with (tr-lift) at every χ and without (G-abs), or a derivation. The two differ in kind: (tr-lift) says that a *property* holds for a family if it holds at points, and (G-abs) that *data* at points assemble. In the second, uniqueness is given by (G-abs) at k ≥ 1 and existence at k = 0. Only existence is at stake.

**No model of this kind separates the two, at truncated G.** Let 𝒳 be an ∞-topos, read by global points, Γ : 𝒳 → Spaces with left adjoint Δ, and suppose Γ Δ S ≃ S for truncated spaces S. Suppose that (tr-lift) holds at every χ, with `dist` tested at points.
1. *A monic G′ → G of groupoids that is onto on points is invertible.* Collapse G′ ⊗ I in G ⊗ I, as above. The arrow over G is `inv` at every point, so it is `inv`. It is `inv` exactly over G′: the locus where it is `inv` is a sub-object computed at each stage K, and so is the pushout before sheafification. So G′ ≃ G.
2. *A truncated f : G′ → G with Γf invertible is invertible.* By induction on the truncation level: the diagonal of f is less truncated and Γ inverts it, so it is invertible, f is monic, and step 1 applies.
3. Take f : Δ Γ G → G, for G truncated. Γf is invertible, so G ≃ Δ Γ G. Δ preserves colimits, so ΔS is the colimit of ⊤ over S, and by descent 𝒳/ΔS ≃ Fun(S, 𝒳). So sections over ΔΓG are families of sections over the points of G. This is (G-abs).

So a model with (tr-lift) and without (G-abs) has to be of another kind, or has to fail at untruncated G. Topoi that are not hypercomplete are the first candidate. The argument is not a derivation, because Δ Γ G is not an object that the kernel can form.

**At untruncated G there is a model that separates them** (`g-abs-uses.md` §6, unchecked): ω-categories in parametrized spectra.

## 5. FULL

Let c(x) be tested by `inv`. Write G ⊆ Core(L) for the locus where c is `inv`. If c is a family over Core(L), by (G-abs), then G is a limit. The full image of G → L is an initial model:

    J := μ(X over L;  j : G → X over G → L,
                      d : (X × X) ×_{L×L} [I, L] → [I, X]  inv,  a section of the comparison)

The entries are allowed: d has a `lim` source, and its base part is an identity. So J → L is fully faithful, and G → J is given.
- (FULL-lift) holds, by full faithfulness.
- (FULL-uni) holds, by (EQ-pt) for J ×_L W → W.
- **(FULL-mark) is missing:** that every point of J comes from G. The condition on c is not stable along arrows of L, so induction over J does not give it.

**5.1 (EQ-pt) needs only one statement from FULL** [2026-12-23, argument level, unchecked]. The derivation (`eq-pt-derivation.md` §4) uses FULL twice.

*The object V of formula (4) is a limit.* Let D := [I, Y]^♮, and let ρ be the family of arrows ρ_d f : R_d f → f over I × D, read as a map ρ̂ : I × D → [I, D]. Put

    V := (I × D) ×_{ρ̂, [I, D], σ*} D,      σ* the constant arrows.

ρ factors through a product, so it is ps. Steps 1–3 of Proposition 3 in `collage-rule.md` §5 then apply, and they use neither FULL nor (EQ-pt), which enters only at step 5:
- a map h into I × D lifts to V iff (h ; ρ) is `inv`, for every source of h;
- V → I × D is monic and fully faithful.

*Why ρ is ps.* ρ_d f at (s, t) is f(min(max(d, s), t)). The map (d, s, t) ↦ min(max(d, s), t) is a map I × I × I → I, by (CONN) and (×-out), and evaluation of D = [I, Y]^♮ is a map out of the product D × I. So ρ is a map out of a product. No `grpd_1` datum is used.

So V has the mark at maps by construction. The rest of the proof of (4) is unchanged. The fibre at 0 is Y, the fibre at 1 is D, and R_d f lies in V because min(d, min(d, t)) ≅ min(d, t). Since the mark is at maps, Step 1 is no longer needed in (4).

*Formula (1).* The other use is

> **(Ends)** for a generic b : ⊤ → I, the map (⊤_b ×_I ⊤₀) ⊔ (⊤_b ×_I ⊤₁) → ⊤ is `inv`. That is, every point of I is one of its ends.

(1) is used at Step 5, item 3, and Lemma 4 of `collage-rule.md` §4.1 uses the same statement. No other use of FULL in the derivation remains. So (EQ-pt) follows from (Ends) and the rules other than FULL.

**5.2 (Ends) is an instance of (FULL-mark).** Take L := I and G := ⊤ ⊔ ⊤ → Core(I), the two ends. G is monic over Core(I), because the ends are monic and disjoint (`collage-rule.md` §4.1, Lemma 4, step 2, without FULL). Let J → I be the full image of G.
1. Both ends lift to J. The arrow between them lifts by full faithfulness. So the recursion of I gives r : I → J, and I → J → I is ≅ 1 by the uniqueness of the recursion.
2. J → I is fully faithful, hence monic, without (EQ-pt). A monic map with a section is `inv`. So J ≃ I.
3. (FULL-mark) for J says that every point of J comes from G. So every point b of I comes from ⊤ ⊔ ⊤. Coproducts are universal, by DESC₀, so ⊤_b ×_I (⊤ ⊔ ⊤) is the coproduct in (Ends). It is monic over ⊤ and has a point, so it is ≃ ⊤, and this is (Ends). ∎

**5.3 Result.** The order is: (FULL-mark) for full images of monic G → Core(L), then (Ends), then (EQ-pt), then (FULL-uni). There is no circle. So, for tests by `inv` whose locus G is an object over Core(L), and given the other rules, (G-abs) included (it forms G), FULL is equivalent to

> **(FULL-mark)** Let G → Core(L) be monic, and J → L the full image of G → L. Then every generic point of J comes from G.

In the other direction, apply FULL to the test "the fibre of G over x → ⊤ is `inv`". That gives a full sub-object to which J maps, so its points come from G.

**5.4 What is not covered.** FULL also takes tests by other marks (`cocart`, `cart`). There G must be the object of the data over Core(L). It is not shown that this is a limit, since the data has infinitely many levels.

**5.5 Can (Ends) be derived directly?** Not found. By (2), a map c : U → I carries the same information as the part U₁ → U over the end 1. (Ends) says that U₁ is a decidable part of U when U is a groupoid. Transport and descent along fibrations over I see U₁ and U₀ separately, and gave me no map U → U₀ ⊔ U₁. With the parts of I below and above c, I get only that U cannot miss both parts, which is weaker. Any derivation must use (G-abs) or something like it. In ω-categories over S := D¹, with points read as sections over S, the identity of S is a point of I that is not an end. (G-abs) fails there too, since {0} → S is a groupoid without points. So this does not separate FULL from (G-abs).

## 6. What to do next, in order

| Item | Owner |
|---|---|
| (Q) of §2 | this thread: `derive-connections.md`, needs a reader |
| The last part of §4, and §5 | a reader is needed; requested from the coordinator |
| (G-abs): what still needs it, and whether it can go | this thread, `g-abs-uses.md` |
| (GLB) and (CONN): one change of the spec once §2 and `connection-marks.md` are read | "Derive groupoid marks from the core" |
| C2(⟦D¹⟧) from the rules, which would remove (DESC-univ) | "Extend classifiers and fibration colimits" (S59), proposed |
| (FULL-mark) for a full image, by proof or countermodel | "Review the conservativity reduction proof" |
| (Ends) without FULL, and the loci G for tests by `cocart` and `cart` (§5.4) | this thread |
| (C1′) at W = ⟦D¹⟧ | this thread |
