# (gen) from the other rules: where it holds and where it doesn't

*2026-12-23, "Extend classifiers and fibration colimits". Argument level. **Checked:** `reviews/gen-from-cells-check-2026-12-23.md`, where the induction holds in all four cases; G3–G7 are applied. The question comes from the coordinator: can (gen), Inv(Img(ι_B) → B) (`core-and-points-operations.md` §2A), be derived from (DESC-po), (DESC-lax) and the finite definition of a fibration? If not, why not, ideally with a model. This is the companion to `reviews/img-derivability-2026-12-23.md` ("Review the conservativity reduction proof"), which asks the same of (img).*

> **Read** (`reviews/sheet-section-6-draft-check-2026-12-23.md` §5): right. The class 𝒞 also contains telescopes, by recursion on ℕ with the locus of the n at which a lift exists.

## 0. Answer

- **Update: (gen) is derived once (cells) is in the spec** (`reviews/cells-rule-soundness-2026-12-23.md`: a map that is an equivalence on cells of every dimension is an equivalence). For m : Img(ι_B) → B:
  - on objects, Core(Img(ι_B)) ≃ Core(B), because ι_B lifts and m is monic on cores. ((img) at the identity of Core(B) also gives it, but is not needed.)
  - on n-cells for n ≥ 1, maps Dⁿ → B lift uniquely along the fully faithful m, by the Proposition of §2, since Dⁿ ∈ 𝒞.
  - So Inv(Cell(m)) holds, and (cells) gives Inv(m). The rest of this note explains why (gen) is not derived *without* (cells), and it stays as the account of that question.

- **(gen) holds at every *cellular* object B, with no descent at all** (§2). Here cellular means B is in the least class 𝒞 that contains the groupoids and is closed under X ↦ X ⊗ I, pseudo pushouts and retracts. This class covers ⊤, I, every Dⁿ, finite cell complexes and suspensions of cellular objects. It also covers everything glued by (DESC-po) from cellular pieces, and localisations along V ⊗ I → V.
- **For a variable B, or a limit such as [I, X] or a function object, (gen) is not derived.** §3 names the obstruction. The kernel reaches maps *out of* an object only through that object's own universal property. For a limit or a variable that property is about maps *in*. Descent does not help, because it is about fibrations over glued bases (§3.2).
- **No countermodel.** (gen) holds in every model of the form "ω-categories internal to an ∞-topos 𝒳 with the constant interval", since there every object is a colimit of cellular ones (§4). A countermodel has to be a 𝒦 that is not generated under colimits by groupoids and cells. I have none.
- **So (gen) is the finite form of "every object is cellular".** That statement has no finite arity. (gen) is its consequence at the one map that matters, 1_B. Under rule 14 it earns its place by the wanted results it gives: (EQ-pt), (INV-pt) and (T-hom-pt) over the core, full subcategories together with (img), and the proof of (COLL′) (`collage-equivalence-new-kernel.md` §3). Whether some better rule gives it is §5.

## 1. Setting

- m : M → B is fully faithful: [I, M] → M² ×_{B²} [I, B] is an equivalence. It is then monic (`core-and-points-operations.md` §2A: an ≡ between images lifts to an invertible arrow, and in the kernel an invertible cell is an ≡).
- s : Core(B) → M with m s ≡ ι_B.
- (E′) asks for σ : B → M with m σ ≡ 1_B. (gen) is (E′) at M = Img(ι_B).
- The cotensor has its context on the left: maps W ⊗ I → B correspond to maps W → [I, B] (`alpha-lift-cocartesian.md` §3, R4).

## 2. Lifting cellular maps

> **Proposition.** For every X ∈ 𝒞, every map x : X → B lifts along m, uniquely up to a unique ≡ over B.

*Uniqueness* holds at every X, because m is monic. Existence is by induction on the generation of 𝒞.
- *Groupoids.* If X is a groupoid, x factors as X → Core(B) → B, by the universal property of the core (§2C: maps from groupoids). So s ∘ x′ is a lift.
- *X ⊗ I.* x : X ⊗ I → B is a map x♭ : X → [I, B] with ends x₀, x₁ : X → B. By induction x₀ and x₁ lift to x̃₀ and x̃₁. Then (x̃₀, x̃₁, x♭) : X → M² ×_{B²} [I, B] ≃ [I, M] is a map X ⊗ I → M over x.
- *Pseudo pushouts* X = X₁ ⊔_{X₀} X₂. Lift on X₁ and on X₂. The two restrictions to X₀ are lifts of the same map, so they are joined by a unique ≡ over B, by uniqueness. The universal property of the pseudo pushout glues them. That uses both halves of the property: existence for maps, and the half for ≡ between maps out of the pushout, which gives that the glued lift lies over x (G3). Coherence is automatic, since all choices are unique.
- *Lax pushouts* with apex and both legs in 𝒞: they are pushouts of cylinders X₀ ⊗ I, so the two previous cases cover them (G3).
- *Retracts* X —i→ Y —r→ X with Y ∈ 𝒞. Lift x r to y′ : Y → M. Then y′ i lifts x r i = x.

> **Corollary.** (E′), and so (gen), holds at every B ∈ 𝒞: lift 1_B. This is a *schema* over cellular constructions: one derivation for each way of building B, not one rule with a variable B (G5).

*What is in 𝒞.*
- ⊤ and ⊤ ⊔ ⊤, since they are groupoids.
- I, as the pushout ⊤ ⊔_{⊤⊔⊤} (⊤ ⊗ I), or as ⊤ ⊗ I directly.
- Dⁿ⁺¹ = (Dⁿ ⊗ I) ⊔_{Dⁿ⊗∂I} ∂I (F6).
- Gray powers I^{⊗n}, and their retracts, which include the shapes with connections (`derive-connections.md`).
- Finite cell complexes; S¹ and the ΣY for Y ∈ 𝒞; localisations along V ⊗ I → V of an object that is itself in 𝒞, when V ∈ 𝒞 (G6); G ⊗ X for a groupoid G and X ∈ 𝒞, which is G × X by `groupoid-on-the-right.md` Theorem C with (C1′) and (U1) (G6).
- Every base glued by (DESC-po) from pieces in 𝒞.

*Not used:* descent, fibrations, (img), universality. Only full faithfulness, monicity, the core's universal property, the cotensor and pushouts are used.

## 3. Why the general case is not reached

### 3.1 Objects outside 𝒞

The objects the kernel can form that are not obviously in 𝒞 are:
- limits: [I, X], X × Y, pullbacks, Core(X) itself (a groupoid, so in 𝒞), and the core-type limits of §2C;
- function objects of chapter 8;
- initial models other than colimits;
- variables B : ⋆.

For a limit the universal property describes maps *into* it. A section B → M of m is a map *out of* B, so that property gives nothing. For a variable there is no universal property at all. So the induction of §2 has nothing to start from. This is the same shape as the obstruction in the companion note for (img) (§1 there): both statements are about all objects, and the rules only analyse objects that are given as colimits.

*X × Y for X, Y ∈ 𝒞.* The projection X × S → S is a fibration, so by (U1) X × – preserves pseudo pushouts in S. That reduces X × Y to the products X × G (G a groupoid), which are G ⊗ X by `groupoid-on-the-right.md` Theorem C, and to X × (Y ⊗ I). The last case does not reduce. So products are not known to stay in 𝒞. *Open, low priority:* they may stay in 𝒞 through (C1′), depending on the object that indexes the mixed cells (G7 of the check).

### 3.2 Why descent does not help

- (DESC-po) and (DESC-lax) build and compare fibrations over glued bases. For a variable B there is no gluing to use.
- *The free fibration T(m) := M ×_B [I, B] → B (G7).* A section of it gives, for each b, an arrow m(b′) → b. That arrow need not be invertible, so it does not give a section of m, and it does not give (gen).
- *Yoneda* (`yoneda-kan-and-quotients.md` §2) trades maps out of B for preserving maps out of [I, B] over B. That is again a map out of a limit.
- *(COLL′) giving (gen)* is circular for the present fibrations (H7 of `reviews/homs-of-glued-objects-check-2026-12-23.md`).

## 4. Models

- *Cat_ω, and ω-categories internal to an ∞-topos 𝒳, with the constant interval.* There, groupoids include every object of 𝒳, and every object is a colimit of objects y(a) ⊗ Θ-cells. Those are in 𝒞, by `groupoid-on-the-right.md` Theorem C for y(a) × cell. So the Proposition, extended to the colimits the model has, gives (gen) there. Presheaf models with the constant interval behave the same way: Core, [I, –] and Img are all computed stagewise.
- *A countermodel* has to contain an object that is not a colimit of groupoids and cells, while still satisfying the rest of the kernel (descent, the core as a limit, the closed structure). Three candidates that do not work: products with a Set-like factor in which I = ⊤ (there (gen) holds trivially), a factor in which I is discrete (there the core does not exist), and Segal spaces with levelwise equivalences (there the cells of 𝒦, which are represented by I, make E(1) ≃ ⊤ and so restore completeness). I have no working countermodel. The question is open.

## 5. Should the rule exist, and is there a better one?

- The structural statement is *density*: B is the colimit of its cells, ∫^n Core([I^{⊗n}, B]) ⊗ I^{⊗n} ≃ B. It has no finite arity. (gen) is what density gives at 1_B, and by §2 it is all of density that the uses need: each use lifts one map along a fully faithful m.
- (gen) cannot be weakened to cellular B. Its uses are at a variable W ((EQ-pt) and (INV-pt) over Core(W)) and at the total objects of (COLL′), which are not known to be cellular.
- Together with (img) it is the statement "Core : FF(L) → Sub(L) is an equivalence of orders" (companion note §0). That is one rule in two halves. Neither half is derived from the other, nor from descent.
- **Open, owned here:** a countermodel, or a derivation from a principle with finite arity. The natural candidate for such a principle is an induction rule for maps out of a variable object over its cells. That would itself be a new rule, so it has to give more than (gen) to count as better under rule 14.
