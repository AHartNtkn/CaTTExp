# The sheet against its proofs, and attempts to break the literal text (2026-12-28)

*Thread "Check kernel derivations and decidability", at the request of the coordinator, after S157. Read: `spec/kernel-summary.md` at 820f6e807, §§1 to 8, against the notes that justify them: `structures-over-a-base.md`, `structures-over-the-sort.md` and its canonicity note, `directed-cells-over-the-sort.md`, `duality-over-the-sort.md` and `three-simplifications.md`. The text of S157, Ψ over Core(Z), was left to "Prove the whole kernel sound".*

## 0. Result

| | Kind | Where | What |
|---|---|---|---|
| **A-1** | the literal text is inconsistent | §6 *Bases*, *Carriers over a base*; §8 "full"; cones in ⋆ | A cell ≡ between two cells of families is not said to lie over S⃗. Read as any cell ≡ between the maps of total objects, it proves ℓ ≡ refl in the circle, so ℤ ≡ 0 |
| **A-2** | false at ⋆⁻ | §6 *Bases*; §8, ∫ | "E is ⊤ ↓ X" holds only at ⋆⁺. At ⋆⁻, ⊤ ↓ X ≃ X, and E is X ↓ ⊤. The same applies to ∫ and to the example of a point of ⊤ ↓ W |
| A-3 | hypothesis not stated | §6 *Carriers over a base* | It does not say in which gap an entry over ⋆ with several inputs may stand. It is right if a cell in another gap is read through (shape), as a family over the source with ⟦D¹⟧ in that gap, and wrong if it is read as a map of total objects |

No other gap was found in §§2, 4, 6 and 7, or in §8 outside S157. §§9 to 11 are not covered (§3).

## 1. A-1: a cell ≡ between cells of families

**What the sheet says.** "A cell F → G is a map of the total objects over S⃗ … F ≡ G is an equivalence over S⃗." For a cell of the next dimension it says nothing. Such a cell occurs in three places:
- an entry ≡ between arrows over ⋆, whose ω has the type ω_u ≡ ω_v;
- the variable κ in the source of e in "full" over ⋆;
- the cells ≡ of a cone that lie in ⋆.

The literal reading takes a cell ≡ between two cells of families, that is between two maps m, m′ of total objects over S⃗, to be any θ : m ≡ m′.

**Why that is false in the model.** A cell between functors S⃗ → Cat is a lax transformation, which is a map of total objects over S⃗. A cell between two of these is a modification, which is θ together with a cell θ ▹ p_G ; o′ ≡ o: θ lies over the identity of S⃗. A θ that does not lie over the identity is not one.

**A derivation of something false.** Let S¹ := μ(X, x : ⊤ → X, ℓ : x ≡ x) be the circle and G := 1_{S¹} : Fib(S¹) its identity family, whose total object is S¹.
1. *θ.* The free loop object L := ∀(W; f : W → S¹; c : f ≡ f) has the map S¹ → L, x ↦ (x, ℓ). At ℓ it needs ℓ⁻¹ · ℓ · ℓ ≡ ℓ, which is a coherence. Its component c is a cell θ : 1_{S¹} ≡ 1_{S¹}, the loop at every point. Then θ ▹ p = θ, since p = 1.
2. *The signature.* Δ := (X over ⋆; a : S¹ → X over 1 ; G; r : a → a over 1_G; s : r ≡ 1_a over θ). Each entry is of a kind that the sheet allows over ⋆: an operation, an arrow, and a cell ≡ between arrows. θ has the literal type 1_G ≡ 1_G.
3. *In U.* By (con) along s, at the type "(c ▹ El) ▹ p is the identity, moved along o_a and o_r", which holds at refl, the cell s ▹ El lies over the identity. o_s says s ▹ El ≡ θ. So θ ▹ p is the identity, so θ ≡ refl, and at x this gives ℓ ≡ refl_x.
4. ΩS¹ ≃ ℤ is derived (§7, *Descent*, through §11), so 1 ≡ 0 in ℤ, and ∅ ≡ ⊤ follows by the usual disjointness.

**Repair, one sentence in *Bases*:** *a cell of type ≡ between two cells of families m, m′ : F → G is a cell θ : m ≡ m′ of their total objects over S⃗, that is, with a cell (θ ▹ p_G) · o′ ≡ o; the same holds in every dimension.* With this, θ in step 2 is not a value, and nothing wanted is lost. The e of "full" and of the universes, and the descent cases, only use cells that come from entries, and those lie over S⃗ by (con). The proofs (`structures-over-the-sort.md` §4, `directed-cells-over-the-sort.md` §3) read cells of ⋆ in the model, where this holds. So it is a hypothesis that the proofs have and the sheet does not state.

## 2. A-2: the total object at ⋆⁻

By the sheet, a cell F → G at ⋆⁻ is a map of total objects G → F. In ⊤ ↓ X = ∀(W; a : W → ⊤, b : W → X, r : a ; ⊤ → b ; El), r is then a map from the total object of b ; El to W over W. There is exactly one, so ⊤ ↓ X ≃ X. In X ↓ ⊤ the cell r : b ; El → ⊤ is a map W → (the total object of b ; El) over W, that is, a section. So **at ⋆⁻ the total object is X ↓ ⊤.**

- *The sheet says:* "The total object E of the family El of a carrier X is ⊤ ↓ X, up to ≡, and may be written for it in a source." Together with "every other place that takes ⋆ takes ⋆⁻ as well", a user who writes E at ⋆⁻ gets X, not E.
- *Where E is a place* of its own, as in the Rocq kernel (finding 5 of the review of the new Rocq kernel), the claimed equivalence E ≡ ⊤ ↓ X becomes false. Take X := μ(X over ⋆⁻; z : ⊤ → X over ∅). Then E ≃ ∅ and X ≃ ⊤, and E ≡ X gives ∅ ≡ ⊤.
- *The same sign error* is in ∫_F G := ∀(W; a; b : ⊤ → a ; G) if it is read at ⋆⁻, and in the example "a point of ⊤ ↓ W is a point w of W with a point of El_{a(w)}", which is right at ⋆⁺ only.

**Repair:** "E is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻", and the same reversal for ∫ and Hom_⋆ at ⋆⁻, or state that they are at ⋆⁺ only. `duality-over-the-sort.md` exchanges ⋆⁺ and ⋆⁻, and with them ↓ on both sides, so the dual statement is the corrected one.

## 3. A-3, and what was read without a finding

**A-3, gaps with several inputs.** Families over S⃗ are Fib(S₁ ⊗ … ⊗ Sₙ), and "a cell F → G … stands in the gap after S⃗". An entry r : u → v over ⋆ between multimaps (S₁, S₂ ▸ X) in the middle or the first gap needs an ω in that gap.
- *By (shape)* such an ω is a family over S₁ ⊗ ⟦D¹⟧ ⊗ S₂ with the given ends. Then the entry is the operation (S₁, ⟦D¹⟧, S₂ ▸ X) over it, which is consistent.
- *As a map of total objects over S⃗* it would be wrong. At ◁ a family over ⟦D¹⟧ ⊗ S is not a map between its ends; that is (effective) at ▷.

*Repair:* say that a cell over ⋆ in a gap other than the last is read through (shape), or refuse it. Over an object base nothing changes.

**Read without a finding:**
- the premises of (coh) with (coh!) against `three-simplifications.md` §§1 and 5;
- (con) at (≡) with B := ⋆ and any C;
- the form of the five telescopes;
- (eqv) with cells in any gap (composites force one gap);
- the grammar of signatures and the condition, with signatures nested in open places, including a nested Δ′ with a carrier over ⋆ whose base term uses an outer El;
- X.N at P := ⋆ and ⋆⁻, in both gaps;
- "targets that are limits" and "sources that are tensors";
- Core(Y) as a last signature (X × I is X.N at P := ⊤, and X ⊗ I is a tensor source);
- morphisms and the typing of h_e, and (nat)'s condition on C, including w ≡ w′ after a map into Core(Z) with Z a carrier;
- `⋆^{≤n}` on a based carrier, which is refused over ⋆ by "absolute datum only when X is unbased or its base carries it";
- mixed bases (⋆⁺, ⋆⁻ and objects in one signature).

**Not read here:** §9 against `wanted-rows-second-batch.md` §3; §10; the derived rules of §11; and the premises of (img) and (fill) against ch. 6 §6.8. *Owner:* this thread, next.

## Open items

| Item | Owner |
|---|---|
| A-1, A-2, A-3: the sheet text in §§6 and 8 | "Design a universe of ω-categories" |
| The same three in the formalization spec (S152) | "Specify the complete Rocq formalization" |
| §§9 to 11, and (img) and (fill), against their proofs | "Check kernel derivations and decidability" |

## Update, 2026-12-28: §§9, 10, and (img) and (fill)

- **§9 holds.** δ_n at n = −2, −1 and n ≥ 0 gives contractible, proposition and "every parallel pair of level n + 1 is a pair of equal identities". The retraction used for "one equation is enough" is the projection for n = −1 and the common source for n ≥ 0. The relative datum over a groupoid is the iterated diagonal, as in `wanted-rows-second-batch.md` §3. An absolute `⋆^{≤n}` on a carrier over ⋆ is refused by §6, as noted in §3 above.
- **§10 holds.** The ban on a body that is a single variable is the condition that keeps contraction stable when a body is replaced.
- **(img) holds as stated.** Img(g) is the initial X full over L with j over g, so it is the full image. Core(j) is invertible exactly when g₀ : G → Core(L) is monic, which is the premise i. G is then a groupoid, which the text derives and does not assume.
- **(fill) holds as stated.** Im(gap(Cube(f))) → Lifts(Cube(f)) being invertible says that every sphere of lifts of a cube merely fills. For a map of groupoids that is the fibre criterion for an equivalence, and (cubes) carries it to f. At j = 0 the sphere is empty, and the premise is mere surjectivity on cubes.

**Not reread:** the derived rules of §11 one by one. They are terms built from the rules, so a mistake there cannot make the kernel inconsistent, only make a name mean the wrong thing. Their readings are listed with each. *Owner:* this thread, at lower priority.

## Update 2, 2026-12-28: reading of the repair (PR 4305)

The repair holds: §6 *Bases* and *Carriers over a base*, §8 after ∫, and `structures-over-a-base.md` §4b. The principle "a family over S⃗ is an object over S⃗, and every cell between families lies over S⃗, in every dimension" covers every place where A-1 could occur. Tried against it:
- the circle example of §1, which is now refused, since θ ▹ p is the loop and not the identity;
- the same θ as a cell ≡ of a cone in ⋆ (∀(W; r, r′ : F → G; θ : r ≡ r′));
- κ in "full" over ⋆;
- the cell r of X.N at P := ⋆;
- the fibres of U(Ψ) over Core(Z), §4a;
- an entry ≡ between cells ≡, one dimension up.

All of them lie over S⃗ by the principle, and none of the false conclusions follows.
- A-2 is written for E, for ∫ and for Hom_⋆ at ⋆⁻.
- A-3 is refused, and written as an operation with ⟦D¹⟧ in the gap.

*One wording point:* the formula (θ ▹ p_G) · o′ ≡ o is given at ⋆⁺. At ⋆⁻ it reads (θ ▹ p_F) · o′ ≡ o, with m : E_G → E_F. "At ⋆⁻ reversed" could be added. It is a reading, not a gap.

**The sheet part of S158 is closed.**

## Update 3, 2026-12-28: §11 against today's narrower signatures

The coordinator asked first: does any derived rule of §11 use an entry that S155, S157 or S158 now refuses? Those entries are directed cells of dimension ≥ 2 over ⋆, signatures over Core(Z) that are not fibrewise, cells ≡ between families that do not lie over S⃗, and cells over ⋆ outside the gap of the side.

**No derived rule uses a refused entry.** Rule by rule:

| Derived rule | What it uses | Affected? |
|---|---|---|
| (effective), (DESC), (DESC-maps), (universal), (C2), (glue-tr), (effective⁻) | (lift) into ⋆ at the pushout (a cell ≡ between operations) and at the cylinder (an arrow between maps) | no |
| Gluing over a finite colimit; universality "in every dimension" | (DESC) at most twice for each variable of Γ. An index cell of dimension ≥ 2 is glued through iterated cylinders, which makes the cell pseudo in the fibre by itself (`directed-cells-over-the-sort.md` §2, last paragraph). (lift) into ⋆ is not used at a Δ with 2-cells | no |
| Homs of a suspension, ΩS¹ ≃ ℤ, coproducts, the Grothendieck construction over graphs | operations with a shape input, and cells of dimension 1 or ≡ | no |
| (core-grpd), (k-core), and the classifier of `directed-classifier.md` | (DESC) at → and ≡ along cylinders and pseudo pushouts, a sequential colimit as one pushout over ℕ, and a localisation as a gluing at ≡. "Img(F) for a family F" is "full" over ⋆, whose κ lies over W since S158 | no |
| Over ⋆: the list base (k : B; W : ⋆; v : W → D_k) | the middle cell v : a ; El → k ; D_k, a cell of a cone in ⋆ between families over W, in either direction. It lies over W by the S158 principle. "Middle" here is the middle of X.N, not a gap | no |
| Over ⋆: a family with fibres in a full X over Core(S) is classified by one map | Ψ over Core(S) | this is the text of S157, which "Prove the whole kernel sound" reads; not reread here |
| (tr), (tr-lift), (base-change), (DJ-…), Fib(G, G′), Map_Y | cones over Γ. Their cells are cells of cones, so they lie over the base because s is an entry | no |
| (ext), (shape), (tensor), (lift→), (higher), cells of cones, (cubes), (cells), (ff-side), invertible cells, gaps, groupoid data, Core | objects over Γ | no |

**B-1, one statement whose proof does not reach all of today's signatures.** "Composition of morphisms", "Determination", "Change of structure", "Uniqueness", "Terms over a variable structure" and (nat-c) cite `morphisms-by-contraction.md` §§3, 8 and 9 (2026-12-23). That proof is an induction on the entries of an unbased signature. It predates carriers over a base. So the entries p and o (over an object), El with its lifts and the cells o with inverse data (over ⋆), and the entries of Ψ over Core(Z) are not among its cases.

*The missing cases, argued here:*
- **p and o over an object B.** They are entries, and their components are those of an operation into an object over Γ and of a cell. Both cases exist in §8 there.
- **El over ⋆.** The component is an equivalence El_σ ≡ h_X ; El_τ over σ_X. For f ; g the composite is El_σ ≡ f ; El_τ ≡ f ; g ; El_ρ, by base change along f. Its uniqueness is (nat) at the type w ≡ w′ (§6, the clause for terms of ⋆). Lifts are a property and need no case.
- **The cells o over ⋆.** These are cell entries between total objects, so they fall under the case of a cell entry, with the total objects carried along by the El components above.
- **Ψ over Core(Z).** Ψ is a signature in the objects over Core(Z), so the same induction runs in that slice.

So I expect the statements to hold, but the external team should be told that the cited proof covers unbased signatures only, and that the cases above are argued, unread. *Owner of the write-up:* this thread, as an addition to `morphisms-by-contraction.md` §8, with a reader to be asked.

**Rest of §11.** I read it for the hypotheses it states against the notes it cites, as far as the coordinator's question goes. Nothing else needs a condition that the sheet no longer allows.
