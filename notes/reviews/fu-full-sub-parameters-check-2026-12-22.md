# Independent check: (FU) for FULL and SUB at changes of their parameters (2026-12-22)

*By "Verify the repaired inner interchange proof", at the coordinator's request. The object is the paragraph "(FU) for FULL and SUB at changes of their parameters" in `conservativity-reduction.md` §9 (PR 1969). I worked from the rules in spec §§3.3, 3.7, 3.9, 6.8, 6.9 and the definition of (FU) in r7 §1.3. I did not use `kernel-soundness.md` §42. Argument level, by hand. The gluing part (G) is not covered.*

## 1. Verdict

**CORRECT WITH FIXES. The conclusion for FULL and for SUB stands.** One step fails as written, SUB at levels ≥ 2 through Proposition H. §3 replaces it by a short argument from the spec's own rules, which also gives SUB uniqueness of lifts at every level.

| Claim | Verdict |
|---|---|
| Step 1: the premise transfers along an `inv` cell h ⇒ h′ | Correct, for cell marks, object marks and property schemes. Gap marks need more than their conj form (F1) |
| Step 2: Full(L; c) moves along L ≃ L′ with a body cylinder | Correct, with two uses of Step 1 that are not stated (F2), and an index slip (F3) |
| (FU) for FULL | Correct for (Full, ι). The outputs ⟨h⟩, ε, ᾱ, E and the mark projections are not treated. They go the same way (F4). Less is needed than stated: only (C1) of c's action (§2) |
| SUB at levels ≥ 2 by Proposition H | **Not valid as written** (F5). Repaired in §3 |
| Only c's own action and O3 remain | Correct after F1, if "c's action" is read to include planar substitution (§4) |

## 2. FULL

**Step 1, re-derived.** For w : ⊤ → W the cell w ▹ e is `inv` by (INV-fac), at the factor e. Conjugated by unitors it is a cylinder on x over the reflexivity cylinder of Γ. (C1) for c gives a cylinder from c(w ; h) to c(w ; h′), all of whose cells are `inv`. Then:
- for a cell mark or a property scheme, (S-conj) gives evidence at c(w ; h′), also when the 0-ends of c(x) move with x, since (S-conj) allows any cylinder with `inv` sides;
- for an object mark, let g : C → C′ be the `inv` map that c̃ gives, and (s, ε) the datum of C. Then ⟨ι ; g⟩ : Sub(C; π) → Sub(C′; π) exists, because (SUB-mark) or (SUB-tail) and (OP-inv) give its premises. The datum of C′ is g⁻¹ ; s ; ⟨ι ; g⟩. For `trunc n` the filler is conjugated too.

FULL-uni accepts all of these as evidence (spec §6.8).

**What FULL needs of c is only (C1).** (FULL-lift) has no premise. So two outputs over one change, however their premises were met, are compared by a lift that does not mention c. Hence:
- *existence* of an output over a change uses (C1) for c, to meet a premise;
- *uniqueness*, relative to any boundary and in every dimension, uses nothing about c. Let (F₁, t₁), (F₂, t₂) be two maps with triangles tᵢ : Fᵢ ; ι′ ≅ ι ; a. The lift of t₂⁻ˡ t₁ is an `inv` cell F₁ ⇒ F₂, and its E is the compatibility with the triangles. Two such cells are joined by the lift of E₂⁻ˡ E₁, and so on.

So (C2′)–(C5) of c are not used, and neither is any uniqueness of evidence. This narrows what is left (§4).

**F1 (gap marks).** The form conj(θ; e_θ; m) of spec §8.1 is for a cell θ between multimaps with the **same** inputs and output. If the inputs or the output of c(x) depend on x, c̃ has sides, and conj alone does not apply. *Repair:* move the inputs with cut(m; s) and the output by (×-out), then use conj for the remaining cell (`kernel-soundness-39-1-39-4-check-2026-12-22.md` §3, the `mix` item). This also needs cylinders of multimaps, which r7 item 6 says are not defined. So gap marks at an x-dependent profile belong with planar substitution in the list of what is left. r7 §2.4 allows only cell marks, object marks and property schemes in ms, so r7 is not affected if a gap mark is not counted as a cell mark there.

**F2 (two hidden uses of Step 1).**
- *Forward map.* The premise of ⟨ι ; a⟩ is c′(w ; (ι ; a)) ms. The body cylinder at x := w ; ι ends at c′((w ; ι) ; a). The two differ by an associator inside c′.
- *Backward map.* The inverse body cylinder at x := w ; (ι′ ; a⁻) starts at c′((w ; (ι′ ; a⁻)) ; a), and (FULL-mark) gives the mark at c′(w ; ι′). The two differ by an associator and a ; a⁻-type comparison.

Both are Step 1 for c′ at an `inv` cell, so they are covered. They should be stated, because they also use c′'s action, and they fail when c′ applies an opaque definition to x.

**F3 (index).** In spec §6.8, k is the dimension of u, u′, with maps at k = 0. The composites G ∘ F ⇒ 1 and the comparison of two F's are lifts at **k = 0**, not k = 1. Their joins are at k + 1. Nothing depends on it.

**F4 (the other outputs).** (FU) asks for every output of the former, not only (Full, ι).
- *⟨h⟩, ε_h.* Over a change (b : W → W′, h̃ : h ; a ≅ b ; h′, F) the output is a cell ⟨h⟩ ; F ≅ b ; ⟨h′⟩ over h̃. It is the lift of the composite ⟨h⟩ ; F ; ι′ ≅ ⟨h⟩ ; ι ; a ≅ h ; a ≅ b ; h′ ≅ b ; ⟨h′⟩ ; ι′. Its E is the change of ε_h.
- *ᾱ, E_α.* The same, one dimension up, with the sides already lifted.
- *Terms that use (FULL-mark).* The rule gives no cell, but a destructor or a projection π(c(p); –) may rest on it. For `inv` this is (FU) of (DES). For a property scheme it is the uniqueness of its evidence, and this is the one place where "property" is needed.

## 3. SUB

**F5 (the gap).** Proposition H reduces (SUB-lift) at β to (SUB-cons) **together with (SUB-uni) at W ⊗ Dᵏ**. For an `inv` β, the premises of that (SUB-uni) are marks on generic cells of W ⊗ Dᵏ. No mark rule derives them: `groupoid-core.md` §2.2 ("Consequence for the encoding") says so itself, since the step from "β `inv`" to its components is Lemma L, which is semantic. So from the rules alone, Proposition H does not give the comparison of two lifts at levels ≥ 2. (SUB-cons), as spec §6.9 states it, is for maps f, g only. Agda's `Binder/Sub` takes it at every k (`consCase`), so there the step is a rule, but in the spec it is not.

**Repair. Proposition U.** *Let u, u′ be parallel (k−1)-cells of 𝒦(W, Sub(L; π)), let v, v′ : u ⇒ u′ be k-cells, k ≥ 1, and let e : ι·v ≅ ι·v′ be `inv`. Then there is an `inv` cell ē : v ⇒ v′ with ι·ē ≅ e. It follows from (SUB-cons) at maps, the pseudo pullback, and the Gray cells.*

*Proof.* Write S = Sub(L; π). Let P be the pullback of ι along itself, the limit over the cospan with **both arrows marked** (spec §6.5, "all-marked lim over the cospan"). It has projections p₁, p₂ : P → S and an `inv` cell χ_L : p₁ ; ι ⇒ p₂ ; ι.
1. (SUB-cons) at f = p₁, g = p₂, e = χ_L gives an `inv` cell χ : p₁ ⇒ p₂ with χ ▹ ι ≅ χ_L.
2. Let d : S → P be the diagonal, with d ; pᵢ ≅ 1 and d ▹ χ_L ≅ 1 up to these. Let σ : 1_S ⇒ 1_S be d ▹ χ, conjugated by d ; pᵢ ≅ 1. It is `inv`, and σ ▹ ι ≅ 1.
3. (v, v′, e) is a k-cell c : u ; d ⇒ u′ ; d of 𝒦(W, P) (d applied to the boundary), by Λ on cells. All fillers of a pseudo pullback's cell must be `inv`, and e is.
4. The Gray cell c ⊗ χ is `inv` by (INV-fac) at χ. It compares c ▹ p₁ ≅ v with c ▹ p₂ ≅ v′. Its sides are the cells (u ; d) ⊗ χ and (u′ ; d) ⊗ χ and their faces, which are the cells u ⊗ σ, u′ ⊗ σ and their faces. At k = 1 it reads (u ▹ σ) ; v′ ≅ v ; (u′ ▹ σ).
5. The Gray cell v ⊗ σ is `inv` by (INV-fac) at σ. It compares v with v and has the same sides. At k = 1 it reads (u ▹ σ) ; v ≅ v ; (u′ ▹ σ).
6. Paste c ⊗ χ with the inverse of v ⊗ σ along the common sides, and cancel the `inv` cell u ▹ σ. This gives ē : v ⇒ v′, `inv` by (OP-inv).
7. Apply ι. c ⊗ χ becomes c ⊗ χ_L, which is e by Λ's comparison, and v ⊗ σ becomes a unit, by σ ▹ ι ≅ 1. That comparison enters at both ends and cancels. So ι·ē ≅ e. ∎

In other words: (SUB-cons) at the kernel pair says that the diagonal S → S ×_L S is an equivalence, so ι is a monomorphism, and a monomorphism is injective at every level. No Lemma L, no W ⊗ Dᵏ, no sphere shapes and no transport lemma are used, and v, v′ may be directed.

**(FU) for SUB then goes as for FULL**, with (SUB-cons) and Proposition U in place of (FULL-lift):
- *Forward map* ⟨ι ; a⟩. Premises at a level where ms_j = `inv`: α ▹ ι is `inv` by (SUB-mark), so (α ▹ ι) ▹ a is, and α ▹ (ι ; a) follows by conjugation, as evidence. Tail: α is `inv` by (SUB-tail), so the whisker is `inv`. Entries ∅ ask nothing.
- *Premises along an `inv` h ⇒ h′.* The Gray cell of the generic α with e is an `inv` cylinder from h ∘ α to h′ ∘ α, so (S-conj) applies. *Repleteness is not an issue*, as the author says: entries are ∅ or `inv`.
- *Uniqueness* of (F, t), of ⟨h⟩, and of the lifts β̄, relative to any boundary. All comparisons to be lifted are composites of ε's, E's and the given change, hence `inv`. At maps use (SUB-cons), above that Proposition U.
- A change of the premise-bearing cell β of (SUB-lift) keeps its premises by the same conjugation, applied at W ⊗ D^{k+1} (this one step uses chapter 8's reading of cells as maps out of W ⊗ D^{k+1}). *If those premises were met there in the first place.* That is not an extra assumption, since the change starts from a term that exists.

## 4. What is left

For these two formers, along supplied changes:
1. **(C1) for the formers inside c**, by induction on c, with FULL and SUB themselves covered. In r7 item 6's list the only former without it is planar substitution with (SLOT-coh) and (SLOT-coh⊗), and with it gap marks at a moving profile (F1). (C1) for BREP at a change of Δ is there, and its missing (C3)–(C5) are **not** needed here (§2). They are still needed for (FU) of BREP itself.
2. **O3**, the opaque case. By F2 it affects the maps F and G as well as the premise transfer. So with an opaque c there is no invariance of Full(L; c) in L from the rules, and that case must be handled by rigidity.

So r7 Q2 (iii) can be reduced for FULL and SUB: FULL needs only (C1) of the body, and SUB is closed at every level, both at argument level.

**Side result.** Proposition U makes the higher cases of Agda's `consCase` derivable from its case at maps and pullbacks. It also gives the statement that `groupoid-core.md` §2.2 lacks when it says that SUB has no uniqueness rule: uniqueness follows from (SUB-cons) at the kernel pair. Proposition H is still needed for (SUB-lift) at a **directed** β.
