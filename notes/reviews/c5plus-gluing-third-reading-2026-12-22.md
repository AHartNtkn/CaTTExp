# C5⁺ by gluing: check of the second reading's new arguments

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11 and C5. Asked: §§2, 3.2–3.4 and 4 of `archive/reviews/c5plus-gluing-second-reading-2026-12-22.md`, above all whether the gap in §4 is real and whether it can be avoided. Everything is at sketch level unless marked. §§2 and 3 below are new and have had no second reader. "Tower" means derivable inverses and witnesses at every level. "Derivably inv" means `inv` read bare or with finite evidence.*

## 0. Verdict

**The gap is real, and it is not only at the apex. It can be avoided by carrying evidence, and the way to do that is to make the apex value a term too.**

| Question | Answer |
|---|---|
| Can comparison cells always be given finite evidence? | **No.** There is one closed object Z with closed points p_w, q_w such that, for some w, an invertible p_w → q_w exists by a tower and no derivably inv cell p_w → q_w exists (§1) |
| Would a stronger evidence language help? | **No.** The argument works for every evidence language with checkable certificates (§1) |
| Does this refute C5⁺? | **No.** It concerns Z, not ⟦Θ⟧ |
| Is 𝓛^sat conservative over the kernel? | **Not in general** (§1.3). At ⟦Θ⟧, given C5⁺ for 𝓛^sat, conservativity is equivalent to C5⁺, so route (A) saves no work |
| Does route (B), evidence as data, avoid the gap? | **Yes, as a plan** (§2). Use the span translation t^J as the syntactic value at every vertex. Five items have to be written out |
| Second reading §2 (two stages) | **Passes**, with one precision (§3). Route (B) replaces its stage 1 |
| Second reading §§3.1–3.4 (corrected β lemma) | **Passes** (§3) |

## 1. The gap is real

### 1.1 A closed object with uncertifiable equivalences

This adapts the clock construction of `conjectures/answered/invertibility-certificates-r3-2026-11-23.md`. There the uncertifiable cell is a loop on an identity. Such a loop may be equivalent to a derivably inv one, so it does not by itself defeat a pullback. The version here has two different ends.

Fix a universal machine. Let Δ be the positive context with sort X and
- operations X → X for the letters of the machine presentation, for s and for t, and an `inv` cell for each word relation;
- cells u : s ⇒ t and v : t ⇒ s, with the marks of r3: u;v → 1, (tu);(tv) → 1 and (tv);(tu) → 1, all `inv`;
- points y₁, y₂ : ⊤ → X, and cells g : y₁ → y₂, r : y₂ → y₁;
- cells λ : g;r → 1, λ′ : 1 → g;r at y₁, and ρ : r;g → 1, ρ′ : 1 → r;g at y₂;
- `inv` cells λ;λ′ → 1, ρ;ρ′ → 1, t(λ′;λ) → 1 and t(ρ′;ρ) → 1.

Every source is X or ⊤, every target is X, and the rest are cells between composites of operations, so Δ is a legal positive context. Put Z := μΔ, a closed object. An input w gives an initial configuration word w₀, a composite of operations, and p_w := w₀y₁, q_w := w₀y₂.

**Lemma 1.** If the machine runs forever on w, then w₀g : p_w → q_w is invertible by a tower of derivable cells.
*Proof.* f₁ := λ′;λ is a 2-cell on 1_{y₁}, and t f₁ is invertible. That is the hypothesis on f in r3's clock criterion, so w₀f₁ is invertible. The criterion's construction uses only the action of the words from the left, so it applies to cells ⊤ → Z. So w₀λ has a left inverse, from w₀f₁ and w₀λ′, and the right inverse w₀λ′. So w₀λ is invertible. The same holds for w₀ρ. So w₀g has the inverse w₀r. ∎

**Lemma 2.** If the machine halts on w, there is no derivably inv cell p_w → q_w.
*Proof.* Use r3's bit model. E has two objects, the bits, and one cell for each label bounded by the labels of its boundary. The model is the disjoint union, over the grades γ of r3's monoid P, of copies of E truncated above degree d(γ). Here it is a left module over the words.
- Letters and s act with bit 0, and t acts with bit 1. The action on bits is join.
- y₁ is the bit 1 and y₂ the bit 0, both at the grade [x] of r3's fresh letter x. This grade has d ≥ 2.
- g, r, λ, λ′, ρ and ρ′ go to the cells of label 0.

The marks hold strictly. g;r has label 0, so λ;λ′ is the only label-0 cell on it, its identity. r;g is the identity on 0, and ρ, ρ′ are identities. λ′;λ is the label-0 endocell of the identity on 1, which is not an identity, and t sends it to one. The marks on u and v are r3's. So this is a Δ-model in 𝒱.

It sends p_w to the bit 1 and q_w to the bit 0, in the fibre of grade [w₀x]. That fibre has finite height when the machine halts. All invertible cells there are identities (r3), so there is none from 1 to 0. A derivably inv cell p_w → q_w would give one, by the soundness of the kernel in 𝒱. ∎

**Theorem.** For some w, the points p_w and q_w are joined by an invertible cell of 𝓕̂, and no derivably inv cell joins them.
*Proof.* The set {w : some derivably inv cell p_w → q_w exists} is recursively enumerable, because derivations and certificates are finite and checkable. By Lemma 2 it is contained in the set of inputs on which the machine runs forever, which is not recursively enumerable. So some non-halting w is missing from it. Apply Lemma 1. ∎

This uses the soundness sketch (Theorem K) and r3 (verified). It uses nothing about how evidence is written, only that certificates are checkable.

### 1.2 Consequences

1. **It already happens at J = pt.** Take w from the theorem.
   - *Marked limits.* The pullback ⊤ ×_Z ⊤ of p_w and q_w has no closed point, since the projection cells of a point would be derivably inv. In 𝓕̂ the pullback has one. So the syntactic pullback is not the pullback of 𝓕̂.
   - *FULL.* Let c := w₀g and P := Full(⊤; x. c inv). The binder variable need not occur in c. A point u : ⊤ → P gives, by FULL-mark at u ; ι, that c is derivably inv. So P has no point, while c is invertible in 𝓕̂.
2. **It happens at the apex.** Take the span (⊤ ← Z → ⊤) and the cell c at the apex. The ends are trivial and carry derivable marks, so this is an admissible J-point of the second reading's stage 1. The kernel's Full at r misses it. So §4 of the second reading is right, and the step cannot be saved by finding evidence for arbitrary apex data.
3. **What in the gluing survives.** `kernel-soundness.md` must not use "syntactic marked limits are limits of 𝓕̂". Three uses are safe.
   - *The pullback formula* lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ), as both readings already require.
   - *Limits in which every marked cell can be contracted*, such as a marked cone over one arrow: replace the leg over the target by the composite. Products and unmarked lax limits have no marks.
   - *Base change along a cocartesian fibration* p : E → X. A point is (a, b, e : p b ≅ f a) with e a tower. Lift e by CF-1 to b → b′. The lift is cocartesian over an invertible cell, so it is invertible, and p b′ ≅ f a is now CF-1's own cell, which is marked. So (a, b, e) is equivalent to a derivable point. The same works at higher levels with CF-hom. Hence the DESC row (§26.1) is not affected.

### 1.3 Route (A), saturation

𝓛^sat is sound and stable under substitution, as the second reading says: soundness because equivalences in 𝒱 are coinductive, and stability because a tower substitutes level by level. But by §1.1 the closed object ⊤ ×_Z ⊤ has a point in 𝓛^sat and none in the kernel. **So 𝓛^sat is not conservative over the kernel for closed objects.** A conservativity proof would have to use something special about ⟦Θ⟧. Given C5⁺ for 𝓛^sat, it amounts to C5⁺ itself: every closed cell e has a w with e ≅ w[η] in 𝓛^sat, and conservativity turns that cell into one of the kernel. Conversely, C5⁺ for both theories gives conservativity at ⟦Θ⟧. Route (A) is useful only as a statement in its own right.

## 2. Avoiding it: evidence as data

**Idea.** The gap needs an apex value that is an arbitrary point of 𝓕̂. The argument never needs arbitrary points. The J-points it uses are Gr(rec_σ), its iterates for nested binders, and what the formers make of them, and all of these are built by kernel rules. So take **terms at every vertex**, the apex included.

**Set-up.** For a cube J = Λᵐ let Γ^J be the finite context whose substitutions are J-diagrams of Γ-models with strong transitions. It has the variables of Γ at each vertex and an `inv` cylinder cell for each variable and each chain of arrows of J. It is finite, because J and Γ are. Then:
- an *evidenced J-point* of Γ is a substitution γ into Γ^J. Its transition cells are derivably inv, because Γ^J declares them so;
- each term t over Γ has a translation t^J over Γ^J, restricting strictly to faces, and t^J[γ] is a **term at every vertex**. This is the span translation of `parametricity.md` §6, which spec §9.3 already states as admissible. For coherence heads it is (HR), proved in `diagram-parametricity-r6` (reviewed);
- M at J is the set of J-points of Y_Gl over u(γ) for evidenced γ, with the output over t^J[γ].

At every vertex the syntactic side is now a given term with a derivable mark, exactly as for M at J = pt. So the handling of marks in the first review's §3 applies unchanged, and no universal property of 𝓕̂^J at arbitrary points is used.

**Why the marks stay derivable.** Let D be the class of derivably inv cells.
- *D is closed under what is needed.* These are pasting, whiskering, Gray tiles with a factor in D, recorded inverses, and conjugation. For conjugation, if θ : t ≅ t′ is in D and t′ has evidence (s′, l′), then s′;t ⇒ s′;t′ ⇒ 1 is a composite of cells in D, so t has evidence. The right side is the same.
- *Translation preserves D.* If Γ ⊢ t inv, then t^J is in D at every vertex, by induction on the derivation. Declared marks are declared at every vertex of Γ^J. inv-intro translates to inv-intro. Marks of comparison cells come from the same rule at the vertex. The cylinder over a coherence head is `inv` by r6.
- *Each rule reads and returns D.* `uni`, FULL-uni, SUB-uni and INIT take premises in D and return comparison cells marked `inv`. No step takes a cell known only by a tower.

**The formers at the apex.**
- *Limits, residuals, INIT.* Reynolds' arrow and INIT over the ends (`parametricity.md` §§6.1, 6.4) are kernel terms. Their universal properties are used only at evidenced models.
- *FULL.* At r the mark must be tested on the whole of r/J (`archive/reviews/theorem-r-second-reading-2026-12-22.md` §3). For x : ⊤ → L_r put its images at the ends, with identity transition cells. Then Full_r is the iterated Full of L_r at the three cells c_r, c₀, c₁. For FULL-uni at h, the ends of the premise are conjugate to these by h's transition cells, which lie in D, so closure under conjugation gives the premise.
- *SUB.* The same, at the generic cell.

**What has to be written out.** These are obligations, not known obstacles.
1. **t^J on cubes for every former**, chosen relative to the faces. r6 covers coherence heads, including the composable chains that occur in Λᵐ for m ≥ 2. The table of `parametricity.md` §6.2 covers the rest on spans, but not DESC, FULL and SUB.
2. **Translation preserves D**, as a complete induction over the mark rules, object marks included.
3. **Constant data.** Theorem R's proof of (B) uses that W and Γ's point are *strictly* constant along Λ. For t^J this holds only up to a cell in D. Either translate relative to the bound variables, leaving terms over Γ alone, or carry the comparison through (B). For coherence heads the comparison cell exists by FULL over pasting arities.
4. **The value over t^J[γ].** M's criterion asks that the syntactic output be a point of the contractible package in Y_𝓕. At the apex this now has to be shown for t^J, row by row, as it was at J = pt.
5. **(P) as data** (§3 below).

If these go through, C5⁺ for the kernel itself needs only the coherence of the slot laws. I recommend route (B) and expect it to work: item 1 for coherence heads was the hard part, and it is done.

## 3. The other sections

**§2, two stages.** Passes. *Precision.* (P) is a statement that a cell exists, so "families satisfying (P)" should carry the cell of (P), with its restrictions along faces, as part of the body data. Otherwise the family and its solution are not natural in J. For bodies that are terms the cell is the one computed in §3.1, and θ_c is given by a formula, so nothing is chosen there. Under route (B) stage 1 is replaced by t^J, and the cell of (P) is still needed at the ends.

**§3.1.** Passes. I recomputed the types. Naturality of β at κ is β_σ(c) ∘ (π_σ·Λκ) ≅ κ[σ] ∘ β_σ(π_X ∘ f), and the triangle gives π_σ·η_f. So θ_c = η_f ∘ (Λκ)⁻¹ has type Λc ≅ c[μΔ]. My first review's "transport along Λκ" was wrong.

**§3.2.** Passes. The induction is on the body, for all extensions 𝓕[Δ] together, and κ is never interpreted, so there is no circle. Under route (B), κ is a term by construction: it is the cylinder of c over the graph of rec at the variable model. So the appeal to the derived unit is not needed, and κ[σ] ≅ ν_σ(c) becomes the compatibility of translation with substitution.

**§3.3.** Passes. q = Λ(Φ(π_X)) is an equivalence, with inverse the leg π_gen at the generic model.
- π_gen ∘ q ≅ Φ(π_gen^X) by β, and π_gen^X ≅ 1, so this is ≅ 1.
- q ∘ π_gen ≅ Λ(Φ(π_X) ∘ π_gen) ≅ Λ(π_X^Φ) ≅ 1, by natW, the cone rule along rec_X, and η.

All these cells are marked, so q is derivably an equivalence.

**§3.4.** Passes. For η, naturality of η at π_gen·g gives (π_gen·g) ∘ η_f ≅ η_g ∘ Λκ, which is the claim. The cone cells, natW and the higher bodies use (C1)–(C4), as stated there.

## 4. Open items

| Item | Owner |
|---|---|
| Fold in §1: marked limits and FULL of the syntax are not those of 𝓕̂, also at J = pt; 𝓛^sat is not conservative. Drop route (A) as a route to C5⁺ | "Prove the whole kernel sound" (E11) |
| Route (B), items 1–5 of §2 | same thread, which already owns route (B) |
| Second reader for §§1 and 2 | requested from "Verify the repaired inner interchange proof" |
| Coherence of the slot laws | unchanged: S40 owner |
