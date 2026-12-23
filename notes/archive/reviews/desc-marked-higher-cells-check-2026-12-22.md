# Check: DESC over marked index cells of dimension ≥ 2 (2026-12-22)

Independent check of the uncommitted changes:
- `notes/desc-marked-higher-cells.md`;
- spec §9.2, the new κ_v clause, "Why the clause is needed" and "Soundness of the repaired shape";
- `archive/agda/src/CaTTExp/Descent/DescMarkedTwoCell.agda`, and its import in `archive/agda/src/Core.agda`.

**Verdict: PASS WITH FIXES.**
- The hole is real and the counterexample is correct.
- The repair is right in content: mark κ_v inv at each marked v of dimension ≥ 2.
- The definition of κ_v at odd d ≥ 3 has the transport on the wrong side. As written it does not type-check (F1).
- The Agda type-checks with `--safe` and has no postulates. Two of its stated results are weaker than the spec and the note say (F2).
- The remaining fixes are wording (F3–F6). There is also one adjacent question about DESC_{k+1} at marked variables (Q1), which this change does not cause.

## 1. Is the hole real?

Yes.

Take Γ = (x, y, f, g : x → y, α : f ⇒ g), all marked, and γ = ⊤.
- S ≃ ⊤. With every cell marked, the colimit of the constant point over the walking 2-cell is its groupoidification, which is contractible.
- Fib(⊤) is the ω-categories, so R_μ M = (M, M, 1, 1, 1).

The old marks hold for the datum (BN, BN, 1, 1, l):
- *Transversal cells.* The cells x⊗t, f⊗t, g⊗t and α⊗t of the Gray cylinder are cells between maps into γ(−) = ⊤. Every such cell is an identity, so the inv marks hold.
- *Cocartesian structure of p_x : E_x → ⊤.* This is trivial. ℓ^♮ lifts identities, and the CF-hom fibrations lie over the homs of ⊤.
- *Pullback comparisons at f and g.* E_x → ⊤ ×_⊤ E_y is E_f = 1, or E_g = 1. Both are invertible.
- *E_α : 1 ⇒ 1 with component l.* This is a natural transformation because BN = ℕ is commutative. Under L it is a lax transformation, but the fibres are 1-categories, so lax and strict agree.

Restrictions all have the new mark. The component of R_μ M at α is the transport along the cocone cell q_α : (q_y ∘ γ(α)) ∘ q_f ⇛ q_g. That cell is inv because α is marked, so the component is invertible. An invertible cell R_μ glue(e) ≅ e of Desc^μ has invertible components at f and g, call them c_f and c_g. Then E_α = c_g · R(…)_α · c_f⁻¹, which is invertible. So l would have an inverse. The argument is correct.

**Could the old text be read so as to exclude the datum?**
- The only candidate reading is that the copy Γ × {0} of the cylinder inherits μ's marks, so that E_α and E_f would themselves be inv.
- That reading cannot be the intended one, because it is unsound in the other direction. It would force E_f to be an equivalence over a non-invertible γ(f), and E_α to be invertible over a non-invertible γ(α). Neither holds for restrictions.
- The spec lists its marks explicitly, which confirms that the copies carry no marks.
- So under the old text the datum is admitted, and DESC₀ applied to it is false in Cat_ω.

The second variant is also correct. With fibres ⊤ ⊔ ⊤, E_f = 1 and E_g = swap, the datum needs an arrow a → b in a discrete category, so no E_α exists and the datum is excluded.

One claim is not verified: the note's "with (DES) a point of the empty object" (F5).

## 2. The repair

### 2.1 Well-definedness and orientation

**d = 2.** The definition is correct and well typed.
- Each component E_α(e) : E_f e → E_g e lies over γ(α)_c, up to the invertible transversal cells. It factors uniquely as the ℓ^♮-lift at the source E_f e followed by a vertical arrow. That vertical arrow is κ_α(e).
- γ(α)_! is a functor γ(f)*E_y → γ(g)*E_y over γ(x) only if the naturality cells of γ(α) have the orientation γ(g)(u) ∘ γ(α)_c ⇒ γ(α)_{c′} ∘ γ(f)(u).
- Chapter 5's right cylinder gives exactly that orientation: f⊗e : x_e ; f_b ⇒ f_a ; y_e.
- The cocone gives the matching orientation. Its 3-cell is α⊗e at the constant end: q_f ; (γ(α) ▹ q_y) ⇛ q_g. So κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g has the orientation of the cocone, as it should.

**d ≥ 3: wrong as written (F1).**
- The hom maps of CF-hom are *cartesian* (spec §9.2). At level 2 the distinguished lift of γ(v)_c : γ(w)_c ⇒ γ(w′)_c therefore sits at the *target* E_{w′}(e), not at the source.
- The cocone cell has the same shape. Chapter 5's rule for odd m gives v⊗e : (w⊗e) ; L(v_b) ⇛ R(v_a) ; (w′⊗e), so q_v : q_w ⇛ q_{w′} ∘ (γ(v) whiskered).
- The correct comparison at d = 3 is therefore
  κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f),
  a vertical cell over γ(x) between the parallel 2-cells γ(w)_! Ē_f ⇒ Ē_g. Here γ(v)_! : γ(w)_! ⇒ γ(w′)_! is the 2-cell transport.
- E_v factors as this vertical cell, over the identity of γ(w), *followed by* the cartesian lift at E_{w′}.
- The spec's γ(v)_! ∘ κ_w ⇛ κ_{w′} does not compose, because the target of κ_w is Ē_g. Its general bullet "followed by a cell κ_v over the identity of γ(w′)" is likewise wrong at d = 3.
- The pattern alternates with the parity of d, matching chapter 5's ε/ε′ rule:
  - for even d, the transport is on the source side, as at d = 2;
  - for odd d, it is on the target side.

Invertibility does not depend on orientation, so the *set* of data the repair excludes is right. But κ_v is a term the checker has to build, so its typing matters.

### 2.2 Necessity

Correct. Every component of R_μ M over a marked v is obtained by applying St(M) to the inv cocone cell q_v. So it is invertible, and so are its naturality cells. The inv mark on κ_v, read as a kernel cell (a lax transformation), asks for both, and both hold.

### 2.3 Sufficiency

Correct relative to the cited Gepner–Heine results and the cell-match assumption. I could not consult arXiv 2608.02592; the argument is checked only as an argument.
- The unstraightened points of the partially lax limit are as the note lists them.
- Pseudo along marked generators extends to composites, because κ of a composite is a composite of whiskered κ's.
- The orientations of the lax components at unmarked variables match Desc^μ at d = 1 and d = 2 (checked above against chapter 5). At higher d they are part of the cell-match assumption, which spec §9.2 already lists as open.

### 2.4 Missing constraints?

**Over unmarked 1-cells, maps do not have to preserve cocartesian edges, and they must not be required to.**

Test case: Γ = (x, y, f), f unmarked, γ(x) = [1], γ(y) = ⊤.
- Under L, the cocone cell q_f is a lax transformation γ(x) ⊗ D¹ → S (spec ch. 9 item 1, "Cells between maps").
- So S is [1] ⊗ D¹ with the end [1] × {1} collapsed. It has a non-invertible 2-cell σ : t₀ ⇒ t₁ ∘ u.
- Fib(S) is the 2-functors F out of S. Unstraightened, E_f sends the cocartesian arrow e → u_! e to F(σ)_e : F(t₀) e → F(t₁) u_! e. That is a cocartesian edge over ⊤ only if F(σ)_e is invertible.
- Every functor E_x → E_y arises in this way, because functors out of a Grothendieck construction correspond to lax cocones.

So E_f is an arbitrary map over γ(f), as both the old and the new text say. Requiring cocartesian maps would push restrictions out of Desc^μ, and R_μ would then not be a substitution map. That requirement would be right only for cocones with cartesian cylinders, γ(x) × D¹ (the (∞,1) lax colimit of Gepner–Haugseng–Nikolaus).

So in the lax-limit description, the 1-cells of Fib(γ(x)) must be *all* maps over γ(x), that is, lax transformations of the straightenings. The note should say so (F4).

**No other point constraint is missing**, at dimension 1 or above:
- unmarked v: arbitrary cell;
- marked f: pullback square;
- marked v with d ≥ 2: κ_v inv.

Cocartesianness of morphisms of descent data is a separate matter, and DESC_{k+1} handles it (but see Q1).

## 3. Agda honesty

`cd src && Agda_datadir=/opt/agda27/data LC_ALL=C.UTF-8 /opt/agda27/bin/agda --safe CaTTExp/Descent/DescMarkedTwoCell.agda` exits 0.
- No postulates, no pragmas, a self-contained Prelude.
- `Core.agda` imports the module. I did not re-check the whole of Core.

What is faithful:
- `Datum`, `OldOK`, `R` and `bad` model the γ = ⊤ shadow faithfully. Over ⊤, κ_α = E_α, and the old marks are E_f and E_g iso.
- `bad-old`, `restr-new` and `bad-new` are what they claim to be.
- `Mon` has no associativity law. That is harmless, and the header says so.

**F2. DMap is not a weakening of maps of descent data.**
- A genuine 1-cell of Desc^μ has, besides φ_x and φ_y, components c_f, c_g ∈ E′_y at f and g, with naturality equations. Its α-compatibility is E′_α · c_f ≡ c_g · φ_y(E_α).
- DMap drops the f and g equations. That weakens it.
- But its field φα : φ_y(E_α) ≡ E′_α is the α-compatibility *at c_f = c_g = e*, which strengthens it. So DMap is incomparable with genuine maps, and the brief's "it makes no-glue stronger" is only half right.
- Concretely, `no-glue` is false for genuine lax maps. Take φ = 0 : M → ℕ, c_f = 0, c_g = 1. Then every equation holds: 1 + 0 = 1 + 0 at α.
- The intended statement is about *isomorphisms*, whose c_f and c_g are invertible. For ℕ⁺ that forces c_f = c_g = 0, and then 1 = 0. So the mathematics stands, but the file checks only the strict case.

So "the new clause is invariant under isomorphism of descent data" (spec and note) and "no restriction maps to it" (note, header) claim more than is checked.

Fix, either of:
- (a) Add c_f, c_g to DMap with the three equations and require them invertible. Add associativity to `Mon`, and prove `new-transport` by conjugation, E′_α⁻¹ = c_f · φ_y(c) · c_g⁻¹.
- (b) Keep the file, but call DMap "maps with identity components at f, g" in the header, the note and the spec. Then say that iso-invariance in general is argued on paper (by conjugation), not checked.

## 4. Binder/Desc0 and the checker

The claim is correct.
- `Binder/Desc0` and the native slice (`checker/src/check.rs`, `desc_datum`) accept only discrete colimits μ(X, i_j : A_j → X) with grpd₁ pieces. Anything with arrows or marks is rejected, as the `16-desc` negatives show. So no positive-dimensional index variable occurs.
- `Kernel.agda`'s `kg` is the same interface.

Accuracy fix (F6). The note says "no other Agda module encodes Desc^μ at a general index". But `Descent/EffectiveGroupoidQuotient`'s `SetDescent` hypothesis is a 1-truncated Desc^{all} over an index with relation cells. It is unaffected because its fibres are sets, so every κ is inv automatically. `Descent/GraySquare` (an unmarked edge) is unaffected as well.

## Fixes

- **F1** (spec §9.2 bullets 1 and 3, note §2 and §5). Restate κ_v with alternating variance:
  - even d: E_v = κ_v ∘ (lift at the source), with κ_v : γ(v)_! ∘ κ_w ⇛ κ_{w′} over the identity of γ(w′);
  - odd d: E_v = (cartesian lift at the target) ∘ κ_v, with κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f) over the identity of γ(w);
  - the variance is that of the CF-hom level d − 1 (Def. 3.2.3), matching chapter 5's parity rule.
- **F2** (Agda, note §1, spec "Why"). Apply (a) or (b) of §3.
- **F3** (spec). Replace "*Independently checked*" with "independently checked, with fixes" and cite this review.
- **F4** (note §3, spec soundness paragraph). State that the 1-cells of the limit's vertices Fib(γ(x)) are all maps over γ(x), because the cocone cells are Gray-lax. Cocartesian maps would be wrong.
- **F5** (note §1). Drop "with (DES) a point of the empty object", or give the derivation. Unsoundness in Cat_ω and a derivably inv non-invertible cell already suffice.
- **F6** (note §4). Mention `EffectiveGroupoidQuotient` (unaffected, set fibres).

## Q1. Adjacent question, not caused by this change

The note's §3 says the higher cells of Desc^μ are unchanged. Check this against marked variables.
- At μ = all, DESC_{k+1} puts no condition on θ.
- Take Γ = (x, y, f) marked, γ = ⊤, u = ⊤ and u′ = D¹. Take θ = (0, 1, θ_f = the arrow 0 → 1), with θ_f non-invertible.
- If θ is a cell of Desc^μ, DESC₁ gives v with (v, v, 1) ≅ θ. That forces 0 ≅ 1.
- So either the kernel's k-cells of Desc^μ have inv components at every inv-marked comparison (the old d = 1 mark, and now κ_v), or DESC_{k+1} at μ = all already has a hole at marked 1-cells.

In the first case the new mark *does* constrain the higher cells, correctly. The wording "unchanged" should then say that. The owner should confirm which reading the kernel uses (Desc^μ_cc in `marks-soundness.md` §11.2 names only the unmarked variables).
