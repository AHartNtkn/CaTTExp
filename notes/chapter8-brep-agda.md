# Chapter 8 as BREP instances in the Agda binder kernel (ledger S40(e), Agda part)

*Thread "Encode BREP at general diagrams and its inverse laws", started 2026-12-16. This note fixes the encoding before the code, and records the comparison that chose it (standard 3).*

## 1. The task

Spec chapter 8 §8.0 and §9.3 (E1)–(E2), with amendments (M1)–(M4), read ⊗, I, \, / and \ᵐ as BREP instances in the multimap judgment:

- U ⊗ V := μ(X, m : (U, V ▸ X)) and I := μ(X, x : ( ▸ X)), initial models with a multimap entry (E2);
- A\C := ∀().(e : (A, Φ ▸ C)), C/A := ∀().(e : (Φ, A ▸ C)) and A\ᵐC := ∀().(e : (A, Φ ▸ C) mix(A|Φ)), each with an empty bound part and a list apex Φ (E1);
- the corollas m, tt, e^ℓ, e^r and e^m are the generic models and the legs;
- the rows and their level-0 cut goals come from Λ, β and η, curried through \ and / (Lemma R of `chapter8-brep.md`).

The Agda part asks for the same translation into `Binder/Brep` terms that `Binder/BrepInit` gives for INIT, checked on examples.

## 2. The obstacle

The binder kernel has unary maps only. Its types are ⋆ and arr A t u. A multimap with n ≠ 1 inputs is not a kernel type. Today the multimap judgment lives in `Gray/Biclosed`'s own syntax, with planar substitution and the checker `infer`, and it reaches the kernel only through the mm/mmc heads, whose side conditions run `infer` (`Binder/Multimap`, `MultimapCells`). (E1) and (E2) need multimap types inside a BREP telescope and as Λ's type, so some kernel reading of multimap types is needed first.

## 3. Options compared

**A. BREP inside `Gray/Biclosed`'s syntax.** Add ∀-formulas and Λ, π, β, η terms to `GB.Fm` and `GB.Tm`, and extend `infer`.
- *Can do:* time slots, gaps and the `here` templates are already there, so the cut goals at every slot can be stated directly.
- *Cannot do:* reuse `Binder/Brep`'s positivity, tags, cylinders (the cone rule) or the certified binder checker. All of that would be rebuilt on a second syntax. The result would not be `Binder/Brep` terms.

**B. Formal lists in the binder kernel.** Add an object former ⟪S₁, …, S_k⟫ for k ≠ 1, the kernel reading of an input list. It has no universal property, and ⟪S⟫ is S itself. Read the multimap type (S₁, …, S_k ▸ T) as arr ⋆ ⟪S⟫ T. Add one-slot planar substitution as a former: for g : ⟪Φ⟫ → S_j, the slot action ⟪L, g, R⟫ : ⟪L, Φ, R⟫ → ⟪L, S_j, R⟫, with f ∘_j g := ⟪L, g, R⟫ ; f.
- *Can do:* BREP's formers at a list apex become ordinary `Binder/Brep`-style formers with W := ⟪Φ⟫:
  - Λc : ⟪Φ⟫ → ∀Δ.Ψ;
  - legs, e.g. e^ℓ = π : ⟪A, A\C⟫ → C;
  - β : ⟪A, Λc⟫ ; π ⇒ c and η : Λ(⟪A, f⟫ ; π) ⇒ f.
  
  A multimap entry of Δ is a map out of a list, so positivity, tags, the cone rule and BrepCoh's laws carry over. The certified binder checker checks the examples.
- *Cannot do yet:* the coherence of slot actions (associativity, units and interchange of two slots, as invertible cells). The instance types never need it. Rows at an inner slot, and cut goals at levels ≥ 1, do. This is the kernel form of the multimap judgment, spec §8.1's open item.

**C. Read multimap inputs through GrayForm's ⊗**, as the mm heads do.
- *Defect:* BREP's U ⊗ V := μ(X, m : U ⊗ᴳ V → X) is then ⊗ᴳ itself, trivially, so the translation would test nothing of S1′.

**Decision, by the comparison: B.** It is the only option that produces `Binder/Brep` terms and makes the instances non-trivial. Its missing piece, the coherence of slot actions, is exactly what the spec names as the kernel's added judgment (§8.0 item 1), so it is not a defect of the encoding. A's strength, stating the cut goals at time slots, is kept by checking B's level-0 goals against `Gray/Biclosed`'s template types under a reading of `GB.Fm` into kernel objects (`Binder/GrayFormEmbed`, with ⟪–⟫ for lists).

## 4. Plan

1. `Binder/MList`: the list former ⟪–⟫ (k ≠ 1) and the slot action, as a binder interface. Examples: types of slot actions, and rejection at a bad slot.
2. `Binder/BrepMM`: Brep's formers with (E1) list apices (W := ⟪Φ⟫, cone-target entries containing the apex block exactly once and never in an output; Φ may be empty, per M1–M3) and (E2) multimap entries in Δ (sources are lists; positivity reads T as the target). Gap marks (M4) are carried as entry marks.
3. `Binder/BrepGB`: the translation. ⊗, I, \, / and \ᵐ become their BREP instances. The corollas m, tt, e^ℓ, e^r and e^m become generic models and legs. Then the unit and pair rows at the outer slots, and their level-0 cut goals, become β/η terms. Each is checked with the certified checker, and the image's type is compared with the translated `Gray/Biclosed` type.
4. Independent honesty review, then merge. Open after this: rows at inner slots, and goals at levels ≥ 1, which need the slot-action coherence.

## 5. Status (2026-12-16)

Steps 1–3 are done, with `Binder/MList` folded into `Binder/BrepMM`, except the M4 gap marks (step 2) and \ᵐ with its corolla e^m (step 3), which are open items (e2) and (e5) below. The formula reading is BrepGB's own `fmT`, not `Binder/GrayFormEmbed`: ⊗, \ and / are read as BREP instances, not as GrayForm's heads.

- **`Binder/BrepMM`.** The formers are `lst k` (⟪S₁ … S_k⟫, k ≠ 1, with ⟪S⟫ := S), `act a n b` (the slot action ⟪L, f, R⟫ : ⟪L, Φ, R⟫ → ⟪L, S, R⟫ for f : ⟪Φ⟫ → S, a + b ≥ 1), and residual BREP `rsd`. Residual BREP is Θ = pt with a list apex Φ (n objects) and k ≥ 1 cone-target entries (L_i, Φ, R_i ▸ T_i), over a positive or empty Δ. Its formers are ∀, π_g, Λ, β_g, β⁻_g, η, η⁻ on maps. The L_i, R_i and Φ are free of Δ, and T_i is a sort or free of Δ. (E2) instances whose input lists are free of Δ (⊗, I) are Brep's own ∀ at pt, because INIT's positivity admits an X-free list source.
- **`Binder/BrepGB`.** This is the translation from Gray/Biclosed syntax. The formulas ⊗, ⟦D⁰⟧ (read as I, identification A1), \ and / are translated. So are the corollas m, pt, e^ℓ and e^r, and the one-slot composites f ∘ (1_L, g, 1_R) ↦ ⟪L, g, R⟫ ; f. At level 0 the goals c and ε are translated for pairR and unitR at L = R = [] (π and β at the model (Z, b)) and for evLR and evRR at every Φ (Λb and β of the residual).
- **`Binder/BrepGBExamples`.** For every translated example term, the certified checker's type for the image equals the image of Gray/Biclosed's inferred type, and that type is well formed. There are further kernel examples: η and η⁻ of residuals, η for ⊗, two-entry and nonempty-Δ residuals, and the list and slot formers alone. Each negative example fails only its side condition.

Open, owned by this thread (ledger S40):

- (e1) The slot-action coherence. This is needed for the inner-slot rows and for goals at levels ≥ 1.
- (e2) \ᵐ. It needs a mix mark, which `Binder/Mark` does not have.
- (e3) Multimap entries of Δ whose input list contains a sort.
- (e4) Λ, β and η on cells, and the inverse laws and coherence clauses, for the residual formers.
- (e5) The gap marks (M4) as entry marks.
- (e6) The probe corolla and the probe row are replaced by clause (a′) (`chapter8-brep.md` §7.9, independently checked). **n = 0 is done** in `Binder/BrepGBMark`. There κ₀ := Λ(⟪C/I, pt⟫ ; e^r) : C/I → lim_{pt} C is marked inv by a mark clause. The clause belongs to a standalone mark judgment (MARK) ∨ (a′₀), not to the kernel's main one, and (DES) gives κ₀ an inverse. At n = 0, (a′) is only the residual's unit law C/I ≃ C. Open: the clause's renaming and substitution laws, and n ≥ 1,: it needs an image for ⟦Dⁿ⟧ and the slot action on cells, which is part of (e1).

## 6. Binary multimaps and the slot laws (2026-12-22)

Thread "Settle chapter 8's multimap judgment" (S40 owner again), with S26j's binary remainder. Binary multimaps are maps out of `BrepMM`'s list former: (S₁, …, S_k ▸ T) is ⟪S₁ … S_k⟫ → T, and cells between them are ordinary kernel cells. What `BrepMM` lacked was any law for planar substitution.

- **`Binder/BrepMMSlot`** adds the laws as formers in both directions, over `BrepMM`'s signature:
  - ⟪L, α, R⟫ on k-cells, for every k ≥ 1, whose boundaries are the images of the whole boundary tower;
  - `nest`, the associativity of planar substitution, which includes functoriality in f;
  - `unit`;
  - `swap`, the interchange of two disjoint slots.
- **Side condition on ⟪L, α, R⟫.** A kernel cell is lax: its time slot is last. A ⊗ – is 2-functorial on lax cells, but – ⊗ B only on oplax ones (spec §8.4). So with R nonempty, every tower cell of level ≥ 1 must be `inv`. That case is argued from Q1: an invertible lax cell is also oplax. It has not been checked independently. The honesty review found this. The first version had no such condition, which is unsound for a lax α with R nonempty.
- **`Binder/BrepMMSlotExamples`** checks:
  - the laws, with negatives;
  - the **inner-slot unit row** at L = [A], with its level-0 cut goal ε : ⟪A, Λx⟫ ; c ⇒ b. It is built by Lemma R, currying through \: an associator, `nest`, ⟪A, β_I⟫ and the residual's β. This is the first inner-slot row in Agda;
  - c of the row at R = [W];
  - A1 as a standalone mark clause, so that (DES) gives (!_I)⁻ˡ : ⊤ → I;
  - weakening, and κ_{A,W} := Λ_{A×W}(c_A, c_W) : ⟪A, W⟫ → A × W;
  - **the pair row at an inner slot** (2026-12-22). At L = [A], from b : ⟪A, U, V⟫ → Z, the example builds c := ⟪A, π_{(A\Z, Λb)}⟫ ; e^ℓ : ⟪A, U ⊗ V⟫ → Z and its level-0 cut goal ε : ⟪A, m_{U,V}⟫ ; c ⇒ b, with the exact type checked, the same way as the unit row. At R = [W] it builds c only. The left evaluation row at apex [U, V] is residual BREP's Λ and β with n = 2. The example checks their exact types, plus one negative (a body whose apex is not after A). The other evaluation rows at a nonempty apex are the same former (`rsd rLam/rBeta`) at other n and at shape [(0,1)]; they are not checked here;
  - **Λ and β on cells for the left residual** (2026-12-22, part of (e4)). These are the formers `rl n` and `rb n d` of `BrepMMSlot`, over residual BREP's Λ telescope for A\C with an apex of n objects and a cell body. `rl` gives Λα : Λ∂⁻α → Λ∂⁺α at every level. `rb` gives β at 2-cell bodies, (⟪A, Λα⟫ ▹ e^ℓ) ∗₁ β_v ⇛ β_u ∗₁ α, and its reverse. The examples check:
    - the exact types of Λ at a 2-cell and a 3-cell;
    - β's type, against a hand-built composite whose two sides are both well typed;
    - four negatives, including a nonempty Δ.

    These are the left evaluation row's level-1 goals c and ε, in the case where the faces are Λu and Λv and the collars are β_u and β_v. Arbitrary collars, and the invertibility of ε, are not encoded. **Only \ is encoded.** A lax cell of maps ⟪Φ⟫ → C/A is a multimap (Φ, D¹, A ▸ C), with the time slot before A. So it is not a kernel cell of ⟪Φ, A⟫ → C, and / needs the time slot in its gap (spec §8.3). That needs multimaps with a time slot inside the list. **Still open in (e4):** η on cells, β at bodies of dimension ≥ 3, the inverse laws, the cone rule on cells, and Δ nonempty;
  - **clause (a′) at n = 1** (2026-12-22, part of (e6)). ⟦D¹⟧ is μ(X, s, t : ⟪⟫ → X, g : s ⇒ t), with its generators given by Λ at the generic model. κ₁ : T/⟦D¹⟧ → lim_{(D¹)°}(const T) is Λ of a cone:
    - its legs are the time-slot readings ⟪W, e_s⟫ ; e^r and ⟪W, e_t⟫ ; e^r;
    - its cell is ⟪W, e_g⟫ ▹ e^r (the slot action on a 1-cell), followed by a right unitor.

    The specified cone has p_f : p_y ⇒ p_x ; F, so the legs are swapped. This is the ° of (a′): the version with the arrow not reversed is checked to be rejected. (a′₁) is a standalone mark clause, as (a′₀) is in `BrepGBMark`. With it, (DES) gives κ₁ an inverse; without it, (DES) does not. **n = 2 is also done** (§8 of the examples). κ₂'s cone uses the time-slot readings of e^r at all five generators of ⟦D²⟧. For the generating 2-cell this reading is the slot action on a 2-cell, `sc` at k = 2. Unitors and one coherence 3-cell correct the boundaries. The examples check:
    - the exact types of the pieces and of κ₂;
    - that the cone with the 2-cell not reversed is rejected, so (D²)° reverses both the 1-cell and the 2-cell (the total dual; every dual of a disk is again a disk);
    - (a′₂) as a standalone clause.

    Unlike n = 1, κ₂ needs one coherence 3-cell (`cohα`, a unit coherence over the D² pasting context). The examples suggest a uniform construction: the legs are `sc` at every level of the generator tower of ⟦Dⁿ⟧, whiskered by e^r, with the arrows of Dⁿ reversed, corrected only by unitor and whisker coherences of the specified cone. This is unchecked beyond n = 2; see Open. **Open in (e6):** the general n as one Agda definition (n = 0, 1, 2 are separate examples), the clause's renaming and substitution laws, and the clause in the kernel's main mark judgment;
  - the (×-out) row types (types only; inhabitants need C1′ and the gap mark, which belong to thread "Get the groupoid core by comprehension").
- **Open:**
  - the inverse laws of each pair and the higher coherences between the laws;
  - ⟪L, α, R⟫'s compatibility with composition of cells;
  - the laws in `CaTTExp.Kernel`'s combined signature;
  - A1 in the kernel's main mark judgment;
  - the goals at levels ≥ 1 of every inner-slot row. They need the slot laws' action on cells (e1). Λ and β on cells for the left residual are now encoded (above);
  - the pair row's ε at R nonempty. It needs ⟪–, β_⊗, W⟫, which is a cell in a slot with inputs to its right, so β_⊗ must carry an `inv` mark. No mark function here gives it one;
  - (e2)–(e6) as in §5.
