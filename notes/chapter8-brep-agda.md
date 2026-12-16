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
