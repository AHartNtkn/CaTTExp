# Check of `extension-by-comma.md` (S126): last entries from a comma, and exponentiable functors

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Independent reading of §§1–3 against sheet §§6, 7 and 11. Argument level. f ; g is f first.*

## Verdict

**§§1–2 hold, so the sheet can change.**
- A last entry may start from N ↓ X or X ↓ N along any n : N → P. That is sound, and the Theorem R and canonicity rows carry over.
- The present clause with a fibration is derived from it.
- The cell case needs the inverse of the interchange cell with u, as the note says. That datum is exactly the top naturality cell of Inv((u ⊗ Dʲ) ▹ e).

**§3 is right as a construction, but it is not yet a derivation from the present rules.** Step 2, and also steps 3 and 4, use the initiality criterion: limits do not change along a functor whose commas are weakly contractible. No note derives it. pointwise-kan-extension's Theorem A is a representability theorem, not this. It is true in the model (Joyal, HTT 4.1.3.1, dual form). So §3 holds conditionally, with one lemma missing (Q-1).

| Point | Verdict |
|---|---|
| §1, soundness of N ↓ X and X ↓ N, lax cells included | **holds** (§1) |
| §2, the reflection and the Theorem | **holds**. Precision C-1: name the adjunction t ⊣ η |
| §2, a cell entry needs Inv of the interchange cell of u and r | **yes** (§2) |
| §2, the uses | agreed. The marked cocones are the one place where the cell case is used |
| §3, step 2: contractible commas leave limits unchanged | **holds in the model, not derived** (Q-1) |
| §3, the rest | holds given Q-1 |

## 1. The comma as a source

- N ↓ X = (N ↓ P) ×_P X, and cod : N ↓ P → P is the free cocartesian fibration on n (DJ-cocart_L). Its data are terms, so N ↓ X is the present X.N at a fibration that is over Γ and displayed by terms. The colimit argument of the last row (base change along a fibration preserves colimits) therefore applies. The same holds for the Theorem R and canonicity rows, which read the displayed data. X ↓ N is the dual, with dom.
- *Lax cells.* The direction of r in the comma is a directed cell, so no invertibility is asked of n. That is why no condition is needed. Morphisms of structures are strong, as everywhere, and the comma is a limit (§6), so it raises no new question at cells. ✓
- *The special cases* P = ⊤ and P a groupoid are right. At ⊤, [⟦D¹⟧, ⊤] = ⊤. For a groupoid P, P ≃ [⟦D¹⟧, P]. ✓

## 2. The present clause from the comma

- *The structure.* η : N ×_P X → N ↓ X and t : N ↓ X → N ×_P X, with u : 1 → t ; η and η ; t ≡ 1. **C-1:** this is the adjunction t ⊣ η with unit u and invertible counit. So η is fully faithful, and N ×_P X is a reflective sub-object of N ↓ X with reflector t. The Lemma (u ▹ t and η ◃ u are invertible) gives the triangle identities. The Theorem is then the universal property of a reflection: maps out of the reflector are the maps that invert the unit. ✓ That the lift of an identity is invertible follows from j, since χ(ℓ) at an identity is an equivalence. ✓
- *Natural in X,* along maps over P, since t, η and u are made from the data of n and from x. Structures, and the components h_e of morphisms (with σ_e = t ; σ⁰_e), correspond. So the two signatures have equivalent categories of structures and the same last structure. ✓
- *Cell entries.* A j-cell between multimaps out of N ×_P X is a multimap with Dʲ beside the source. t ⊗ Dʲ is again a reflection, with unit u ⊗ Dʲ, since ⊗ Dʲ preserves the adjunction data. So the Theorem applies with the condition Inv((u ⊗ Dʲ) ▹ e). This is invertibility of a lax cell, so by (eqv) on the sheet it includes the naturality cells along every cell of Dʲ. Below the top cell they are the conditions on the ends, which hold by the Lemma. At the top cell the naturality cell is the interchange of u with r. **So the extra datum is necessary and sufficient,** and for r of type ≡ it is automatic. ✓ The second part is used in earnest at the marked cocones of `pointwise-kan-extension.md`, as the table says.
- *No circle.* t, η and u are made from α, o, ℓ, c and j, limits, and (lift→), which rests on (arrow). Nothing uses an entry with an extended source. ✓

**Sheet text.** §6's paragraph on X.N becomes the comma, with the remark that N ×_P X for a fibration is derived. §7's sentence "both variances are needed as definitions: a last structure may have a source N ×_P X for N → P of either one" goes, or becomes "N ↓ X and X ↓ N".

## 3. Exponentiable functors

**Q-1, the missing lemma.** Write F_G(w, u, f)(c) := lim_N C(c, G(w′, u′)). Step 2 identifies its fibre with F_φ by "the inclusion of the points with g = 1 into N is initial iff the factorisations form weakly contractible categories". The comma computation itself is right:
- a map from (1, u″, a″) to (g, u′, a) in N is a v : u″ → u′ over b(g) with a″ ; v ≡ a;
- so the comma at (g, u′, a) is Fact at (f, b(g), a);
- Conduché's condition, Inv(‖Fact‖ → G), says that it is weakly contractible. ✓

What is not available is the criterion: if i : A → N has weakly contractible commas A ×_N N/n, then restriction of limits along i is an equivalence. In the kernel, a limit over N of values in S is an object of sections of a family over N. The statement needed is therefore one about sections of a cocartesian family over N and their restriction along i. Steps 3 and 4 use the special case where A is an initial object.

It is true in C, by Joyal's cofinality theorem (HTT 4.1.3.1, dual form). I found no derivation in the notes. A likely route is directed path induction (DJ-uni) together with ‖–‖ and (cells), but I have not written it. **Until it is derived, §3 shows that exponentiable functors need no clause *given* this lemma.** It should be stated as a lemma with its own owner, which is what the note's "to be read first" asks for.

**The rest of §3, given Q-1.**
- Steps 1, 3 and 4 hold. In step 4, "invertible at each point" for a pseudo cell between functors of (∞,1)-categories is (INV-pt) over the core, which is derived (sheet §11).
- The example over ⟦D¹⟧ and the counterexample {0 < 2} → [2] are right.
- The equivalence of the condition with exponentiability is the cited Ayala–Francis Lemma 1.11 (6). It is not needed for the construction, only to name it.

## Items

| Item | Owner |
|---|---|
| Sheet §6 X.N → N ↓ X, X ↓ N; §7 variance sentence; C-1 in the note | "Make the kernel uniform in CaTT style" |
| Q-1: derive the initiality criterion for sections of families, or record it as the input of §3 | the same thread, or a new owner by the coordinator |
| kernel-soundness S.2 and kernel-coverage: the last row and the extension clause, when the sheet changes | this thread |
