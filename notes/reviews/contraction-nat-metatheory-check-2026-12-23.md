# Check of `contraction-nat-metatheory.md` (PR 3475), with the canonicity argument for a general C first

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Read in full. The point asked about is canonicity for a general type C (§§1 and 4 of the note). Soundness in C is my `reviews/morphisms-by-contraction-soundness-2026-12-23.md` (PR 3469), which uses the same Yoneda argument as §2 here. Argument level.*

## Verdict

**The rows hold, and canonicity holds for a general C.** There are three write-ins, K-1 to K-3, and none changes a conclusion.
- K-1 is a real imprecision in §4: the glued value is not componentwise when the target is a last structure.
- K-2 makes explicit a step of §1 that is used without being stated.
- K-3 says where the morphism program goes for the algorithm.

| Section | Verdict |
|---|---|
| §1, canonicity by the translation: c° ≡ p⟨h⟩ by determination | **holds**. Determination is sound for any C (my check, §3), and the cell is a term over the arity, so it is natural (K-2) |
| §2, Theorem R: C a left fibration over σ/Str_J(Δ)^{str}, solutions the cocartesian lifts at p | **holds**. "Comparison of T" goes, as claimed, since T(h) := 1⟨h⟩ is an instance |
| §3, T5 in Gl^{(J)}: §62.3's H4′(b) together with the package | **holds** |
| §4, canonicity directly | **holds with K-1**: the glued value is Yoneda in Gl, and is not "the C-part's transport of p_C along h_C" when T is a last structure |
| §4, the algorithm | **holds with K-3** |

## Canonicity for a general C

**The row, stated so that it does not depend on how T is glued.**
1. *In Gl.* Gl is a model of the other rules, with morphisms of structures pseudo. Theorem R in its relative form in Gl makes the ends a and b of C natural. T is a functor on strong morphisms by H4′(b) in Gl^{(J)}. That covers glued last structures too: those are not componentwise (§10.4 of the canonicity note), but they are functorial. So the glued elements of C form a left fibration F_Gl over the coslice σ/Str_Gl, and 1_σ is initial there. Put p⟨h⟩_Gl := the cocartesian lift of p along h. Its solution space is contractible.
2. *Its syntactic part is the syntactic term.* The projection Gl → 𝒮 preserves the glued formers, so it carries F_Gl to F_𝒮 and the lift to a natural section of F_𝒮 with value p at 1_σ. The rule in 𝒮 gives another such section, p⟨h⟩. **By determination in 𝒮** (the rule at the type of the cell between them) the two are ≡. So the glued value has p⟨h⟩ as its syntactic part, up to a cell of 𝒮.
3. *Its C-part* is the transport in the C-part of the glued target.
   - If T is componentwise (limits, linear sources), that is T_C(h_C) applied to p_C, which is what §4 says.
   - If T is a last structure, the glued target is (P, U_syn, x) with P the last structure over G(U_syn), and the C-part of the transport lives in P, not in U_C.

   **K-1:** §4 should read "the transport of p in Gl, whose C-part is the transport in the C-part of the glued target". Canonicity reads C-parts only at free shapes (§10.4), so nothing downstream changes.
4. *Read-off.* A closed arrow e_Θ w → e_Θ w′ built with p⟨h⟩ has a glued value by 1–3, so the read-off at free shapes applies as for every other row.

*No general C escapes.* Step 1 uses only that C is a space-valued functor on the coslice. That needs:
- sources over Γ;
- a covariant target;
- ends natural along strong morphisms;
- nat cells of type ≡.

These are exactly the side conditions, as checked in my soundness note. The two counterexamples there (a lax h, and a residual by a carrier) fail at the left fibration, and they fail it in Gl as in C.

## The write-ins

- **K-1** (§4): above.
- **K-2** (§1): "this cell is a term over the arity, so it is natural in the arguments". This is right because determination is the rule itself at the type c° ≡ p⟨h⟩, whose ends are terms over Γ, Δ^σ with the side conditions. Say that this type satisfies them. Its sources are those of C, and its target is that of C.
- **K-3** (§4, the algorithm): "the evaluator computes p⟨h⟩ through its old body p ▹ T(h)". At C := (T(σ) ▸ T(τ)) and p := 1 the old body is 1 ▹ T(h), with T(h) = 1⟨h⟩ itself. So at that instance the evaluator must compute T(h) at a closed h by recursion on T and on the h_d, which is the old morphism program. That program leaves the checker's trusted text, but it is still needed in the evaluator, where it has to terminate (it recurses on T). Say this in `canonicity-algorithm.md`, so that the pointer is not read as circular.

## Items

| Item | Owner |
|---|---|
| K-1 to K-3 in `contraction-nat-metatheory.md` | its author, "Review the conservativity reduction proof" |
| K-3 in `canonicity-algorithm.md` | that note's author |
