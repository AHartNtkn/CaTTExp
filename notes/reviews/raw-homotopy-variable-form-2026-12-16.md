# Independent check of `notes/raw-homotopy-variable-form.md` (ledger S66(d))

*Thread "Check Response 222 for coherence insertion", 2026-12-16. Independent reviewer of PR 974. I checked the note's claims against the sources it re-runs: unit-condition r4 Responses 6, 8, 15 and 16, unit-condition r5 Response 1, and `lax-sc-completeness.md` (Theorem 1, Lemma 4.2, §3.3). I also checked them against spec §2.2. I did not start from the note's conclusion.*

## 0. Verdict

**The note holds at argument level.** S66(d) closes at argument level, given Theorem 1 of `lax-sc-completeness.md`. I found no gap. Five points are corrections to wording or supplements, listed in the table. None of them changes the conclusion.

| Claim | Verdict |
|---|---|
| F1: H^V_Δ → 𝔉(Δ) is a globular trivial fibration | **correct**. A lifting problem at prescribed parallel raw faces t, u and a cell c : ⟦t⟧ → ⟦u⟧ is exactly FULL at the type t → u. Theorem 1 gives it. Theorem 1 does not depend on r4/r5/r9 (`lax-sc-completeness.md`: its inputs are Steiner generation, (B), (C), strengthening, Lemma 1.3, Theorem B). So using F1 inside the proof of the directed unit (R16) is not circular. *Wording:* "stronger than what the full-support sources prove" is inaccurate. For the full-support rule, r9 Response 1 also gives the trivial fibration at every cell (`lax-sc-completeness.md` §3.3). The real difference is that F1 is direct and does not go through the directed unit |
| F2: Var = projected generating support | **correct**, but the citation is too narrow. Lemma 4.2 is stated over pasting contexts. The note uses it over arbitrary globular sets (R50/R51 support arguments). The same induction works there: in a free strict ω-category on a polygraph, the closed generating support of σ_*(x) is the union over g ∈ supp x of the closed supports of σ(g). Generators never cancel, and an identity label carries its face's support. A head's tag has full projected generating support (τ, or 1_{⟦t⟧} with Var(t) everything). *Fix:* state the extension and this one-line reason |
| F3: W_{L^V} = r⁻¹ W_L | **correct**. The check: invertibility of arrows uses only cells and L-operations. Fixed homs carry the CaTT structure of the suspended heads. On a single hom ΣΘ both coherence forms are Finster–Mimram's (variable form: `Gray/SingleHom.agda`; full-support form: ν(λΘ) has no tensor basis elements, so full support = every variable). L ⊆ L^V as rules, because full support implies every variable occurs |
| Table rows R6, R7, R8, R11, R14 | **correct** |
| R15 row (transport, two-out-of-six) | **correct**. Two-out-of-six is immediate from F3, since r preserves composition. The contractible lift spaces follow from F1 as stated |
| R16 row (disk spaces at a head's value, realization) | **correct**. R16's argument at a generic head is: take a raw representative, lift, compare two writings by lifting identities at the prescribed faces, invert the comparisons. It uses the rectangle lifting of R8/R15 only as a lifting statement at that value. F1 supplies the same statement at every value. Invertibility of raw cells over identities also comes from F1 (lift the reverse, then the cancellations, coinductively). *Wording:* in "any cell of 𝔉(Γ)", Γ is R16's name for the head's arity, a pasting context. F1 does not apply to arbitrary contexts, and is not needed there |
| r5 R1 row (acyclicity, recognition) | **correct**. The acyclicity lemma is generic in the theory. It needs E to preserve and detect W (R16 row), generators with strict retractions (ℓ of the L-ones), and E(ℓ j) ≃ E(j). For the last, a simpler argument than choosing R_{L^V} to extend R_L: E_{L^V} ∘ ℓ and E_L both preserve colimits (each is a left Kan extension of P ↦ G_P). They agree on free arity algebras, since ℓ h_P = h^V_P and both send it to G_P naturally in L-substitutions. Every algebra is the canonical colimit of its charts, so E_{L^V} ∘ ℓ ≅ E_L. The equation W ∩ J-inj = I-inj transfers formally: ℓ sends I_L to I_{L^V}, and f has the lifting property against ℓ j iff r f has it against j |
| §3, the return into H^V_Γ | **correct** |
| §0/§4: "R222's conservativity holds for two-tier L as specified" | **needs the scope** of `r222-two-tier-2026-12-16.md` §3.2–3.3. What is proved is the raw-parallel relation ≈_{A,U} (S66(b) open) and the head-free fragment, with opaque heads by Lemma 3.3 (S66(c) open). *Fix:* "for pure two-tier L (variable form), for the raw-parallel relation ≈_{A,U}" |

## 1. A cleaner way to state (iv)

The model structure of (iv) is the structure **right-transferred along r : Alg(L^V) → Alg(L)**: weak equivalences and fibrations are r⁻¹ of L's. Generating sets are ℓ(I_L) = I_{L^V} and ℓ(J_L). r preserves filtered colimits, since both theories are finitary. Every object is fibrant because every L-algebra is.

The only non-formal input is the acyclicity condition: pushouts of ℓ(J_L) are in r⁻¹W_L. Pushouts in Alg(L^V) are not pushouts in Alg(L), so this does not reduce to L. It is exactly where the note needs E for L^V, so F1 (through R16) is the substantive step. This framing confirms that F3 and the formal parts of the r5 R1 row are right.

## 2. What S66(d) now rests on

- Theorem 1 of `lax-sc-completeness.md`, which is on paper. Its non-literature inputs are Lemma 1.3 of `surface-conservativity.md` (argued, routine: compositionality and substitution stability of the strict interpretation) and strengthening (standard, not formalized). I know of no independent check of Theorem 1 itself.
- The r4/r5/r9 sources, verified earlier by other threads (per `r222-inputs-2026-12-16.md`).

So the T₁ promise for two-tier L as specified rests on these, together with the scope limits S66(b) and S66(c). Soundness is unaffected, because the kernel re-checks every inserted term (S62).

## 3. Changes and owners

- Ledger S66: (d) is marked "independently checked at argument level; closed given Theorem 1".
- The wording fixes above (F1 "stronger", F2 citation, R16 "𝔉(Γ)", §0/§4 scope) are for the author thread ("Verify R222's input responses"), which owns the note. I sent them there.
- Nothing new is unowned. S66(b) and (c) keep their owners.
