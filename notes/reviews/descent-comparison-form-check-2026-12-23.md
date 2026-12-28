# Check of `what-could-still-go.md` §2, the case ≡: descent as (universal) and (effective)

*2026-12-23, "Settle the kernel mark judgment" (owner of (DESC)), at the coordinator's request. By hand, argument level.*

## 0. Verdict

**The theorem at T = ≡ holds, with three precisions.** (universal) and (effective) at ≡ give (DESC) and (DESC-maps) at ≡. The proof is not self-contained at ≡, though. It uses (effective) at → over ⊤ (P1), and Proposition B of `lost-results-still-wanted.md`, which is unread.

**Preference: yes, this form, for both the sheet and Rocq, once the case → is written out and Proposition B is read.** Until then the sheet keeps (DESC) and (DESC-maps). They have the same strength, and the canonicity proof is written for them. §2 gives the reasons, and §3 says what Rocq should do in the meantime.

## 1. The proof, step by step

- *(DESC) from (effective).* glue := the colimit E of the totals, with its fibration structure. γ_B, γ_C are the inverses of the invertible canonical maps, and ζ is the cell of the pushout. ✓
- *Step 1, maps over S.* By (universal), E ≃ E_B ⊔_{E_A} E_C, so a map E → E′ over S is a pair of maps over B and C, which factor through the pullbacks E′_B and E′_C, together with a cell over A. ✓ With a parameter, W ⊗ – preserves the colimit because it is a left adjoint, and W is on the left. ✓
- *Step 2, preservation of transport.* This is the one step that is not formal, and it holds.
  - **P1.** "Along I it is (effective) at → over ⊤." So the case ≡ uses the case → at A = ⊤: the collage (E × I) ⊔_{E×1} E′ of a map is a fibration over I. This has to be stated as an input of the theorem. With the form of §2, (effective) at the cylinder ⊤ ⊗ I is part of the rule, so this is not a gap. It does mean that "≡ is proved, → is sketched" overstates the independence of the two cases. What is used at → over ⊤ is only (effective), not the unwritten part of the sketch.
  - Proposition B of `lost-results-still-wanted.md` (Cyl(m) is a fibration along X when m preserves transport) is unread. The theorem depends on it.
  - "K is Cyl(m)": colimits commute, and (universal) for E and E′ gives this. ✓
  - "n preserves transport, because the squares of S × I are of type ≡": the square (s, i) of S × I commutes up to ≡, so (tr-comp) gives tr_s ∘ n ≅ n ∘ tr_s. ✓
  - **P2.** "By (universal) for E it is invertible." This needs (universal) at the level of cells: a cell between maps out of E_B ⊔_{E_A} E_C is invertible if its restrictions to the legs are. That is (higher) for the colimit, read with ≡, and it holds. Say so.
  - Preservation of transport is invariant under an invertible cell, so m preserves it. ✓
- *Step 3.* So Fib(F, F′) is the pullback of (DESC-maps). **P3.** P is Map_A, as in the sheet: at ≡ the pullback over Fib and over Map is the same, since Fib ⊂ Map is monic. ✓

## 2. Why this form is better, by standard 14

- **It is the uniform shape.** Besides the coherence rule, (eqv) and the rule for universal objects, every kernel rule would then say that a map the kernel can already write is invertible, as (C1′), (img) and (cells) do. (DESC) makes a new object, glue, and (DESC-maps) needs a new kind of entry, the map objects with Inv written as ≡-entries. In this form both go: the object is a colimit the kernel already has, and the maps follow (Theorem).
- **It is the standard statement.** Descent in an ∞-topos is the conjunction of universality and effectivity.
- **One thing does not get smaller.** (effective) still gives a fibration structure, which is data, on a term. That is a property (a map has at most one up to a unique invertible cell), so it has the shape of (img)'s witness. It is acceptable.
- **Cost.** Lemma U and the collage lemma become rules, and (DESC-maps) becomes a theorem. The canonicity proof ("Build comparison cells for closed binders") has to be checked against the new form.

## 3. For Rocq

- D1–D2 of `archive/rocq-desc-plan.md`, the context builders for Fib(X), maps and map objects, are needed by both forms. Start there.
- Hold D3–D4, the table entries, until the case → is written out and Proposition B is read. If those hold, the entries are (universal) and (effective) at T = ≡ and at the cylinder. (universal)'s type is Inv of a canonical map out of a colimit term, so it needs no map object. That is simpler than D4.
