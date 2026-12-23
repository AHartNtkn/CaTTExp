# Check of `matching-of-chosen-cells.md` (PR 2525), and of the corrected coherence-head case of Theorem G

*2026-12-23, by "Check kernel derivations and research answers", at the coordinator's request (S66). Read against main after PR 2525, together with `desc-cocone-route-check` §4.6 as corrected ("Coherence heads"), `layer-decomposition.md` Theorem L, and the uses of (LF) in `conservativity-reduction.md` §11, `displayed-fillers.md` and spec §5.4.2.*

**Verdict: CORRECT at argument level, with M1–M5.**
- The sphere recursion of §2 step 4 fits Theorem G's order and is not circular (M4).
- The claim that (LF), (LF-χ) = (Late) and T-1 are not needed **for Theorem G** holds, given Lemma 1's hypothesis on ≈ (M5).
- Before the conventions are removed from the spec, two things need doing: canonical normal forms in (CL) (M1), and a check of the other uses of (LF) (M5).
- The corrected coherence-head paragraph of §4.6 agrees with §2 here. It replaces my point C-1 (`theorem-g-check` §6.4), which asked for a decorated comparison that does not exist in general, as §2 notes.

## 1. Word heads (§1)

- **Lemma 1 (a): right.** In a linear pattern, two index cells meet either at a cut j where one of them is a whisker of dimension j + 1, or at the top cut of the moving cells, both of dimension j + 1. In both cases they cannot be interchanged.
- **Lemma 1 (b): right, including Tr_n (M2).** Over a cell e of Dⁿ, the leg over a whisker at cut j has dimension ≤ j + 2 + dim e. Legs that meet are composed along the cut j + 1 + dim e. So one of them has dimension at most (cut) + 1, and it is a whisker. The count is the cone's count shifted by dim e on both sides, as the note says. Co-shapes are dual.
- **Lemma 2: right, with M3.** It uses two facts:
  - two pastings with the same 𝔉-image are related by the strict ω-category laws. That is the definition of 𝔉;
  - the whiskers of a layer are determined by the 𝔉-image together with the order of the layers, so that a change of order is an interchange.
- **M3.** The second fact is **not** Theorem L as stated. Theorem L is existence, plus "every pure term of that type is joined to it". It is a standard property of composites of atoms in strongly loop-free Steiner complexes. Cite it (Steiner 2004 on composites of atoms, or a layering result such as Hadzihasanovic's), or prove it in `layer-decomposition.md`.
- **Proposition C, words:**
  - Step 1 is right: rules applied at subwords change outer labels only through their arguments, and substitution keeps the order fixed by Lemma 2.
  - Step 2 is Lemma B's counting.
  - Step 3 is Lemma U.

## 2. Coherence heads (§2) and the corrected case of Theorem G

- **(CL) is a legitimate choice.** It is a function of the class of (Q, B). It is made in order of dimension and is stable under substitution. It has the prescribed type.
- **M1 (canonical normal forms).** N(s) ends at P(nf s). R2 says that nf is determined only up to rebracketing. For N(s) ; ψ₀ to compose literally, (CL) needs one of two things:
  - a canonical normal form, for example fully left-bracketed, with s₀ that form; or
  - N(s) followed by a fixed rebracketing comparison P(nf s) → P(s₀).

  Either is easy. Without one, (CL) is not well formed as written.
- **Steps 1–3 of "What R2 needs": right.**
  - The middle parts are literally the same term.
  - The arguments are handled by R2 in the inner recursion, at smaller weight.
  - The outer parts N(s), N(s′) are made factor by factor of the same splitting heads, applied to values of faces, so of index dimension n − 1.
- **M4 (step 4, the sphere recursion): fits, and is not circular.** State Theorem G as Σ_n: *for every k, every k-sphere of comparisons between computed values at index dimension n is filled*. The proof is then:
  - an outer induction on n, assuming Σ_m for all m < n. The base case is the dimension where no face values occur, handled by follow-up §3.1;
  - inside n, the recursion on (weight, number of heads) of §4.6.
  
  Step 3 uses the hypothesis only at face values, which have index dimension n − 1. Step 2 uses the inner recursion only at arguments, which have smaller weight. G1, follow-up §3.1, HSS and Lemma U hold for spheres in every dimension, as §4.6 says. So the proof of Σ_n at k-spheres has the same shape as at loops. No use is at the same (n, weight, heads). §4.6 should state Theorem G in this Σ_n form, not as a remark after the proof.

## 3. The claim that (LF), (LF-χ) and T-1 are not needed (M5)

**For Theorem G: right.**
- For word heads, Lemma 1 rules out every interchange of two index cells and of two legs. So any fixed filler works, and the order of interchangers that pass each other (T-1) cannot create a braid. Interchanges of a leg with an index cell are the case Lemma U handles.
- For coherence heads, (CL) replaces the convention.
- This needs the hypothesis of §4 item 4: that surface ≈ uses only (A), (U), (D₀), clause (ii) and congruence. (D_j) with whiskers of dimension j + 1 is covered.

**Before the spec drops them:**
- Keep (LF) as one admissible filler. Make (CL), (N′) and B-3′ the requirement, as §3 suggests.
- Fix M1.
- Check the other uses of (LF).
  - `conservativity-reduction.md` §11 uses it for (N′) compatibility. It says "(LF) needs no further clause". That is unaffected, since (N′) stays.
  - `layer-decomposition.md` uses it only to write admissible fillers.
  - `displayed-fillers.md` (Fill) bundles (LF), (Late) and T-1 into the filler requirement. That is what changes.
  - I found no other place where (LF) is a hypothesis of a proof. If one is found, the convention cannot be dropped there.
- (CL) is needed. A per-occurrence choice produces Example X, according to the dimension-3 search in `displayed-fillers.md`. That search is consistent with this note.
