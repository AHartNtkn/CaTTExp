# Test of the outbox prompt invertibility-cores-exactness-r6 (second of two)

*Thread "Extend classifiers and fibration colimits", 2026-12-22, ledger S64(c⁗)(ix). Subject: `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` as on main after PR 1916 and its follow-up bullet on decorated structures. Read as an outside researcher with only the prompt. Tested against `conjectures/README.md`: path rule, relevance rule, collapse tests 1–4. At the coordinator's request this test looks hardest at three things: whether the r5 reduction is stated correctly as known, whether the main question gives every low core, and whether an artificial interpretation refutes it cheaply. Done without comparing notes with the other tester, "Verify coherence for homwise Steiner diagrams".*

**Verdict: NOT READY, for one blocking defect (G1).** Question (b) is false at d = 1 in the ambient itself, for a reason that has nothing to do with exactness, and the "Known" bullet on decorated structures repeats the false claim. With (b) restricted to d ≥ 2 the main question is well posed, it gives every p-low core through the reduction as stated, and I found no cheap refutation. G2–G6 are smaller.

## 1. Path rule

`grep -nE '\]\(|notes/|src/|answered/'` has no hits.

## 2. Defects

**G1 (blocking: false for an artificial reason).** Question (b) asks, for every d ≥ 1, that Q([∂Dᵈ, X], [∂Dᵈ, i]) → [∂Dᵈ, T] be an equivalence. At d = 1, ∂D¹ = ⊤ ⊔ ⊤, so [∂D¹, X] = X × X. It is graded over N × N, not over N, and [∂D¹, i] = i × i advances both grades.
- In the ambient, N ≃ ⊔_ℕ ⊤, and the pseudo coequaliser of 1 and i × i on ⊔_{m,n} X_m × X_n splits by the offset c = n − m ∈ ℤ.
- Each offset class is the sequence (X_k × X_{k+c})_k, whose colimit is T × T.
- So the source is ℤ × T × T. This is not T × T unless T is empty.
- The simplest instance is X = N × Y with i the successor, where T = Y.

So (b) fails at d = 1 in the ambient, and an answer can refute the main question in one line without touching exactness. The reduction uses (b) only at d ≥ 2, where ∂Dᵈ is connected and the prompt itself notes N → [S, N] ≃ N. At d = 1 it uses only base changes, so nothing is lost by restricting.

*Fix:* state (b) for d ≥ 2, and say why d = 1 is excluded (the offset decomposition), or regrade [∂D¹, X] along the diagonal of N × N. The bullet "Decorated structures do not refute (a) or (b)" ends "So (a) and (b) hold there". It needs the same restriction, since its structures have the ambient as underlying category.

**G2 (the r5 reduction as known).** The reduction is stated correctly as far as I can check from the text: (C-ker) is equivalent to t monic by the split-pair lemma, (C-bd) is reduced to a lift through a mono once (C-ker) holds, and the grid lemma turns (C-ker) into c_X and c_T. One step is not supported by the stated facts. "The lifting rule for C then follows from a separate reduction. If a **mono** C → Y …" needs C → Y to be monic, and the prompt only says that C factors through t and passes L_d. Say where monicity comes from. Two candidates are the contraction of the kernel pair in the ungraded signature (as for Im_B in item 5), or C → T being an equivalence.

**G3 (the failed route).** The prompt gives the counterexample for the first restriction (Y = Σ²ℕ, Z = Y, T = ⊤). It does not give one for "restricting further to invertible squares gives the pseudo pullback, but that is not cocartesian". The example is Z = ⊤ at the object, T = Y = Σ²ℕ and t = 1. The pseudo pullback is contractible, and its hom map ⊤ → Σℕ has no cartesian lift of a 1-cell n ≠ 0. Without it, the claim is unsupported.

**G4 (self-contained).** "M_{≥1}" and "(BʳN)^♯" are used in two bullets and defined nowhere. Either define them (the structure, its classes in every degree ≥ 1, and the object at which density fails), or state the facts without the names: "there is a structure interpreting items 1–7 in which globe evaluation does not detect monos", and "a decorated structure over the ambient whose colimits carry the generated class".

**G5 (wording).** Item 7 says "Three readings are meant throughout" and lists five.

**G6 (the ambient claim).** "In the ambient both comparisons hold: sequential colimits commute with finite limits, and globes are compact" cites HTT §5.3.3, which is about (∞,1)-categories. For coinductively complete (∞,ω)-categories a sentence is needed. One route: with the ambient presented as the limit of the (∞,n)-categories along the cores, the cores preserve filtered colimits, so filtered colimits are computed levelwise and inherit left exactness and compactness of globes from each level. Otherwise give a reference. (b) at d = 1 is excluded from this claim by G1.

## 3. The three points asked about

*Does the main question give every low core?* Yes, with G1's restriction. The p-low core for p ≥ 2 is cut d = p − 1 ≥ 1, and the reduction asks for (C-ker) and (C-bd) at every cut d′ ≤ d.
- (C-ker) comes from c_X and c_T, both instances of (a).
- At d′ = 1, (C-bd) comes from c_Z at V ×_{Y₁} X and T ×_{Y₀} V, again (a).
- At d′ ≥ 2, base change along V → [S, Y] is (a) applied to the graded sequence [S, X] → [S, N] × [S, Y] ≃ N × [S, Y] with base [S, Y]. This uses N → [S, N] ≃ N, which holds because N has decidable equality (so it is 0-truncated) and S is connected. The other half is (b) at d′.

So the claim "(a) and (b) for T at every cut give every p-low core" holds once (b) is read for d ≥ 2, apart from G2. The groupoid core is known separately, so no cut is missing.

*Is there a cheap refutation by an artificial interpretation?* Only G1. I tried three others.
- *Reduced products of the ambient.* Initial algebras are computed pointwise, so N is nonstandard, and the comparisons hold pointwise.
- *(∞,ω)-categories internal to a presheaf ∞-topos.* Internal sequential colimits there are levelwise and pullback-stable.
- *Decorated structures over the ambient.* The prompt's own bullet covers them, given G1.

A structure that refutes (a) must make Q(X, i) more than a filtered colimit of its stages, as the prompt says. That is a real question, not an artefact.

*(a) for arbitrary X.* (a) quantifies over every graded X with any i, not only the stages of T. In the ambient this is still a sequential colimit, since N is the coproduct of points, so it is true there and asks no more than needed.

## 4. Collapse tests

1. *Breaking the rules.* From items 1–7 I could not derive a point of ∅, a filler between arbitrary parallel cells, or an arbitrary invertible cell. Item 5's restriction to the invertible level and the cocartesian restriction in item 7's gluing of maps and cells block the two known collapses, and the prompt says so.
2. *Against the spec.* Item 7's bare criterion is CF-L (CF-1, CF-hom with Def. 3.2.3's variance, CF-wh), with half-adjoint data and one chosen triangle each, as in spec §9.2. The base-change reading ("the base change of a cocartesian fibration along any map is a cocartesian fibration") is DESC-pb.
3. *Two presentations of D².* Item 7 states descent for graph indices only and reduces an index cell of dimension d to a pseudo pushout of (X ⊗ Dᵈ⁻¹) ⊗ I, the lax colimit of an identity over one arrow. Both presentations of D² (the walking 2-cell over ⊤, and J ⊗ D¹ with its ends collapsed) reduce to the same arrow step over X ⊗ D¹. That arrow step allows any map, which is the corrected form of `heads-r5-correction-check-2026-12-22.md` §3. They agree on objects, maps and higher cells.
4. *Chosen comparisons.* There is one chosen triangle each for (CF-1) and (CF-hom), with the other derived. In descent only the gluing equivalence is chosen. Nothing is left that an automorphism could twist.

## 5. Relevance

The main question decides whether every p-low core has a term with a lifting rule (S64(c⁗)(ix), the derivability of SUB's low profiles). The second question is the high-cut half of the same item, and the fallback is the 2-low core. Every bullet in "Known" is used by a question, or blocks a known wrong route.

## 6. Owner

G1–G6: "Get the groupoid core by comprehension" (author). After G1 the prompt needs a re-read of the changed lines only.

## 7. Re-read of the revision (PR 1940)

Only the changed passages were read.

**G1–G6 are fixed.**
- (b) is restricted to d ≥ 2. The example Q(N, s) ≃ ⊤ against Q(N × N, s × s) ≃ ℤ is right, and the cut-one note is right.
- Monicity of C now comes from the kernel-pair constructor of Im_Y.
- Both B²ℕ examples are now given, and both are right.
- The decorated-structures bullet is defined and restricted to d ≥ 2.
- The density bullet is restated without names. The wide sub-object with only invertible cells distinguished receives every globe, because globes have no non-invertible distinguished cells, and it is proper.
- "Five readings" is fixed.
- The coinductive-ambient line is added: cores are right adjoints to inclusions that preserve compact objects, so filtered colimits are levelwise.

**The other changes:**
- G groupoidal on lax commas: correct.
- Fullness on cells in item 4: correct.
- The projection reading: correct. The pullback along K ⊗ I → K is (E, E, 1) over the lax arrow 1 : K → K.
- The groupoid remark: correct, with the citation Sojakova–van Doorn–Rijke, LICS 2020.
- ∂D: consistent throughout.

**One remaining point (G7, not blocking).** The new definition of A_0 says that the globe family G → N is "defined by recursion over N". It also uses "the internal object of maps from that family into Y". Items 1–7 have no recursion into objects. The family can be an initial algebra over N by item 5, as a sort over the base N, and the sentence should say so. The fibrewise object of maps is an exponential along G → N, and item 3 gives only absolute exponentials. Either add exponentials along cocartesian fibrations over groupoidal bases, which G → N is, or say how this object is built from items 1–7. Rounds 2–5 used the same object unstated, so this is a gap in wording, not a new defect.

**Verdict on the revision: PASS**, with G7 as a one-sentence fix that needs no further reading.
