# Second test of the outbox prompt semistrict-surface-heads-r7

*Thread "Extend classifiers and fibration colimits", 2026-12-22, ledger S66(c). Subject: `archive/conjectures/retired/semistrict-surface-heads-r7.md` as merged in PR 1888, read as an outside researcher with only the prompt and the r6 prompt it links (pinned at 3053fe3). Tested against `conjectures/README.md`: path rule, relevance rule, collapse tests 1–4. Done without comparing notes with "Verify the repaired inner interchange proof", whose first test is `semistrict-surface-heads-r7-prompt-test-2026-12-22.md`.*

**Agreement with the first test (compared after writing).** Both tests find the prompt not ready. They agree on the summary of ≈ (F1 here, its §4), the missing definitions (F2, §4), fact 2.1 (F4, §2), Q1 versus Q2 and (e) (F5, §2 row 2.4), Cone and Tr_n not being covered (F7, §3.1), Q3(G) being refuted by the loop of 2.5 (F8, §3.2), Q3 lacking a definite meaning (F6, §3.3) and the second bullet of 2.5 (F9). The first test goes further on (f): it shows that (f) as written still admits a literal-equality test, and gives a replacement that subsumes F3 here. This test adds the explicit derivation of the collapse in F1 and the quantifier over chosen terms in F6.*

**Verdict: NOT READY.** F1 makes T_≈ non-conservative for a trivial reason on the prompt's own summary of ≈, and F2 leaves the facts that §3's reduction rests on unusable as written. F3–F8 are corrections of substance, F9–F10 are minor.

## 1. Path rule

`grep -nE '\]\(|notes/|src/|answered/'` has one hit, the r6 prompt at a pinned github.com URL. The README asks for the URL in angle brackets; the prompt uses a Markdown link (F10).

## 2. Defects

**F1 (blocking; collapse test 1). The summary of ≈ adds interchange.** §1 says ≈ contains "a coherence between two words with the same image in 𝔉 is ≈ to an identity". In r6 §1 (i)–(ii) the pairs are words equal in the free algebra for A, U and D₀, which is finer: 𝔉 has strict interchange inside a hom. On the summary's clause, over (X, C : ⋆, f : X → C, α : 1_f → 1_f) with A = α ▹ 1_f and B = 1_f ◃ α, the words A ; B and B ; A have the same image in 𝔉, so the interchange coherence A ; B → B ; A is ≈ to an identity, and so is the unit coherence back. Their composite ℓ (r6 §3 item 5, the self-braiding) is then ≈ to 1_{A;B}, the type ℓ → 1_{A;B} is ≈ to 1_{A;B} → 1_{A;B}, and 1_{1_{A;B}} inhabits it in T_≈. In T there is no such cell, by the S² model of r6 item 5 (Hopf element). So Q1 and Q2 are false in dimension 5 for a reason that is not the question, and the clause contradicts the prompt's own "There is no interchange" and §2.5. *Fix:* "a coherence between two words equal in the free algebra for A, U and D₀ (r6 §1 (i)–(ii))".

**F2 (blocking; self-contained). §2.2, §2.3 and §3 use notions that neither prompt defines.** "Raw algebra", "the model structure on raw algebras", H, U, V_∞, "resolution of the operads for A, U and D₀", "decorated with a path", "ELid", "raw readout", "paths in V_∞" do not occur in r6 (grep). A researcher cannot use 2.2 (i)–(iii), 2.3 or the homotopy of §3 as written. "A paper result" also reads as published, but the resolution is the project's own argument (D₀ part read once). *Fix:* inline the definitions (raw algebras over the variable-form rule, the model structure with trivial fibrations by globe lifting, V_r and V_∞, the fibre of decorated tuples), or cite the r6 follow-up response by a pinned URL with the sections to read; say "unpublished" for 2.2 and its operad input.

**F3 (test 2). (f) drops a clause.** The wording proposed in `semistrict-surface-heads-r6-response-check-2026-12-22.md` §6 ends "and a mark premise is about one entry or term at that type". The prompt's (f) omits it. Restore it, or say why it is not needed.

**F4. §2.1 overstates.** "Two signatures with (a)–(e) fail conservativity, at dimensions 1 and 2." The independent check (same review, §6) found the dimension-2 example valid on every reading. The dimension-1 example satisfies (b) only if (b) is about cells and not about objects given by a formation rule (its object B with 1_B satisfies the rules given for A with !_A). Either state that reading in (b) or say "one signature, at dimension 2, on every reading; a second at dimension 1 if (b) concerns cells only".

**F5. Q2 is not an instance of Q1 as stated.** Q1 is for lifting-presented signatures, i.e. (a)–(e) with (f). §1 says 𝒦 has (a)–(d) and (f), and is silent on (e). §2.4 gives actions only along *supplied* changes and only for FULL, SUB, BREP and DESC (not DES or the pseudo cotensor [D¹, E]^♮). So a proof of Q1 need not settle Q2, and r6's question "does 𝒦 have (e)?" has been dropped without saying whether it is known. *Fix:* state what is known about (e) for 𝒦, and either ask it as part of Q2 or say that Q2 must be proved without it.

**F6 (well-posed). The homotopy of §3 is not precise enough to prove or refute.** A computed change of a binder's output contains heads (a transport of a cone along a change of diagram), but the paths are said to lie in V_∞, the free semistrict algebra on pure generators. It is not said over which computad V_∞ is taken, what a "raw readout" is, what "coherently, in every dimension" requires, or how the chosen terms are quantified: for the given choice, for some admissible choice, or for every one. §5 says a counterexample must work for every admissible choice; Q3 should say the same, or the opposite, explicitly.

**F7 (fact). Cone and Tr_n versus Desc^μ.** §3 says that for Cone and Tr_n "the shape at a generator and the closure of each of its faces are cones over finite globular diagrams". Literally this fails when Θ has a cell with identity boundary, such as α : 1_f → 1_f: its closure is not globular. What is true is that the value at each coherence is Π on Cone(Q) for a pasting context Q, glued by substitution. Step 1 of Desc^μ has the same form (chosen terms on Q ⊗ D¹), so the prompt should say that the difference lies in step 5, where the boundary datum of E_v is the pasting of lower data over the closure of the face, and why that pasting is not a substitution instance of a pasting-context shape.

**F8 (possibly trivially answered). §2.5 sits inside case (G).** The first bullet of §2.5 gives, over a context with a cell with identity boundaries, two parallel invertible comparisons with equal 𝔉-image that are not joined. (G) asks for the homotopy "for every finite pure index Γ", including such contexts. A reader may take §2.5 as refuting (G) at Γ ⊇ (X, C, f, α) with a further cell on α, unless the prompt says whether the two paths of (G) can be the self-braiding and an identity. If they can, (G) is false and the question should be what replaces it. If they cannot, say why (for example, the paths of (G) are constant in V_∞ at A, U, D₀ steps).

**F9 (minor).**
- The second bullet of §2.5 ("the relation obtained by restricting ≈ to steps typed over pasting contexts collapses to ≈ as soon as conversion is present") is not used by any question and is unclear as written. Drop it or say what it rules out.
- (B): the body of FULL is c(x) over Γ and x : ⊤ → L, not over Γ, Δ, and it is a parameter, not a premise.
- The list of formers in §1 omits the pseudo cotensor [D¹, E]^♮, which r6 §2 counts as a former of 𝒦.

**F10 (minor).** Write the pinned URL in angle brackets, per the path rule.

## 3. Collapse tests

1. *Breaking the rules.* No new rule is added beyond (f), so tests 1–4 fall on r6's rules, which were tested (PRs 1702, 1713, 1731). The prompt's own summary of ≈ fails test 1 (F1). With F1 fixed I found no point of ∅, filler between arbitrary parallel cells or arbitrary `inv` mark from the r7 text.
2. *Against the spec and the check.* F3, F4.
3. *Two presentations.* r6's DESC step 5 has the corrected form B_v = γ(x) ⊗ Dᵈ⁻¹ and one boundary identification (PRs 1671, 1676), which passed the D² comparison in `heads-r5-correction-check-2026-12-22.md` §§2–3. Nothing in r7 changes it.
4. *Chosen comparisons.* r7 adds none. F6 asks for the quantifier over chosen terms in Q3.

## 4. Relevance

Each question bears on Q0.3 (always-on strictness versus insertion, `conservativity-reduction.md` §9) through S66(c). Q4 is a fallback and acceptable. The only irrelevant item found is the second bullet of §2.5 (F9).

## 5. Owner

Fixes F1–F10: "Settle what the surface may identify" (author). A re-read after the fixes is needed before the prompt is called ready.
