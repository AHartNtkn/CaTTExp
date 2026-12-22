# Prompt test: `invertibility-cores-exactness-r6`

By "Verify coherence for homwise Steiner diagrams", 2026-12-22, new to this line. By hand, argument level. Version tested: PR 1919. Tests 1–4 of `../conjectures/README.md`.

**Verdict: NOT READY.** One part of the main question is false for a trivial reason (X1). One stated example is wrong (X2), one hypothesis was dropped (X3), and one input is missing (X4). All fixes are short. Part (a), which is the real question, survives every attempt I made to refute it cheaply.

## 1. Must fix

**X1. Question (b) is false at d = 1, in the ambient.** ∂D¹ = ⊤ ⊔ ⊤, so [∂D¹, X] = X × X, and the two components may have different grades. Take Y = ⊤, X = N and i the successor. Then T = Q(N, s) ≃ ⊤ and [∂D¹, T] ≃ ⊤. But Q(N × N, s × s) is the set of differences, ℤ. In general, for X with stages X_n and colimit T, the left side is a coproduct over ℤ of copies of T × T. The same example refutes the claims "in the ambient both comparisons hold" and "(a) and (b) hold there" (decorated structures), if they are read for (b) at d = 1.
- The reduction is not affected. B_N(X) keeps the index constant along S, and [S, N] ≃ N holds only for d ≥ 2, as the prompt says.
- *Fix.* Ask (b) for every d ≥ 2, and say that cut one needs only (a), at Z = V ×_{Y₁} X and Z = T ×_{Y₀} V. The alternative is to state (b) for the constant-index object [∂Dᵈ, X] ×_{[∂Dᵈ, N]} N, for every d ≥ 1.

**X2. The example Y = Σ²ℕ is wrong with the prompt's own Σ.** Item 2 defines Σ as suspension. In the double suspension of the set ℕ a pole has only its identity arrow, and that arrow has only its identity 2-cell. So for Z = Y and T = ⊤ at a pole, the comma restricted to invertible arrows is ⊤, which is the pseudo pullback. No non-invertible square occurs. The example works for the double delooping B²ℕ (one point, one arrow, the monoid ℕ of 2-cells): there the restricted comma is Bℕ and the pseudo pullback is ⊤.
- The next sentence, that the pseudo pullback "is not cocartesian", also fails for this example, because every map to T = ⊤ is a cocartesian fibration. It is meant in general.
- *Fix.* Write B²ℕ and define it. Say "is not cocartesian over T in general", or give a second example.

**X3. "Outgoing lax commas are fibrations" dropped its hypothesis.** The prompt says it for any a : G → Y. What was proved and checked is the case of a groupoidal G (`invertibility-cores-r5-followup-check-2026-12-22.md` §2). *Fix.* Add "with G groupoidal".

**X4. Fullness on cells is used but not stated.** Item 4 says only when a *map* W → L factors through the full sub-object, tested at the groupoid-parametrised points of W. For a cell W ⊗ I → L between two maps that factor, this needs the points of W ⊗ I, which are not known to factor through its ends. The boundary test, which is under "Known", uses that such cells lift (same review, §3, "fullness on homs with parameters"). The kernel has it as (FULL-lift). *Fix.* Add to item 4: "Every cell between maps into the full sub-object, taken in L, lifts, at every level and for every W."

## 2. The added readings

| Reading | In the intended semantics | Remark |
|---|---|---|
| G ⊗ W ≃ G × W, G groupoidal, W arbitrary | true | also in the kernel |
| I ⊗ I is the square of edges with D² attached along ∂D² | true | not a separate kernel rule; it comes through (K2′) |
| Restriction natural along maps of presentations | true, by naturality of straightening | **X5** |
| Base change of a cocartesian fibration is one | true | the kernel's (DESC-pb) |

**X5. The projection example is not well formed.** "Pulling a fibration over K back along K × A → K gives the family (K × A, K × A, 1) over a lax arrow when A = I." There are two problems.
- The family should consist of the fibration, not of the base. For E → K it is (E, E, 1).
- The object that a lax arrow K → K presents is K ⊗ I. It is K × I only when K is groupoidal.

*Fix.* "In particular, pulling E → K back along the collapse K ⊗ I → K gives the family (E, E, 1) over the lax arrow 1 : K → K." The use in the detection proof is this statement. Also say that a map of graphs sends pseudo arrows to pseudo arrows. A lax arrow may go to either kind.

## 3. Is the main question trivially false for an artificial interpretation?

For (a) I found no cheap failure.
- **Non-standard N.** Ultrapowers of the ambient have a non-standard N. Finite limits and colimits, and initial algebras of finite signatures, are computed componentwise there. (a), and (b) for d ≥ 2, are statements about such terms, so they pass from the factors to the ultrapower.
- **Only groupoids.** Let every object be groupoidal and ⊗ = ×. Then (a) says that sequential colimits over N commute with pullback. This is known inside homotopy type theory, by induction on the internal N, whatever N is (Sojakova, van Doorn, Rijke, *Sequential colimits in homotopy type theory*, LICS 2020; I am citing its main theorem from memory and confirmed only that the paper exists). So a non-standard N gives no counterexample there either.
- **Degenerate structures** (0 = 1, or all objects contractible) satisfy (a).
- **ω-categories internal to an ∞-topos** satisfy (a), since filtered colimits are exact there.
- **General diagrams.** The grading is needed. Without it, Q(X, i) is a general coequaliser, and base change along a map that is not a fibration can fail. The prompt includes the grading.

So (a) is a real question, and its content is base change along maps Z → Y that are not fibrations. The groupoidal case is worth one line under "Known", together with the reference. It shows a researcher that the difficulty lies in the non-invertible cells and not in N.

The added sketch on decorated structures (PR 1919) is plausible for (a), and for (b) at d ≥ 2. Two corrections:
- Its last sentence says that a counterexample "must" have sequential colimits that are more than unions of stages. The sketch shows this for decorated structures only.
- "Decorated structure" and "generated class" are not defined (X6).

## 4. Definitions an outside reader lacks (X6)

- **"Decorated structure", M_{≥1} and (BʳN)^♯** are used and never defined. The round 5 prompt defined them. Either inline two or three sentences from there, or drop the names: "there is a structure for items 1–6, and by a sketch 7, in which maps out of globes do not detect monos".
- **A₀**, the "evaluation of the globes that pass L_d", is a component of the "finite term", but globes of every dimension occur in it. Say how it is one term: the family of globes over N defined by recursion, and the full sub-object of its internal mapping object on the passing maps. "Internal globe evaluation" needs the same sentence.
- **"Positive faces"** can be read as target faces. Say "faces of dimension ≥ 1".
- **‖Y‖_{n+1}** is not defined. "The (n + 1)-truncation of Y" is enough.
- **"Three readings are meant throughout"** is followed by five.
- S is a set of levels, a boundary and a colimit, and T is a parameter object and the main term. Renaming the boundary or the set of levels would help.

## 5. Tests 1–4

1. *Breaking the rules.* From the text alone I did not get a point of ∅, a filler for arbitrary parallel cells, or invertibility of an arbitrary cell. I tried constructors over a base (the base condition stops them), localisation at non-groupoidal X (item 6 excludes it), and maps out of a lax cylinder (the restriction to cocartesian maps stops them).
2. *Against the spec.* X3 and X4 are the dropped conditions I found. I compared the statements added in this round, and items 4 and 7 where the known facts use them. I did not repeat the comparison of the unchanged text of items 1–6 from round 5.
3. *Two presentations.* For D² as a lax index 2-cell and as the quotient of I ⊗ I, the data are the same: two fibres and one natural family I × E₀ → E₁. The prompt defines the first through the second. Maps and higher cells also agree, with the restriction to cocartesian ones.
4. *Chosen comparisons.* Both adjunctions carry one triangle, and the types are right (εℓ ∘ ℓη and ρε′ ∘ η′ρ). For gluing, only one comparison is chosen. Pass.

I did not check the claim that the walking adjunction has an epimorphic 2-core beyond this: a counit is determined by the two functors and the unit, which gives it at the level of adjunction data. I did not check the reduction again, since it was checked in round 5.

## 6. Relevance and shape

- The main question decides whether the low cores are definable, and the second whether the k-cores are. Together they decide whether the wide sub-object rule can stop being primitive (S64(c⁗)(ix)). Nothing is irrelevant, apart from the undefined names in X6.
- The lead question is general. With X1 fixed, "(a) and (b) for T at every cut give every p-low core" is consistent with the stated reductions.
- Path grep clean. The papers arXiv:2607.18418 and arXiv:2608.02592 exist with fitting titles. I did not check the theorem numbers.

After X1–X6 are applied, a read of the changed passages is enough.

## 7. Reread of the changed passages (PR 1940), 2026-12-22

**Verdict: PASS, with three wording fixes, which I made directly.** X1–X6 are applied correctly. The new counterexample (Z = ⊤, T = Y = B²ℕ) is right: the hom map ⊤ → Bℕ has no cartesian lift of n ≠ 0. The ambient argument for (a), and for (b) at d ≥ 2, through the core functors is right as a sketch.

Fixes made:
1. *A₀.* The text made A₀ the object of maps, which has no evaluation to Y without a point of the globe. It is now P_d ×_N 𝔻, with P_d the groupoidal object of the passing maps. The name G for the family of globes clashed with G for a groupoid, so it is 𝔻.
2. *The B²ℕ example* used a letter x that is not defined. It now says that Z → Y is the identity.
3. *Item 3* now says that the mixed cells in the localisation come from cells with groupoidal parameters. That was already the meaning of "cell" in the Background, and the detection argument needs it.

**For the owner.** Point 3 is stronger than the kernel's rule. In spec §8.1, (MIX-intro) asks for the premise at every X, not only at groupoidal X. Detection, and with it the reduction for the low cores, needs the groupoidal test. For the kernel this is an extra input, called (GLT) in `../truncation-from-homs.md` §2, which holds in Cat_ω. The prompt is fine, since it states the stronger rule. The transfer to the kernel is owed.
