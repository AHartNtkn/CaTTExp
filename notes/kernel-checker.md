# A runnable kernel checker: findings from dogfooding

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-16. From the external review's recommendations 3 and 4, and point 3 of Anthony's second set of review notes (sharing in the kernel). Code: `checker/` (README there). Ledger: S62(b), S67.*

## 1. What was built

`checker/` is a native checker (Rust, no dependencies, about 3,700 lines) for a concrete slice of the two-tier L kernel. It follows the spec after PR 938 (two-tier L is the kernel, no `ord` stage, object marks `grpd_k`, `trunc n`, `linv_p`):

- CaTT with the side condition decided in 𝔉(Γ), variable form (spec ch. 2; a port of `Gray/Support.agda` with `CohCaseVar`'s coherence case);
- the mark judgment of spec §3.2–3.3 (every clause except the evidence layer and (INV-clock)) and (DES)'s destructors;
- BREP with Δ empty over diagrams of dimension ≤ 1 (terminal object, products, pseudo pullbacks, commas), and BREP at Φ = X (initial models: ℕ, ℤ, the circle) with β, β on cells, η, the cone rule for map-only Δ, Λ on cells, and the object-mark rules (T-lim), (O-init), (T-init);
- hash-consed terms, types, contexts, heads and diagrams; definitions as shared nodes.

It is untrusted under `trust-policy.md`. It is tested against the certified Agda checker (§4).

## 2. Vignettes

Seven files, each ending in negative controls (`fail` items that must be rejected, with the expected reason). All pass.

| file | content | items | total time | distinct nodes |
|---|---|---|---|---|
| `01-coherence` | pentagon, triangle, pentagon at composites, inverse of the pentagon by (DES) | 24 | 1.9 ms | 390 |
| `02-lax-naturality` | the interchanger (accepted, reverse rejected); lax naturality square; pseudo by one `ps` mark; (INV-fac) at an invertible arrow; one-sidedness of (PS-fac) | 32 | 2.5 ms | 643 |
| `03-gray-cube-eh` | the Gray cube (a 4-cell, unmarked, accepted; reverse rejected), Eckmann–Hilton | 38 | 5.6 ms | 1,177 |
| `04-limits` | ⊤ and η, products and swap ; swap ⇒ id, pseudo pullback, comma (lax at one leg), h-levels and `linv_p` of limits | 44 | 3.0 ms | 677 |
| `05-nat` | ℕ := μ(X, z, s), addition by rec, **associativity of addition** by the BREP form of Freyd's argument (`binder-representability.md` Prop. B.1 steps 1–4), 1 + (1 + 1) ⇒ (1 + 1) + 1, ℕ is a set | 44 | 2.3 ms | 474 |
| `06-int` | ℤ := μ(X, z, s^inv), predecessor by (DES), negation by rec, ℤ is a set | 35 | 1.2 ms | 265 |
| `07-circle` | S¹ := μ(X, b, l : b → b): β at the point and at the loop (a 3-cell); the directed loop has no inverse; with l^inv, loop⁻¹ | 33 | 1.4 ms | 262 |

Times include the prelude (17 heads). The associativity proof is 114 DAG nodes and 12,300 tree nodes; it is checked in well under a millisecond.

## 3. Sharing: measurements

Three generated families (`checker/bench/gen.py`). Times are wall clock for the whole file, release build, one core.

| family | size | DAG nodes | tree size | time |
|---|---|---|---|---|
| n-ary associativity, one head | n = 8 / 32 / 128 | 44 / 164 / 644 | 346 / 1,474 / 5,986 | 0.2 / 0.5 / 5.0 ms (the head) |
| interchanger with k identities padded in, one head | k = 16 / 64 / 256 | 55 / 103 / 295 | 2,809 / 9,433 / 35,900 | 0.4 / 1.0 / 3.2 ms (the head) |
| ℕ: m + b ⇒ m ; succᵇ by b β-steps, a chain of b lemmas | b = 100 | 1,250 | 6.2·10⁶ | 16 ms |
| | b = 1,000 | 12,050 | 6.0·10⁸ | 138 ms |
| | b = 3,000 | 36,050 | 5.4·10⁹ | 382 ms |
| | b = 10,000 | 120,050 | 5.9·10¹⁰ | 1.4 s |

**Finding K1 (sharing needs definitions as nodes, not only hash-consing).** The first version hash-consed terms but checked each `let` under fresh parameter variables. A chain of lemmas P_k(m) := … P_{k−1}(m) … then re-instantiated every earlier lemma at a new variable, so the store grew quadratically: 6.0 million nodes and 32 s at b = 1,000, and out of memory at b = 3,000. The fix makes a definition a node that is referenced, not re-expanded: parameters are canonical variables (one per position of a telescope prefix), and a definition applied to its own parameters is its stored body. The store is now linear (19,242 nodes at b = 1,000, 190,242 at b = 10,000) and the time is linear. This is the design S62 records ("named definitions as named nodes"): hash-consing alone does not give it, because a definition's body under a fresh variable is a new term. Two consequences:

- *Q5.2 option B is cheap.* "Show only the type and store the term behind a name" was listed as requiring "the checker to accept stored terms by reference". The checker does that, at no cost in trust, since equality is still node identity and definitions add no definitional equality.
- *Check time tracks DAG size.* At b = 10,000 the tree is 5.9·10¹⁰ nodes and the check is 1.4 s. No normaliser was needed: every equation in these proofs is a cell, and the only "computation" is β-cells composed by the author. The reviewers' worry about "zero definitional computation" is a writing cost (the proof of m + b is b explicit β-steps), not a checking cost.

**Finding K2 (the side condition is cheap at these sizes).** The 𝔉 check on one head grows mildly superlinearly with the context (n = 128: 5 ms). The Gray cube, a 4-cell over a 3-dimensional context, checks in 0.7 ms.

## 4. Cross-check against the certified checker (S62(b))

`kcheck --agda OUT` exports every coherence head of a run, as Agda syntax with nested heads named, together with the native checker's verdicts. `checker/cross-check.sh` generates the module from all seven vignettes and two bench files and type-checks it. Each head gets two claims, each proved by `refl`:

- `SV.sideG Θ A t u ≡ b` (the side condition alone), with SV = `Gray/SupportG ∅ ccV`: the variable-form coherence case, nested coherence-case cohs read as identities, closure-form operation case; its strict-model soundness is `CohCaseVarSound.soundV`;
- `is-just (V.infer Θ (coh Θ (arr A t u) id)) ≡ b′`, with V the certified checker `CheckWith ∅ SV.sideG`. For b′ = true the `just` carries a typing derivation.

**Result (2026-12-16, after the review fix): 221 heads, 216 accepted and 5 rejected; all 442 claims proved by Agda.** The heads include the Gray cube, Eckmann–Hilton, the padded interchangers, the pad/unpad pair that only the variable form accepts, and the regression `padunpad` (below). A deliberately flipped verdict is caught (checked).

*Correction (independent review, `notes/reviews/kernel-checker-2026-12-16.md`, K-R1).* The first version of this section claimed the cross-check against `graySideV`. That was true as run, but `graySideV` is not the spec's rule: its support function reads a nested coherence by `graySide`'s full-support clause, while the native checker (correctly, by spec §2.2) reads every coherence-case coh as an identity. The two differ on inputs that nest a variable-only coherence: `coh padunpad : vcomp2(pad(a, b), unpad(a, b)) → id3(beta_first(a, b))` is accepted natively and by `SV.sideG`, rejected by `graySideV`. The export now targets `SV.sideG`, `padunpad` is a regression head in `02-lax-naturality`, the native operation case compares closures as `opCaseC` does (it compared generators, which agreed on all 245 heads the reviewer tried but is not proved equal for SupportG's supports), and the checker rejects any node other than variables and coherences in a head's context and type before the side condition (K-R2).

**Finding K3 (Gray.Check is the full-support form).** `Gray/Check.agda` is "the certified checker for two-tier L", but it instantiates `CheckWith` at `graySide`, the full-support coherence case. Spec ch. 2 states the variable form, which accepts strictly more (βα → βα₂ on ΣD¹ ∨ ΣD¹, `Gray/CohCaseGap.agda`; the vignette's pad/unpad). The variable form is `graySideV` only at top level; the function that agrees with the spec on nested coherences is `SupportG ∅ ccV`'s `sideG` (previous paragraph), which the cross-check uses. Already noted by thread "Revisit decisions forced by uniform L" (`two-tier-redecisions.md`).

**Marks (2026-12-16, S62(a) step 2).** The Agda mark judgment `Gray/Marks.agda` is not the kernel's: its (COH-inv) and operation case are `Gray/Support`'s full-support form, and it has no (OBJ-seg) and no `trunc n` atom. `Gray/MarksG.agda` (parameters 𝕊 and the coherence-case predicate cc) is spec §3.2–3.3's pure rule set at `SupportG cc`: (MARK), (COH-inv) by `cohG`, (OP-inv) and (OP-ps) by `opCaseC`, (INV-fac), (INV-obj), (PS-fac), (OBJ-seg), (OBJ-k), (INV⇒PS), with object atoms `grpd_k` and `trunc n` (read through trunc n ⇒ grpd_{max(1, n+1)}); `linv_p` has no pure reader and ps* is a definition (`MarksNoPsStar`), so neither is a component. The export adds, for every accepted check whose context is pure, one claim `MG.judge ms Γ t ≡ MG.ip i p` per pure subterm t of positive dimension (reached through coh arguments and destructors), with ms the context's declared marks and (i, p) the native `inv`/`ps` verdicts. Vignette `08-marks` exercises each rule with a negative control, (OBJ-seg) on the Gray cube with a `grpd_2` middle object. **Result: 163 mark claims (29 inv, 34 ps) proved by `refl`, with the head claims (284 heads, 275 accepted, 568 claims), over the nine vignettes and two bench files; 9 checks are skipped because their context is not pure (the export prints the count).** Substitution preserves MarksG's judgments (`Gray/MarksGSubst.agda`, `inv-[]`, `ps-[]`, for any cc and any typing side condition, constants closed): a substitution that sends inv/ps-marked variables to inv/ps terms and grpd/trunc-marked objects to variables with an entailing atom preserves every derived inv and ps, including (OBJ-seg), whose object images are substituted with γ.

**Finding K10 (the Agda binder kernel was the full-support form).** `Gray/MarksB.Kernel`, the formal binder kernel with marks, is `Binder.TypingWith` at `graySideD` (full-support coherence case after erasing destructors) with `Gray.Marks`' rules: like K3 for the pure kernel, it is not spec ch. 2's variable form, and it lacks (OBJ-seg) and the trunc ⇒ grpd entailment. `Gray/MarksBG.agda` is the kernel's judgment on binder syntax and `MarksBG.Kernel` the binder kernel at `DesSideWith … sideG`; `MarksBGKernel` proves MarkVar, MarkSub and MarkRen for it, so substitution and renaming hold (`Binder.Subst`, `Binder.Rename`). Ported onto it (ledger S71, 2026-12-16): the DES instance with substitution (`Gray/MarksBGDes`, constants closed is the only hypothesis: with no fuel there is no CellDim, DimOK or presupposition hypothesis); presupposition for (DES) at the variable-form side condition (`Gray/DesPresupG`, any base signature, given Closed and SigOK; `Gray/DesPresupGPure` discharges both over pure syntax), which needed the side condition to accept DES's composite and identity heads in every dimension (`Gray/DesSideG`: the composite by the full-support operation case `WhiskerSide.gop-BK0` read as closures through `Graded.PsSide`, since supports of variables at variable towers do not see cc; the identity by ccV, var-fullness from Lemma 4.2's `var-used` and `coh-Dsk`) and the side condition's independence of the signature on pure syntax (`Gray/SupportGIota`, with `Gray/CcV` stating ccV over any signature); INIT beside DES (`Binder/InitDesG`, examples `InitDesGExamples`); the DES mark examples (`Gray/MarksBGExamples`). The full-support modules are kept as references and say so in their headers; The evidence layer is ported to `MarksG` separately (`Gray/MarksGSaturation` and siblings, ledger S72).

**Finding K9 ((OP-ps) at hom-dimension 0).** The first run disagreed on comp(f, g) for `inv` arrows f, g: `Gray.Marks`' (OP-ps), as spec §3.3 stated it, derives `ps`, while the native checker (like (INV⇒PS)) concludes `ps` only at hd ≥ 1. At hd(t) = 0 the Gray cell y ⊗ t of an earlier positive y is a whiskering of y, so "t ps" would assert that every earlier positive cell is invertible, false in general (true only in cases such as a `grpd_1` 0-target, where (OBJ-k) already gives it). No rule reads `ps` at hom-dimension 0 ((PS-fac) and (OP-ps) read it on factors with dⱼ ≥ 1), so the extra derivations could only satisfy a declared `ps` on an arrow variable. Spec §3.3's (OP-ps) now has the premise hd ≥ 1, and `MarksG` encodes it. `Gray.Marks` and its stability proofs keep the old rule; they are the full-support reference and are not the kernel's judgment.

Coverage: pure heads, and marks on pure terms. (DES) and BREP terms are not in the Agda export, because the certified checkers for them (`Binder/`, `Gray/MarksB*`) take binder syntax. A shared input format (S62(a)) is what makes the rest of the vignettes exportable. Its first step is done: the native checker writes DAG certificates for pure problems and `Dag.SoundWith sideG` certifies them (`dag-certificates.md`, "The two-tier kernel").

## 5. Findings about the rules

**K4 (Λ on cells has no mark clause).** With Δ empty, swap ; swap ⇒ id is built from η, Λ on cells and η again. Every piece is invertible (η and its reverse are BREP head marks, and Λ's body cells are invertible), but Λ on cells has no clause, so the composite is not derivably `inv` and `(swap2)⁻ˡ` is rejected (`04-limits`). The same happens for the leg at the generic model, gen ⇒ id, over an initial model that is not a set, e.g. A + 1 := μ(X, z : ⊤ → X, i : A → X) with A unmarked: its reverse has to be written by mirroring each step (in ℕ it does not, because ℕ is a set by (T-init) and (OBJ-k) inverts every 2-cell into it; `05-nat` shows both the (DES) inverse and the mirrored construction). Proposed clause:

> (LAM-inv) If every body cell of Λ on cells is `inv`, then the Λ-cell is `inv`.

Soundness: Λ on cells is the action on cells of the equivalence 𝒦(W, ∀Δ.Φ) ≃ Cone(W) (BREP's universal property); an equivalence of ω-categories, like any functor, sends invertible cells to invertible cells. Now in spec §3.3 and on by default in the checker (`--no-lam-inv` turns it off): `checker/vignettes/09-lam-inv.ktt` checks swap ; swap ⇒ id and A + 1's id ⇒ gen as (DES) inverses, and both are rejected with `--no-lam-inv`; a Λ-cell over a non-invertible body stays non-invertible (negative control). `04-limits` now accepts `(swap2)⁻ˡ`. Ledger S67(a).

**K5 (the cone rule with cell variables).** The cone rule is stated for map-only Δ. For the circle (Δ = X, b, l : b → b), uniqueness of maps out of S¹ needs a cone with a 3-cell at l, which the slice does not have (`07-circle`, negative control). This is ledger S52(b3)'s open "(C3) beyond map-only Δ"; the vignette confirms that it blocks the most basic HIT uniqueness statement.

**K6 (error messages, Q2.3).** Option C ("report the nearest accepted type") costs one extra side-condition run for the most common error: when a head fails, the checker tries the reversed type and says "The reversed type is accepted." It needs no search. Option B (printing supports) was not implemented; the supports are integer chains, short enough to print. The message's weak point is elsewhere: the checker prints the elaborated head with every implicit argument (the `ich_rev` report is truncated at 160 characters), because it does not remember that the author wrote `alpha_first(a, b) -> beta_first(a, b)`. Since definitions are shared nodes (K1), a printer can fold nodes back to the definitions they came from; any option for Q2.3 needs that (`surface-mockups.md` §1). **Done 2026-12-16** (thread "Finish the surface walkthrough"): the elaborator records the definition and explicit arguments each node came from, heads print with their explicit arguments only, and a failed side condition also prints both supports by maximal cells, the failed clause and the reversed-type hint (option B with C). The `ich_rev` report is now `side condition fails for ich_rev : alpha_first(a, b) -> beta_first(a, b). Source support {a⊗g, f'⊗b}, target support {a⊗g', f⊗b}. …` (`surface-decisions.md` §1).

**K7 (writing cost, measured).** In the ℕ file, 30 of 65 former applications are associators, unitors and whiskerings (`assoc`, `lu`, `whiskL`, …) and 35 are BREP formers. In the limits file the split is 23 to 49. The first group is exactly what coherence insertion (T₁, S19) would remove. The proof of m + b by β-steps is 3 heads per step. Marks written: 4 in the ℕ file, 3 in ℤ, 3 in S¹, 14 in the limits file (each pseudo arrow of a diagram carries one).

**K8 (slice restrictions that real proofs hit).** Operation sources in positive contexts are X or Δ-free; binary trees (X × X → X) need a product source. Diagrams of limits are of dimension ≤ 1. Both are restrictions of this implementation, not of the spec.

**K11 (`grpd 0` accepted outside the spec).** The parser accepted `grpd 0`, which spec §3.2 does not have (k ≥ 1), and the entailment `grpd_k ⇒ linv_p` was coded for k = 1 only, so `grpd 0` failed to entail `linv 2` (non-monotone). Found by the mark-inference experiment. Fixed 2026-12-16: `grpd` needs k ≥ 1, `trunc` n ≥ −2. No vignette used either; verdicts unchanged.

**K12 (minimal markings are not unique).** `--infer-marks` lowers marks one step at a time from the strongest assignment while a check still passes. Over vignettes 01–09, 15 of the 20 checks that need marks have between 2 and 6 incomparable minimal markings. For example, the pseudo naturality square checks with any one of `al^ps`, `u^inv`, `B^{grpd 1}`, `C^{grpd 2}`. Every written marking is one of the minima (`--lint-marks` finds nothing to drop). This settles Q3.3 against inferring marks (`surface-decisions.md` §2).

## 6. Open items

| item | owner |
|---|---|
| S62(a) step 2c: mark claims in the DAG table format | done: `Dag/MarksTab.agda`, `Dag/MarksCert.agda` (`dag-certificates.md`) |
| S62(a) step 3a: the binder kernel at the variable-form side condition with the kernel's marks | done: `Gray/DesSideWith.agda` (any binder-free side condition on binder syntax, conservative), `Gray/MarksBG.agda` (MarksG on binder syntax: (OBJ-seg) through γ, trunc ⇒ grpd, former marks and a former clause hook), `Gray/MarksBGSubst.agda`, `Gray/MarksBGKernel.agda` (MarkVar, MarkSub, MarkRen) |
| S62(a) step 3b: the native checker's binder slice (BREP limits and initial models, (DES)) as an Agda binder signature, cross-checked against `Binder.CheckWith` at `MarksBG.Kernel`; then binder items in the DAG tables | this thread |
| (LAM-inv) over an initial model (body under the binder) is not expressible through MarksBG's former clause, which sees the arguments' judgments only | this thread (with step 3b) |
| S19 / T₁: coherence insertion as a producer in this tool (guaranteed core, bounded search, budgeted complete search), re-checked by the kernel | this thread (after S62(a)) |
| S67(a): (LAM-inv) into spec §3.3/§9 and the Agda mark judgment | done by thread "Settle chapter 8's multimap judgment" (spec §3.3; `Binder/LamInvMark*.agda`, `Binder/LamInvSound.agda`) |
| S52(b3): cone rule with cell variables (K5) | thread "Encode BREP β on cells and telescopes" (existing owner) |
| independent honesty review of the checker and the cross-check (rule 8) | requested from the coordinator |
| S73: the settled surface as producers; K8 (2-dimensional diagrams, product sources); multimaps (`surface-decisions.md` §10) | unowned, coordinator asked |
