# One integrated Agda kernel (blind spot 5, ledger S77)

The external blind-spot review (2026-12-16, point 5, "island drift") found that the formal pieces of the kernel lived in separate Agda modules, each with its own signature. Two-tier L, the mark judgment, BREP with its binder laws, FULL/SUB, DESC, chapter 8's multimaps and the defined truncation were each checked alone. The native checker was cross-checked against the certified checker on pure heads and pure marks only. A rule that is consistent in its own module could still disagree with the same rule as another module or the native checker uses it. This note records the integrated kernel, the cross-check that widens slice by slice, and the seams it found.

## 1. The module

`src/CaTTExp/Kernel.agda` is one signature and one judgment:

- **Interface.** `KF`, with one former family per kernel piece:
  - `kb`: BREP (`Binder/Brep`) at any diagram;
  - `kl`, `ka`, `kr`: chapter 8's lists ⟪–⟫, slot actions and residual BREP (`Binder/BrepMM`, now generic in its injections: `MMConstructionG`);
  - `kd`: (DES)'s destructors (`Binder/Des`);
  - `kg`: DESC₀ over a discrete colimit with grpd₁ pieces (`Binder/Desc0`, new);
  - `kf`: FULL (`Binder/Full`'s `FullConstruction`), with ⊤ = lim_ε as its terminal object (`topB`);
  - `ks`: SUB (`Binder/Sub`'s `SubConstruction`), with the same ⊤ (K-I13).

  The interface functions dispatch to each construction. Equality on `KF` is decidable and sound. Its reflexivity is proved, which `fistab` uses.
- **Side condition.** The variable form of two-tier L: `SupportG ∅ ccV`'s `sideG`, read through `DesSideWith`, which erases destructors to their cell.
- **Marks.** The kernel's judgment `Gray/MarksBG`. Its former clauses are:
  - head marks: (DES), BREP's β/η/cone cells and their inverses, residual β/η, DESC₀'s square;
  - (O-init): the sort's marks at ∀ over pt;
  - (T-init) at ∀ over pt with operation targets X, and (T-lim) at lim (∀ at a non-pt diagram with Δ empty), on the terms the former can read (§3, K-I3, K-I12);
  - (BREP-mark): Λ at an inv operation entry, both forms, the body Δ-free or π_{X,Δ} ; o (K-I2);
  - ⊤ = lim_ε is contractible (`mtrunc 0`);
  - FULL's and SUB's head marks (ε, ε⁻, η, η⁻, FULL's inverse laws), and (SUB-grpd);
  - the term hook (`termMarks`): (FULL-mark) and (SUB-mark) with the tail's use rule.
- **Checker.** `CheckWith 𝕊 sideD mark` is certified, and `sound` turns a `true` into a derivation of `MarksBG.Kernel`.
- **Admissibility.** `FormerStable` (monotone, §3), `FormerInvStable` and `TermStable` are proved for every clause. FULL's hook is stable by `Binder/FullMarkStable` and SUB's former marks and hook by `Binder/SubMarkStable` (PR 1052), both generic in the former set (`subStable`). So `Admissible laws` gives MarkVar, MarkSub, MarkRen and substitution `tm[]`, relative to the binder laws of the interface. These laws are proved for FULL and SUB (`FullLaws`, `SubLaws`), open for BREP (S52(b1)) and not proved for BrepMM or DESC₀.

**Not in the module:**
- Pseudo limits (K-I8).
- FULL-mark, A1/C1′/(a′) and the evidence layer.

## 2. The cross-check

`kcheck --agda-kernel OUT` (`checker/src/kexport.rs`) writes every accepted check of the given files as kernel syntax. Each check is the claim `checks Γ t A`, Agda's certified checker on the integrated kernel. Every subterm of positive dimension also gets the claim `mark Γ minv s ≡ native inv verdict`. The claims are collected in a list, and `all-agree : failing claims 0 ≡ []` is proved by `refl`. Terms are shared as top-level nodes per file, so the module stays at about 0.6 MB.

What the export translates:
- coherences, as closed heads;
- BREP objects, legs, Λ, β, η and cones, at pt and at globular diagrams;
- (DES);
- DESC₀;
- chapter 8 (S1′), by the translation of `Binder/BrepGB`:
  - (X₁ … Xₙ ▸ Z) ↦ ⟪X₁ … Xₙ⟫ → Z;
  - ⊗ ↦ ∀ at pt;
  - \ and / ↦ residual ∀;
  - corollas ↦ Λ and π;
  - planar substitution ↦ one-slot actions, left to right, skipping identity slots;
  - the outer-slot cut goals c and ε of the left, right and pair rows ↦ residual Λ/β, or π/β at pt.
- The unit point tt ↦ Λ into ⊤ = lim_ε (K-I10).
- Since PR 1032, `trunc n` claims carry witness atoms `Mm::TrW(n, ctr)` over P_{n+2}(C), a Lim built by `Checker::pn`. Those are the terms to map when the export widens to truncation.

`checker/cross-check.sh` runs it over vignettes 01–25, with (LAM-inv) on since S77(a) (K-I4 closed): every vignette check must be accepted natively, and every exported claim must hold in Agda. On 2026-12-17 all claims agree: **238 checks and 2661 inv verdicts** (235 and 2655 before η over limits, K-I21; 229 and 2643 before vignette 25-multimap-entries, PR 1102; 226 and 2622 before the identity-arrow items of K-I20; 224 and 2617 before the rose-tree items of K-I19; 214 and 2578 before S77(m) exported vignette 24-sources and 09-lam-inv gained its derived-inv item; 211 and 2560 under the earlier `--no-lam-inv` run, which pinned five rejections: 04-limits:38, 09-lam-inv:24, 09-lam-inv:40, 21-rewrite:224, 21-rewrite:238; with (LAM-inv) all five are accepted, 09-lam-inv:40 is claimed, and the other four are skipped for the reasons below; the rest of the difference is more inv verdicts and 09-lam-inv's two new claim items). The claims are typing and inv verdicts, false ones included; truncation marks are never claimed, so (T-init) and (T-lim) are checked only through their inv consequences ((OBJ-k) at level ≥ 1).

These are not exported, with their counts and the reason printed by `KEXPORT_VERBOSE=1` (counts of the 2026-12-16 run):
- pseudo limits (10);
- sealed heads (14; S76);
- context marks `trunc` (23; truncation is defined, S74) and `linv` (3);
- truncation witness atoms `fill_w`/`ctr_w` (5; K-I15);
- polarity diagrams (3; K-I9);
- Λ on cells (11) and β (3) over non-pt limits (K-I11; η over limits is exported since K-I21, and three checks that were skipped for η are now skipped for Λ on cells);

The slices, in the order the review asked for:

| Slice | State |
|---|---|
| pure heads and pure marks | done before (S62(b), K9) |
| DES + BREP | done: every BREP/DES check of 04–14, 16–21 that the Agda syntax has |
| S1′ (chapter 8 read as BREP in the multimap judgment) | done: 15-multimaps, 20 checks, all but two forms (K-I10) |
| DESC | DESC₀ done (16-desc). Diagrams with arrows and DESC_{k≥1} have no native or Agda encoding yet |

## 3. Seam findings

These are recorded the way K3/K4/K9/K10 were. "Agda side" means the integrated kernel lacked a rule that the spec and the native checker have. "Native side" findings go to the checker thread.

**K-I1 (⊤ was not contractible in Agda).** `asc(⊤)` in 16-desc needs ⊤ = lim_ε to be grpd₁ (T-lim). The Agda kernel gave ∀ at the empty diagram no marks. Fixed: `mtrunc 0`, from which grpd_k follows for every k ≥ 1.

**K-I2 (BREP-mark at an operation with source X).** inv_l(succ) in 06-int needs Λ(π_{X,Δ} ; o) inv when o is inv. MarksBG's (BREP-mark) covered only the Δ-free form. Fixed:
- `genOp` compares the body with the canonical π_{X,Δ} ; o built from the telescope.
- `fistab` proves this stable under substitution. It needed `==KF` reflexivity, and a lemma that the canonical body commutes with substitution.

**K-I3 ((T-init) was missing, and former marks could only be stable monotonically).** "ℕ is a set" (05, 12, 17) makes every 2-cell into ℕ inv by (OBJ-k). The Agda kernel had no (T-init), so 47 inv verdicts and 4 typing results disagreed. Adding it showed a design point in `MarksBGSubst`:
- `FormerStable` asked former marks to be *equal* under a substitution.
- A clause that reads the telescope's terms, such as T-init reading an operation's source, can only be monotone. A variable source has no level, and the substitution may instantiate it by a former that has one.

Fixed:
- `FormerStable` is now monotone: anyM p (formerMarks Δ) ⇒ anyM p (formerMarks Δ[σ]) for locally closed σ.
- `FormerStableEq` and `eq⇒stable` keep the old form for clauses that are equal.
- Every use was positive already, so no proof had to change beyond `isGrpd-[]`, `truncOK-[]` and the bnd case of `judge-[]`.

The Agda clause reads sources and vertices that are variable-free, Δ-free former occurrences. The native checker also reads variables' marks and finite products (K8). This gap is recorded, not closed: former marks do not see Γ (§5).

**K-I4 ((LAM-inv) on initial models is not expressible in MarksBG).** Λ on cells over μ is inv when every body cell is inv, which is a judgment under the binder. MarksBG's `formerInv` sees only the arguments' judgments. This holds for (LAM-inv) over limits as much as over μ. Five checks need it (04-limits:38, 09-lam-inv:24, 09-lam-inv:40, 21-rewrite:224, 21-rewrite:238), so the cross-check ran `--no-lam-inv` with those five pinned as rejections. **Closed 2026-12-16 (S77(a)).** `Gray/MarksBGL` is MarksBG with a parameter `lamBodies b y Δ` (how many trailing tags of the telescope are body cells) and the clause: a binder term is inv when it has k ≥ 1 body cells and each is inv, judged in the body's own context `Γ ⧺ openTel (len Γ) Δ` at the body opened at fresh variables. The judgment recurses into opened bodies, so it runs on fuel (`judgeN`), with `Gray/MarksBGLFuel.fuel`: any fuel above the size gives `judge`. Substitution and renaming stability (`Gray/MarksBGLSubst`, `Gray/MarksBGLKernel`) are proved for any class of substitutions closed under lifting into a body's telescope; the instances are renamings (lifted by `tel-ren`) and typed substitutions respecting marks (`RespL`, lifted by `tel-sub` plus weakening by the renaming instance). New hypotheses on the parameters, all proved for `Kernel`: the term hook is stable at locally closed substitutions and does not read the context (`termLC`, `termCtx`), and `lamBodies` does not see a substitution of the telescope (`lamStable`). `Kernel.lamBodies` gives one body cell to Λ at pt with a cell body, which is every Λ on cells Agda's BREP has (K-I11). The cross-check now runs with (LAM-inv) and requires every vignette check to be accepted. Of the five, 09-lam-inv:40 is claimed and agrees; the other four are skipped for unrelated reasons (η or Λ on cells over a non-pt limit, K-I11; a pseudo limit, K-I8). 09-lam-inv also gained both directions as claims: Λ on cells over an inv-marked body cell is inv, over an unmarked one it is not (and a well-typed `fail` control; the old control there was rejected for an ill-typed body, not for the mark).

**K-I5 (residual β/η had no head marks).** inv_l(cute(l; b)) in 15-multimaps needs ε inv. The native checker marks it, and so does the spec ("the head marks of BREP's comparison cells"). `Kernel`'s former marks covered BREP's β/η but not BrepMM's residual ones. Fixed.

**K-I6 (the sphere of a cell over a multimap type).** (DES) on a cell whose base is a multimap type needs the objects ⟪X₁ … Xₙ⟫ and Z in its sphere. The native `sphere_args` stops at a `Multi` base, because native (DES) handles that base itself. The export now builds the sphere itself. This was an export bug, not a kernel disagreement.

**K-I7 (⊤ in FULL).** FULL's `isTop` recognised only a constant. The spec and the native checker use lim_ε. Being fixed on the FULL thread's branch (`topB?`).

**K-I8 (Agda BREP diagrams are unmarked).** Pseudo limits (marked diagram entries) cannot be written. Nor can DESC's comparison into the pseudo pullback. 10 checks are skipped.

**K-I9 (Agda's cone shape is globular).** `LimHeadsExamples.coneShape` reads a diagram as a globular context. A cell with a composite boundary, such as μ : f ; f ⇒ f or a unit id ⇒ f, has legs through P(…), the polarity reading of spec §4.4, which Agda's BREP does not encode. 14-diagrams:29, 39, 45 failed to type before they were skipped.

**K-I10 (the unit of ⊗: ⊤ against I; fixed by cut-row formers).** The native checker types tt : (▸ ⊤) and its unit row inserts ⊤. `Binder/BrepGB` reads ⟦D⁰⟧ as I := ∀(X, x : ⟪⟫ → X).X, identifying I with ⊤ by A1 (a stated translation choice). The export maps tt to Λ into ⊤, which agrees. The unit row's goals have no Agda image, since Agda's are against I. They are skipped, and so is the inner-slot pair row (BrepGB scope: needs the slot-action coherence). **Fixed:** `Kernel` now has chapter 8's cut rows at any slot as formers `kc` (pair and unit, c and ε, ε inv), with the unit ⊤ = lim_ε as spec §8.1 has it and ε's type written through the S1′ slot action, as the native checker's r(c). The export emits them for the inner pair row and the unit row, and both checks agree (vignettes: 2 more checks, 4 more inv claims).

**K-I11 (β, η and Λ on cells only at pt in Agda).** Native β/η over limits (`BetaCL`, `Eta` at non-pt diagrams) and Λ on cells over limits have no Agda former. 7 checks are skipped. η over limits is closed by K-I21; β and Λ on cells over limits remain (14 skips in the 2026-12-17 run).

**K-I12 (T-lim fired beyond lim; T-init ignored targets).** Found by the honesty review of PR 1042. The (T-lim) clause ran over the whole telescope of ∀ at any non-pt diagram, Δ included, and read an operation `s → X` of Δ as if it were a vertex. So ∀_{(X, z : ⊤ → X)}.(⊤, ⊤) at a two-point diagram got `mtrunc 0`, which spec (T-lim) does not give (it is a rule on lim, Δ empty). Fixed: the clause fires only when the telescope's length is the diagram's (Δ empty); stability uses `len-tel[]`. Likewise (T-init) now asks every operation's target to be X (`isBV00 t`), as the spec does; the kernel's typing had rejected the probes anyway. Re-checked: the reviewer's probe `d2-marks` no longer holds.

**K-I15 (truncation witness atoms have no Agda term).** Since PR 1032 the native checker states a derived `trunc n` claim through witness atoms `fill_w`/`ctr_w` (`Mm::TrW`), accepted exactly where its decision procedure derives the claim. The Agda kernel derives the level as an `mtrunc` mark (T-init, T-lim) and reads it only through (OBJ-k); it has no witness term. The export skips such checks (5 on 2026-12-16) and counts them. Open (§5).

**K-I13 (SUB had no way to name ⊤ = lim_ε).** `SubConstruction`'s base check accepted only a constant named by `top?`. In the kernel ⊤ is lim_ε, a former occurrence, so no SUB telescope would have typed. Fixed as FULL's K-I7: `SubConstruction` takes `topB?` (found here and, in parallel, by thread "Encode FULL in Agda", whose PR 1052 landed the parameter). `KernelFullSubExamples` checks that both comprehensions type over lim_ε and are rejected with another object in its place.

**K-I14 (FULL and SUB were not in the native checker).** The checker thread added them (PR 1056, `Tm::Cm`). **Closed:** the export translates Full, Sub, ι, ⟨h⟩ (maps and FULL's 2-cells), ε, ε⁻, η, η⁻ into `kf`/`ks` occurrences: Full's body with its point as the telescope's entry 2, SUB's profile as level entries and a tail entry, and intro/ε/η telescopes built by Kernel's `fullIntroK`, `fullEtaK`, `subIntroK`, `subEtaK` (the construction's own `introTelOf`, premise entries included). All 15 checks and 30 inv verdicts of vignette 23 agree; flipping one verdict breaks `all-agree`. `KernelFullSubExamples` stays as the Agda-side test.

**K-I16 (Agda's BREP takes narrower operation sources than spec §9.3).** Spec §9.3 lets X occur in the source of an operation under any accessible covariant operation, finite limits included. 22-trunc:152 forms μ(X, i : A → X, o : Ar(X) → X) with Ar(X) = lim{x y f | X, X, id(X)}; the native checker accepts it, and the Agda kernel's BREP rejects it (its sources are a sort or Δ-free). The cross-check caught it (claim 2123). **Closed (S77(k))** for finite limits: BREP's `boundOK` is now `positiveK` (`Binder/Brep.agda`), INIT's positivity with a wider source check `srcK`. A source is a sort, Δ-free, or lim_{Θ′}(θ′) (∀ at Θ′ with empty bound part) whose object components are again sources and whose other components are Δ-free or coherences over sorts (one binder deeper). That is the native `positive_src` class (finite limits of X and fixed objects, arrows fixed or identities of X), widened from identities to all coherences over sorts, which are natural in X because no Δ-free term has a type mentioning X. BREP recognises its own lim former through a new parameter `lim? : B → Maybe P.Ctx`; a proposal is used only after `b ==B inj (brep kAll Θ′)` confirms it, so a wrong `lim?` can only reject. Formation, π, Λ and β use it (β needs no source action: the action is written out in the body, as in 13-trees' nodeT). `KernelK8Examples`: binary trees and μ(X, i, o : Ar(X) → X) form; a source limit over an operation e of Δ is rejected (13-trees:72). The export now carries such telescopes: 13-trees' two β checks and 22-trunc:152 agree. Colimits, ⊗ with fixed objects and cotensors in sources (the rest of §9.3) are in neither checker.

**K-I17 (the cone rule at a limit source; closed).** The cone rule's model-morphism cylinders need each operation's source to act on maps: for node : X × X → X the component is h × h. Agda's cylinders (`Binder/Cyl`) gave a binder term no cylinder, and the cone's `okBelow` rejected such entries, so Agda rejected 13-trees:59, which native accepts. Now `Binder/Brep.agda` builds the action as native `src_action` does: S(h) = Λ over Θ′ of (π_j ; h) at an X component, π_j ; T(h) at a nested limit, and π_j at a Δ-free component (`actTm`). `cylTyK` uses it for the component's target, and `okBelowK` accepts an operation into a sort whose source is such a limit (`actOK`). As natively, arrow components that mention X (Ar(X)'s id(X)) are refused: that refusal is load-bearing (review of PR 1053). 13-trees:59 agrees. The same run showed that the earlier skip had also hidden 13-trees:55 ("trees form a set"). That check needs (T-init) through the product source X × X, and Agda's `srcT` read only X and closed sources. `srcT` now reads variable-free finite products (`prodT`), as native does, and 13-trees:55 agrees. `KernelK8Examples` covers both, with controls (Ar(X): cone rejected, no level).

**K-I18 (the rest of §9.3's sources: colimits, ⊗ and cotensors; closed).** The native checker takes them since PR 1079 (K19, vignette 24-sources); until now the export skipped those 9 items. Agda side (S77(m)): `BrepConstruction` takes a source oracle `SrcO` instead of `lim?`. It proposes lims, lists ⟪–⟫ and cotensors and supplies the formers the actions need (list, slot action, residual ∀/Λ/leg at the shapes [(1,0)] and [(0,1)]); every proposal is confirmed by `_==B_`, so a wrong oracle can only reject (`noSrcO` and `limSrcO` for the instances without them; BrepMM and `Kernel` give the full one). `srcK` accepts colimits (∀ at pt over Δ′ = (Y : ⋆, operations into Y whose sources are again sources, anything else free of Δ); U ⊗ V is the μ with one operation from ⟪U, V⟫), lists of sources, and P\S, S/P with P free of Δ. The action `actTm` builds what native `src_action` builds: for a colimit, rec(M⁻; M⁺, m_j) with m_j = S_j(h) ; o_j and o_j = Λ_{M⁺}(g_j); for a list source the composite is native mcomp's chain of slot actions ⟪L, T(h), R⟫ ; –, left to right; for a cotensor, the cut of ev ; S(h). It runs on fuel (`sizeTm S`), since the recursion passes through proposed sub-sources. One Agda-side bug was found in the port: a colimit's model entries sit outside the μ's binder while its sources live inside, so the composite S_j(h) ; o_j has to lower S_j by one binder (`lowTm`). Before that fix the 5 cone items disagreed, and after it all 9 items agree (9 checks, 37 inv claims). Control: the ⊗ cone with an arbitrary k : P ⊗ C → P ⊗ D in place of the action, over a context the checker accepts, is rejected (probe `reviews/s77m-sources-twist-probe.agda`). Not in the class at first: colimit sources whose operation sources mention Y (closed by K-I19; native accepts them) and diagram arrows that mention X (both checkers).

**K-I19 (colimit sources whose operations mention their own sort; closed).** Native `src_action_mu` already handled them: for an operation g_j : S_j(X, Y) → Y with Y in S_j, o_j = Λ_{M(D)}(S_j(D, rec) ; g_j) over the source S_j(D, M(D)), where rec : M(D) → Y is the leg at M(D)'s generic model, and m_j = S_j(h, M(D)) ; o_j. No vignette item exercised it, and two pieces were missing on the export/Agda side. (1) kexport refused cuts and planar substitutions inside a Λ body ("a cut under a binder"); they are now typed at the body's generics like cone components already were (`infer_body`). (2) Agda's `actOK` required colimit operation sources to be Y-free; it now accepts a Y-mentioning source when it is in the class for Y as well (`itemOK 0 1`), and `muModel` builds the native o_j (`instY`, `bvSub`). One seam turned up while matching the terms: the abstract source, read only to see where Δ occurs, had Y replaced by M(D), but M(D) mentions the cone's targets, which sit at Δ's own binder level, so the identity slot M(D) of X ⊗ M(D) was taken as mentioning X and acted on. Y now goes to a closed term there. It was found by diffing Agda's action against the exported native one path by path. New items in 24-sources: rose trees μ(X, node : LP(X) → X) with LP(X) = μ(Y, nil : ⊤ → Y, cons : X ⊗ Y → Y), their cone rule, and a fail control. Agda control: the rose cone with an arbitrary k : LP(C) → LP(D) in place of the action, over a context the checker accepts, is rejected (`reviews/s77m-rose/RoseTwist.agda`, against the export `reviews/s77m-rose/KCRose.agda`).

**K-I20 (identity diagram arrows in sources, both checkers; closed at dimension 1).** A limit source may have a diagram arrow f : x → y that is X's identity. The lax arrow object Ar(X) = Lim{(x y)(f : x → y) | X, X, id(X)} is P₂(X)'s building block; §9.3 admits such sources, and `positive_src` already formed them. Natively, `src_action` refused them (review of PR 1053: the refusal was load-bearing, since the old action built π_y ; h → (π_x ; h) ; id(D) with no cell). It now builds the cone cell at f from π_f : π_y ⇒ π_x ; id(C): c_f = ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru'(π_x ; h) (new canonical head `ru`). Nested occurrences go through the same recursion. Diagram cells above dimension 1 that mention X (P₃(X)), and arrows mentioning X other than as X's identity, are still refused. Agda: `actTel` accepts an arrow component that is the identity of a sort (`srcIdOfSort`), and `idCell` builds the same term (whiskers `rwT 0 1`, vertical composites `rwT 1 0`, unitors `srcRu`/`srcRu′`). One port slip was found by diffing against the export: the vertical composites were first built with `comp` (= `rwT 0 0`, the 1-cell composite). The cone side condition at ΔarM flips to true (`KernelK8Examples`). New 24-sources items: the cone at arM, the cone at Ar(X) nested in a limit source, and controls for the reversed structure cell, an arbitrary action, and a P₃(X) source. In 22-trunc the arM control is now a check. All 13 checks and 55 claims of 24-sources agree. Agda control: the arM cone with an arbitrary m : Ar(C) → Ar(D) in place of the action is refused over a well-formed context (`reviews/s77m-arrows/ArTwist.agda`, against the export `KC24.agda` there). Still open (owner: this thread): diagram 2-cells mentioning X (P₃(X), needed for ‖A‖₁'s cone together with model morphisms at cell variables of dimension ≥ 3).

**K-I21 (η over limits; S77(e), first part).** Native η at a limit over a diagram of dimension ≤ 1 (objects and arrows between objects) builds Λ of f's cone: c_g = f ; π_g at an object, and (f ◃ π_g) ∗₁ assoc′(f, π_x, θ_g) : f ; π_y ⇒ (f ; π_x) ; θ_g at an arrow g : x → y. The export refused it ("η over a limit"). Agda's BREP now has the same rule: `kindOK kEta` accepts a non-pt Θ when Δ is empty, Θ has dimension ≤ 1 (`low1`), and f is a map W → ∀Θ (`kEtaLimOK`); the result type is Λ(cone of f) ⇒ f (η⁻ the reverse), with the cone built by `EtaLim` from the native canonical heads whiskL and assoc′ (their contexts copied exactly, since heads compare syntactically) and vertical composites `rwT 1 0`. Substitution stability is proved (`BrepLawsGen`: `kEtaLimOK-stable`, `etaOK-stable`, and `ELσ.lam-[]` for the result type), so `Kernel` still type-checks with its `FormerStable` field. η on cells over limits and η at diagrams with 2-cells are not in this slice; native refuses both too (`lim_dim2`, and η's argument must be a map into the object). Of the four checks skipped for η, 04-limits:12 (η into the terminal object, Θ = ε) is now exported and agrees; the other three (04-limits:38, 09-lam-inv:24, 17-producers:120) also use Λ on cells over a limit, so they are still skipped, now for that reason. New 04-limits items: η and η⁻ over a lax pullback (two arrows), and a `fail` control for the reversed direction. Agda controls: `checker/agda/probes/EtaTwist.agda` (against the export `probes/KC04Eta.agda`) shows the lax-pullback claim holds while the reversed claim and a claim with the first arrow's cone component replaced by the second's both fail. Full cross-check (vignettes 01–25): 238 checks, 2661 claims, all agree. Still open (owner: this thread): β and Λ on cells over limits (K-I11 remainder).

**Probe files cited above were never committed.** K-I18 cites `reviews/s77m-sources-twist-probe.agda`, K-I19 `reviews/s77m-rose/{KCRose,RoseTwist}.agda`, and K-I20 `reviews/s77m-arrows/{ArTwist,KC24}.agda`; none of these is in the repository (found 2026-12-17 while committing K-I21's probes). The claims those probes backed are the Agda-side negative controls for the ⊗ cone, the rose-tree cone and the identity-arrow cone. Owner: this thread, to regenerate them under `checker/agda/probes/` (the cross-check library, so they type-check with `include: . ../../src`) and fix the citations.

**Export depth bug (found by S77(k), fixed).** The export wrote a limit's or Λ's telescope one Agda binder deeper only for bound variables free outside the exported fragment. Inside an initial model's body or telescope, the model's own variables stayed at their native depth, so `prod(X, X)` in a μ telescope came out with `bvar 0 0` for `bvar 1 0`. No earlier export reached it, since such terms were skipped (K-I16, "cone components under a binder"). 13-trees:27 failed on the first run. Now `deeper` gives the shift for every Agda-only binder, a closed term or object resets the depth, and a Λ component inside a μ body is typed at the body's generics.

**Export bugs (fixed, not kernel findings).**
- Closed-term memos were keyed across files, which mixed up heads: 65 → 20 failures on the first run.
- The DES sphere (K-I6).

## 4. Opacity (S76(a)), the part done here

- `CaTTExp.Opaque.Conservative.MarkUnf` now carries the typing. Its hypotheses are the derivation of t in the extended system and of its unfolding in the base system (which the theorem builds before it needs the mark), besides goodness of t's occurrences. The occurrence form `MarkUnfOcc` implies it (`occ⇒MarkUnf`). `Example` and `ExampleRec` pass through it.
- (COH) is monotone in μ for the kernel's judgment: `Gray/MarksBGSubst.cohRules-μ`. For any two contexts and argument lists, pointwise more inverse/pseudo arguments and more object facts give at least the same coh-rule marks. Its core is MarksG's `grayInv-mono`/`grayPs-mono`. This is the fact §4.3 of `opaque-definitions.md` argued on paper.

## 5. Open items (owner: this thread unless stated)

1. ~~**(LAM-inv) in MarksBG** (K-I4)~~ **done** (S77(a)): `Gray/MarksBGL`, stability in `Gray/MarksBGLSubst`/`MarksBGLKernel`, the cross-check runs with (LAM-inv). Over non-pt limits it waits on item 5 (K-I11).
2. **Former marks that see Γ** (K-I3 remainder). T-init/T-lim at variable sources and products. This needs `formerMarks` to take the context, with monotone stability through `Resp`.
3. **Polarity diagrams** (K-I9): a cone shape for diagrams with composite boundaries in Agda's BREP.
4. **Pseudo limits** (K-I8): marked diagram entries in Agda's BREP.
5. **β/η/Λ-on-cells over general diagrams** (K-I11). η over limits of dimension ≤ 1 done (K-I21); β and Λ on cells over limits open.
16. **Regenerate the uncommitted K-I18/19/20 probes** under `checker/agda/probes/` and fix their citations (see the note after K-I21).
6. **FULL and SUB** in `Kernel`: **done** (formers `kf`, `ks`; term hook FULL-mark ++ SUB-mark; stability from `FullMarkStable`/`SubMarkStable`; `KernelFullSubExamples`, with a negative control).
7. **Negative controls.** The checker thread records rejected `fail` items in `Elab.rejected` (label, Γ, A, t). This is on its branch and ships after PR 1032. Then the export claims `checks Γ t A ≡ false` for each. Caveat from the review of PR 1053: `Elab.rejected` records t before `close_gap` and T₁ insertion, so a rejection after insertion would be claimed of the pre-insertion term. The export must use the post-insertion term or carry the rejecting stage.
8. **S76(a) remainder.** The unfolding theorem for `MarksBG.Kernel` with a sealed head as a former with stored marks (opq-mark), so that OBJ-k, INV-obj and INV⇒PS are discharged on the kernel's own judgment. The template is `MarksBGSubst.judge-[]`, case by case, with `cohRules-μ` for (COH). The obstacle is goodness of sealed occurrences *inside types*, which (OBJ-k) reads: an object-valued sealed head at the 0-target of a variable's type. That needs either presupposition for the extended kernel, or an induction indexed by the context derivation, so that the occurrence's arguments are typed in Γ and not in a prefix.
9. **Unit of ⊗** (K-I10): **done** (cut-row formers `kc`).
10. **Binder laws** for BREP (S52(b1)), BrepMM and DESC₀, on which `Admissible` depends. These are tracked under S52 and S40.
11. **Truncation witnesses** (K-I15): a kernel term for fill/ctr of a derived trunc n (a former whose typing reads the mtrunc mark), so the export can claim them.
12. **FULL and SUB export slice** (K-I14): **done** (vignette 23, all agree).
13. **Operation sources built from the sorts** (K-I16): **done for finite limits** (`positiveK`, `KernelK8Examples`; 13-trees and 22-trunc:152 agree). Colimits, ⊗ and cotensors in sources are in neither checker (spec §9.3).
14. **The cone rule at a limit source** (K-I17): **done** (`actTm`, `cylTyK`, `okBelowK`; (T-init) through products, `prodT`; 13-trees:55 and 59 agree).
15. ~~**The rest of §9.3's sources** (S77(m))~~ **done**: native (PR 1079, K19) and Agda (K-I18). Colimit sources whose operations mention their own sort are done too (K-I19, rose trees). Identity diagram arrows (P₂(X)) are done in both (K-I20). What remains outside both: diagram cells above dimension 1 that mention X (P₃(X); owner: this thread).
