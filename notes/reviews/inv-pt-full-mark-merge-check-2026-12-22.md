# Independent check: merging (INV-pt) into (FULL-mark) (`truncation-from-homs.md` §9.3, last part)

2026-12-22, thread "Check kernel derivations and research answers". By hand, against spec §3.3 (INV-pt), §3.7 (evidence), §6.8 (FULL), and `kernel-soundness.md` row 48.

## Verdict: correct, with three fixes

The two rules are interderivable over FULL, and (FULL-mark⁺) is sound. Row 48's proof carries over unchanged. Two things differ from (INV-pt):
- **Search.** The search restrictions are not inherited. They become unnecessary, and the decision becomes structural.
- **Where the conclusion lands.** One direction lands at the *evidence* level rather than at the judgment. So:
  - as derivable facts with evidence, the merged kernel proves exactly what (INV-pt) proves, and on the premise side slightly more;
  - as the decided judgment `inv` with evidence `!`, it is smaller. The checker no longer finds "α inv" by itself. The user supplies Full, ⟨1_W⟩ and a conjugation.

The merge removes a binder from the presentation. It does not remove any assumption.

## 1. Soundness of (FULL-mark⁺)

Take h : V → W ending in ι : Full(W; w. (w ; α) inv) → W, with α ps a k-cell (k ≥ 1) between maps W → Z.
- ι ; α is pseudo, and it is invertible at every object of Full by the definition of Full.
- So it is invertible by Theorem 2.2′ (full form), the criterion behind (INV-pt). Hence h ; α = u ; (ι ; α) is invertible.
- The ps premise is necessary, by the same countermodel as for (INV-pt) (`Descent/FibTrPointwiseCC`). There, Full = W and ι ≅ 1, so a lax α with identity components would be judged `inv`.

## 2. The two directions

**(INV-pt) ⟹ (FULL-mark⁺): holds.**
- ι ; α is ps by (OP-ps), since whiskering preserves ps.
- At a generic point v of Full, v ; (ι ; α) is `inv` by (FULL-mark) at the point v ; ι, modulo F3 below.
- So ι ; α is `inv` by (INV-pt). Its side conditions hold:
  - the domain is Full, not ⊤;
  - ps comes from α by whiskering, not from (INV⇒PS) on the same cell.
- Whiskering by u then gives h ; α, again modulo F3.

**(FULL-mark⁺) ⟹ (INV-pt): holds, at the evidence level.**
- (FULL-uni) at h = 1_W gives i := ⟨1_W⟩ and ε : ι ∘ i ⇒ 1_W, `inv`. Its premise is (w ; 1_W) ; α, which comes from w ; α by unit conjugation evidence. FULL-uni's premise accepts evidence.
- (FULL-mark⁺) at i ; ι gives (i ; ι) ; α `inv`.
- α is not that cell. It is joined to the ε-conjugate of it by the interchanger ε ⊗ α, which is `inv` by (INV-fac) because ε is `inv`.
- So α is `inv` **by evidence**: `can` for the conjugate, then the parallel case of (S-conj) along the interchanger (§3.7, Agda-encoded in `MarksGDesEvidence`). It is **not** `inv` by `!`. §9.3 says "so α is", which should say "by evidence".

## 3. Fixes

- **F1. State the clause by pattern, not as "c(h)".** c(x) is a term in a context with a *point* x. Substituting a map h : V → L for x is not a substitution, and for a general c it is not even well typed: c may use that x has domain ⊤. The clause makes sense only when c ≡ x ; α, with α a k-cell, k ≥ 1, not mentioning x, and inv ∈ ms. The query must be a whisker h ; α with the same α. Every other comprehension keeps the points-only (FULL-mark). §9.3 already says this in effect ("the domain check stays for everything that is not a pseudo cell"). It should be written as the clause's form.
- **F2. Direction 1 lands at evidence.** This matters only where a judgment with `!` is required and evidence is not accepted. I checked the current uses of (INV-pt):
  - groupoid-core §1.18, ends and pseudo families;
  - Proposition Q (spec §6.10, "Uses");
  - globe-tests §6;
  - Sub(W; {1}, 2) `grpd_1`, through the object datum.

  All of them consume the conclusion through (DES) at evidence (linv(e) and so on), `can` at propagation premises, FULL-uni and SUB-uni premises, or an object datum. All of these accept evidence. So no current use is lost. A future use in a position that does not accept evidence would be lost.
- **F3. Bracketing of whiskers.** Both directions pass between w ; (ι ; α) and (w ; ι) ; α. §6.8's closure of the matcher covers bracketings of *map* composites, not whiskers of a cell by a composite. Either the FULL-mark matcher reads a whisker by a composite in either bracketing, or each step takes associator conjugation evidence. The first is sound by the same repleteness argument as §6.8's unit closure.

## 4. Search restrictions and row 48

- **Search.**
  - The (INV-pt) restriction at W = ⊤ disappears. There is no search for "α inv" from points. At V = ⊤ the clause is just (FULL-mark).
  - The restriction against meeting ps by (INV⇒PS) on the same α also disappears. The clause's subgoal is "α ps", and α is a strict subterm of the query h ; α. If α inv is tried for it, the clause could fire again only if α is itself a whisker ending in some ι′, with a strictly smaller cell.
  - So the decision is structural and terminates, with no extra restriction. That is an improvement on (INV-pt).
- **Row 48.**
  - The gluing proof transfers with no new ingredient. Read the clause over the glued comprehension as in row 33. The glued α is ps by mark transfer. The glued ι ; α is pointwise invertible in the fibre over the syntactic image. Theorem 2.2′'s relative form then applies, exactly as row 48's (c′).
  - Row 48 becomes the row of the (FULL-mark⁺) clause. Its "decision restriction" entry becomes "none needed".
- **Duality.** The clause is invariant under D_{2,3,…}, for the same reason as (INV-pt) in `kernel-duality.md` and the dual of Full in §6.8.

## 5. Is the unified rule at least as general?

| | (INV-pt) | (FULL-mark⁺) |
|---|---|---|
| Facts derivable with evidence | α inv for every ps α inv at points | the same (direction 1) |
| Premise | the judgment at w | the judgment, *or evidence*, as FULL-uni allows |
| Found by the checker as `inv` by `!` | α itself | only whiskers ending in ι |
| User cost per use | none | Full(W; w. (w ; α) inv), ⟨1_W⟩, one conjugation |
| Binders | FULL-uni, (INV-pt) | FULL-uni only |
| Search restrictions | two | none |

So, as a body of derivable facts, the unified rule is at least as general: equal, plus evidence at the premise. As an automatic judgment it is less general. Both kernels are sound and equivalent in content. The trade is one fewer binder and a structural decision, against three extra terms at each use.

## Owner

"Verify coherence for homwise Steiner diagrams" owns §9. If the merge is adopted, it should:
- apply F1–F3 to the clause;
- rewrite row 48;
- start the Agda change (standard 9). That change gives `Binder/FullBG`'s term hook a premise for this pattern, extends `Binder/FullMarkStable` to it, and adds the derivation of (INV-pt) at evidence.
