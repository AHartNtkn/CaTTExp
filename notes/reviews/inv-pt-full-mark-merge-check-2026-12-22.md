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

## 6. The written-out draft (`rule-replacements.md` Part A)

I read Part A against §§1–5. Part B was checked elsewhere.

**A.1, A.2 and A.4 are correct.**
- A.1 already states the clause by pattern (F1).
- A.2 lands at evidence and says so (F2). Its step 4 uses the parallel case of (S-conj), as I did. Step 3's query (i ; ι) ; α matches literally, so F3 arises only in the converse. That converse is now a soundness remark, not a step the checker takes.
- The A.4 example is valid. In L = [⟦D¹⟧, Y], α = λ is lax, F = Inv(Y), and ι ; λ has the non-invertible filler of the §6.8 square as a naturality cell.
- A.4's substitution and duality claims hold.
- The two files A.5 items 7 and 8 name exist: `rocq/Descent/FibTrPointwiseCC.v` and `checker/src/check.rs` `full_mark`.

**The claim that the elaborator can always write the evidence holds only after one addition (F4).** The elaborator can replay the old decision procedure, with (INV-pt)'s two restrictions, and replace each (INV-pt) node by A.2's fixed term. So the cost is linear in the old derivation.

That works only if every position that consumed a `!` judgment from (INV-pt) accepts evidence. I went through the consumers:
- (DES), through linv(e) and the rest;
- the propagation premises, through `can`;
- the premises of FULL-uni, SUB-uni, LAM-inv and LIFT-inv;
- (MIX-intro), through intro(e);
- substitution into marked variables;
- the point premise of a nested use, which is now a FULL-uni premise.

All of these accept evidence. **One consumer does not: (INV⇒PS).** The `ps` evidence grammar (§3.7) has only `!` and conj(θ; e_θ, e′). So a cell that is `inv` only by evidence has no route to `ps`.
- *Example.* α inv by A.2's evidence e. Its inverse linv(e) is `inv` by dinv(e). Before the merge, α⁻ˡ was `inv` by `!` and so `ps` by (INV⇒PS), and the composite β ; α⁻ˡ with β ps was `ps` by (OP-ps). After the merge, linv(e) ps has no evidence, so that composite is no longer `ps`.
- α itself is unaffected, since (INV-pt) required α ps already. The cells built from α are affected.
- **F4 fixes this.** Add (INV⇒PS) at evidence:

  ```
  Γ ⊢ t ps by inv(e)    if  Γ ⊢ t inv by e  and  hd(t) ≥ 1
  ```

  It is sound by (INV⇒PS). It is not certification of `ps` from data, because the premise is invertibility, so §3.7's "ps is declared, never certified from data" is unaffected. That remark is about cells that are pseudo but not invertible. Also let the clause's own premise "α ps" be met by ps evidence. That is needed for stability under substitution into a ps-marked variable whose argument is ps only by evidence, as FULL-uni's premise allows.
- The same gap already exists for inv-intro evidence, so F4 is a fix to the evidence layer in general. The merge makes it more frequent.

With F4 the elaborator claim holds: every former (INV-pt) node has a fixed evidence term, accepted where the judgment was. Without F4, A.3's "the notes that cite it remain correct" still holds for the current uses (F2), but the general claim fails at (INV⇒PS).

**Edits to A.5 when it is applied.**
- Add F4 to item 2: spec §3.7, the ps grammar.
- Item 6 is right that row 48's "glued premise at a point variable" is no longer needed. In the glued Full, the components are `inv` by definition.
- Item 2's phrase "by evidence" should name the form: FULL-uni at 1_W with the unit conjugation of the premise, the clause at maps, then (S-conj) along ε ⊗ α and the unitor.
