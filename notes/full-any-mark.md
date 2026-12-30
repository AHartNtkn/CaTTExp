# FULL by any mark; FULL-uni's premise checked by the kernel's mark judgment (ledger S64(c‴), S64(c⁗))

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

*Thread "Generalize FULL-inv to any mark", 2026-12-16. Follows `full-subobjects.md` §2 and spec §6.8, which adopted FULL-inv: the full sub-object of L on the points x at which a cell c(x) is `inv`. An external review (2026-12-16) asked two things before the former hardens: (a) should it be comprehension by **any** cell or scheme mark, Full(L; x. c m), rather than a special case for `inv`; (b) can the Agda premise check be made to see the marked variables of Γ (kernel-summary §11 item 2). Kernel: two-tier L. No universe is involved (standard 5). Agda: `archive/agda/src/CaTTExp/Binder/Full.agda`, `archive/agda/src/CaTTExp/Binder/FullExamples.agda`, type-checked locally with Agda 2.7.0.1.*

## 0. Results

| Item | Result | Status |
|---|---|---|
| (a) any mark | **Yes.** The rule is stated for any finite list ms of marks of the mark judgment, judged of any term c(x) over Γ and a point x (a cell, a map or an object term). FULL-inv is the case ms = [inv]. The soundness proof of `full-subobjects.md` §2.2 never used what the property is: it holds for every mark that has a sound reading (§2). The former is invariant under equivalence exactly when the reading is replete, which holds for every mark of the kernel (§3). The generalization costs nothing: same rule shape, same decision procedure, same Agda encoding with a mark list where `inv` was | **adopted**; soundness: proof (§2); invariance: sketch (§3) |
| (a′) dimension | The restriction "c of dimension ≥ 2" is dropped. Which marks a term can carry is the mark judgment's business. FULL-mark must then check explicitly that p is a point (domain ⊤), which the dimension condition used to force (§2) | **adopted**, Agda-checked (a map and an object term as property terms) |
| (b) premise | **Fixed.** FULL-uni's premise Γ, w : ⊤ → W ⊢ c(g ∘ w) m is now checked by the **kernel's mark parameter** in the context Γ extended by the binder's telescope, so the marks of Γ's variables are visible, and any clause the kernel's mark judgment has is used. No change to the binder interface was needed (§4) | **Agda-checked** (`Binder/FullExamples`: a premise discharged by a marked variable of Γ is accepted, and rejected when the variable is unmarked) |
| (b′) residue | The Agda instance of the mark judgment used with FULL (`fullMark`) has (MARK), (FULL-mark) and the head marks of ε, ε⁻, η, η⁻, but not chapter 3's coherence clauses. **Closed 2026-12-16 (§4.1):** `Gray/MarksBG` has a term hook (a clause on arbitrary terms, joined to the judgment, hypothesis `TermStable`); FULL runs under MarksBG with FULL-mark as the hook (`Binder/FullBG`). ε/η on cells, the inverse laws, BinderLaws and FULL-mark stability are encoded, and CaTT + FULL under MarksBG has MarkRen/MarkSub (`Binder/FullOnly`) | **closed** (Agda-checked; residue: BREP + FULL laws wait on BREP's, ledger S52 (b1)) |
| (c) other levels | Comprehension on k-cells (k ≥ 1) is a different former: the result is wide, not full, and needs the mark to be closed under composition. Its `inv` case at every level is the groupoid core, which `universe-free-principles.md` §6a and S43(b) record as missing. Not proposed here; analysed in §5 | **open**, ledger S64(c⁗) |

## 1. The rule

Let Γ ⊢ L : ⋆, let Γ, x : ⊤ → L ⊢ c(x) be a term whose only variable besides Γ is the point x, and let ms be a finite list of marks. Write `c(p) ms` for "c(p) m for every m ∈ ms" (a cell mark when c is a cell or a map, an object atom when c is an object term).

```
(FULL-form)   Γ ⊢ Full(L; x. c ms) : ⋆            Γ ⊢ ι : Full(L; x. c ms) → L

(FULL-mark)   p : ⊤ → L a point that factors through ι (p = u ; v with v = ι, or v itself such a composite)
              ⟹  c(p) m   for every m ∈ ms

(FULL-uni)    Γ ⊢ h : W → L      Γ, w : ⊤ → W ⊢ c(w ; h) m   for every m ∈ ms
              ⟹  ⟨h⟩ : W → Full(L; x. c ms),   ε_h : ι ∘ ⟨h⟩ ⇒ h  and  ε⁻_h,  both inv

(higher)      ι is full on cells, in chapter 6's horn form (unchanged)

(FULL-η)      f : W → Full(L; x. c ms)   ⟹   η_f : ⟨ι ∘ f⟩ ⇒ f  and  η⁻_f,  both inv
```

Every clause is the clause of spec §6.8 with `inv` replaced by "every mark in ms" at the property term. The marks of ε, η and their inverses stay `inv`: they are comparison cells, not property cells. FULL-mark is still what makes the premise of ⟨ι ∘ f⟩ in FULL-η derivable.

**Instances.**
- FULL-inv: ms = [inv]. Inv(Y), Map^{cc}_C(E, E′), and (LIM-pt) are unchanged.
- Pseudo arrows: Ps(Y) := Full([⟦D¹⟧, Y]; x. (λ ∘ x) ps), the full sub-object of the lax arrow object on the arrows that interchange invertibly with every cell composed before them. Agda: `FullExamples`, where FULL-mark gives `ps` and not `inv` at a point through ι, and ⟨ι⟩ is typed.
- An object mark at a point: for p : E → B and the fibre E_b := ⊤ ×_B E at a point b (an object term over b), Full(B; b. E_b trunc n) is the full sub-object of B over which p has n-truncated fibres. Full(L; x. Hom_L(x, x) grpd_1) is the full sub-object of points whose endomorphism object is a groupoid. Agda: `FullExamples`, with the object term a variable of Γ marked grpd_1.
- Conjunctions: Full(L; x. c (m₁, m₂)). The list form makes these one former. Iterating Full gives the same object up to equivalence, so the list is a convenience, not new strength.

## 2. Soundness for every mark

**Proposition G.** Let M be any model of the kernel in which the mark judgment is sound for some reading ⟦m⟧ of each mark m (a set of cells, or of objects, of the model, closed under nothing in particular), for example Cat_ω with the strict readings of chapter 3. Interpret Full(L; x. c ms) as the full sub-ω-category of ⟦L⟧ on the objects x with ⟦c(x)⟧ ∈ ⟦m⟧ for all m ∈ ms. Then every rule of §1 is sound.

*Proof.* Write S for that set of objects of ⟦L⟧.
- *FULL-form.* A full sub-ω-category on any set of objects exists, and ι is its inclusion.
- *FULL-mark.* If p : ⊤ → L is a point with p = u ; v, v = ι or v such a composite, then ⟦p⟧ is an object of the full sub-ω-category, so it is in S, which says ⟦c(p)⟧ ∈ ⟦m⟧.
- *FULL-uni.* The premise is derivable in Γ, w. Soundness of the mark judgment at every valuation of w gives ⟦c(w ; h)⟧ ∈ ⟦m⟧ for every object w of ⟦W⟧, so ⟦h⟧ sends every object into S. A strict functor factors through a full sub-ω-category iff it does so on objects, and the factorisation is unique; ε_h and ε⁻_h are identities.
- *Higher levels and FULL-η.* As in `full-subobjects.md` §2.2: the objects of Dⁿ ⊗ W are pairs of objects, so a cell of Fun_lax(W, ⟦L⟧) lies in Fun_lax(W, Full) iff its two end functors do. η is an identity.
- *Substitution.* The rule's premises are judgments of the kernel, and the mark judgment is stable under substitution (chapter 3, `Gray/MarksGSubst`). So a derivation of the premise stays one after substitution of Γ, and the former commutes with substitution like any binder.

No step used what the readings are. ∎

So the special case for `inv` carried no content of its own: the proof of FULL-inv is this proof at ms = [inv].

**Decidability.** FULL-form's side condition is syntactic (c mentions only x among the binder's variables). FULL-uni's premise is a mark judgment in Γ extended by one point variable, decided by chapter 3's syntax-directed rules for every mark: cell marks by §3.3, object atoms by §3.2's judgment on object terms, schemes by §3.9's generic rules. FULL-mark is a syntactic match, which must include the domain ⊤ of p: for a map W → L through ι with W ≠ ⊤ the conclusion is false in general (with c(x) = x and ms = [inv], it would say that ι is an equivalence). The dimension ≥ 2 condition of FULL-inv as first adopted had been forcing this implicitly, so dropping it needed the explicit check (found by the independent Agda review of this change; regression examples in `FullExamples`).

## 3. Invariance (sketch)

Kernel objects are fixed only up to equivalence (J2). So Full(L; x. c ms) should not depend on the representative of L or of the point x, which holds when S is **replete**: x ∈ S and x ≅ x′ (an invertible cell between points) imply x′ ∈ S. Proposition G does not need this, so the rules stay sound in models where it fails, such as Cat_ω with the strict reading of `trunc n` ("cells above level n are identities"). It is what makes Full a homotopy-meaningful construction in (∞, ω)-categorical models.

**Lemma R (sketch; item 1 proved for the model S_L(𝒱) as Lemma R1, `marks-soundness.md` §10.5).** In an (∞, ω)-categorical model (or in Cat_ω with weak readings), every mark of the kernel's mark judgment has a replete reading at points:
1. *The term is functorial in x.* A term c(x) over Γ, x is a functor out of the free model of (Γ, x). An invertible cell e : x ≅ x′ therefore gives a cylinder c(e) from c(x) to c(x′), whose side cells are images of e, hence invertible (images of invertible cells under a functor are invertible). For an object term D(x), it gives maps D(x) ⇄ D(x′) that are inverse up to invertible cells, an equivalence.
2. *Cell marks.* `inv` and `ps` are defined from invertibility in the ambient ω-category (§3.2: ps asks the Gray cells y ⊗ t to be invertible). An invertible-sided cylinder exhibits c(x) and c(x′) as equivalent objects of the arrow ω-category, and invertibility is invariant under such equivalence. For `ps`, the cells y composed before c(x′) correspond to those composed before c(x) by whiskering with the invertible side cells, and the Gray cells correspond up to conjugation by invertible cells.
3. *Object atoms.* `grpd_k`, `linv_p` and the weak reading of `trunc n` are invariant under equivalence of ω-categories, since each is stated by invertibility of cells or by the existence of invertible fillers.
4. *Property schemes.* Entailment between built-in marks is defined as inclusion of saturated orthogonality classes (U3, spec §3.9). A saturated class is closed under isomorphism in the arrow category, so it is replete.

**What is excluded, and why.**
- *Proof-relevant schemes* (user schemes without a property certificate, such as LAdj, spec §3.9). They are not marks of the mark judgment: they live in the evidence layer (§3.7), and their projections take evidence. FULL-mark would have to produce evidence for c(p) at every point through ι, uniformly, which is a choice of lift per point. That is the full-image construction of `full-subobjects.md` §2.4, which needs an ∃ over points. A property scheme (Inv, Ps, Grpd_k, Trunc_n, and any user scheme with a property certificate) is a mark and is covered.
- Nothing else. In particular the gap marks of chapter 8 are covered by Proposition G at the spec level (they have sound readings). They are not encoded in Agda, because the FULL instance has no multimap marks.

## 4. The Agda premise check (S64(c‴))

**The defect.** The binder interface decides a former's side condition `bside b y Δ` from the telescope Δ alone (`Binder/Signature`). FULL-inv's encoding decided FULL-uni's premise there, by a context-free sufficient check (FULL-mark's pattern, or a head declared inv). So a premise that needed a marked variable of Γ was rejected, and so was every premise needing another clause of the kernel's mark judgment.

**The fix, without changing the interface.** The binder rule already types its telescope in Γ ⧺ (opened telescope) (`TypingWith.bnd-wf`), and the argument rule already checks the marks of a marked argument entry with the kernel's mark parameter in the context where the arguments live. FULL's intro (and ε, ε⁻) telescope gets one entry per base map g of h:
```
T, L, x, c^ms, W, h, w, π_g …        π_g := tag A (mk^ms_n(∂A, c(g ∘ w))),   A the type of c(g ∘ w)
```
where `mk^ms_n` is a mark-ascription former: its arguments are the disk Dⁿ (the boundary of A, then the cell), its top argument entry carries the marks ms, and its type is A. Typing π_g in the opened telescope types c(g ∘ w) and checks every m ∈ ms of it with the kernel's mark parameter, in the context Γ, T, L, x, c, W, h, w. That is the spec's premise, in the spec's context, judged by the kernel's own judgment. The side condition now only checks that the π entries are the canonical ones (a syntactic comparison). `mk` is the identity on its last argument; it encodes the judgment form `Γ ⊢ t m` as a typing premise and nothing else reads it. The marks ms are carried on c's telescope entry, which also gives FULL-mark the list to read. (The variable that entry opens is never mentioned by the premise: c, W and h are checked to mention only x and Γ.)

**Checked** (`Binder/FullExamples`, all by `refl` with the certified checker):
- `mk` types iff the marks hold: mk^\[inv](θ) is typed when θ is an inv-marked variable, and not when θ is unmarked or the asked mark is `ps`.
- *A premise reading Γ's marks:* with θ : a ⇒ b an inv-marked variable of Γ, ⟨id⟩ : [⟦D¹⟧, Y] → Full([⟦D¹⟧, Y]; x. θ inv) is typed; with θ unmarked it is rejected; with ms = [ps] it is rejected. The old context-free check rejected the first.
- *An object mark:* with C an object variable of Γ marked grpd_1, Full([⟦D¹⟧, Y]; x. C grpd_1) and ⟨id⟩ are typed; with C unmarked, ⟨id⟩ is rejected.
- *Another mark through FULL-mark:* Ps(Y) as in §1; c(p ; ι) is ps and not inv; ⟨ι⟩ is typed.
- *FULL-mark at points only:* for Full([⟦D¹⟧, Y]; x. x inv), the map id ; ι : Full → [⟦D¹⟧, Y] is not judged inv and mk^[inv] of it is rejected, while p ; ι for a point p is inv and ⟨ι⟩ is typed.
- Every earlier example (Inv(Y), ⟨ι⟩, ε, ε⁻, η, η⁻, the non-invertible 2-cell lifted through ι, the negatives) still holds, now with the premise checked through π. The earlier negative "the property term must have dimension ≥ 2" is now a positive (§0 (a′)).

**What was not covered** (closed in §4.1) was a property of the mark judgment given to the instance, not of FULL's encoding: `fullMark` has no coherence clauses (row (b′) of §0). For example, the premise (θ ∘ (h ∘ w)) inv for an inv-marked θ needs (COH)'s whiskering clause. With MarksBG as the kernel's mark parameter it would be decided with no change to `Binder/Full`, once MarksBG can carry FULL-mark, which is a clause on arbitrary terms c(p) and not on a former occurrence.

### 4.1 FULL under MarksBG; ε/η on cells; laws (ledger S64(c⁗)(i), (iii), 2026-12-16)

*Thread "Encode FULL in Agda". All type-checked locally with Agda 2.7.0.1.*

- **Term hook.** `Gray/MarksBG` takes a parameter `termMarks : Ctx → Tm → List Mark` read like a variable's marks and joined to the judgment: `judge Γ t = hookIP Γ t ⊔ judgeC Γ t`, and grpd/trunc atoms read the hook too. The substitution theorem (`Gray/MarksBGSubst`) and the kernel laws (`Gray/MarksBGKernel`: MarkVar, MarkRen, MarkSub) take one more hypothesis, `TermStable`: a mark the hook gives t it gives t[σ], for σ a mark-respecting substitution or renaming. FULL-mark is the hook: `termMarks _ t = fullMarksOf t`, the marks ms of a comprehension whose ι some subterm s of t ends in, when s is a point over its base and t is the body at s.
- **FULL under MarksBG** (`Binder/FullBG`, `Binder/FullBGExamples`): every FULL example re-runs with MarksBG as the kernel's mark parameter. New: premises needing chapter 3's clauses are accepted where `fullMark` rejects them: Full(L; x. 1_{c(x)} inv) (identity cell, (COH)), the whisker θ ▹ g of an inv-marked θ, the whisker of FULL-mark's arrow at a point, and the comprehension Full(Inv(Y); x. (c(x; ι) ▹ g) inv) with its ⟨–⟩. With these clauses mk^[ps] of an inv 2-cell is typed (inv ⇒ ps).
- **ε/η on cells** (`Binder/Full`): for a cell h of dimension ≥ 2 the ε cell is the naturality cylinder along ε of the lifted boundary, built by Brep's β-on-cells recursion (`Binder/Cyl`'s rwI/lwI with FULL's minus copy ⟨–⟩ and cylinder ε at lower cells, ι at objects), and dually η along ⟨ι ∘ –⟩. ε⁻ and η⁻ have the reversed types. The four laws ε ∗ ε⁻ ⇛ 1, ε⁻ ∗ ε ⇛ 1, η ∗ η⁻ ⇛ 1, η⁻ ∗ η ⇛ 1 are formers with these types (vertical composite as Cyl's rwT, identity as the disk coherence), marked inv. The construction is defined at every dimension and typed on examples: `Binder/FullCellsExamples` checks ε, ε⁻, η, η⁻ at 2-cells (well-formed, boundary and faces, inv) and ε, η at 3-cells (well-formed, of dimension 4), and the laws at ι, at a 2-cell, at a map and at a 2-cell for η, with negatives.
- **Laws** (`Binder/FullLaws`, `Binder/FullScope`, `Binder/FullMarkStable`): side, args and res commute with locally closed substitutions, res is scoped where the telescope is, and FULL-mark is stable under substitution, generic in the injection of FULL's formers. `Binder/FullOnly` assembles BinderLaws for CaTT + FULL alone and, with FormerStable, FormerInvStable and TermStable, gives MarkVar, MarkRen and MarkSub for MarksBG with these binders, assuming that constants have closed types and that the equality test on constants is reflexive (both discharged in `Binder/FullOnlyExamples`).
- **Residue.** The laws for BREP + FULL together need BREP's own BinderLaws (ledger S52 (b1), owned by its thread); the FULL lemmas apply at FULL's formers there unchanged. The inverse laws are stated as cells, not derived. MarkRen/MarkSub are not proved for the smaller judgment `fullMark` (superseded by MarksBG).

## 5. Comprehension on k-cells (analysis, not proposed)

The natural further generalization binds a k-cell α of L in place of a point. Call it Sub_k(L; α. c(α) ms): all cells of dimension < k, the k-cells α with c(α) ms, and every higher cell whose boundary lies in it.
- It is a sub-ω-category only if the property is closed under the compositions ∗_i (i < k) of k-cells, the identities on (k−1)-cells and whiskering by lower cells. For `inv` this is a theorem (chapter 3's closure rules). For an arbitrary mark it is a closure question, and for user schemes closure has no decidable criterion (spec §3.9). So the former would need a closure certificate per mark, as user schemes do.
- It is not full on objects, so it is not an instance of Full, and Proposition G's proof does not apply as stated: maps into it are maps into L that send *every* k-cell of the source into the property, which is a premise over a generic k-cell of W (a binder over a cell variable, as in (GRPD-intro)).
- Its `inv` case at every level k ≥ 1 is the groupoid core L^≃, which `universe-free-principles.md` §6a needs for T-init-grpd and `ordinary-math.md` §7 (S43(b)) needs for A^lax over (∞, 1)-categories. Whether the core is derivable from FULL and limits is open; the natural attempt, the hom-wise Full(L(a, b); f. f inv) iterated, describes the core's homs but gives no object whose homs they are.

Recorded as ledger S64(c⁗) (ii). **Settled 2026-12-16 in `groupoid-core.md`:** adopted as SUB (spec §6.9); the core is not derivable from the lax-functorial formers, and derivability from the whole kernel was Conjecture C. **Refuted 2026-12-22** (`groupoid-core.md` §1.4): the core is a pullback of the marked cotensor of the Gray cylinder.
