# Mark schemes: is invertibility special? (S35)

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

*Design note, 2026-11-24. Ledger S35 (new). Thread "Decide whether invertibility needs special marks". Builds on `marking-alternatives.md` (S17, S21, S22), `invertibility-markings.md`, spec chapter 3, `archive/design-decisions.md` §1.4(c) and §1.8 (E12, S31), `semantics-gaps.md` (S3).*

*Markers: **[proved]** proved here; **[Agda]** machine-checked; **[paper]** checked against the source; **[sketch]** argument given, not written out in full; **[proposal]**; **[conj]**.*

## 0. The question and the short answer

Anthony (2026-11-24): a cell is invertible when it carries an infinite tower of coherences (an inverse, unit cells, inverses and units for those, and so on). Other structure declared as part of a category is also an infinite tower. Why treat invertibility specially, instead of handling it like any other declared tower?

**Short answer.**
1. **Declaring invertibility is not special, and the kernel already treats it as a declared tower.** An `inv` mark is a finite name for an infinite tower: (DES) gives t⁻ˡ, t⁻ʳ, λ_t, ρ_t, the mark on λ_t and ρ_t gives the next level, and so on. The tower it unfolds to is the coinductive walking equivalence. ICaTT writes it as a context (Benjamin–Champin–Markakis, arXiv 2602.16602, Def. 4.1: E^{n+1} = D^{n+1} ▷ (e : Inv(d))) **[paper]**. Nothing about the `inv` mark touches the coherence side condition. So the declaration can be one instance of a general mechanism: a **mark scheme**, a finite marked context extension over a generic cell, read coinductively (§2). In Agda, ICaTT's inv-intro is exactly the generic intro of the Inv scheme, for all inputs (§5).
2. **Three facts about invertibility are special, and they are facts about the kernel rules, not about the declaration.**
   - (a) *Closure across all shapes.* Coherences are invertible, and so are composites, whiskerings and Gray cells with an invertible factor. These are the propagation rules (COH-inv), (OP-inv), (INV-fac), (INV-obj), (OBJ-k), (PS-fac). They are theorems about this one tower. A general scheme does not have them: idempotents do not compose (§4.2).
   - (b) *Property, not structure.* Any two inverse towers on a cell are equivalent. This is why one t⁻ˡ per cell (a proof-irrelevant mark) is sound. A general scheme is structure, so its projections have to depend on evidence (§4.3).
   - (c) *Shape-indexed towers cannot be declared this way, whatever they are about.* A law's coherence tower (E12) and `ord` (E13) range over every pasting shape. They go through the side condition. Invertibility's own tower is indexed by dimension only, which is why a finite scheme can carry it (§4.1).
3. **Verdict (§6).** Adopt mark schemes as the general form of cell marks **[proposal]**. Inv, Ps and Grpd_k become three built-in schemes. Their propagation rules stay as built-in closure rules, until a closure criterion for schemes makes them instances of something general. Users may write further schemes, such as adjoint towers and one-sided inverse towers, which the current marks cannot express. Every current judgment is unchanged. `ord`, `iord`, `lsplit` and `rsplit` stay as object modes acting through the side condition. They are not towers.
4. **What is open.** The closure criterion: which schemes are closed under which operations, and whether Inv's closure rules over L can be derived rather than assumed. In plain CaTT they can be derived (Benjamin–Markakis, arXiv 2406.12127, Prop. 16 and Thm 33) **[paper]**. That question goes out as `conjectures/answered/mark-scheme-closure-2026-11-25.md`, and in-house work continues on it (§7).

## 1. What the `inv` mark already is

**The unfolding.** Take `(x : u → v)^inv`. The rules of spec §3.3 give:
- level 0: x;
- level 1: x⁻ˡ, x⁻ʳ : v → u, λ_x : x⁻ˡ ; x → 1_v and ρ_x : x ; x⁻ʳ → 1_u, with λ_x and ρ_x inv;
- level k + 1: the same four cells for each inv cell of level k, one dimension up.

At each dimension this adds finitely many generators, and the pattern at dimension n + 1 is the suspension of the pattern at dimension n.

- **(DES-inv) is not part of this unfolding.** It makes x⁻ˡ inv, which would add cells in x's own dimension. It is a closure fact: x⁻ˡ is invertible with x as an inverse, using λ and ρ (§3.2 of `marking-alternatives.md`).
- **Semantics.** A model interprets the mark by a chosen tower (spec §3.3, Semantics). That is a map out of the walking tower. The intended semantics are the coinductive ones, or inductive ones with exactly these cells marked (`semantics-gaps.md` (S3), citing Hadzihasanovic–Loubaton–Ozornova–Rovelli 2404.14509 and Henry–Loubaton 2301.11424). In those semantics, mapping out of the walking tower is the same as being invertible **[paper, via S3]**.

**So the current design already does what Anthony's question describes, for one tower.** The question is whether to fix that one tower in the kernel or let a context declare any tower of the same kind. The rest of this note answers that.

## 2. The general mechanism: mark schemes [proposal]

**Definition.** A **scheme** P of dimension n consists of:
- the disk context Dⁿ with its top variable t;
- a finite list of **∃-clauses**: clause variables c₁ : A₁, …, c_k : A_k, each Aᵢ a type over Dⁿ ▸ t ▸ c₁ ▸ … ▸ c_{i−1}, each optionally marked with a scheme (P itself, or another scheme);
- a finite list of **∀-clauses**: a parameter context Π over Dⁿ ▸ t (for example "a cell y composed before t"), a term s over Dⁿ ▸ t ▸ Π, and a scheme Q, meaning "s carries Q for every instance of Π".

Schemes are suspension-stable: the scheme at dimension n + 1 is the suspension of the one at dimension n. A scheme is written inline in the mark, like INIT's μΔ (spec chapter 9), so that files carry no meaning (spec §0.1).

**The three built-in schemes.**
```
Inv(t : u → v)  :=  ∃ s, s′ : v → u.  ∃ l : s ; t → 1_v [Inv].  ∃ r : t ; s′ → 1_u [Inv].
Ps(t)           :=  ∀ y with hd(y) ≥ 1 composed before t.  (y ⊗ t) [Inv].         (with ps* on boundaries, spec §3.4)
Grpd_k(C : ⋆)   :=  ∀ t with 0-target C and hd(t) ≥ k.  t [Inv].
```

**Rules, generic in the scheme.**
- (S-mark) `(x : A)^P ∈ Γ` gives `Γ ⊢ x : P` by `hyp`.
- (S-proj) If `Γ ⊢ t : P by e`, then for each ∃-clause cᵢ there is a projection term πᵢ(t; e) : Aᵢ[bd t, t, π₁, …], and it carries cᵢ's mark. For Inv this is (DES): π₁ = t⁻ˡ, π₂ = t⁻ʳ, π₃ = λ_t, π₄ = ρ_t. The projections depend on the evidence e, except for property schemes (§4.3), where they depend on t only.
- (S-intro) If cells c₁ … c_k have the clause types, with evidence for the marked clauses, then `Γ ⊢ t : P by intro(c⃗; e⃗)`. For Inv this is ICaTT's inv-intro.
- (S-∀) If `Γ ⊢ t : P` and P has the ∀-clause (Π, s, Q), then for every substitution of Π, `s[t, π] : Q`. For Ps this is (PS-fac); for Grpd_k it is (OBJ-k). **∀-clauses have no intro rule**: Prop. 8.2 of `marking-alternatives.md` shows that a Ps-intro from data could only certify invertible cells, and the same generic-cell argument applies to any ∀-clause whose test can be freely attached.
- (S-sub) A substitution into a P-marked variable must supply evidence that the image carries P. This is S21(c), generalized.
- (S-coh) **[sketch — false as stated, see §8.2; repaired as (S-coh′) in §9.1]** Every coherence-case coh carries every scheme whose ∃-clause types are built only from t, its boundary and earlier clause cells. *Argument:* take each clause cell to be a coherence-case coh over the same pasting context. In F_V(Γ), every ingredient is an identity, and parallel cells built from identities by the operations of V are the same identity (a Gray cell with an identity factor is an identity). So each clause type is again a coherence-case type, and the construction repeats one dimension up. For Inv this is (COH-inv) together with BM's Prop. 16. The fullness half of the coherence case is not written out.

**Decidability.** Evidence is finite and checked structurally. Clause cells are type-checked by the certified checker, and their types are compared syntactically. So checking is decidable, as for the S21 evidence layer **[Agda, dimensions 1–2]**. Theorem 3.3 of `marking-alternatives.md` still applies: no scheme that contains Inv can be saturated *and* proof-irrelevant *and* decidable. Evidence is what makes saturation decidable.

**Soundness.** Read a P-marked variable as the infinite context obtained by unfolding the scheme. Its models are models of the base context together with a chosen P-tower on the variable. Then:
- (S-mark) and (S-proj) are projections from that infinite context;
- (S-intro) supplies the first level and delegates the rest to the evidence, by coinduction (the greatest-postfixed-point argument of BM 2406.12127 §3.4);
- (S-sub) is precomposition;
- (S-∀) is the meaning of a ∀-clause.

**[sketch]**, now **proved** in §9.5 (Theorem 9.5, final-coalgebra reading); nothing here depends on which scheme it is. The scheme-specific rules (closure, §4.2) need their own soundness proofs, as now.

## 3. What a general scheme can express that `inv` marks cannot

| Scheme | Clauses | Expressible with `inv` marks today? |
|---|---|---|
| **RInv** (coinductive right inverses) | s : v → u; r : t ; s → 1_u [RInv] | No. Declaring r `inv` is strictly stronger: in Γ₃ below, x is RInv but not inv. |
| **LAdj** (adjoint at every level) | s; η : 1 → t ; s [LAdj]; ε : s ; t → 1 [LAdj]; triangle cells [Inv] | Only one level. Today η and ε would have to be plain variables or marked `inv`. |
| **Full dualizability** (every cell has adjoints on both sides, all the way up) | LAdj and RAdj clauses together, recursively | No. In (∞, n) this is a finite tower of n levels; in ω it is genuinely coinductive. |
| **Inv** | as above | Yes (it is the `inv` mark) |

**Worked example (RInv, Agda).** Γ₃ = (a, b : ⋆)(x : a → b)(s : b → a)(r : x ; s ⇒ 1_a)^{RInv}.
- x carries RInv by intro(s, r; hyp).
- x is not derivably inv, and the same data is rejected as Inv evidence.
- One level up, Γ₄ adds s₂ : 1_a ⇒ x ; s and ρ₂ : r ; s₂ ⇛ 1_{x;s}, with the hypothesis only on ρ₂. Then x carries RInv by intro(s, r; intro(s₂, ρ₂; hyp)). The nested level is checked: the hypothesis on the wrong cell fails.

`archive/agda/src/CaTTExp/Gray/MarkSchemes.agda`.

## 4. What is special about invertibility

### 4.1 Periodic towers versus shape-indexed towers (why E12 and E13 do not apply to `inv`)

E12's argument (`archive/design-decisions.md` §1.4(c)) was against a **law** declared as a cell κ : u ≅ v. Two different splittings of A₁ ∗ A₂ ∗ A₃ past B are composites of κ-instances, and nothing relates them unless a 6-cell is declared, then a 7-cell, and so on. That tower is indexed by the **pasting shapes** κ can be used in: composites of any length, in any position. A finite scheme attached to κ adds finitely many cells per dimension, and its clause types mention only κ and its own cells. So it cannot name a coherence between two arbitrary composites of κ-instances. The only finite device that quantifies over every pasting shape is the side condition. That is why laws are object marks acting through the side condition (§1.8 there), and why `ord` is too (E13: inverting every inner letter does not connect H to 1_w).

Invertibility's tower is indexed by **dimension only**: four cells per inv cell per level. The interaction of inverses with arbitrary shapes is not a further declared tower. It is closure (§4.2): the inverse of a composite is built from the components' inverses. So the dividing line is:

| | Tower indexed by | Declarable as a finite scheme | Where it lives |
|---|---|---|---|
| Inv, RInv, LAdj, … | dimension | yes | marks (schemes) |
| Ps, Grpd_k | dimension, plus a ∀ over cells | yes, with ∀-clauses, declared only | marks (schemes) |
| a law κ, the splits, `ord` | every pasting shape | no | side condition (object modes) |

That is the principled reason the `inv` mark can be a tower and `ord` cannot. It is not a reason for invertibility to be the *only* tower.

### 4.2 Closure is a theorem about Inv, not a consequence of declaring a tower

The propagation rules of spec §3.3 conclude `inv` for cells that are not projections of any marked variable. Examples are a vertical composite of two inv cells, a whiskering, and x ⊗ β with x inv. For a general scheme the analogous closure fails.

**Counterexample [proved].** Let Idem(t : a → a) := ∃ c : t ; t → t [Inv]. In the 1-category Set (an ω-category with identity higher cells, a model of L and of P), Idem(t) holds iff t is idempotent. Take e₁, e₂ on {0, 1, 2}:
- e₁ = (0 ↦ 0, 1 ↦ 2, 2 ↦ 2);
- e₂ = (0 ↦ 1, 1 ↦ 1, 2 ↦ 2).

Both are idempotent. The composite e₁ ; e₂ (e₁ first) is (0 ↦ 1, 1 ↦ 2, 2 ↦ 2), which sends 0 ↦ 1 ↦ 2 when applied twice, so it is not idempotent. So no (OP-Idem) rule is sound, and closure under composition is a property of particular schemes.

**What is known for Inv.**
- In plain CaTT (all of weak ω-categories), closure is a theorem, with a syntactic construction. Full coherences are invertible, with inverse coh(B, v → u) and units coherences (BM 2406.12127, Prop. 16, by coinduction). Composites of invertible cells are invertible, with the inverse built by a meta-operation (Thm 33) **[paper, from the abstract and the stated results; the proofs were not re-checked here]**. ICaTT nevertheless adds `can` as a primitive (BCM 2602.16602 §4.3, internalizing their Thm 3.8).
- In L, the rules are proved sound semantically (spec §3.3, Lemmas 2.1–2.3). Whether they are syntactically admissible from the Inv scheme, (S-coh) and (S-intro), is open. Note that in L some invertible cells have no finite certificate at all (§9–10 of `marking-alternatives.md`), so admissibility cannot be taken for granted.

**Consequence for the design.** Under schemes, Inv keeps its closure rules as kernel rules attached to the Inv scheme, exactly as now. A user scheme gets the generic rules only, until a closure criterion (§7) gives it more. That is why user schemes would be less convenient than Inv today: an adjoint tower on f and one on g do not yet give one on f ; g, although they do in every model.

### 4.3 Property versus structure (the completeness angle)

Spec §3.3 interprets the destructors by a choice of inverse for each invertible cell. That is sound because the space of invertibility data on a cell is contractible in the intended semantics. This is exactly where coinductive completeness (Rezk-style) enters: the walking coinductive equivalence is contractible coinductively, but not in the raw inductive theory (S3). So a mark can be proof-irrelevant, with one t⁻ˡ per cell, and two derivations of `t inv` yield the same term.

A general scheme is **structure**. For RInv, two right inverses s, s′ of x need not be related at all. If the projection π₁(x) depended on x only, a substitution x ↦ t would have to pick one right inverse for t globally. Then the data supplied by intro would be forgotten, and the intro rule would say nothing.

So:
- schemes are proof-relevant by default: projections take the evidence, as `linv(e)` does in S21;
- a scheme may be used proof-irrelevantly only when it is a **property scheme**, i.e. its space of towers on any cell is contractible in the intended semantics;
- Inv is one. So is LAdj (adjoints are unique up to contractible choice) **[conj for the coinductive ω case]**. RInv and Idem are not.

The current proof-irrelevant `inv` judgment is the property-scheme special case of the S21 evidence layer, which becomes the general form.

### 4.4 ∀-towers

Ps and Grpd_k quantify over cells that do not exist yet: every y composed before t, or every cell into C. They fit as ∀-clauses. Prop. 8.2 (`marking-alternatives.md`) is the reason they have no intro rule, and it applies to every ∀-clause of this generic kind. That is a fact about ∀-clauses, not about invertibility.

## 5. Machine check

`archive/agda/src/CaTTExp/Gray/MarkSchemes.agda` (checks under `--safe`, Agda 2.7.0.1, no postulates):
- **Schemes as data.** Clause types over the disk context, clause marks naming schemes. Inv and RInv are presented at dimensions 1 and 2. Clause marks that land in dimension 3 name schemes without a presentation, which accept `hyp`, the existing evidence layer for Inv, and (since §9.1) `cohS` through suspension invariance (§9.1 Corollary, on paper, not encoded).
- **Generic checker `checkS`.** Evidence `hyp`, `old e` (the S21 layer, Inv schemes only) and `intro cs es`. Clause cells are type-checked with the certified checker, and their types are compared with the instantiated clause types.
- **`inv₁-instance`, `inv₂-instance`.** For every marked context, term t, candidate cells s, s′, l, r and S21 evidence eL, eR, the generic intro of the Inv scheme, with the unit cells' evidence given as `old eL`, `old eR`, gives the same answer as `inv₁` / `inv₂` of `Gray/MarksSaturation.agda`. So ICaTT's inv-intro is the generic intro of one scheme. Scheme evidence of other forms on the unit cells (`hyp`, nested `intro`) is outside the theorem and can accept more, since scheme hypotheses are invisible to the S21 layer.
- **The Inv tower is connected inside the mechanism.** Inv₁'s unit cells are marked Inv₂, and an example derives Inv₁ for x in Γ₁ from scheme hypotheses on l and r alone, with a wrong-scheme control.
- **RInv examples.** Γ₃ and Γ₄ of §3, with negative controls (no mark, wrong cell, an Inv intro from the same data failing for lack of a left unit, a scheme with no presentation). That `inv` marks cannot express RInv is the informal argument of §3, not a formal result: the Agda checks `x inv` false only with no inv marks.
- **Assumptions, as in `MarksSaturation`.** t is assumed well-typed, and the scheme marks are assumed well-formed (`hyp` and `old` do not check dimensions).
- **Reviewed** by an independent agent (2026-11-24): honest. Its findings were all fixed: Inv₁'s unit cells had been marked with the dimension-3 name, the theorem scope was stated too broadly, and a negative example failed for an arity reason.
- The Γ₁ example of `MarksSaturation` re-derived through the generic intro.

**Not encoded:** projections as term formers (no destructors in the core syntax, E4), ∀-clauses (they are the existing rules, reached through `old`), presentations at dimensions ≥ 3 (suspension invariance for `cohS` is the §9.1 Corollary, on paper), the (S-coh′) theorem itself (only its check and examples are encoded, §9.1), and (S-sub).

## 6. Verdict by the evidence

| | Inv as the only built-in tower (now) | Mark schemes with Inv, Ps, Grpd_k built in |
|---|---|---|
| Every current derivation | yes | yes (the built-in schemes keep their rules) |
| inv-intro | a special evidence former (S21) | the generic intro of Inv [Agda] |
| Adjoint towers, one-sided inverse towers, full dualizability | not expressible | expressible (§3) |
| Closure for new schemes | n/a | none until a criterion (§7) |
| Proof-irrelevant marks | yes | for property schemes only (§4.3) |
| Laws, splits, `ord` | object modes | unchanged: not schemes (§4.1) |
| Rule classes (std 5) | ICaTT-style judgment and destructors | the same shapes, indexed by a scheme. A scheme is a finite context extension, intro and projections are ICaTT's Inv-intro and destructors made generic, no equations. Not itself published: ICaTT has the one instance. |
| Decidable | yes | yes |

Standard 4 (most general first) picks schemes. They strictly extend what can be declared, change no existing judgment, and the evidence shows the declaration of invertibility is not special. What is special about invertibility (closure, being a property) stays attached to the Inv scheme. Nothing else needs it.

**Spec.** Chapter 3 gets §3.9, "Marks as declared towers (schemes)", as a proposal. It records Inv, Ps and Grpd_k as the built-in schemes and leaves §3.3 unchanged.

## 7. Open items

| Item | Ledger | Status |
|---|---|---|
| Closure criterion: for which schemes are scheme-structured cells closed under composition, whiskering, Gray cells and coherences, in strict and weak Gray-enriched settings; and whether Inv's closure rules are syntactically admissible over L | S35(a) | out to researcher (`conjectures/answered/mark-scheme-closure-2026-11-25.md`) and in progress here |
| Property schemes: a usable criterion for "the space of towers is contractible" (Inv yes; LAdj conjectured; RInv, Idem no) | S35(b) | in the same prompt |
| (S-coh) written out, with the fullness half | S35(c) | in progress (this thread) |
| Agda: projections on evidence, ∀-clauses as schemes, suspension | S35(d) | blocked on E4 (destructors in the core syntax) for projections; ∀-clauses and suspension unblocked |
| S21(c) substitution with evidence becomes (S-sub) for all schemes | S21 | owner unchanged |

## 8. After the researcher answer (2026-11-25)

`conjectures/answered/mark-scheme-closure-2026-11-25.md`, Response 1, verified there. It answers S35(a) and (b) and changes three statements above.

**8.1 What is now known.**
- **No decidable closure criterion exists** **[proved by the researcher, checked]**. Already for existential schemes on endo-1-cells and vertical composition (c), closure is undecidable: a finitely presented group with unsolvable word problem is encoded by Britton's lemma. So "a criterion on the clause list, as decidable as possible" has no decidable form, even for (c) alone.
- **The exact criterion is semantic** (free-arity theorem, existential schemes, both settings). Form the walking arity A of the operation, glue the walking P-cells W onto its structured inputs, U = A ⊔_{∐Dᵢ} ∐Wᵢ. The closure rule holds in every model iff the output D_o → U extends along D_o → W. On failure, U with its tautological inputs is the countermodel. With ∀-clauses there is no walking object. A set-sized countermodel search is still exact, but it is not effective.
- **The proposed syntactic conditions are false.** "Built from t and earlier clause cells" plus "functorial in t" does not give (a), (b) or (e). The scheme P_n(t) = "an arrow from the ultimate target of t to its ultimate source" fails on 1_f in the walking arrow f : 0 → 1, while 1_{1_0} has it, and 1_f = f ◁ 1_{1_0}.
- **Uniform constructions.** In general there are none, even when closure holds semantically. A ∀-scheme that holds on every arrow has no substitution-natural recipe for whiskering, because its output must change under an inclusion of models. For **Inv's two Gray factor rules** (x ⊗ y with x or y Inv) there is a finite recipe: a dovetailed search for one whole layer (two reverses, two cancellations) in the generic presentation of Eⁿ ⊗ Dᵐ. It terminates because the collapse Dⁿ⁻¹ ⊗ Dᵐ has no non-identity cells in degree ≥ n + m. This is a search, not a Benjamin–Markakis-style closed form. Its admissibility is stated for the researcher's presheaf syntax (pasting along globe attachments, Kan fillers), not for a CaTT-style raw syntax.
- **Table** (existence of closure; property in the weak setting).

| Scheme | (a) coh | (b) whisker | (c) vertical | (d) pasting | (e) earlier / later | property |
|---|---|---|---|---|---|---|
| Inv | yes | yes | yes | yes | yes / yes | yes |
| RInv | yes | yes | yes | yes | no / no | no |
| LAdj | yes | yes | yes | yes | yes / yes | **no** |
| Idem | strict yes, weak no | yes | no | no | no / no | no |
| Ps₀ (top test only) | yes | yes | yes | yes | yes / yes | yes |
| Ps_* (with boundaries) | no | no | yes | no | no / no | yes |

- **LAdj has exactly the support of Inv.** In an LAdj tower every cell has two contractions, so its members are invertible. Conversely, every invertible cell has an adjoint-equivalence tower. So LAdj adds no new supported cells, only structure.
- **Property criterion.** A representable scheme is a property iff the fold W ⊔ʰ_D W → W is an equivalence. On clauses: the limit of the prefix spaces is subterminal. A sufficient syntactic condition is blocks of the form "a new endpoint together with a path to it".
- **LAdj is not a property** in the ω case. In K(C₂, 3) two LAdj structures on the identity differ only in their triangle witnesses, and a mod-2 cohomology class separates them. The swallowtail is missing.

**8.2 Corrections to the sections above.**
- §2 **(S-coh) [sketch] is false as stated.** P₁ has its only ∃-clause type built from t's boundary, yet the identity coherence 1_f does not carry it. The sketch's step "each clause type is again a coherence-case type" fails whenever a clause type relates boundary cells that the coherence does not identify. (S-coh) holds for Inv, LAdj and Ps₀ (table, column (a)). For a general scheme the exact condition is the free-arity test at the coherence arity, which is semantic. A repaired syntactic sufficient condition is needed (S35(c), owned by SCHEME).
- §4.3 "So is LAdj **[conj]**" is **refuted**: LAdj as written (two triangle witnesses, no swallowtail) is structure. It cannot be used proof-irrelevantly.
- §4.2 "Inv's closure rules over L can be derived rather than assumed" (open) is **answered for the two Gray factor rules**, in the researcher's syntax and by search. For CaTT-style raw syntax over L it is still open.
- §0 item 4 and §6 "until a closure criterion makes them instances of something general": no decidable criterion exists. A user scheme can gain a closure rule only through a **closure certificate** checked per scheme. One natural form is the postfixed-family proofs the researcher uses for RInv and LAdj: a finite grammar of pastes S, with a finite recipe showing that S is postfixed for the scheme. This is in-house work (§8.3).

**8.3 Follow-ups (owners in the ledger, S35).**
1. Restate (S-coh) with a sufficient syntactic condition, and prove it.
2. Define closure certificates for user schemes, and check that RInv's (a)–(d) and LAdj's support proofs are instances. This replaces "until a closure criterion".
3. Decide whether a finite coherent-adjunction scheme (LAdj with one triangle witness and a swallowtail, or a half-adjoint form) is a property with the support of Inv. Attempt in-house first, then the outbox if it stalls (standard 12).
4. Decide whether Inv's Gray factor rules are admissible in the CaTT-style syntax of L, by a uniform construction or by a search in L's own free objects. The researcher's search needs a syntax with pasting along arbitrary globe attachments.
5. Agda (standard 9): encode P₁ and the Idem composite as a negative example for the old (S-coh) sketch, and encode the corrected statement.

## 9. Follow-ups after the answer (2026-11-25, SCHEME)

### 9.1 (S-coh′): a repaired coherence rule [proved on paper, Agda on examples]

The old sketch assumed that a clause type built from t's boundary stays a coherence-case type at a coherence. P₁ refutes this: at 1_f, its clause asks for an arrow 1 → 0, and the two endpoints are different objects. The repair checks the scheme once, at a generic identity, instead of arguing about all coherences at once.

**Condition (generic check).** Let P be a scheme of dimension n whose base is the disk Dⁿ, with no restrictions on t such as "t is an endomorphism". Work over the disk Dⁿ⁻¹ with top variable u, and put t₀ = 1_u. For i = 1, …, k, let cᵢ be the coh over Dⁿ⁻¹ of the clause type Aᵢ instantiated at (bd t₀, t₀, c₁, …, c_{i−1}). P **passes** if every cᵢ is accepted in the coherence case, and every scheme named by a clause mark passes too.

The recursion is over finitely many scheme names. In two-tier L no 1-cell coh is in the coherence case (even 1_x is an operation), so the check is made at n = 2, the lowest dimension with coherence-case cells, and the suspended instances above follow from the corollary below. For a scheme of base dimension 1 the theorem says nothing about 1-cells, since none are coherence-case.

**Theorem (S-coh′).** If P passes, then every coherence-case coh c = coh_{Γ,A}[γ] carries P. Its clause cells, at every level, are coherence-case cohs over Γ substituted by γ.

*Proof.* Work at γ = id, then substitute: substitution preserves acceptance and the scheme relation. Let A = (p → q), so ⟦p⟧ = ⟦q⟧ in F_{V+S}(Γ), Var(p) = Var(q) = Var(Γ), and ⟦c⟧ is the identity (spec §2.2: in the coherence case the only simple path is empty).
1. There is an algebra map φ : F_V(Dⁿ⁻¹) → F_{V+S}(Γ) with u ↦ ⟦p⟧. It exists because F_V(Dⁿ⁻¹) is free on the disk, and V ⊆ V + S.
2. Define the clause cells at c by the same recipe: c′ᵢ := coh_Γ of Aᵢ instantiated at (bd c, c, c′₁, …).
3. By induction on i, ⟦c′ᵢ⟧ is an identity, so the endpoints of the instantiated type at c are φ applied to the endpoints at t₀. This uses ⟦c⟧ = 1 = φ⟦t₀⟧ and, inductively, ⟦c′ⱼ⟧ = 1 = φ⟦cⱼ⟧.
4. Hence the two endpoints have equal images, because they do at t₀.
5. Fullness: an endpoint at t₀ uses every variable of Dⁿ⁻¹, so it mentions u (the only top variable). Its counterpart at c then mentions p, q, c or an earlier clause cell, and each of these uses every variable of Γ.
6. So each c′ᵢ is accepted in the coherence case. A marked clause cell is again a coherence-case coh, and its scheme passes, so the argument repeats one level up. This gives the tower coinductively, as a postfixed family. ∎

**What it covers.**
- Inv, RInv and LAdj pass.
- P₁ fails: its cell would be coh_{D¹, y → x}, which is not accepted.
- Idem is excluded by the disk condition. Its weak failure (the associator endomorphism α(1, 1, 1) of the C₂ cocycle) needs the endpoints to be identified by the substitution γ, which the generic check never sees.
- ∀-clauses are not covered. Ps uses its own rules.

The condition is sufficient, not necessary. A clause whose endpoints are equal but not full, such as 1_a → 1_a on the ultimate source, is refused although an identity would fill it.

**Suspension (S35 (e′), settled 2026-12-14).** The scheme is applied to cells of every dimension n + k by suspension, so the check at the base dimension must stand for the suspended instances. Two facts settle this.

1. *Coherence-case acceptance is not suspension-stable in general in uniform L.* The stationary split (7) of the bottom table of B is an equation of V at cut 0: a block crossing equals each of its two subdivisions (`archive/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md` §2, items 1 and the 2-word paragraph). So over a context with a composite crossing a cell at cut 0, the head "crossing of the composite → paste of the two crossings" is in the coherence case. Its suspension is the inner strip of spec §2.3 Example (b), where ⟦u⟧ ≠ ⟦v⟧ unless the target object carries `lsplit` (or `ord`). So the suspended head is rejected over an unmarked context. A general proof that "accepted at n implies accepted at n + k" is therefore impossible, and none is used.
2. *Over disks it is stable, and that is all (S-coh′) needs.* The generic check only ever evaluates over a disk Dᵐ.

**Lemma D (the free V-algebra on a disk is the disk).** Every cell of F_V(Dᵐ) is a cell of the globe Dᵐ or an identity on one; equivalently F_V(Dᵐ) is the free strict ω-category on Dᵐ, and the same holds for F_{V+S} for every S.

*Proof.* Induction on the number of heads in an operation term over Dᵐ. In the globe every proper cell of dimension ≥ 1 has the same 0-source a and 0-target b ≠ a, and in general the two proper k-cells s_k ≠ t_k of the globe are its only k-cells. So no composite, whiskering or interchange head along a cut k can take two inputs that are both proper above dimension k: that would need t_k(x) = s_k(y) with both proper, i.e. t_k = s_k. Hence every head application in a term over Dᵐ has all but at most one input degenerate along its cut. The strict unit laws of V and the declared unit values of the heads of B on degenerate inputs (an identity, or a lower head on the remaining inputs; K58 in `archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`, recorded for the full table in the 2026-11-22 presentation §2, item 2 and the K58 paragraph) rewrite the head to a term with fewer heads. A term with no heads is a generator or an identity. Laws of S only add equations, and the quotient map is the identity on this already-strict object. ∎

**Corollary (suspension stability of the generic check).** For a scheme P of base dimension n and every k ≥ 0, the generic check of the k-fold suspended scheme over D^{n+k−1} passes iff the generic check at the base passes.

*Proof.* By Lemma D both checks compute in strict globes: each clause value is an identity (step 3 of the theorem), and each endpoint is the strict evaluation of the clause type at (bd t₀, t₀, c₁, …). Strict suspension Σᵏ : Dᵐ → D^{m+k} is an isomorphism onto the globe one level up that commutes with strict evaluation of operations and is injective on cells, and the suspended generic identity is Σᵏ(1_u) = 1_{Σᵏu}. So endpoints agree at the base iff they agree after suspension. Fullness is syntactic: an endpoint mentions the top variable u iff its suspension mentions Σᵏu. The marked clause schemes recurse over the same finite set of names. ∎

**Two-tier L.** There the side condition is evaluated in the Gray quotient 𝔉(Dᵐ). On a disk, 𝔉 has one hom with a single factor, so 𝔉(Dᵐ) = ν(λDᵐ) is the free strict ω-category on the globe: the globe's cells plus identities, since no two proper cells compose along any cut. So the corollary holds for two-tier L directly, with no appeal to B's unit values. Where the coherence case asks for full Gray support instead of every variable (the checker `graySide` of `Gray/Pure.agda`), the fullness step is the same: a cell of the globe has full support iff it mentions the top generator, which Σᵏ preserves and reflects.

So the theorem holds for the suspended instances with no assumption. In particular the check is computable once, at the base dimension, by evaluating the clause endpoints in the strict globe. The counterexample in 1 shows why the corollary must go through Lemma D and not through a general suspension argument: for coherences over non-disk contexts the theorem is still applied, but only through the substitution in its proof (φ out of the free disk algebra), never by suspending an accepted head.

The status is **proved on paper**, relying on the unit-value table of B as recorded in the verified presentation. Agda for Lemma D over the modelled layers is not written (the F_V layers are not constructed in Agda, ledger S3a).

**Agda.** In `Gray/MarkSchemes.agda`:
- evidence `cohS`, with the generic check `genericOK` at dimension 2;
- Inv₂ and RInv₂ pass; P₁ (`Back₂`) fails, and its would-be cell is rejected by the certified checker;
- 1_f and the left unitor carry Inv₂ by `cohS`; 1_f is refused for P₁; a 2-cell variable is refused;
- an RInv₂ tower at 1_f is closed by `cohS` one level down, with no hypotheses.

The theorem itself, the step from the generic check to every coherence, is on paper.

### 9.2 Closure certificates for user schemes [proposal, RInv instance on paper]

No decidable criterion exists (§8.1), so a user scheme earns a closure rule by a certificate checked per scheme.

**Definition.** A *closure certificate* for P is a finite set 𝒮 of *paste templates*. Each template is a term over a generic context (generic P-cells, generic cells, coherences), stable under suspension. For each template T there is a *recipe*: terms over T's generic context that fill P's ∃-clauses at T. Each clause cell must be a substitution instance of a template in 𝒮 (possibly suspended), a coherence-case coh of a passing scheme (§9.1), or a generic P-cell's own clause cell.

Checking is decidable: recipes are type-checked, and membership is syntactic. Soundness follows from the greatest postfixed point: the instances of 𝒮 form a postfixed family. A certificate yields the closure rule "every instance of a template in 𝒮 carries P".

*User schemes with a ∀-clause get no certificate, for closure or for entailment (2026-12-22).* A recipe fills ∃-clauses only, and ∀-clauses have no intro (§2). The restriction matters for the surface. If a closure certificate could conclude a user scheme P with a ∀-clause, its instances would compute to fixed evidence that no longer names the cell. In T a cell isomorphic to a template instance has only conjugation evidence, whose instances are conjugations. An opaque definition would separate the two, and conversion along ≈ would not be conservative (`reviews/semistrict-surface-heads-r7-final-reading-2026-12-22.md` §3). The built-in Ps is not affected: its result scheme is `inv`, and its rules are judgments.

**RInv instance (closure under (a)–(d)).** Let 𝒮 be the vertical composites, in one hom, of whiskerings of generic RInv-cells and coherence-case cells, in every dimension. The recipes:
- *(b) whisker:* for w ◁ x, take s := w ◁ s_x and r := (coh) ; (w ◁ r_x). Here w ◁ r_x is a whisker of an RInv-cell one dimension up, so it lies in 𝒮.
- *(c) composite:* for x ; y, take s := s_y ; s_x. Take r to be the vertical composite of: the associator, the whiskering x ◁ r_y ▷ s_x, the unitor, and r_x. That is a composite of coherences and whiskered RInv-cells one dimension up, so it lies in 𝒮.
- *(a):* by §9.1.
- *(d):* layer the paste into a vertical composite of whiskered top cells (a coherence-case coh relates the paste to a layering, as in spec §2.4 "two layerings"), then apply (b) and (c).

This matches the researcher's postfixed-family proof for RInv. LAdj is the same with two clauses.

**Agda (T1M, 2026-12-14): `Schemes/CertSyntax.agda`.** Over an abstract kernel (contexts, terms, environments carrying the towers of marked variables, basic evidence for (S-mark)/(S-proj), substitutions with the substitution lemma, recipes with their interpretation as clause data and syntactic marked positions), a certificate is a family of templates (name, generic context, root, recipe) with, at each marked position of each recipe, a membership witness: basic evidence (a generic P-cell or its own clause cell, at any depth), or root j [σ] for a template j, by syntactic equality. Proved: the instances form a postfixed family, so `step : Cert R` and every instance carries a tower whose clause data is the recipe's; and membership is decidable given hints (a template and σ), from Boolean equality on names and terms. Instance: Bi(t) := ∃ s : t⁻ [Bi], t∘s = 1, s∘t = 1 over the endofunctions of Bool. Closure under composition is a one-template certificate whose marked clause s_g ∘ s_f is the template's root along x ↦ s_g, y ↦ s_f, so the certificate genuinely corecurses (the marked component of the composite's tower is, by refl, the certificate's tower on (s_g, s_f)). Not formalized: a concrete CaTT kernel as an instance (its semantic fields are the unmarked kernel's soundness); recipe checking; finding σ; finiteness of 𝒮; ∀-clauses in templates; coherence-case members (S-coh′); suspension as a member case (covered only if the kernel's substitutions include it); substitution images needing certificate evidence (handled by enlarging the family); RInv in a non-strict model.

### 9.3 A coherent-adjunction scheme that is a property [proved, modulo standard facts]

**HAdj** (half-adjoint), for t : u → v:
- s : v → u;
- η : 1_u → t ; s, marked Inv;
- ε : s ; t → 1_v, marked Inv;
- τ, the single triangle: the composite t ≅ 1_u ; t ⇒(η ▷ t) (t ; s) ; t ≅ t ; (s ; t) ⇒(t ◁ ε) t ; 1_v ≅ t, related to 1_t by τ, marked Inv.

**Support.** HAdj(t) implies that t is invertible: s is a two-sided inverse up to the invertible η and ε. Conversely, every invertible t has an HAdj structure, by the usual improvement of η. So the support is Inv's.

**Property (weak, coinductive setting).** Fix an invertible t. Then each block of the structure space is a contractible fibre.
- *Block (s, η).* Inv is a property, so an Inv-marked η is a point of the core. The block is the fibre over 1_u of the core of t ; – : 𝒦(v, u) → 𝒦(u, u). That map is an equivalence of homs, so the fibre is contractible.
- *Block (ε, τ).* Given (s, η), the map ε ↦ (the triangle composite built from ε) is precomposition with the invertible η ▷ t followed by whiskering t ◁ –. Both are equivalences of homs. So the pair (ε, τ) is a point of the fibre over 1_t of an equivalence, which is contractible.

So the structure space is contractible whenever it is inhabited: HAdj is a property. This is the ω-analogue of "isHAE is a proposition". It uses only that whiskering by an equivalence is an equivalence of homs and that the fibres of an equivalence are contractible, both standard in the coinductive theory.

LAdj fails because its second triangle adds a block that is not of this form. In K(C₂, 3) that block is exactly the C₂ the researcher found.

**Consequence.** For uses that need a proof-irrelevant adjoint-equivalence scheme, HAdj is the property scheme. LAdj, adjoints at every level, stays structure. That answers §8.3 item 3 without the outbox.

### 9.4 Inv's Gray factor rules in L's raw syntax [reduction]

Write x ⊗ y with x Inv. The natural uniform recipe is:
- inverse x⁻ˡ ⊗ y, a substitution instance of the same interchanger head;
- unit: (x⁻ˡ ⊗ y) ; (x ⊗ y) ≅ (x⁻ˡ ; x) ⊗ y, a binary subdivision of the Gray cell along x's direction;
- then λ_x ⊗ y : (x⁻ˡ ; x) ⊗ y → 1 ⊗ y, an (INV-fac) instance one dimension up;
- then 1 ⊗ y ≅ 1, a degenerate Gray cell, which is a coherence.

The family "pastes of Gray cells with an Inv factor and coherence-case cells" is postfixed under this recipe. So the rule is admissible exactly where the side condition supplies the binary subdivision coherence, in every dimension.
- **Two-tier L:** the strict Gray tensor is functorial in each variable, so the subdivision holds in 𝔉(Γ), and the coherence exists in every dimension. The rule is **admissible by the uniform recipe** **[sketch]**. (OP-inv) is admissible the same way: reverse a layering of whiskered tops, with telescoping cancellation as in Benjamin–Markakis Thm 33.
- **Uniform L over V + S:**
  - the outer unary subdivisions are in V, so the recipe works for crossings with one factor of hom-dimension 1;
  - the binary subdivision of W at (2, 2) fails in every setting (the outer W-strip, E13), so the uniform recipe is blocked there.

  Whether the factor rule holds at all at (2, 2), in every algebra of V + S, is E14(b), already out as `archive/conjectures/answered/invertibility-in-directed-interchange-r2-2026-11-25.md` Q1. Per standard 11 this item is merged into that line rather than given its own prompt. If E14(b) is negative, (INV-fac) at (2, 2) leaves the kernel, and the admissibility question disappears. If it is positive, a non-uniform construction is needed, which the researcher's search provides in presheaf syntax.

### 9.5 Soundness of the generic scheme rules [proved, relative to the soundness of the unmarked kernel] (T1M, 2026-12-14)

This replaces the **[sketch]** under "Soundness" in §2. Nothing in it depends on which scheme it is.

**Setting.** Fix a finite set 𝒩 of scheme names, closed under the names used in clause marks and ∀-clauses (mutual recursion allowed). **No name of 𝒩 marks a parameter of a ∀-clause** (condition S1, PR 2409): names occur only as ∃-clause marks and as the scheme a ∀-clause concludes, never in its parameter context Π, in a clause type or in the term s, also not inside a former there (`archive/scheme-declarations.md`, §3 for the proof that F is then polynomial with a final coalgebra). Without it F is not a polynomial functor (a name in Π is a negative occurrence), and P(t) := ∀ (y : u → v)^P, (c : y → t)^inv. t Inv has no towers at non-invertible t. The Agda and Rocq Tower types already force it. Fix a model M of the unmarked kernel, so that every context Γ has a set ⟦Γ⟧ of interpretations, every term t over Γ a cell ⟦t⟧γ of M, and substitution is interpreted by composition: ⟦t[σ]⟧γ = ⟦t⟧(⟦σ⟧γ). That is the soundness of the unmarked kernel, assumed here. Write Cell for the set of cells of M, of all dimensions. A scheme of base dimension n is applied to a cell of dimension n + k through its k-fold suspension, so "Aᵢ instantiated at x" makes sense for every cell x of dimension ≥ n.

**Towers.** For each P ∈ 𝒩 define a functor on 𝒩 × Cell-indexed families of sets, X ↦ F(X), by

  F(X)_P(x) := Σ_{c₁, …, c_k} [cᵢ ∈ Aᵢ(x, c_{<i})] × Π_{i marked Qᵢ} X_{Qᵢ}(cᵢ) × Π_{(Π, s, Q) a ∀-clause} Π_{π ∈ ⟦Π⟧(x)} X_Q(s[x, π]).

Here cᵢ ranges over the cells of the instantiated clause type, and ⟦Π⟧(x) is the set of interpretations of the parameter context over x. F is a polynomial functor on a presheaf category over a set (a finite sum of finite products of reindexings and dependent products over sets), so it has a final coalgebra (Tow, out : Tow → F(Tow)), with out an isomorphism (Lambek). Tow_P(x) is the set of **P-towers** on x. Towers are data, so this reading is proof-relevant. Property schemes (§9.3) are those where each Tow_P(x) has at most one element, up to the evident equivalence.

**Interpretation of marked contexts and evidence.** A context with marked variables (x : A)^P is interpreted by the set of pairs (γ, τ) with γ an interpretation of the underlying context and τ assigning to each marked variable x a tower τ_x ∈ Tow_P(⟦x⟧γ). An evidence term e for `Γ ⊢ t : P` is interpreted, by recursion on e, as a function (γ, τ) ↦ ⟦e⟧(γ, τ) ∈ Tow_P(⟦t⟧γ).

**Theorem 9.5.** If `Γ ⊢ t : P by e` is derivable with the generic rules (S-mark), (S-proj), (S-intro), (S-∀), (S-sub), and with closure certificates (§9.2), entailment certificates (`design-decisions.md` §9.2) and (S-coh′) (§9.1) as the scheme-specific sources of evidence, then ⟦e⟧ is well defined and lands in Tow_P(⟦t⟧γ) for every interpretation (γ, τ).

*Scope (2026-12-22).* The list of rules does not include (S-conj) (spec §3.9). (S-conj) is sound only in models where a cylinder all of whose cells are `inv` is a path in the space of cells: C and the coinductively complete model (`reviews/kernel-soundness-39-7-check-2026-12-22.md` §3). With (S-conj), the theorem holds in those models, and the extra induction case transports the tower along that path.

*Proof.* Induction on the derivation.
1. **(S-mark).** e = hyp(x), and ⟦e⟧(γ, τ) := τ_x.
2. **(S-proj).** Let out(⟦e⟧) = (c⃗, ε⃗, φ⃗). Put ⟦πᵢ(t; e)⟧ := cᵢ. It has the clause type, because F says so. Its evidence is the component εᵢ ∈ Tow_{Qᵢ}(cᵢ). The projection depends on e, as stated in §2. For a property scheme it does not, up to the uniqueness of towers.
3. **(S-∀).** The component φ at the ∀-clause (Π, s, Q), applied to the interpretation of the given Π-instance, is a Q-tower on ⟦s[t, π]⟧.
4. **(S-intro).** Only for schemes without ∀-clauses, as §2 already requires: ∀-clauses have no intro rule. Given cells with the clause types and evidence eᵢ for the marked clauses, put ⟦intro(c⃗; e⃗)⟧ := out⁻¹(⟦c⃗⟧, ⟦e⃗⟧). This is well typed, since F(Tow)_P(x) has no ∀-factor here.
5. **(S-sub).** A substitution σ : Γ → Δ with evidence ε_y for each marked variable y of Δ is interpreted as (γ, τ) ↦ (⟦σ⟧γ, (⟦ε_y⟧(γ, τ))_y), an interpretation of Δ. By the substitution property of the unmarked kernel, together with the evident one for evidence terms (proved by the same recursion), a derivation over Δ interpreted at this point gives a tower on ⟦t[σ]⟧γ.
6. **Certificates (coinduction).**
   - A closure certificate (§9.2) gives a family 𝒮 of templates and, for each template, recipes for the ∃-clauses whose marked clause cells are again instances of 𝒮, generic towers, or coherence-case cells.
   - Interpreted in M, the instances form a family R ⊆ 𝒩 × Cell together with a map R → F(R ⊔ Tow) that is the recipe. Generic towers are taken from τ. The coherence-case cells use (S-coh′), whose own instances form a family of the same kind.
   - The final coalgebra gives the unique coalgebra map R ⊔ Tow → Tow that is the identity on Tow. It sends each instance to a tower. This is the greatest-postfixed-point argument (BM 2406.12127 §3.4) in coalgebraic form.
   - An entailment certificate P ⊑ Q is the same construction with R := {(Q, x) : x has a P-tower}.
   - (S-coh′) is the special case where 𝒮 is the coherence-case cohs of passing schemes, and the recipes are step 2 of its proof.
6a. **Primitive heads and former schemes** (F1, F9). A primitive evidence head (DESC₀, (LOC-fib), DESC^−, DJ-cocart_L) is interpreted by the tower that its rule's row constructs (`kernel-soundness.md` §45), and (S-proj) on it by that tower's components. *Former schemes:* the index is 𝒩 × Map, and a clause's position object is the model's hom between the interpreted former objects. Formers are interpreted functorially, so the clause functor is polynomial, and the final coalgebra, Lambek and reindexing carry over.
7. **Decidability is not used.** The interpretation needs only that evidence terms are finite and well typed. That is what the checker decides. ∎

**Theorem 9.5′ (natural reading; with (CYL-ind), `parametricity-axiom.md` §3 and `s-forall-nat-draft.md` §3, and its instance (S-∀-nat), spec §3.9, after the repairs R1–R4 of `reviews/s-forall-nat-check-2026-12-22.md`)** [in house, 2026-12-22, argument level, unchecked]. Theorem 9.5 also holds with (S-conj) and (CYL-ind) added to its list of rules, in the form stated in `s-forall-nat-draft.md` §5 as decided in PR 2195: ind(A; d; δ′, c) is a head with the cylinder as argument; the cells of c are `inv` by any evidence, with no R1 (the same scope as (S-conj)); the comparison of Q-evidence is the primitive judgment e ≈_c e′ with refl, at every user scheme (`s-forall-nat-draft.md` §6); and A, scanned with opaque names tracked, mentions no gap mark and no bare atom. So it also holds with the instance (S-∀-nat), in the coinductively complete model D, in the marked gluing over C (`kernel-soundness.md` §46.3), and in C for the kernel without the tower sources (§46.1–46.2: C's own interpretation fails at tower evidence), when the ∀-factor of F(Tow)_P is read as a space of **natural sections** and not as a product.

*The reading.* For a ∀-clause (Π, s, Q) and a carrier x, let Π^≃(M) be the core of the parameter object. Its points are the instances δ, together with Q-towers at the proof-relevant marked entries. Its paths are the invertible cylinders d that carry the Q-comparisons (spec §3.9, parameter cylinders). Over Π^≃(M), the towers Tow_Q(s[x, δ]) form a family of spaces. The transport along a path is (S-conj)'s, which is sound in exactly these two models (Scope, above). The ∀-factor of F(Tow)_P(x) is the space of sections of this family. In the product reading of Theorem 9.5, Π^≃(M) is replaced by its set of points.

*Scope (replaces R1).* In C's own interpretation, a cylinder whose cells are `inv` only through tower-sourced evidence need not be a path (`kernel-soundness.md` §46.1). So the items below are read in D, or in the marked gluing, where every `inv` cell, tower-sourced included, is an equivalence (§39.6, §46.3 step 1). C models them for the kernel without the tower sources (§46.2, corrected).

*Proof.* As for Theorem 9.5, with these changes and additions to the induction.
3′. **(S-∀).** The section φ, evaluated at the point given by the instance.
8. **(CYL-ind).** ⟦E_δ⟧ is the space of paths in Π^≃(M) out of ⟦δ⟧, with the Q-comparisons, read as the primitive judgment e ≈_c e′ and given at every user scheme (`kernel-soundness.md` §46.3 step 2, R1–R2). At a property-certified entry q is **supplied** by the certificate's instance cert_Q(conj(c; e), e′), and at `trunc n`, `linv_p`, the gap marks and uncertified schemes it is free (spec §3.9, X4 of PR 2356). Either way ⟦E_δ⟧ is a based path space: a supplied q ranges over a contractible space because the certificate makes Q-evidence contractible in D and the gluing (`kernel-soundness.md` row 54). In D and in the gluing, every `inv` cell is an equivalence, so the cylinders are genuine paths. The primitive comparison makes the Q-data at the far end a path too, so no Q-evidence is left free (`kernel-soundness.md` §46.3 step 2). So ⟦E_δ⟧ is a based path space, contractible with centre (δ, 1), and because ind is a head on an actual cylinder, the interpretation commutes with substitution. ⟦A⟧ is a family of spaces over ⟦E_δ⟧ by (Core), item 8b, and not by any syntactic (E-act); the scan excludes gap marks and the bare atom. Then ⟦ind(d)⟧ is the transport of ⟦d⟧ along the contraction, which is path induction in spaces. The computation cell is the transport along the constant path, which is `inv`. The higher levels (C1)–(C5) need no separate interpretation: in the syntax they are derived by repeated (CYL-ind) (condition 3), and each such use is interpreted the same way. In the gluing, ⟦ind(d)⟧ at c is the transport of d by the uniqueness of sections over a contractible base (`kernel-soundness.md` §46.3 step 4). Under a binder, ind is interpreted at diagrams of models by the row of §46.3 step 5 (R3, sketch). Projections at ind evidence are covered by the line added to §39.6.
8b. **Where the action along paths comes from, former by former (semantic (E-act)).** `cylinder-induction.md` Lemma 2 derives the *syntactic* actions, (E-act) included, from (CYL-ind). So the soundness proof may not assume them. It uses only the *semantic* fact that ⟦A⟧ is a family over ⟦E_δ⟧, and that comes from each former's interpretation, not from any syntactic action. This is (Core) of `reviews/cyl-ind-check-2026-12-22.md` §5, in the form (Core_J) of `kernel-soundness.md` §46.3: at every shape J of □_Λ, each former's interpretation in J-diagrams is natural on the core of its parameters, evidence and binder bodies included, compatibly with (E) and (I). It is proved by induction on A, at every J at once, because BREP-β uses the body at J × Λ (§46.4). For a binder (BREP, FULL, SUB, (G-abs), DESC's diagram), the induction hypothesis is that the body is natural on cores, and only then does the former's own clause apply, because the problem that it solves contains the body. By `kernel-soundness.md` §44.3 (criterion F3), every former is interpreted in one of two ways:
- *(a) functorially from its term inputs:* (COH) and the operations, (LOC-fib), opaque definitions (interpreted as their bodies, C5⁺ after unfolding), and, in this natural reading, proof-relevant scheme evidence (natural sections, item 3′), together with ind and comp themselves (transport is functorial in d and c). A functor sends paths to paths, in every dimension.
- *(b) unique up to contractible choice given its premises:* the Trunc fillers, SUB and FULL, (DES), linv/rinv/λ/ρ, dinv, the object-atom data, and the LIFT-stated heads BREP, DESC (DESC₀'s cocart evidence head included, `kernel-soundness.md` §45), (FIB-tr), INIT, (GLB), (GRPD-intro-rel) and (G-abs). The output is a section of a family with contractible fibres, and such a family is a family over any space, so a path in the base gives a unique path of outputs.
- *Evidence inputs.* Evidence of the exempt built-in marks is a proposition, so a change of it moves nothing. Evidence of a user scheme moves as compared data, along ≈ (item 8): along a free q if the scheme is uncertified, along the supplied certificate instance if it is property-certified, and proof-relevant evidence as a natural section (item 3′).
- *Excluded by the scan:* gap marks and the bare object atom. Their readings are invariant (§39.4, column (a)). They are excluded for a syntactic reason, namely that they do not move along cells (C2), not because the semantics fails.
- *Statuses.* BREP with an open body rests on Theorem R, a sketch checked twice (`kernel-soundness.md` §21). The other binders rest on their checked rows.
- *What is still open, and what is not.* The two syntactic cases that `conservativity-reduction.md` §9 leaves open, BREP at an `inv` entry of Θ and DESC's κ_v, are closed semantically by (b), since both read `inv`, a property. Their syntactic form is derived by Lemma 2. Because user-scheme evidence moves as compared data, (CYL-ind) does not need (i) the property criterion (G-d) for user property schemes or (ii) uniqueness of (DES) inverses at them. Both stay on the ledger for FULL (S35), not for this rule. Every other former is covered by its existing soundness row, and the action adds no obligation to it.
8c. **"ind(d) is `inv` when d is"** (`s-forall-nat-draft.md` §5). ⟦ind(d)⟧ is the image of ⟦d⟧ under the transport, which is an equivalence between the fibres at (δ, 1) and (δ′, c). Being invertible is a property of the fibre, invariant under equivalence, so it holds at the far end. The same proof gives `ps`, the object marks and user schemes. For a mark that A may mention, "ind carries m" is also derivable: take ind at "ind(…) carries m", with base d's evidence moved along comp. For `mix`, which A may not mention, it is not derivable: it rests on `mix` being replete, with the transport of `kernel-soundness.md` §39.4's table (final-text check §2(f)). If d is `inv` by tower evidence, it is an equivalence in D and in the gluing, and its tower moves as a natural section. In the gluing, `inv` satisfies transfer (d) (§39.4 table).
8d. **The opaque leaf of §5.1.** A model interprets o as its body, so ⟦o[σ]⟧ = ⟦b_o[σ]⟧ by definition; no cell joins them in the kernel (spec §1.6), and none is used. C5⁺ is stated for unfolded terms, and unfolding sends ind(A; d; δ′, c) to ind(|A|; |d|; |δ′|, |c|). With no R1 the flag is no longer needed for soundness. It is kept only if the draft keeps it for other reasons.
8a. **(S-∀-nat), as the instance.** A := the cylinders inst(e, δ) ⇝ inst(e, δ′). This is a family of spaces because φ is a section. So ⟦nat_k(e; d)⟧ is the action of φ on the path ⟦d⟧, with its coherences up to dimension k. A section over a space carries this action in every dimension. Its faces are the lower actions, and (C1)–(C5) are functoriality at identities, composites and inverses.
9. **Evidence at a ∀-clause** (`reviews/cyl-ind-final-text-check-2026-12-22.md` §4). The interpretation of evidence at a ∀-clause is a natural section. For a variable it is given. For a computed form it is *defined* as the recipe's values with the naturality data that (Core) gives the recipe; for ind and conj it is the transported section. So inst at a neutral form, after substitution of computed evidence, is the recipe's value by definition, and so is its action. This is the substitution lemma. No `can` cell is interpreted to get it.
6′. **Certificates.** The coalgebra R → F(R ⊔ Tow) is now a map of families over the parameter spaces. The unique coalgebra map R ⊔ Tow → Tow is natural automatically. *(Corrected, S2 of PR 2409.)* Naturality is by finality over the space of cells, not path by path: take R to be the core of the template's generic context, mapped to Cell by the template's root, and the recipe a map of families over it by (Core). Then the unique coalgebra map R ⊔ Tow → Tow is a map of families over that space, which gives the coherences at all levels at once. *Scope (S3).* Certificates conclude only schemes without ∀-parameters (§9.2), so this item concerns the ∀-instances that recipes use, not certificate conclusions at ∀-clauses. *Extension (2026-12-23, `reviews/fixed-marks-kernel-check-2026-12-23.md` §4, argued).* If certificates may conclude ∀-clauses with parameters, as in the repaired rule of `archive/fixed-marks-kernel.md`, the item extends. Taken one stage at a time, the clause functor has the ∀-factor Γ(δ ∈ Π^≃(x); X_R(s[x, δ])). By (Core), the recipe over Θ, δ is a map of families over the total space of δ over the core of ⟦Θ⟧. Currying turns it into exactly that section, so the same finality argument applies with nothing added. Until that rule is adopted, S3 stands.

*Gluing.* In the glued model, E_δ is glued from the syntactic telescope and its interpretation, and it is contractible when both are. The comma is pseudo (§39.4 row 52 reading), so the glued A is a family when its marks satisfy (d) of §39.4. So C5⁺ for (CYL-ind) needs (d) only for the marks that occur in A, and condition 2 already excludes the gap marks, where (d) is not stated.

*What does not change.* (S-mark), (S-proj), (S-intro) and (S-sub) are as before. (S-coh′) becomes (S-coh₁) (draft §6): its evidence is conj along a cylinder with tower-free evidence, so it stays sound in C. At coh₁(u) itself the projection is still the recipe's coherence. The Agda towers (`Schemes/Tower.agda`) still validate only the product reading, and a natural ∀-component there is S35 work.

**What this does and does not cover.**
- *(COH) over marked contexts.* By `design-decisions.md` §9.1, a P-marked variable adjoins its clause cells to F(Δ, μ) as generators, unfolded level by level. A tower τ gives an algebra map F(Δ, μ) → M extending γ, sending the adjoined cells to the tower's components. So a head accepted over F(Δ, μ) is interpreted by the image of its forced value, and soundness of (COH) over scheme-marked contexts reduces to soundness of the unmarked rule over the free object, which is assumed.
  - For `inv` the kernel uses the stronger localisation F[M⁻¹, O] (U1), and that needs the Inv-specific fact that an Inv-tower makes the cell invertible in M. This is (COH-inv)'s own soundness, not a generic rule.
- *Scheme-specific closure rules* (Inv's (INV-fac), (OP-inv), Ps's (PS-fac), (OBJ-k), (OBJ-seg)) keep their own soundness proofs, as before. The built-in ones are recorded as built-in certificates (`design-decisions.md` §9.1). The certificate form of each is item S35(f), which is Agda work.
- *Weak models.* Nothing above uses strictness. The theorem holds in any model of the unmarked kernel. Towers there are towers of cells of that model.

**Agda** (`archive/agda/src/CaTTExp/Schemes/Tower.agda`, 2026-12-14). Over an abstract scheme signature (the data of F), `Tow` is a coinductive record. The module has:
- projections and their towers (S-proj), the ∀-component (S-∀), and `intro` with its computation laws (S-intro, only where there are no ∀-instances);
- `Cert R` and `unfold` for closure certificates, and `Entail` for entailment certificates.

The instance is a strict toy model, the Inv scheme over the endofunctions of Bool. Towers give two-sided inverses, the two constant functions have none, the two bijections have towers, and closure of Inv under composition is a closure certificate (`compCert`, `tow-comp`). In that strict model the composition certificate is non-recursive: its unit cells collapse to the identity cell, and only the identity cell's certificate corecurses. This is S35 (d)'s projections and ∀-clauses and S35 (f)'s certificates, at the level of the semantics. (S-sub) appears only as precomposition at a fixed cell.

Not checked:
- that the kernel's syntax denotes a signature (the unmarked kernel's soundness);
- ~~a syntax of evidence terms and the interpretation ⟦e⟧~~ **now in `Schemes/Evidence.agda` (2026-12-15, T1M; honesty review passed)** for the fragment base ((S-mark)/(S-proj) on variables and their clause cells), (S-intro), closure certificates and (S-sub), over CertSyntax's abstract kernel: ⟦_⟧E : Evd Γ P t → (ρ : Env Γ) → Tow P (⟦t⟧ρ) by recursion on the evidence, with a Bi instance combining intro and the composition certificate. Not covered: projections of derived evidence and (S-∀) **now in `Schemes/EvidenceProj.agda` (2026-12-22, T1M; honesty review PASS WITH FIXES, applied)** for marked ∃-clauses: projection terms π e k for any evidence e and (S-∀) along kernel-supplied instance data, with ⟦_⟧E's type as soundness; still open there: unmarked ∃-clause cells (Tower's Sig gives none), π-terms as subterms of kernel terms, substitution into π-terms, ∀ on π-cells; entailment certificates, (S-coh′), and substitutions whose marked images need derived evidence;
- §9.2 certificates as syntax and their interpretation as coalgebras (now in `Schemes/CertSyntax.agda`, over an abstract kernel; see §9.2);
- (S-coh′) as a certificate source;
- uniqueness of the coalgebra map;
- the other half of Lambek.

### 9.6 Projections at conjugation evidence [argued 2026-12-22, "Verify the repaired inner interchange proof"; checked 2026-12-22, CORRECT WITH FIXES G1–G4, `archive/reviews/mark-schemes-9-6-lemma-f-and-lid-check-2026-12-22.md`; fixes applied 2026-12-22]

(S-conj) (spec §3.9) concludes Γ ⊢ t′ P by conj(c; e_c, e) from Γ ⊢ t P by e and a cylinder c : t ⇝ t′ all of whose cells are `inv`. (S-proj) then needs clause cells at t′. They cannot be new unrelated heads: the gluing has no value for those when P is proof-relevant (`reviews/kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2). This section builds them as terms.

An *inv cylinder* is one all of whose cells are `inv`, bare or by evidence. Terms act on cylinders (N, spec §5.2, on the cylinders of §5.3.1), the action on an `inv` cylinder is `inv` by (INV-fac), (OP-inv) and (COH-inv), and faces go to faces literally.

**Lemma F (lid with filler).** Let m ≥ 1, and let an inv cylinder over ∂Dᵐ go from (A⁻, A⁺) to (B⁻, B⁺). For every m-cell F : A⁻ → A⁺ there are an m-cell F′ : B⁻ → B⁺ and an `inv` (m+1)-cell that together extend the cylinder to one over Dᵐ, with ends F and F′. Conversely F can be built from F′.

*Proof.* Induction on m. We use the lid lemma of `grpd-datum.md` §4.1, which gives a lid without a filler in every dimension, and one addition to it: *if F is `inv`, its lid is `inv`*, because the lid is built from F by whiskering and composing with `inv` cells.

*Inverse data.* Let u := e_a be the component at the first 0-dimensional face, u⁻ := u⁻ʳ and ρ : u ; u⁻ ⇛ 1. The usual correction of the other cancellation gives λ′ : u⁻ ; u ⇛ 1 with an `inv` triangle cell τ : u ; λ′ ≅ ρ ; u. It is a finite pasting of destructors and interchangers. Write ρ⁻ := ρ⁻ˡ : 1 ⇛ u ; u⁻ for the inverse that λ_ρ : ρ⁻ · ρ ⇛ 1 cancels. Then τ and λ_ρ give an `inv` 3-cell

  τ̂ : (ρ⁻ ; u) · (u ; λ′) ≅ (ρ⁻ ; u) · (ρ ; u) ≅ 1_u.

*Reading a cylinder in a hom.* A cylinder over Dᵐ with ends A, B is read below as one over Dᵐ⁻¹ in the hom, from A ; e_b to e_a ; B. The two readings have the same cells, up to rebracketing of whiskered composites. The rebracketing is the RC cell (spec §5.1) on the generic cylinder context, substituted, and the fillers below are conjugated by it.

*m = 1.* F′ := u⁻ ; F ; e_b, and the filler F ; e_b ⇛ u ; F′ is ρ⁻ whiskered, with associators and a unitor.

*m > 1.* Put k := m − 1, and write L := u ; – and M := u⁻ ; –, acting on the cells of the homs.
1. The rest of the cylinder is one over ∂Dᵏ in the hom from the source of A to the target of B, from A^± ; e_b to L B^±. By induction it extends over F ; e_b, with other end G : L B⁻ → L B⁺ and an `inv` filler.
2. λ′ gives an inv cylinder over ∂Dᵏ from M L B^± to B^±. By induction it extends over M G, with other end F′ : B⁻ → B⁺. Call the extended cylinder Φ.
3. *Claim: there is an `inv` cell ψ : G ≅ L F′ between these parallel cells.* The action of the cell ρ⁻ on G is an inv cylinder from G to L M G, over ρ⁻_{L B}. (No cylinder is inverted: ρ⁻ is itself a cell, and x ↦ (–) ; x acts on it.) Composed with L Φ, which goes from L M G to L F′ over L λ′_B, it gives an inv cylinder Ψ from G to L F′. The boundary cylinder of Ψ is ρ⁻_{L B} followed by L λ′_B. The action of τ̂ on B (N for the term x ↦ x ; B) joins (ρ⁻ ; u) · (u ; λ′) acting on B to the identity cell acting on B, at every face of B at once, with matching boundaries by construction. Three comparisons identify its ends with the boundary of Ψ and the identity cylinder:
   - N of a whiskered cell against N on a whiskered term, (ρ⁻ ; u) ; B against ρ⁻ ; (u ; B), and likewise for u ; λ′;
   - N of a vertical composite against the composite of the N's;
   - N of an identity against the identity cylinder.

   Each is an RC cell on a *generic* cylinder context, with variables in place of u⁻, u and the 1's, and is substituted afterwards. The order matters: a context with a cell u ; u⁻ ⇒ 1 is not pasting, and RC does not apply there. So the source and target of Ψ's principal cell are joined to G and L F′ by an inv cylinder over ∂Dᵐ. The principal cell of Ψ is an `inv` m-cell of that hom, and its lid along this cylinder is ψ. The lid lemma is used here only for existence, so there is no induction on a higher dimension.
4. The filler of the original cylinder is the filler of step 1 composed with ψ.

*The converse* runs at the other end. Put v := e_b, R := – ; v and N := – ; v⁻, with v⁻ := v⁻ˡ, λ : v⁻ ; v ⇛ 1 and a corrected ρ′ : v ; v⁻ ⇛ 1. The converse at k gives G : A⁻ ; v → A⁺ ; v from e_a ; F′. The forward form at k, along the action of ρ′, gives F from N G. Then G ≅ R F as in step 3, by acting on G with λ⁻ˡ : 1 ⇛ v⁻ ; v, and the triangle (v ; λ⁻ˡ) · (ρ′ ; v) ≅ 1_v. At m = 1, F := e_a ; F′ ; v⁻. ∎

**Definition.** Let P have ∃-clauses c₁ : A₁, …, c_r : A_r. Put C₀ := c. Suppose C_{i−1} is an inv cylinder from (t, π₁(t; e), …, π_{i−1}(t; e)) to (t′, c′₁, …, c′_{i−1}). The two endpoints of the clause type A_i act on it, with the same faces, and give an inv cylinder over the boundary of A_i. Lemma F at F := πᵢ(t; e) gives c′ᵢ and an `inv` filler, and the filler extends C_{i−1} to C_i. Then
```
πᵢ(t′; conj(c; e_c, e))  :=  c′ᵢ
its mark Qᵢ, if the clause is marked:  conj(C_i restricted to cᵢ; –, e.i)
```
where e.i is the evidence for the mark of πᵢ(t; e). A ∀-clause (Π, s, Q) at parameters π′ over t′ is met by transporting π′ back to parameters π over t (the converse half of Lemma F, one entry at a time), taking the Q-evidence of s[t, π], and applying conj along the cylinder that s makes of (t, π) ⇝ (t′, π′).

**What follows.**
- (S-conj) still adds no primitive term: the projections are built from (DES) heads and coherences.
- Theorem 9.5's extra case for (S-conj) transports a tower along the path given by c. The definition computes that transport level by level.
- *In the gluing.* The displayed values of c′ᵢ exist, because they are interpretations of terms in displayed cells and destructors at cells that are already equivalences. An Inv-marked clause cell is an equivalence, since it is a conjugate of one. So §39.6 of `kernel-soundness.md` covers projections at conj evidence too.
- For Inv, the result differs from the (DES) heads at t′, and the two are joined by `inv` cells, since Inv is a property.

**Relies on:** the action of terms on `inv` cylinders in every dimension (spec §5.2, §5.3.1), as (S-conj) itself does.

**A uniform form of steps 2 and 3 [argued 2026-12-22, ROCQ; checked by hand by "Verify the repaired inner interchange proof", correct with fixes, `reviews/mark-schemes-9-6-uniform-recursion-check-2026-12-22.md`; fixes applied].** Steps 2 and 3 say that L = u ; – is full on cells of every dimension, up to `inv` cells. The recursion below gets each dimension from the one before by formal steps. It needs no comparison of N on composites with composites of N. RC on generic cylinder contexts is still used where a cylinder is read in the hom, and the base case is needed suspended.

*Data at level j ≥ 2.* For parallel (j−1)-cells X, Y out of the target of u: a term P sending a j-cell H : L X → L Y to P H : X → Y, with `inv` (j+1)-cells ψ_H : L P H ≅ H and ω_B : P L B ≅ B for B : X → Y. All three are terms in H or B, so they act on (j+1)-cells: 𝒢 : H → H′ gives P𝒢, and naturality cells LP𝒢 · ψ_{H′} ≅ ψ_H · 𝒢 and PL𝒳 · ω_{B′} ≅ ω_B · 𝒳. The naturality cells are `inv`, and so are theirs in turn; the induction carries this, because they are cancelled and inverted. Below, ⁻ is always the left inverse, and a cancellation on the right uses the right inverse, which is a different head. At j = 2 this is λ′ and τ: P is `pulled`, ψ is `psi` in `LidTwo.v`, and ω_B is interchange of λ′ with B followed by a cancellation.

*Correcting ω.* Put ω′_B := ω_{PLB}⁻ · P(ψ_{LB}) · ω_B : P L B → B. Then L ω′_B ≅ ψ_{LB}:
- ψ is natural at ψ_{LB}, and ψ_{LB} cancels, so LP(ψ_{LB}) ≅ ψ_{LPLB};
- ω is natural at ω_B, and ω_B cancels, so PL(ω_B) ≅ ω_{PLB};
- ψ is natural at L ω_B, so LPL(ω_B) · ψ_{LB} ≅ ψ_{LPLB} · L ω_B. With the second line, L ω_{PLB} · ψ_{LB} ≅ ψ_{LPLB} · L ω_B;
- so L ω′_B ≅ (L ω_{PLB})⁻ · ψ_{LPLB} · L ω_B ≅ ψ_{LB}.

*Level j + 1.* For 𝒢 : L B → L B′ put P′𝒢 := ω′_B⁻ · P𝒢 · ω′_{B′}. Then L P′𝒢 ≅ ψ_{LB}⁻ · LP𝒢 · ψ_{LB′} ≅ 𝒢 by the triangle and naturality of ψ. And P′(L𝒳) = ω′_B⁻ · PL𝒳 · ω′_{B′} ≅ 𝒳 by naturality of ω′. These are the new ψ and ω, again terms. (In the first, use L(ω′_B⁻) and the triangle once, so that two inverses are never compared.) From level 4 on, ω′_B⁻ acts on a cell that moves B. This is the action through a (DES) head, and it is defined by conjugating the naturality cell of ω′.

Lemma F at m + 1 is then: apply Lemma F at m in the hom to F ; e_b, which gives G with a filler, and take F′ := P G and the filler composed with ψ_G⁻. The recursion uses the action of terms on one cell with its boundary fixed, in every dimension, which is a part of what the section already relies on. Inside P(ψ_{LB}) the argument moves together with its boundary, so P must unfold to whiskers and vertical composites. L(P𝒢) must be the action of L P H on 𝒢; if the two coherences differ, one coherence joins them.

**Rocq** (`rocq/Naturality/Lid.v`, `Triangle.v`, `LidTwo.v`, 2026-12-22): Lemma F at m = 1 (both directions) and m = 2 (forward), with the fillers and their `inv` marks, as terms of the kernel with (DES) over generic contexts. There the 3-cells are terms, not equalities, and no bicategory law is assumed. λ′ is built from the right inverse w of u⁻: u⁻ ; u ⇛ (u⁻ ; u) ; (u⁻ ; w) ⇛ u⁻ ; ((u ; u⁻) ; w) ⇛ u⁻ ; w ⇛ 1. τ : u ; λ′ ≅ ρ ; u is then a composite of coherences, interchangers and cancellations. Dimension 3 (`rocq/Naturality/LidThree.v`, `LidThreeTyped.v`, 2026-12-22) follows the uniform recursion above from level 2 to level 3: the triangle for ω′, then P′ with ψ′, then the lid with the suspended lid for 2-cells. A 3-cell over the inv cylinder on the boundary of the 3-disc has a lid, inv when the 3-cell is, and an inv filler with the type of the cylinder's last entry. The three formal steps are single definitions over variables, so they do not depend on the level. Dimension 4 was built by the same recursion and accepted by the compiled checker, not inside Rocq (2026-12-23); it was stopped there, since induction on ≡ replaces the recursion (`archive/port-scope.md`, R10).

**Agda** (`Schemes/ConjLid`): the bicategorical shadow, where "an `inv` 3-cell exists" is the equality of 2-cells. In any bicategory, from bare bi-invertibility data: the corrected λ′ and τ̂ (`adjust`); the action of τ̂ on B, with the bicategory axioms in the place of G2's comparisons (`zig`); step 3 by acting with ρ⁻ (`ψ`); Lemma F at m = 1 and 2 with fillers, the lid of an `inv` cell is `inv`, and the converse through the opposite bicategory. The bicategory laws are a hypothesis there. Honesty review PASS WITH FIXES, applied (`archive/reviews/conjlid-agda-honesty-review-2026-12-22.md`). **Not encoded:** m ≥ 3, where step 3's claim about every face of B at once first matters, and the RC cells on generic cylinder contexts. Those need N beyond dimension 1 (ledger C1d) and wait for the Rocq evidence layer (ledger S35).
