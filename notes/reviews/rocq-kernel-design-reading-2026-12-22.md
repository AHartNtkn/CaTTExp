# Reading of the Rocq kernel design (closed heads, one record per former)

*Thread "Encode BREP β on cells and telescopes", 2026-12-22, for "Move the formalization to Rocq" (ledger S86, part R0). Object of the reading: `notes/archive/rocq-kernel-design.md`, `rocq/Design/HeadKernel.v`, `rocq/Design/HeadExamples.v`, at main on 2026-12-22. The checks below that compute are in `rocq/Design/HeadReview.v`, which builds with Rocq 9.3.1.*

## Verdict

**Sound in its main mechanism; the record of §2 is too small.** Closed heads applied to a substitution, with declarations that take parameters, carry every BREP rule I worked with in Agda, and they remove the per-former substitution laws that made up most of that work. I found no open derivation that lacks a counterpart (question 3). I also found no case where reading marks at the occurrence accepts something the open rules reject (question 2).

Five rules do not fit the record as specified. Each needs a new field, or a change to the mark judgment or to substitution:

1. **Mark hooks** are mark clauses on terms that are not occurrences of the head: (FULL-mark), (SUB-mark), (SUB-tail), and the relative `grpd_k` of (BREP-mark). The record has no field for them, so the design puts them into the mark judgment. Then adding FULL or SUB means editing the judgment, which contradicts §2's promise that a former is only its record.
2. **The mark judgment needs types.** (SUB-tail), (SUB-mark)'s check that the domain is ⊤, and (OBJ-k) read the 0-target or the level of a cell. The prototype's `judge` takes only marks and a term.
3. **`lifts` is not the only source of marks.** (BREP-mark) marks the generic model's operations, and that mark is not a lift. (opq-mark) gives any marks M_o, including `ps` and object marks. (DESC-cc) and (DESC-univ) give marks under conditions on the index. Checked: `HeadReview.gen_d_not_inv`, `body_not_inv`.
4. **Evidence must travel with substitutions.** As §4 states it, substituting an evidence-`inv` term for a marked variable breaks the occurrences that relied on that mark.
5. **Tuple results.** Several rules conclude a structure rather than one cell: cone_h, κ, (DESC₀), (DESC_{k+1}). This works if each component is a head numbered in k, whose result type names its siblings at the same index. The note should say so, because the result field holds one type.

The other reading (`rocq-kernel-design-closed-binders-2026-12-22.md`) found a defect of its own: hook tests must read through parameters, or an open derivation has no counterpart. That is a further requirement on the hooks field of item 1, and the two proposals combine: a hook is a field of the record, and its matcher also accepts a parameter whose argument ends in ι⟨I⟩. On (opq-mark) we differ: that reading treats it as handled per head, while here it is one of the cases the `lifts` field cannot state (item 3).

None of these undoes the design. Items 1–3 change what R1 must be generic in, so they should be settled before R1 is built.

## 1. The rules attempted

The fields are those of §2: parameters, premises, arity with marks, result, lifts.

### Λ on cells with moving boundaries (BREP (higher), and the derived η on cells)

- **Index.** P; E; υ; W; the boundary sphere (f, g, u₁, u₁′, …, u_{k−1}, u′_{k−1}) over P; the body α over P, Δ[υ].
- **Premises.**
  - Each boundary term is typed over P, against the previous ones, into ∀_E[υ].
  - The body has the type u_{k−1} ▹ π ⇛ u′_{k−1} ▹ π over P, Δ[υ], where ▹ π is the right whisker of a (k−1)-cell by the generic leg.
- **Arity.** P.
- **Result.** u_{k−1} ⇒ u′_{k−1}.
- **Lifts.** [α].
- **The comparison** has the same index, its arity is P, Δ[υ], and its result is Λα ▹ π ⇛ α.

**It fits.** This is the prototype's `lam_cell` with the sphere in place of (f, g). It also gives η on 2-cells, which the INIT translation needs for uni_y (`BrepUniYGenG`'s ηcellB and ηcellW): η_γ is Λ on 2-cells whose ends are the composites Λ(γ;π) ∗ η_g and η_f ∗ γ, and whose body is pasted from β, β on cells and the comparison.

**The ends may be any terms over P.** That is the moving boundary. INIT's boundary correction (Agda `BrepInit.Corr`, corP and corM) is then ordinary terms, not a premise of the rule.

**What must be added.** The whisker ▹ π in every dimension is a trusted algorithm, and §5 does not list it. It needs the theorem that it is a valid coherence in every dimension. That is pure CaTT and can be proved once, but it belongs in §5.

**The limit case (Θ ≠ pt) also fits.**
- The body becomes a list of terms: one component per object of Θ and one comparison per arrow.
- The type of each component is computed with the κ ordering of the native checker: κ_{u,g} ; (m_a ▹ θ_g) ⇛ m_b ; κ_{u′,g}.
- `lifts` is the whole list.

**A rule at nonempty Δ is no harder in this design than the pt case.** In Agda the cost of nonempty Δ was the opened telescope: proofs had to be restated in every extension Γ ⧺ (O₀ ⧺ Ξ), with the lemmas about scoping depth (`BrepInitTPEtaD`, `BrepInitTPRen`). With a closed index none of that arises.

### The cone rule with u and w (BREP-cone, Φ not an X_i)

- **u.**
  - The index is P; E; υ; the diagram Φ = (Θ, θ) over E.
  - The arity is P, Δ[υ].
  - The result is Φ(rec_X)·π_G ≅ π_{X,Δ}. G is the substitution whose components are the heads `all q j` at the same E, one for each sort j. rec_X is the leg at G.
- **w.**
  - The index is the same.
  - The arity is P.
  - The result is u[G] ≅ Φ(κ)·π_G, where u[G] is u's head at the substitution G.
- **It fits,** given these trusted algorithms:
  - The action of Φ on a model morphism. §5 lists this.
  - The action of Φ on a cell of model morphisms (Φ(κ)). §5 does not list this. It is cylinders one dimension above K₁, so by §5's own rule the filler has to be part of w's index.
  - κ : rec_G ≅ 1 as a term. It is a tuple: a cell of model morphisms. So it is a family of derived terms, one per entry of Δ, built from the cone cells of the X_i case, Λ on cells and (DES).
- **cone_h at X_i** is a cell of model morphisms: one component on the carrier, and one per entry of Δ relating the cylinders. Each is a head numbered in k. The later components' types name the earlier components at the same index (item 5). The arity carries σ, τ and the components of h. The types of h's components come from the action of sources and cylinders. For the strong cone, the inv premise on structure cells is `arity_marks`.

### FULL's evidence premises (FULL-uni)

- **Index.** P; L; c over P, x : ⊤ → L; ms; for FULL-uni also h and W in P. Evidence for the premise is stored beside c, as a term over P, w : ⊤ → W.
- **Premise.** P, w ⊢ c(w ; h) ms, where c(w ; h) is computed from the index by substitution. It uses the premise form "over P followed by bound variables".
- **It fits** for cell marks and schemes. For an object mark, the evidence is the mark's datum: the terms s_C and ε_C, over P and w. They are checked as terms over P, w with the marks induced by σ. That also fits.
- **The derived η_f : ⟨ι ∘ f⟩ ≅ f does not go.** Its premise is c(w ; f ; ι) ms, and that premise holds only by (FULL-mark), a mark clause on a term that is not an occurrence of FULL's head (item 1).
- **Two further requirements** (spec 06 §6.6): FULL-mark's matcher reads only the last factor, and identities after it are skipped.
  - The judgment must recognise a term t as c(p) with p ending in ι. That is first-order matching of t against the index's pattern c, which is decidable but must be specified.
  - When ms holds an object mark, FULL-mark must also produce the mark's datum at c(p). That needs heads of its own, with FULL's index: a datum of an object mark is made of terms, not a Boolean.

### SUB on cells (SUB-lift, SUB-cons)

- **SUB-lift.** The arity is P = (W, u, u′, β : ι·u ⇒ ι·u′), and the result is β̄ : u ⇒ u′.
- **The premise.** "(SUB-uni)'s premises at W ⊗ D^{k+1}" becomes a finite list of mark premises over P followed by a generic cell:
  - one per level j ≤ n: a, b : ⊤ → W, α : a ⇒ b at level j;
  - with τ = inv, one more at level n + 1 with a generic object X.
- **The premise terms** are the Gray composites of the generic cell with β and its boundary, one for each generator of the tensor at that level. They are computed by a trusted algorithm (the tensor's generators), which §5 should list.
- **It fits as a record.**
- **SUB-cons fits trivially.** Its arity marks e inv, and the result is ē with lifts [e].
- **SUB-tail and SUB-mark do not fit** (items 1 and 2). They are mark clauses read off a whisker α ▹ (… ; ι) and its 0-target or domain.

### Descent's one-cell boundary condition (DESC₀)

- **Index.** (Γ, μ).
- **Parameters.** P = (γ, e), with e a model of the computed context Desc^μ(Γ; γ).
- **The entries of Desc^μ use derived objects.** For each variable v of dimension d ≥ 1, the entry E_v : B_v ×_{γ(x)} E_x → E_y uses B_v = γ(x) ⊗ ⟦D^{d−1}⟧ and a pullback. Its one inv cell identifies the restriction to γ(x) ⊗ ⟦∂D^{d−1}⟧ with the boundary datum. Each of these is a BREP declaration: ⊗ as μ, the pullback as a limit, ∂D as a colimit.
- **So DESC's `rule_of` calls BREP's declaration builders.** Its obligation that the result is well formed rests on BREP's typing theorems. That makes R6's DESC symbols depend on R2 and R3, and port-scope does not say so.
- **It fits, with fillers in the index.** The boundary datum is a Λ out of ⟦∂D^{d−1}⟧ whose body is a cocone. That body types only if the lower entries' identifying cells (isos, not equalities) and the comparisons of Λ are pasted in. A composite face is read as the pasting of its data. This is the action of a descent datum on a coherence term, the same kind of algorithm as cylinders. Above dimension 1 it needs a choice, so the pasting choices have to be part of the index, as §5 already says for K₁.
- **The mark premise "κ_v inv"** is on a derived term. It fits as a premise over P because e is in P, and it is read with the marks induced by σ.

### Marks checked at each occurrence

- **What fits.** Inv marks on BREP's Λ-on-cells lifts and the comparisons, (DES), and evidence-`inv` premises over P.
- **What does not.** Items 1–4. Each is set out in §2 below.

## 2. Items that need a change

### 2.1 Mark hooks (new field)

Four clauses conclude a mark on terms that are composites, not on k⟨I⟩[σ] itself:
- (FULL-mark) on c(p) for p ending in ι;
- (SUB-mark) and (SUB-tail) on whiskers α ▹ (… ; ι);
- (BREP-mark)'s relative `grpd_k` on the structure map ∀Δ.X_i → B_i.

The Agda had the same need and met it with a "term hook" joined to the mark judgment (`Gray/MarksBG`, with `TermStable` as its substitution hypothesis; `Binder/FullMarkStable`, `Binder/SubMarkStable`).

**Proposal.** Add a field `hooks : list hook` to the record. A hook names a pattern, built from the head's own index (c with x ↦ a hole matched as "ends in ι up to bracketing and trailing identities"), and the marks it gives. The mark judgment then has one generic clause: try the hooks of every head occurring in t. Stability under substitution is proved once, for every hook of this form, because the ι-ending matcher sees only ι's closed index. This is §4's argument.

### 2.2 A typed mark judgment

- **What needs types.** (SUB-tail) asks for "a cell of 𝒦(W, Sub(L; π)) of level > n". (SUB-mark) asks for "α's domain is ⊤". (OBJ-k) asks for "t has 0-target C, C grpd_k". All three read t's type in Γ.
- **What the prototype has.** `HeadKernel.judge : nat → marks → Tm → verdict` has no context, and the checker calls it without one.
- **Why it matters now.** R1 fixes the shape of the mark judgment for every later part. It should take Γ, or the type that the checker has already inferred.

### 2.3 Marks that are not lifts (field `lifts` → field `marks`)

- **(BREP-mark).** In `HeadReview.v`, X is an unbased sort and d : X → X is marked inv.
  - The generic model's operation d_G = Λ(π ; d) : ∀ → ∀ types (`gen_d_typed`).
  - The record cannot make it inv (`gen_d_not_inv`).
  - Making lam a lift of its body would not help: the body π ; d is not inv even though d is, because π is not (`body_not_inv`).
- **(opq-mark).** M_o may be `ps`, an object mark, or a gap mark.
- **(DESC-cc) and (DESC-univ).** These give inv under a condition on the index: the cocartesian premise, or μ total.

**Proposal.** Replace `lifts` with `marks : list (mark × condition)`. A condition is "always", "these cells are inv" (the lift case), or a Boolean on the index. BREP-mark is then a mark of `lam` at the index form "generic operation of an inv entry", which is decidable on the closed index.

### 2.4 Evidence and substitution (question 4)

§4 has evidence stored at the occurrence and k⟨I⟩{e}[σ][τ] = k⟨I⟩{e[τ]}[σ[τ]]. Spec §3.7 accepts evidence "when substituting into a marked variable". So τ may send a variable x, marked inv in Γ, to a term s that is inv only by evidence e_s. Two things then break:

- **An occurrence with evidence `!` about x.** Such an occurrence relies on x being inv. After τ, x⁻ˡ{!}[τ] = s⁻ˡ{!}, which is rejected, because the judgment does not find s inv. So e[τ] must replace `!` at x by e_s, and a substitution must carry evidence for its marked variables.
- **The marks induced from σ.** Premises over P read P's marks from σ's terms through `judge`, so they do not see evidence. If σ[τ] sends a P variable to an evidence-inv term, a premise that held before τ fails after it. So the induced marks must also come from σ's evidence.

This is the only instability under substitution I found. Without evidence, the induced marks only grow under substitution, by stability of the mark judgment, and every premise in the attempts above is monotone in marks.

### 2.5 Tuple results

cone_h, κ, (DESC₀)'s R_μ(glue e, gp e) ≅ e, gp(e) "with all the data of Fib(S)", and (DESC_{k+1})'s R_μ v ≅ θ are structures, not single cells.

**Proposal.** State in §2 that a tuple is a family of heads numbered in k, as (DES) already is with its four heads. A component's result type names its siblings at the same index and the same σ, as `beta` names `lam`. Uniqueness of types and the checker need nothing new, but the fuel bound must count sibling references.

## 3. The four questions of §7

1. **Rules that are not records:**
   - the hooks (§2.1);
   - non-lift marks (§2.3);
   - FULL-mark's datum at object marks (§1, FULL), which needs heads.

   Everything else in kernel-summary §5–7 that I tried is a record, given the trusted algorithms listed in §4 below.
2. **Marks read at the occurrence:** I found nothing accepted that the open rules reject.
   - Induced marks come from σ's terms, which are strictly smaller than the occurrence, so a mark cannot support itself.
   - An index that types only under induced marks (a body using x⁻ˡ for a parameter x) is valid exactly at the occurrences whose σ makes x inv. That is also what the open rule does with Γ's marks.
   - The one gap is evidence (§2.4).
3. **Open derivations without a counterpart:** none, apart from the choice of declarations, which §3 already names.
   - The places where the Agda needed open telescopes all have counterparts. Λ at an operation whose source is a different sort W = ∀Δ.X_j is the same E with another i. The β cells inside η's index, and nested binders, are already in the prototype. Composite boundaries are terms over P.
   - Closed heads also make η_f available at every f by substitution: `HeadExamples.eta` at σ. The Agda had to build one telescope per f, and every lemma had to quantify over f in every extension of the context.
4. **Side conditions unstable under substitution:**
   - Only with evidence (§2.4).
   - Positivity reads marks, and it is antitone in them: an inv OP needs S `lim`. But it reads only the declared marks of E's own entries, which are in the closed index. It does not read marks induced on Q. So it is stable.
   - Counts are in k, which avoids `SubSideUnstable`.

## 4. Trusted algorithms to add to §5

- The whisker by the generic leg in every dimension (Λ on cells, the comparison).
- The action of a diagram on cells of model morphisms (w's Φ(κ)), with the filler in the index above K₁'s dimension.
- The generators of W ⊗ D^{k+1} at each level (SUB-lift's premises).
- The pasting of descent data along composite faces (DESC₀), with its choices in the index.
- First-order matching of a term against FULL-mark's pattern c(–), and the ι-ending matcher.

## 5. Checks

`rocq/Design/HeadReview.v` (`rocq compile -Q . CaTTExp Design/HeadReview.v` after the prototype; it is also in `_RocqProject`) has three:
- `gen_d_typed`: the generic operation d_G is formed;
- `gen_d_not_inv`: the record cannot make it inv;
- `body_not_inv`: neither can making lam a lift.

The other items are statements about the record's fields and the judgment's signature, read off `HeadKernel.v`.
