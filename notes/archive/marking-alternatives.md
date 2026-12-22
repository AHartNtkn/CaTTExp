# Alternatives to the marking system (S17): archived sections

**Archived 2026-12-22.** Sections moved out of the live note [`../marking-alternatives.md`](../marking-alternatives.md), with their old numbers. Reason: these compare the marking systems we did not choose; the outcome and reasons are in `design-decisions.md` §18 and in §6 here.

## 4. The candidates

Each subsection gives the description, then what is derivable, decidability, fit with standard 5, how `ord`/(COH-ord) and `ps*` fit, and user cost.

### 4.1 (d) Proof-irrelevant judgments (current)

*Description.* As in §1.
- **Derivable.** Exactly the inductive closure of the rules: unsaturated (§3.1). With (DES-inv) the inverse gap is closed.
- **Decidable.** Yes, syntax-directed. Theorem 3.3 says this is only possible because it is unsaturated.
- **Standard 5.** Matches the inductive judgments of published variants (`⊢ps`, ICaTT's invertibility criterion as a side condition) and the marked computads of Benjamin–Champin–Markakis (arXiv 2606.30254), where marking is a designated set of generators. In BCM the marked cells are generated inductively from marked generators and the unit constructors `lunit`, `runit` (§3.2 there). That is the same shape as our judgment: marked by generation, not by any data a cell may have.
- **ord, ps\*.** `ord` and `grpd_k` are marks on object variables, and (COH-ord) changes the side condition (§4.5). `ps*` is a recursive judgment.
- **User cost.** One mark per declared pseudo structure cell (spec Q3.1, M1). An equivalence given by data cannot be used where `inv` is needed at all.

### 4.2 (a1) An equation-free invertibility type (ICaTT minus its equations)

*Description.* A type former `Inv(t)` for each arrow t, with evidence terms: variables, `inv(t, s, s′, l, r, e_l, e_r)` (inv-intro), `can(coh[γ], {e_x})`, and destructors `linv(e)`, `rinv(e)`, `lunit(e)`, `runit(e)`, `ilunit(e)`, `irunit(e)`. No β, η, can or rec equations (standard 5). Over L, every propagation rule with an `inv` premise becomes an evidence former: can over L's top generators, and factor formers for (INV-fac), (INV-obj), (PS-fac) and (OBJ-k). `ps` needs its own type `Ps(t)`.

- **Derivable.** Everything (d) derives, after erasing evidence. Plus inv-intro: x in Γ₁ and the naturality cell in Γ₂ get evidence.
  - Conversely, erasing evidence maps every (a1) typing to a (d) typing, *except* inv-intro.
  - (a1) also *loses* something. Two derivations of the same invertibility give two different terms linv(e₁), linv(e₂). These are connected only by a cell, where (d) has one term t⁻ˡ.
  - Without β, `linv(inv(t, s, …))` is not s. The inverse a user supplied is forgotten as soon as it is packaged, and every use needs a transport cell from s.
- **Decidable.** Yes: evidence is explicit, and checking is syntax-directed.
- **Standard 5.** A type former with intro and elim rules, as in ICaTT (published). Acceptable once the equations are removed.
- **ord, ps\*.** `ord` cannot be evidence (E13): it changes which cohs exist. It stays a mark on object variables, as in (d). `ps*` becomes a recursive evidence type, or a type `Ps(t)` together with Ps evidence on the boundaries.
  - **Ps-intro by data needs a binder.** `ps` quantifies over every cell y composed before t, so evidence that t is pseudo by data is a term in an extended context (a generic y), like ICaTT's rec (§6.1).
- **User cost.** Every use of an invertible cell carries its evidence term. A surface can infer evidence wherever (d) would derive the judgment, which reduces the cost to (d)'s except where inv-intro is used.

### 4.3 (a2) Marked arrow types

*Description.* Arrow types carry the mark: `u ≅_A v`, `u →^ps_A v`. A marked declaration is a variable of a marked type, which is the most direct reading of BCM's marked generators. `ps*` falls out for free: a cell is `ps*` when every arrow in its type is ps-marked, because the boundaries' types are part of the type.

**The obstruction [proved].** In CaTT a term has a unique type, read off syntactically: x has its declared type, and coh_{Γ,A}[γ] has A[γ]. Take Γ = (a, b)(x : a → b) and the unary composite c = coh_{Γ, a → b}[x]. Substitute x ↦ t with t : a ≅ b invertible. The problem already appears at the substitution itself, since t has type a ≅ b and x has type a → b. And c[γ] has type a → b (unmarked) but is invertible. Three ways out, each costly:
1. *Subsumption* `u ≅ v ≤ u → v`, needed for the substitution itself, together with a rule that upgrades the type of c[γ]. That is subtyping, which no published CaTT variant has (standard 5). The type of a term is then no longer A[γ], so the substitution lemma has to be reproved for a non-structural typing rule.
2. *Annotations everywhere*: variables declared at marked and unmarked types, and coh_{Γ, a ≅ b} as well as coh_{Γ, a → b}. Two distinct raw terms for the same composite, connected only by a cell. A 3-cell between composites then depends on which annotation was chosen.
3. *The marked type is only a lower bound* and a separate judgment finds the rest. That is (d) with a cache.

- **Derivable.** No more than (d) (or (a1), if inv-intro is added as an intro rule for `≅`).
- **Decidable.** Yes under (1) and (2).
- **ord.** Not expressible as a type mark (E13); it stays an object mark.
- **User cost.** Same as (d) at declarations. Under (2), extra transport cells between differently annotated composites.

### 4.4 (b) Complicial / thin-cell marking

*Description.* Following Verity's complicial sets (Riehl, *Complicial sets, an overture*, arXiv 1610.06801; Ozornova–Rovelli, arXiv 2007.01235), cells are simplices and some are *thin* (marked). Thin simplices witness composition, so coherence itself is a marking. Fibrancy is a lifting property against complicial horn extensions and thinness extensions. *Saturated* complicial sets also lift against saturation extensions, and the r-equivalences then satisfy 2-out-of-6 (Ozornova–Rovelli Def. 1.6 and §1.1). Saturated N-complicial sets model (∞, N)-categories (Thm. 1.7 there).

- **What it would change.** Coherences would not be `coh` terms but marked horn fillers, and the propagation rules would be the thinness extensions. That replaces CaTT's core (globular pasting schemes and the single `coh` rule) with a simplicial core. It is a different kernel, not a different marking.
  - No CaTT-style type theory for complicial sets is published. A literature search (2026-11-21) found none.
  - So it fails standard 5's "rule classes of published CaTT variants".
- **Decidability.** The saturated marking is closed under 2-out-of-6, which contains inv-intro. As a judgment on a syntax of this kind it would meet the analogue of Theorem 3.3 **[conj]**. The theorem is proved for this kernel's raw terms. The same monoid reduction is expected to go through for finitely presented marked simplicial sets, but that was not checked. Unsaturated thinness is decidable, but it is the analogue of (d), not something new.
- **What it confirms.**
  - The complicial picture separates *thinness* (coherence) from *saturation* (equivalences are thin). Our (COH-inv) is the first, and §3.1 is exactly a failure of the second.
  - Saturation is a fibrancy (lifting) condition there, never a decidable syntactic one. That matches Theorem 3.3.
- **ord, ps\*.** No counterpart for `ord`. "Strict inside an object" is uniqueness of thin fillers in complicial terms, not a mark. `ps` would be thinness of the cylinder simplices of a Gray product. Ozornova–Rovelli–Verity use Verity's tensor ⊗ (with a pretensor ⊠ in the background); whether lax and pseudo versions differ only in marking was not checked from the source here.
- **User cost.** A new core, with every construction rewritten simplicially.

### 4.5 (c) Modes, one per strictness level

*Description.* Each object (or hom) has a mode, for example lax, ordinary, or k-groupoidal. Rules depend on the modes involved, and adjunctions between modes give change-of-mode operations, as in multimodal type theory (Gratzer–Kavvos–Nuyts–Birkedal, arXiv 2011.15021).

- **Object marks are already modes.** `grpd_k` says "C lies in Cat_{k−1}". `ord` with (COH-ord) changes the coh rule for heads whose objects are `ord` (E13 forces this). Substitutions must send an object of a given mode to one of the same mode. That is a mode discipline in all but name, and the open question about heads mixing `ord` and non-`ord` objects (E15) is the usual question of how modes interact.
- **Cell marks cannot be modes on objects or 1-cells [proved].** Pseudo-ness of a transformation is not determined by its objects and functors.
  - Let C be a 2-category with an arrow p : c → d and a non-invertible 2-cell ε : p ⇒ p. Let F : D¹ → C pick p.
  - The lax transformations F ⇒ F with identity components and naturality cell 1_p, respectively ε, have the same source, target, domain and codomain. The first is pseudo, the second is not.
  - So a mode carried by objects or 1-cells cannot express `ps`. A mode on the hom or on the 2-cell's arrow type is possible, but it is (a2) (§4.3) or R10's option C (two kinds of 2-cell), already judged heavier and subsumed by marks.
- **MTT itself is excluded.** Its modal types have β/η rules (standard 5). Change-of-mode functors would be object formers (reflections τ_k, the reflection onto ordinary ω-categories): free objects, not marks.
- **Verdict.** Modes describe the object-level part of the current system exactly, and nothing more.

### 4.6 Already compared elsewhere

- **Separate kernels for lax and pseudo** (spec §0.4): rejected by principle 0.4.
- **Two kinds of 2-cell** (R10): subsumed, and §4.5 shows it is what "modes for cells" would be.
- **Full ICaTT with β/η**: excluded by standard 5.
- **Inverse data as declared hypotheses** (`archive/design-decisions.md` §1.4(c) style: declare y, l, r as variables instead of marking x). No kernel change. It is weaker than (a1): in Γ₂ the naturality cell at x stays non-invertible, because propagation rules read marks and not hypotheses.

## 5. Worked examples across the options

### 5.1 The examples

| # | Example | (d) current | (d) + DES-inv | (a1) Inv evidence | (a2) marked types | (b) complicial | (c) modes |
|---|---|---|---|---|---|---|---|
| W1 | Pseudo naturality of α marked ps (spec Ex. 3.3(a)) | 1 mark | same | 1 evidence variable | 1 marked type | thin cylinder simplex | not expressible per cell |
| W2 | x in Γ₁ (equivalence by data) is invertible | **not derivable** | **not derivable** | `inv(x, y, y, l, r, e_l, e_r)` | not derivable without inv-intro | in the saturated form | n/a |
| W3 | Naturality of lax β at x in Γ₂ | **not derivable** | **not derivable** | `can` with the W2 evidence | as W2 | as W2 | n/a |
| W4 | t⁻ˡ is invertible | **not derivable** | rule | inv-intro with t | rule | 2-out-of-6 | n/a |
| W5 | c[x ↦ t] for c = coh_{x : a→b, a→b}[x] and invertible t | inv by (OP-inv) | same | `can` | type a → b, needs subsumption or a second term | thin filler | n/a |
| W6 | Directed EH inside an `ord` object (spec §3.6 Ex. (a)) | (ORD) via (COH-ord) | same | same (object mark) | same (object mark) | no counterpart | the mode of C |
| W7 | Ring object, `grpd_1` (spec Ex. 3.3(d)) | 1 object mark | same | 1 object mark (or evidence per witness) | object mark | 1-trivial marking | the mode of R |
| W8 | Pseudo modification between strong transformations | `ps*` on every higher cell | same | Ps evidence on cell and boundaries | automatic from the type | thinness on each cell | not expressible |

### 5.2 Summary comparison

| | (d)+DES-inv | (d)+DES-inv + evidence layer (§6) | (a1) alone | (a2) | (b) | (c) |
|---|---|---|---|---|---|---|
| Saturated (W2, W3) | no | **yes** | yes | no | only if undecidable | n/a |
| Decidable | yes | yes | yes | yes | saturated: no by the analogue of Thm 3.3 [conj] | n/a |
| Unique inverse per cell | yes | yes for derived marks; evidence-indexed for data | no | yes | n/a | n/a |
| Published rule classes (std 5) | yes | yes (ICaTT formers, no equations) | yes | needs subtyping | no | MTT needs β/η |
| `ord` | object mark, side condition | same | same | same | none | is a mode |
| `ps*` | recursive judgment | same | recursive evidence | free from types | thinness | no |
| User cost at the common case | lowest | same as (d); evidence only when using inv-intro | evidence everywhere unless inferred | (d) plus transports | new core | (d) |

## 7. Open items from this note

| Item | Ledger | Status |
|---|---|---|
| (DES-inv) in Agda | E4 (extended) | with E4 |
| Evidence layer: general-dimension inv-intro in Agda, spec text (Ps-by-data closed, §8.2) | S21 | in progress (this thread) |
| Finite certificates in free L-models | S22 | closed: finite certificates are incomplete (§9, r2), and invertibility is not r.e., so no decidably checked certificate language is complete (§10, r3) |
| (INV-clock) checking in Agda, as part of the evidence layer | S21 | in progress (this thread) |
| Mixed `ord` heads as mode interaction | E15 | unchanged owner |

## 11. Follow-up (2026-11-24): is invertibility special at all?

Anthony asked why invertibility is not handled like any other declared infinite tower. The answer is in `mark-schemes.md` (ledger S35). The `inv` mark already is a finite name for a tower. ICaTT's inv-intro (the evidence former `inv` of §6) is the generic intro of the Inv scheme. What is specific to invertibility is closure across shapes and being a property. The evidence layer of §6 becomes the general, proof-relevant form for all schemes.
