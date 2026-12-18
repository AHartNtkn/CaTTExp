# Does the kernel reflect CaTT's design aesthetic? (ledger S79)

*Thread "Audit the kernel against CaTT's aesthetic", 2026-12-17. Anthony: "does the current kernel design *really* reflect the design aesthetics of CaTT?" Spec at main @ c29b031.*

Markers: **[checked]** (read off the spec or the Agda source, file named), **[sketch]** (argument given here, not independently checked), **[conj]**.

Earlier audits asked different questions: `design-preference-audit.md` (2026-12-14) checked the design against Anthony's stated preferences, and `primitive-audit.md` (S78) asked which primitives standard definitions replace. This note asks what CaTT's aesthetic *is*, as a short list of structural invariants that the published variants keep, and checks each kernel construct against that list.

## 0. Answer

**Partly.** The coherence fragment (chapters 1 and 2, operation heads, DES) is CaTT-shaped, and L's side condition is a faithful generalisation of Finster–Mimram's, not a departure (§2.1). Everything added for the content of 𝒦 (binders, the mark machinery beyond the variable marks, chapter 8, DESC, the h-level closure list) is not. Some of that is unavoidable: CaTT is a theory of *all* weak ω-categories and has no content, and this project wants the internal language of one particular object. So "CaTT's aesthetic" can only mean CaTT's *method*: invariants I1–I5 below. Measured that way, there is one concrete break that can be repaired, and the repair also removes a large open workload:

- **The binding formers (BREP, FULL, SUB) are open terms.** Their telescopes and bodies live in the surrounding scope, and substitution goes inside them. CaTT's coh is the opposite: its data (Δ, A) are closed, and substitution touches only σ. That one difference is why the binder kernel needs `BinderLaws` proofs per former, which have taken staged work across several threads and are still open with source extensions (S52(b1′), S64(c⁗)(ii″), §3.1). **Closed binders**, written like coh as a former with closed data applied to a substitution (∀_{P;Δ;Φ}[ρ], with P an explicit parameter context and ρ : P), are literally instances of `Binder.Heads`, whose `head-laws` already derives `BinderLaws` for any former with closed data (§3). The cost is that "close, then substitute" and "substitute, then close" can give different syntax. As in CaTT, the two are related by cells, not by an identity (§3.3).

The other misfits (§2) are already on the ledger, with owners. This note gives them one common criterion, so it is easier to judge whether a proposed fix brings the kernel closer to CaTT or further from it.

## 1. What CaTT's aesthetic consists of

Read off Finster–Mimram ("A type-theoretical definition of weak ω-categories", LICS 2017), Benjamin–Finster–Mimram ("Globular weak ω-categories as models of a type theory"), CaTT_lim (Mikhail, arXiv 2412.13310) and the invertibility work (Benjamin–Markakis, arXiv 2406.12127). Each variant keeps these five invariants:

- **I1. Closed heads.** Every term is a variable or a former with *closed* data applied to a substitution. In coh_{Δ,A}[σ], Δ and A mention nothing outside Δ. Substitution acts on σ alone, so the substitution lemma is a one-liner and needs no per-former laws. CaTT_lim keeps this: lim_Γ[γ] and uni[σ] have closed indices. The project's own Agda states it as the design of `coh` (`Binder/Syntax.agda`: "Γ and A are closed; only σ is in the surrounding scope").
- **I2. Local, decidable side conditions.** A former's admissibility is a decidable predicate on its own closed data. It never looks at the ambient context or at σ (spec §1.4: "This is what makes substitution admissible for every choice of SC").
- **I3. One term judgment over computads.** Contexts are finite computads. The only auxiliary judgment is shape recognition (`⊢ps`), which decides a property of a context and carries no proof data.
- **I4. Syntactic identity only.** No conversion. Two terms that "should" be equal are related by a cell.
- **I5. One generating schema.** There is one rule family (coh), plus admissible meta-operations on syntax (suspension, functorialisation, naturality, opposites). Structure is derived, not listed.

A sixth property, **pure coherence** (every type over a pasting context is either empty or inhabited up to contractible choice, so the theory has no content), is given up on purpose by this project's goal (spec §0.1), and it is not counted against the kernel.

## 2. The kernel against I1–I5

| Construct | I1 | I2 | I3 | I4 | I5 | Verdict |
|---|---|---|---|---|---|---|
| coh with L's side condition (ch. 1–2) | ✓ | ✓ (§2.1) | ✓ | ✓ | ✓ | CaTT-shaped |
| Operation heads, sealed definitions (§1.6) | ✓ | ✓ | ✓ | ✓ | – | CaTT_lim-shaped |
| DES destructors (ch. 3 §3.3) | ✓ (closed heads, `Binder/Des`) | ✓ | ✓ | ✓ | – | ICaTT-shaped |
| Cell marks `inv`, `ps` with (mark) and one (COH) rule | ✓ | ✓ | ✓ (like `⊢ps`: a proof-irrelevant judgment) | ✓ | ✗ (clause list) | close |
| Evidence layer `t inv by e` (§3.7) | ✓ | ✓ | ✗ (a second, proof-carrying judgment) | ✓ | ✗ | misfit, kernel summary §11.3 |
| Schemes with closure only by certificate (§3.9), h-level closure list (§9) | – | ✓ | ✗ (certificates are proof data inside a judgment) | ✓ | ✗ | misfit, S49(h), summary §11.5 |
| BREP, FULL, SUB (ch. 6, 9) | **✗ (§3)** | ✓ (positivity, mark profiles: syntax-directed) | ✓ | ✓ | ✗ for FULL, SUB beside BREP | **repairable break (§3)**; three formers is summary §11.2, Conjecture C |
| Chapter 8 multimap judgment, A1, C1′, (a′) | ✓ in Agda (`Binder.Multimap`: closed head family `mm_{k,Φ,t}`) | ✓ | ✗ (second judgment form) | ✓ | ✗ | misfit, S40 |
| DESC (ch. 9 §9.2) | ✓ (heads over a computed shape, like CaTT_lim) | ✓ | ✓ | ✓ | ✗ (DESC-tr, the marked CF-L clause) | close, summary §11.6 |

### 2.1 L's side condition is a generalisation, not a departure

It can look as if L replaces CaTT's syntactic variable check with evaluation in a strict model (𝔉(Δ)). By Lemma 2.2.1 it does not, in the sense that matters for I2. Both clauses are **support tests**: equality of downward-closed supports, and supports equal to those of ∂^∓τ. The only change is the basis. P's basis is the variables of Δ (the Steiner basis of ν(λΔ)). L's basis is that of the unfolding Θ₁ ⊗ … ⊗ Θₙ, whose elements are tensors of variables. On a single hom the two coincide (`Gray/SingleHom.agda`, E1) **[checked]**. A variable set alone cannot decide L: in Example (a) of §2.3, both layerings use the same variables and have different supports in the tensor basis. So "Var" becomes "supp in the tensor basis", and that is the least change possible. The test still sees only Δ and A, so I2 holds, and the cost is the n⁶ check instead of a set comparison.

## 3. The binder break, and closed binders

### 3.1 The break **[checked]**

In the binder kernel an occurrence is `bnd b y Tel ts` (`Binder/Syntax.agda`). For heads, Tel is closed. For BREP it is not. Λ's body c, the weight W and the cone data θ are written into Tel as *tag entries* over Γ, Δ (`Binder/Brep.agda`, "How bodies are passed"), and the side condition reads them back and type-checks them. Substitution therefore goes into Tel, and every former must prove that its side condition, argument telescope and result type commute with that substitution (`Binder/Laws.agda`, `BinderLaws`: `side-stable`, `args-stable`, `res-stable`, `res-sc`). For BREP this is S52(b1′). It is proved in eight stages for `cohSig` (`Binder/BrepCohLaws`, 2026-12-17), and it is still open with source extensions: side stability must be redone for the μ, list and cotensor checks, and args stability "is open even for lims … proof or counterexample open" (S52 row). SUB's BinderLaws and TermStable are open (S64(c⁗)(ii″)). The uni_y defect found on 2026-12-16 has the same source: a free variable of Δ was read as an entry of the generic context, because Δ's parameters were implicit (`brep-type-preservation.md`, "Step 1: status", S52(b4)(i)).

None of this work exists in CaTT, because coh's data are closed.

### 3.2 Closed binders **[sketch]**

Write every binding former like coh. The former is indexed by closed data, and the surrounding scope enters only through a substitution:

```
∀_{P; β; Φ}[ρ]        π_{P; β; Φ; g}[ρ, σ]        Λ_{P; β; Φ; W; c}[ρ]        (and likewise β, η, cone, Full, Sub, …)
```

Here P is an explicit **parameter context**, and β = X₁ … X_m. Δ, Φ, W and c are over P (and the bound part). All of this is closed. The argument ρ : P supplies the parameters from the surrounding context. The side conditions (positivity of Δ, the target condition on Φ, c : Φ(W) over P, Δ, the mark profile of SUB) are decided once, on closed data, exactly as coh's is.

Every closed binder is an instance of `Binder.Heads`. A head there is `bnd h y Θ σ` with closed index Θ, and `head-laws` derives `BinderLaws` from `HeadAt b`, which says the index, arity and type are closed wherever the side condition holds (`Binder/Heads.agda`; HeadOK gives presupposition by `head-presup`). For closed BREP, the index is P ⧺ Δ ⧺ tags, the arity is P followed by the model σ where the former takes one, and the result type is built from closed data and the argument variables. It is closed as soon as the former's output only mentions its index and arguments, which is the scoping fact `res-sc` already asks for. So:

- **S52(b1′) and S64(c⁗)(ii″) become instances of `head-laws`**, for every source extension at once, because σ never meets the side condition.
- **S52(b4)(i) cannot occur**, because Δ's parameters are P, which is explicit, and uni_y's generic context is P ⧺ Δ ⧺ … by construction.
- **SUB's premise reads the marks of P's entries.** Today it reads the marks of the ambient Γ through the generic point (S64(c⁗)). Marks travel with P, since a substitution must preserve marks.

The open-binder form is recovered by **closure** (λ-lifting): an open occurrence in Γ becomes the closed former at P := the closure of its free variables in Γ, with ρ the inclusion. This is what `Binder.Close` and `HonestHeads.open-cl` already do for heads.

### 3.3 What it costs

Close-then-substitute and substitute-then-close can differ as syntax. Take an open ∀ whose Δ mentions f : A → B. Its closure has P = (A, B, f). Substituting B := A, f := g gives ∀_{P;…}[A, A, g], but closing the substituted term gives P′ = (A, g : A → A) and ∀_{P′;…}[A, g]. With open binders these are the same term. With closed binders they are two terms.

This is exactly CaTT's situation with coh over different pasting contexts, and the CaTT answer is a cell. Both objects are ∀ of the same Φ-cones, so Λ of each one's legs, into the other, gives comparison maps, and β, η make them invertible **[conj; the expected proof is the Yoneda argument by Λ, π, β, η, with a parameter-substitution lemma for the side condition]**. At the surface, the elaborator closes terms canonically (abstract each maximal bound-free subterm, one parameter per occurrence, then close under dependencies). On the substitutions that actually occur (injective on the abstracted subterms) the two orders then agree as syntax. Where they don't, the elaborator inserts the comparison cell, like any other coherence insertion (spec §0.5).

What does not change: positivity, the cone rule, BREP's higher clauses, the head-free premise of coh (S69, closed binders are formers like any other), and what is derivable, up to the comparison cells above.

### 3.4 Agda: closed binders for any binder kernel **[checked]**

`src/CaTTExp/Binder/Lift.agda` turns **any** binder signature 𝕊 into a closed-binder signature `liftSig` with formers (b , p) (since 2026-12-18 (b , p , m), m declared targets, §3.5). An occurrence is `bnd (b , p) y (P ⧺ Δ′) (ρ ++ ts)`, with the index closed. b's own interface is read on the reopened telescope, with P's entries as the variables `var 0 … var (p − 1)` and nested closed binders turned back into open ones (`unclose`). b's argument telescope and result type are closed again (`lift`): a nested binder in them becomes a closed occurrence over a prefix of P (originally all of P; since 2026-12-18 the shortest prefix its telescope needs, see "Minimal re-closure" in §3.5). Every former of `liftSig` is a head in the sense of `Binder.Heads`, so **`liftSig-laws : BinderLaws` holds for every 𝕊, with no hypothesis on 𝕊's interface**. (Constants keep their types only when those are binder-free, as in every signature of the development. A constant with a binder in its type would get type ⋆ in `liftSig`; the laws are unaffected.) This is `head-laws` applied to `closed-head`.

What is by construction and what is not:
- The closedness of the arity and the type is a Boolean conjunct of the closed side condition. So the laws hold by construction, which is the point: closed data leave substitution nothing to prove.
- `lift` is partial. A nested binder in b's outputs whose telescope mentions anything other than P and its own entries (b's arguments, or the entries of an enclosing nested binder) is not handled, and neither is a free variable ≥ p or a coh with a binder in its data (excluded anyway by S69). In those cases the side condition fails. Handling the first case needs parameters drawn from the arguments too. None of BREP's outputs in the examples needs this.
- Whether the closed side condition still accepts the intended terms is not by construction. `src/CaTTExp/Binder/LiftExamples.agda` checks it with the certified checker of `liftSig` over BREP's signature, all by `refl`:
  - ℕ, zero and suc (p = 0) have their types, and β at a model, closed over its context (p = 3), has exactly the open term's type after `unclose`;
  - with a parameter source over Γ = (A : ⋆), the closed ℕ_A := ∀(X, g : A → X).X and Λg : A → ℕ_A are typed, and the ∀ that `lift` builds in Λ's type is syntactically the closed ℕ_A. β at the model (B, h) with p = 3 has the open term's type after `unclose`;
  - substitution A := ⊤ changes only the parameter argument, the substituted terms are typed at the substituted types, and `unclose` of the substituted closed term is exactly the substituted open term (here close-then-substitute and substitute-then-close agree after unclosing);
  - three negatives are rejected: an index with a free variable (by the closedness conjunct); a closed index whose reopened telescope is not positive (by BREP's own side condition through `reopen`, the only conjunct that fails there); and a body of the wrong type (by telescope well-formedness, in both forms).

Independent honesty review (2026-12-17): pass with nits. The nits (the reason the wrong-body negative is rejected, a header slip, the constant-type default, a comment on `lift`'s depth, and the partiality statement) were fixed as above.

The closure translation in general (item (b) below) is not formalised. The comparison cell (item (c)) is formalised on one instance (§3.5, "The comparison cells in Agda").

### 3.5 The comparison cell: an obstruction in `Lift`, and the repair (explicit targets)

**The obstruction [ΓAB fact checked; general argument argued].** In `Lift`, a closed former's output type is b's open output *re-closed over the occurrence's own parameter context* (`lift`). So the ∀ in the type of Λ_{P;…} is ∀ closed over Λ's P. Consequently a closed ∀ over a smaller parameter context gets maps from Λ only for weights over that smaller context. Until minimal re-closure (2026-12-18, below), `LiftExamples` checked this over ΓAB = (A, B : ⋆): Λ g closed over (A, B) had type A → ℕ_{(A,B)}, whose ∀ is syntactically different from ℕ_A closed over (A), though both unclose to the same open ∀. With minimal re-closure that particular case now gives A → ℕ_A, but the general argument below (P and Q unrelated) still applies, as the close-then-substitute instance in "The comparison cells in Agda" shows (Sc ≠ S′c). In general, close-then-substitute gives A := ∀_{P;Δ;Φ}[τ], and substitute-then-close gives B := ∀_{Q;Δ[τ];Φ[τ]}[id_Q], with τ from P into Q. Λ gives A → B (weight A, body π_A at the generic model of Δ[τ]), but not B → A: that needs Λ into A with a weight over Q, and P and Q are unrelated in any closed index. So, as built, the closed system is not known to recover the open one's universal property. Λ, the only former into a closed ∀, gives no B → A, so no derivation of §3.3's comparison cell is known from these rules (this rules out the Λ route, not every conceivable derivation).

**The repair [sketch]: formers carry their target, as coh carries its type.** Let every BREP former other than ∀ name the ∀ it is about in its own index, as a nested closed occurrence T. Examples are Λ_{Q; T; W; c}[υ] : W → T and π_{Q; T; g}[υ, σ]. The side condition checks that `unclose`(T), read over Q, is the open ∀ whose telescope Δ′ the former is about. The output type uses T as given, not a re-closure. The former is still a head (index Q ⧺ T ⧺ W ⧺ c is closed, and the output mentions only it and the arguments), so `head-laws` still applies. Now the universal property of any closed ∀-term T is available at every weight over any context where T lives, with bodies over that context and unclose(T)'s telescope. That is exactly the open rule.

**Then the comparison follows [sketch, at Φ = pt].** If unclose(A) = unclose(B) (for close-then-substitute against substitute-then-close, this is the `unclose` commuting with substitution that `LiftExamples` checks on the parameter example; the general lemma `uTm (t[σ]) = (uTm t)[uSub σ]` is proved in `Binder/LiftSubst`, 2026-12-18), then
- f := Λ_{target B}(π_A at the generic model) : A → B and g := Λ_{target A}(π_B at the generic model) : B → A;
- f ; g ⇒ id_A is η⁻¹ : f ; g ⇒ Λ_A(π_A ∘ (f ; g)), then Λ_A on the cell π_A ∘ g ∘ f ⇒ π_B ∘ f ⇒ π_A (β for g, then β for f, at the generic model), then η : Λ_A(π_A) ⇒ id_A. Each step is `inv` (β, η have inverse formers, and Λ of an invertible cell is invertible, LAM-inv), so f ; g ≅ id_A. g ; f ≅ id_B is symmetric.

This is the same argument that makes ∀ unique up to isomorphism. For general Φ it needs β and η at general Θ, which BREP itself has only for Θ of dimension ≤ 1 (S52(b2′)).

**In Agda [checked], 2026-12-18.** (This paragraph describes the first version of declared targets, where a target named a whole occurrence; it was generalised to declared heads the same day, see "The comparison cells in Agda" below. The examples here are special cases of heads.) `Lift` now has declared targets: the former is (b , p , m), and the m index entries after P say, in order, how the nested occurrences of b's result type are written. A tag entry t →_A t, with t a closed occurrence over P, says "this occurrence is t", and is accepted only if t reopens to that occurrence. An entry of type ⋆ says "close it again" (over P then; minimally since 2026-12-18). Argument telescopes are always closed again. Formers are still heads, so `liftSig-laws` is unchanged. Unlike coh's type, a declaration is not forced (unused targets are accepted, and only a tag entry's source is read), so closed syntax is not canonical; `unclose` forgets the targets. The positional form is needed because a weight and a target can have the same open form: in f : A → B below, both are the open ℕ_A. `LiftExamples` checks the following:
- Over (A, B), Λ g declaring ℕ_A has type A → ℕ_A, with exactly ℕ_A closed over (A). The obstruction case now reaches ℕ_A from an occurrence with a larger parameter context, and unclosing it gives the same open Λ.
- A target that mentions the target entry itself is rejected (by the telescope premise, since the index is ill-formed; the `refsOK` check, which forbids targets that mention entries other than P and a telescope that mentions targets, has no negative example of its own).
- The two comparison maps f : ℕ_A → ℕ_{(A,B)} and g : ℕ_{(A,B)} → ℕ_A are typed, as Λ of the other one's leg at the generic model.

The invertibility cells were built on 2026-12-18 (below, "The comparison cells in Agda").

Independent honesty review (2026-12-18): pass with nits (the reason the bad-target negative fails, tag form not checked, unused targets accepted, a stale header), addressed in comments and above.

**The comparison cells in Agda [checked], 2026-12-18 (thread CLB).**
- *Declared heads.* A declared target now names a *head*: a closed index with its parameter arguments. The next nested occurrence of the output, with its own former, selector and own arguments, is written with that head (`retarget` in `Lift`), and is accepted only if the result reopens to the occurrence. This was needed because β_g's output g ; π^A_σ ⇒ π^B_σ contains legs at β's own argument σ. σ is not an entry of the index, so the whole occurrence π^A_σ cannot be declared. Its head can: the closed ℕ_A with parameter A. The earlier examples are special cases (an occurrence with no own arguments and the declared target's former) and still check.
- *`unclose` commutes with substitution* (`Binder/LiftSubst`, for every binder signature): `uTm (t [ σ ]) ≡ (uTm t) [ uSub σ ]` for any raw t and any locally closed σ (`uTm-sub′`, the hypothesis on the closed side; `uTm` preserves local closure). Local closure is needed: substitution passes under a binder without a shift, while `unclose` moves the parameter arguments under the former's binder with one.
- *The composites* (`Binder/LiftCompositeExamples`; first on the ΓAB pair, PR 1125, then, after minimal re-closure below, on a genuine instance). Over (A, B) let S := ∀(X, g : A → X, k : B → X).X, closed minimally over (A, B), and substitute B := A. Close-then-substitute gives Sc := S_{(A,B)}[A, A]; substitute-then-close gives S′c := ∀(X, g k : A → X).X closed over (A). Agda checks that these are exactly the two orders (`closeIn` then `[ A, A ]`, and `[ B := A ]` then `closeIn`), that they are different closed terms, and that they unclose to the same open ∀. The comparison maps f := Λ_{S′c}(π^{Sc}) : Sc → S′c and g := Λ_{Sc}(π^{S′c}) are typed. So are the cells f ; g ⇒ id_{Sc} and id ⇒ f ; g, and g ; f ⇒ id_{S′c} and id ⇒ g ; f, each η⁻ ∗ Λ(α) ∗ η with α the body cell (f;g);π ⇒ f;(g;π) ⇒ f;π′ ⇒ π ⇒ id;π (associator, f ◃ β_g, β_f, left unitor⁻) or its reverse. Unclosed, each closed composite is exactly the open composite on the open ∀, which BREP types.
- *Minimal re-closure* (finding of item (d), 2026-12-18). `lift` used to close a nested occurrence again over all of the former's parameter context P. Closing FULL's examples showed this is inconsistent: a context entry's type is closed over its own prefix, while the same term inside an index was closed over all of P, so ⟨p ; ι⟩ over Γp = (Y, p : ⊤ → Inv(Y)) failed the telescope premise (p's type said Inv(Y) over (Y), the index said Inv(Y) over (Y, p)). Now a nested occurrence is closed over the shortest prefix of P that contains its telescope's free variables, which makes the closed form of an occurrence the same wherever it is closed. `liftSig-laws` is unaffected (closedness is still a conjunct of the side condition). One consequence: the ΓAB pair of §3.5 (ℕ_A over (A) against the same ∀ over (A, B)) no longer arises by re-closure, only by an explicit declaration. That is why the composites were moved to the substitution instance above, which is the situation §3.3 is about. The general obstruction argument (P and Q unrelated) is unchanged.
- *Independent honesty review (2026-12-18): pass with nits* (stale statements in §3.4, §3.5 and in `LiftExamples`, a header slip in `LiftSubst`, the open composite's context left implicit), all fixed. The reviewer also confirmed by a counterexample that the local-closure hypothesis of `LiftSubst` is needed.
- *What "≅" means here.* The cells go both ways, and each is a vertical composite of cells that come in inverse pairs: η/η⁻ and β/β⁻ (BREP gives them as pairs and does not encode the inverse laws), CaTT coherences, and Λ on a body cell built from these. Two things are not checked: that the two composites are mutually inverse as 3-cells, and an `inv` mark on them. The binder-level mark judgments have no mark for coherence composites (`LamInvMarkExamples`, lamC-*), so the mark statement belongs with the integrated kernel's mark judgment (§4, item 4).

Fixed on the way: `unclose` put a nested occurrence's parameter arguments into its telescope without shifting their bound variables (`openAt` now applies `shSub 0`, as `opTm` does under a binder). It mattered only for a nested occurrence whose arguments mention an enclosing binder, which no example before the targets had.

### 3.6 Closed FULL and SUB **[checked]** (item (d), 2026-12-18)

`Lift` is generic, so closed FULL and SUB are `liftSig` of their signatures; what needs checking is that the closed side conditions accept the intended terms. `Binder/LiftClose` closes open syntax: each top-level occurrence over the shortest prefix of the context its telescope needs, contexts entry by entry. It also reads the open kernel's mark judgment and coherence side condition through `unclose` (`markᶜ`, `sideᶜ`). `Binder/LiftFullExamples` and `Binder/LiftSubExamples` take the example suites of `FullExamples` (BREP + FULL, mark judgment (MARK) + (FULL-mark) + head marks) and `SubOnlyExamples` (CaTT + SUB under MarksBG with SUB's former marks and term hook). For each term they close it, and check by `refl` that unclose gives back the open term and that the closed type, unclosed, is the open type. Positive cases are accepted in closed form and negative cases rejected in both forms. Covered: Inv(Y), ι, ⟨ι⟩, ε, ε⁻, η, η⁻, ι full on cells, premises that read Γ's marks, an object mark, FULL's negatives; Core(L), Loc(L), ⟨g⟩ and the rejected ⟨h⟩, a non-canonical premise entry, η, θ ▹ ι, the level count, the inverse laws, the (higher) clause on cells with its accepted and rejected cases, level-2 components, and the side condition's rejections. FULL's and SUB's mk premise entries are nested closed occurrences inside intro's index, and the premises are judged on them by the closed checker's argument rule.

Not given: a mark judgment stated natively on closed syntax. The one used is the open kernel's, applied to unclosed terms. Its stability under substitution should follow from the open one's and `uTm-sub`, but that is not assembled here.

## 4. Follow-up work (ledger S79; owned by the thread "Finish closed binders for BREP, FULL and SUB" (CLB) since 2026-12-18)

1. **(a) Closed BREP in Agda: done 2026-12-17 (§3.4)**, generically for every binder signature, with BREP examples. Independent review passed with nits, fixed. Open within (a): `lift` for nested binders whose telescopes mention the former's arguments.
2. **(a′) Explicit targets: done 2026-12-18 (§3.5, end).** Positional declared targets in `Lift`. The ΓAB case is reached, and the comparison maps f, g are typed.
3. **(b) The closure translation.** Show that an open BREP derivation in Γ maps to a closed one with ρ the inclusion, at the same type, and back. This is the BREP analogue of `HonestHeads.op-intro`/`op-inv`.
4. **(c) The comparison cell.** With re-closed targets, Λ gives no B → A, so no derivation is known (§3.5; the ΓAB syntactic fact is checked, the general argument argued). With explicit targets: argued at Φ = pt (§3.5). **Done in Agda on one close-then-substitute instance, 2026-12-18 (CLB)**: declared heads, the four composite cells, minimal re-closure, and the general lemma that `unclose` commutes with substitution (§3.5, "The comparison cells in Agda"). Still open: (c′) the comparison uniformly, for every pair close-then-substitute / substitute-then-close; (c″) the inverse laws and `inv` marks of the composites, which need BREP's inverse laws and a binder-level mark for coherence composites.
5. **(d) FULL and SUB: done in Agda on their example suites, 2026-12-18 (CLB)** (§3.6).
6. **(e) `lift` for nested binders whose telescopes mention the former's arguments** (§3.4, partiality).

If (a)–(c) go through, the binder chapters move to the closed form, and the open-binder `BinderLaws` items S52(b1′) and S64(c⁗)(ii″) close as consequences of `head-laws`. The other misfits in §2 stay with their current owners (S40, S49(h), §3.7's saturation, Conjecture C).
