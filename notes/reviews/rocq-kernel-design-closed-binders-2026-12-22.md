# Independent reading of the Rocq kernel design: closed formers, declarations and marks

*Thread "Build comparison cells for closed binders" (CCB), 2026-12-22. Ledger S86, port part R0. Reads `notes/archive/rocq-kernel-design.md` and `rocq/Design/HeadKernel.v`, `rocq/Design/HeadExamples.v` at main as of 2026-12-22. No Rocq toolchain was available in this container, so the prototype was read, not run; its `vm_compute` examples are taken as stated.*

## Verdict

**Adopt the design, with one kernel change to the mark judgment (§4 below) and two small prototype fixes.**

- The declaration encoding is sound for the reasons the design gives. It is cleaner than `LiftPD`.
- The composite example is exactly β ∗ β⁻″.
- Both counterexamples from the stored-outputs analysis are ruled out by construction.
- Marks read at the occurrence are sound and stable under substitution, provided the mark judgment is monotone.
- One defect concerns completeness, not soundness, and it answers question 3 negatively as the design stands. FULL's and SUB's mark hooks read the syntax of a composite that mixes a bound variable with an ambient ι. Combined with a rule that has alternative mark premises, such as (INV-fac), this gives an open derivation with no counterpart that uses declarations (§4, argued). The fix is a kernel change: hook tests at a parameter read the parameter's argument. Without the fix, the conjecture in design §3 (R11) is false.
- Note §11's phrase "or equivalently a monotone formula in the marks of the arguments" is wrong for the same reason. It is corrected in the verification note.

## 1. Is `composite_accepted` the same example? Yes.

The original example is `Binder/LiftNestedExamples`, read with audit §3.4.1. Over (A : ⋆):

- S := ∀(X, x : A → X).X and U_X := ∀(Y, y : X → Y).Y;
- g := Λ_{U_X}(x ; y) and c := g ; π^{U_X}_{(X, id_X)};
- β_S(c) is taken at the model (S, Λ_S(c));
- β⁻″ is β⁻ for Λ_{S″}(c″) at (S, S, Λ_S(c)), with S″ := ∀(W, X, x : A → X).X and c″ the same body as c with X at entry 1.

The prototype has the same pieces entry for entry:

| Original | Prototype |
|---|---|
| U_X | `U x`, the declaration `u_sig` (one parameter, sort Y, y : X → Y) at x |
| g = Λ_{U_X}(x ; y) | `into_u a x m`: one `lam 3 1 1` index with P = (A, X, m : A → X), υ = (X), W = A and body m ; y |
| c | `c1` = `through_u (var 0) (var 1) (var 2)` over `s_sig` = (A, X, x) |
| c″ | `c2` = `through_u (var 0) (var 2) (var 3)` over `t_sig` = (A, W, X, x) |
| β, β″ | `beta1` at `model1` = (A, S, Λ_S c), `beta2` at `model2` = (A, S, S, Λ_S c) |
| the middle cell c[S, Λ_S(c)] | `middle`, with `bodies_meet`: c1[model1] = c2[model2] |

There is one difference: β⁻″ is (DES)'s left inverse of β″, which is `inv` because `beta` has empty lifts, instead of BREP's β⁻ former. That changes nothing about the meeting.

**Why it meets now.** In `Lift`, the nested U_X had to be closed over the enclosing scope, which is (A, X) in c and (A, W, X) in c″. The reason was that a declared target could mention only the former's parameters. Here the nested ∀ is the head `all` of `u_sig` applied to X, and Λ into it is one index with P = (A, X, m) applied to (A, X, x). Head arguments may be any terms, including bound variables of the enclosing model. So both bodies contain literally the same nested heads, and substitution moves only arguments. This is the freedom the stored-outputs translation response used: a general (P, ρ) for each occurrence. Here the kernel admits it directly.

## 2. The stored-outputs counterexamples do not arise

- **§1 of the analysis (map β, a projection out of U₁ where U₂ is needed).** This came from generating heads in outputs over the shortest supporting prefix. Here every head in a result type comes from the former's own index, at a substitution:
  - `beta`'s result uses `lam`'s own index at the identity, and E's `leg` at `model P q v E`;
  - the leg's source is therefore ∀_E[υ] = U, literally.

  So nothing is chosen and nothing can disagree.
- **§3 of the analysis (an erasure-only declaration of the middle object).** No object in a result is declared separately: the middle object of β's composite *is* ∀_E[υ]. There is nothing to declare wrongly.
- **`LiftPD`'s guard.** That guard type-checks the generic interface. Here the premises do this by definition: `lam` checks the target ∀, the weight and the body, and `beta` checks `lam`. Presupposition is the per-record obligation that the design lists. For `beta`, the result arr (arr W X) (comp W U L X π) c is over D = P ⧺ Δ[υ], and each part is typed by `lam`'s premises. I checked this by hand for `beta`, `lam_cell` and `beta_cell`.

## 3. Questions 2 and 4: marks at the occurrence are sound and stable

**Soundness (question 2).** Premises are checked over P under the marks that σ's parameter arguments have in Γ. Take an occurrence whose premises hold under those marks. Every term in them, instantiated by σ, is then typed over Γ by the substitution lemma, because the marks used are marks that σ provides. So the occurrence has an open counterpart. Nothing is accepted that the open rules reject: the premises are an open derivation over Γ, factored through P.

Can the index's own typing "rely on" an induced mark? Yes, by design. An entry of P or E whose type mentions f⁻ˡ types only where f's argument is `inv`. That is what the open rules do at Γ. `premise_marks` replaces P's declared marks ns by the induced ones. Since `check_sub` requires ns of σ, the induced marks always contain ns, so nothing is lost.

**Stability (question 4).** Under a substitution τ, each argument's marks can only grow, because marks are stable under typed substitution. If the premises are monotone in the marks of P, the occurrence stays valid. Every mark premise in spec/ is positive, as §11 of the verification note found: (SUB-cons), the alternatives of (INV-fac), and Tr_n's `inv` derivations. Two conditions must be kept:

- **(PAR) reads declared marks.** Its "no source of an entry marked `inv` or `grpd_k` as an operation" is a negative condition. In this design it is safe only because the entries of Δ′ sit in the index with fixed declared marks. If an implementation ever reads that condition on derived marks, it becomes anti-monotone in induced marks, and a valid occurrence could fail after a substitution. Example: a source that is a parameter whose argument gains `grpd_k` gives the entry a derived relative `grpd_k`. So "marked" in (PAR) must stay "declared".
- **No negative mark premise and no type computed from a mark** (§11, attempt 1). This is unchanged.

## 4. Question 3: an open derivation with no counterpart, through the mark hooks

**The issue.** (FULL-mark) and (SUB-mark) do not take a mark from an argument's mark. They read syntax:

- (FULL-mark): p : ⊤ → L, a composite ending in ι, gives c(p) ms;
- (SUB-mark): ι ∘ θ gets ms_j.

When the composite contains a variable bound by the former, only the ambient ι is a subterm free of bound variables. Abstracting it to a parameter i : F → L loses the hook. The induced marks of i are its own marks, which are none (ι is a map), and "ends in ι" is no longer true of x ; i.

**With one hook position.** The conjecture in design §3 ("abstract the maximal subterms free of bound variables") then fails to translate a body that needs c(x ; ι) ms. An example is a body using (DES) on c(x ; ι) with ms = inv. The elaborator can repair this case: keep ι literal there, with its own arguments abstracted. This meets in the β ∗ β⁻″ pattern too. Suppose one body needs the hook at a position and another body has a variable z there that σ instantiates to ι. Then the second body cannot be typed in its own scope, so the two never have to meet.

**With alternative premises it cannot be repaired by choice.** Take a nested body N(a, b) := (a ⊗ (b ▹ h))⁻ˡ, which by (INV-fac) is well formed when a is `inv` or b is `inv`. Let θ₁ and θ₂ be bound by the nested binder, and let

- c₁ contain N(ι ∘ θ₁, z ∘ θ₂), where a is `inv` by (SUB-mark) and z is a variable of c₁'s model;
- c₂ contain N(w ∘ θ₁, ι ∘ θ₂), where b is `inv` by (SUB-mark) and w is a variable of c₂'s model.

Both are typed in their own scopes. Arrange them as the bodies of β and β⁻″ exactly as in §1, at models with z ↦ ι and w ↦ ι. Then the two forced middle cells are the same open term N(ι ∘ θ₁, ι ∘ θ₂), and the open composite is typed.

With declarations:

- c₁'s nested index must keep ι at a, because nothing else makes a `inv`, and it cannot have ι at b, because z is there;
- c₂'s index is the reverse.

The two forced cells differ in their nested index, and conversion is syntactic. So the composite has no counterpart without a comparison cell. This is argued, not machine-checked: the prototype has no FULL or SUB. It is the hook analogue of §2 of the marked-variables review, which reading marks at the occurrence fixes for variable marks but not for hooks.

**The fix (kernel).** Make hook tests read through parameters. In the premises, a composite that ends in a parameter i counts as ending in ι when σ(i) is, syntactically, a composite ending in ι⟨I⟩. The hook's data (the c and ms of (FULL-mark), and π for (SUB-mark)) are then read from that ι's index I.

- **Stability.** ι's index is closed, so "σ(i) ends in ι⟨I⟩" survives substitution, as design §4 already notes for the hooks themselves.
- **Monotonicity.** The test only adds marks.
- **Effect.** Every ambient subterm can be abstracted again, c₁ and c₂ get the same nested index, and the example meets.

In the prototype this is an extension of `induced`. Besides `inv`, it records for each parameter whether its argument ends in an ι, and with which index.

An alternative restates (SUB-mark) as a relative mark on maps ("postcomposition sends j-cells to ms_j cells"), which parameters can inherit like other marks. That works for SUB. It does not work for FULL, whose mark is on c(p) and carries the term c. So reading through parameters is the uniform fix.

**With the fix, the conjecture (R11) becomes the following.**

- **Choice.** Abstract every maximal subterm that is free of bound variables. Give the parameters generic types (globes on further parameters), and share parameters by the most general unifier of the typing equations.
- **Claim.** Then every open derivation has a counterpart that uses declarations, and the forced faces of any two formers in it meet.

Argument sketch (not a proof):

1. Forced faces are always instantiations of index data.
2. The pattern of a nested occurrence is then a function of its open form, because the sharing constraints are first-order equations, whose most general unifier is unique.
3. Marks no longer constrain the choice: all of them are induced, hooks included.

Two things remain open:

- Mark premises that are not hooks but read an argument's syntax in some other way. I found none in spec/: (opq-mark) is per head, and (COH) is per argument through F(Δ, μ_γ).
- A proof of item 2 when the typing equations involve the types of parameters of higher dimension.

R11 is owned by CCB.

## 5. Smaller points

1. **P is never checked to be a context** (prototype). `lam`, `beta`, `lam_cell` and `beta_cell` check terms over P, but no premise says that P is well formed. `check_args` does not check it either. An ill-formed P can still receive arguments when bases coincide after substitution. For example, P = (x, y : ⋆, f : x → y, z : (f ⇒_{x→x} f)) is ill formed, but it has arguments with y := x. I found no ill-formed result type from this, because the substitution lemma does not need a well-formed P. Still, the metatheory will want Γ ⊢ σ : P to presuppose P ⊢. Fix: add `has_ctx P ns` to these four records. E is checked through `all`'s premise.
2. **`beta` and `beta_cell` lack `Nat.eqb p (len P)`.** It holds through the `lam` premise (`rule_of lam` returns None otherwise), so there is no bug, but the check is indirect.
3. **Question 1 (expressiveness) was not attacked in depth.** BREP's legs at operation entries and (BREP-mark) are not in the prototype. As records they need fixed marks from E's ms, which the record has. cone_h needs a model morphism as index data, which fits. I see no rule of kernel-summary §5–7 that cannot be a record, but this reading did not go through them one by one.
4. **The relation to `LiftPD`.** `LiftPD` is this design with the index computed from an open former by reopening and closing again. Its guard is this design's premises, and its declared targets are this design's explicit E and υ. The design drops the computation, which was the source of all of `LiftP`/`LiftPD`'s machinery (codes, slot consumption, endpoint tests read on erasure). The Agda suites under `LiftPD` therefore carry over as evidence that the required indices exist for those examples, not as tests of this kernel.
