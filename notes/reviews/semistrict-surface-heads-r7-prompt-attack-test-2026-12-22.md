# Attack test of the revised prompt semistrict-surface-heads-r7

*Thread "Review the Rocq port", 2026-12-22, ledger S66(c). Subject: `archive/conjectures/retired/semistrict-surface-heads-r7.md` as merged in PR 1918. Read from the prompt's text alone; the spec was opened only afterwards, to place the defects. Done without comparing notes with the other current tester. All arguments are on paper; nothing was machine-checked.*

**Verdict: NOT READY.** As written, Q1 has a cheap negative answer (§1), and so does Q2 (§1 and, independently, §2). The first comes from two conditions of the spec that the prompt drops, so it does not touch the kernel. The second comes from (c) and (e) of Q2. Both repairs are short. No attack on Q1 through the formers of §2 succeeded (§3).

## 1. Q1 fails through the projections of a user scheme

§1.2 lets a user declare schemes, with (S-mark), (S-proj) ("its existential clauses can be projected out"), (S-intro) and (S-conj). §3 makes ≈ a congruence for every term former of §1. The prompt never says what a projection is at a term that is not a variable, or that it depends on the evidence.

**Counterexample, with projections read as term formers π(t).** Declare the scheme P(t : u → v) := ∃ s : v → u, with no further clause. Let

  Γ = (x, y : ⋆, f : (x → y)^P).

- *The type.* f ; 1_y has P by (S-conj), along the unitor cylinder. So π(f) and π(f ; 1_y) are both terms y → x of T, and π(f) → π(f ; 1_y) is a T-type.
- *In T_≈.* f ; 1_y ≈ f by (U), so π(f ; 1_y) ≈ π(f) by congruence. The identity of π(f) has the type.
- *In T.* No stated rule relates the two projections. For the fragment of coherences, marks and P, translate into (x, y : ⋆, f : x → y, s, s′ : y → x). Send π(f) to s. Send π(t), for any other t with P, to the cell that t's evidence gives, starting from s′ in place of the projection of f. The coherence rule forbids π in its context and type, so every rule is respected. An inhabitant would give a cell s → s′, and there is none. No rule of §2 mentions π, so I expect the same for all of T (argued, not checked former by former).

The failure is at dimension 2, with one marked variable. It also refutes Q2, since T is meant to be an instance. It is item 5 of the prompt's own §4 again: a head with no rule beyond (op).

**The spec does not have this problem.** Spec §3.9 says that the projection πᵢ(t; e) depends on the evidence e, that at built evidence it *is* the clause cell the evidence supplies, and that it is a head only at neutral evidence such as a marked variable. At conjugation evidence it is the transport of the projection of t. Then π(f ; 1_y; conj) is a term joined to π(f) by an `inv` cell.

**A second dropped condition.** §2.4 allows any list of marks in Full(L; x. c ms). Spec §6.8 allows cell marks, object atoms and *property* schemes. With a proof-relevant P, (FULL-mark) gives neutral evidence at c(p) for every p ending in ι, so π(c(q ; ι)) and π(c(q′ ; ι)) with q ≈ q′ raise the same problem, now at terms that are not variables.

**Repair.** In "Schemes", add: "A projection takes the evidence: π(t; e). If e is built by (S-intro), a certificate or (S-conj), it is the cell that e supplies or its transport along the cylinder. It is a primitive term only at a marked variable." In (FULL), add: "each m ∈ ms is a cell mark or object mark of §1.2, or a scheme whose evidence is unique up to contractible choice". If user schemes are not needed for the decision that depends on Q1, removing them from the prompt is simpler, and it satisfies the README's rule that only needed questions go out.

## 2. Q2 fails through a comparison chosen by the index

(c) lets a computed shape depend on a pure term "only through its image in 𝔉, up to `inv` coherences". Item 4 says that, over a context with identity boundaries, two such coherences with equal image need not be joined. So a shape can hide the braid ℓ in its choice.

**Signature.** Let w := A ; B and ℓ : w → w be as in item 4, and w′ := w ; 1. Let ℓ′ : w′ → w′ be ℓ conjugated by the unitor. For u ∈ {w, w′} let

  Θ_u = (X, C : ⋆, f : X → C, α, g : 1_f → 1_f, b : u → g).

Add to CaTT_G one former, with the context Θ_u as a parameter, an introduction and one comparison:

  σ : Γ → Θ_u  ⟹  p_u[σ] : u[σ] → g[σ],  R_u[σ] : p_u[σ] → S_u[σ],  R_u[σ] `inv`,

where S_w := b and S_{w′} := ℓ′ ; b.

**It satisfies (a)–(f) as written.**
- (a) It is an introduction with an `inv` comparison R x ≅ y.
- (b) Two families with the same rules are joined through R.
- (c) S_u is a pure term over Θ_u, commutes with substitution, and changes with u by a composite of `inv` coherences whose image in 𝔉 is that of the unitor. The boundary terms of Θ_u are pure.
- (d) There is nothing to add: the only coherence is R, and p can be replaced by S_u.
- (e) For each fixed u, S_u is a pure term, so it acts on cylinders. The action of p_u is that action conjugated by R_u. For the parameter Θ_u itself, §1.3 defines no action: Cyl(Δ) relates two substitutions into one context, not two contexts with different boundary terms.
- (f) The premises are typings. The context parameter ranges over a stated list, closed up under ≈ by giving every other u the plain choice S_u := b.

**It is not conservative.** Take Γ = Θ_w and the type b → ℓ ; b.
- *In T_≈.* b also has type w′ → g, so p_w[id] ≈ p_{w′}[id] by congruence in the context parameter. An inverse of R_w followed by R_{w′} is a cell b → ℓ′ ; b, and ℓ′ ≈ ℓ by (ii) and (U).
- *In T.* Interpret p_u as S_u and R_u as an identity, in the model of item 4 with hom(X, C) = S². With g := w and b := 1, an inhabitant would join ℓ to the identity, and ℓ is the Hopf element.

b is a 4-cell, so the failure is at dimension 5. The trick is the prompt's own: T's Π(Q, B) is also "chosen once" for each written (Q, B).

**Why T is not affected.** Every choice in T (Π, the values of Tr_n and of the Gray cylinder at coherences) is made over a shape on a *pasting* context Q, and §2.3 says that two choices there with the same image are joined. No choice is indexed by a looped context.

**If (e) was meant to exclude this**, the prompt has to say so. With a comparison Θ_w ≅ Θ_{w′} given by the unitor, (C1) asks for an `inv` cell b ≅ ℓ ; b, and the signature is excluded. But that action is nowhere defined, and (G) in §5 turns on the same notion.

**Repair.**
- In (c), replace the last clause by: "that commutes with substitution and is built generator by generator, where every chosen term is a term over the shape on a pasting context, with prescribed image in 𝔉".
- In §1.3, define a change of a context parameter. For Θ, Θ′ with the same variables and ≈-related types, it is the substitution each way that is the identity on variables, corrected by the associativity, unit and whisker coherences of the derivation. Then (e) should require the action along these changes, compatibly with the cylinder action.

## 3. What did not break Q1

Each former was tried in a small context against the two earlier tricks (a test of literal equality, one witness at two types) and against opaque definitions, which are now rigid.

| Former | Attempt | Why it fails to separate |
|---|---|---|
| (DES) | t⁻ˡ at t and at t ; 1, and at two different pieces of evidence | inverse data with both cancellations is contractible |
| Opaque definitions | o inside a binder body, whose bound context converts | the arguments of o show the type of every variable they use, so if o's arguments are typed in T on both sides, those entries did not change |
| Opaque with (BREP-β) | β_σ⁻¹ ; β_{σ′} : o[σ] → o[σ′] for σ ≈ σ′, inhabited in T_≈ | also inhabited in T, by the cone cell along the identity model morphism |
| (BREP) with Δ empty | looped index (f : x → x, α : 1_f → 1_f), looking for a conversion loop equal to ℓ | conversion joins A ; B to B ; A only through unitors, never through the interchanger. This is (G), and stays open |
| (BREP) with Δ | twist u or a cone cell by an automorphism of the leg | w pins u at the generic model, and naturality along rec_X does the rest |
| (FULL) | c(x) := o[x], with p rebracketed or padded by identities | see F3. Neither theory marks the unmatched form, so nothing separates |
| (SUB) | the same, and (SUB-cons) against (SUB-lift) | the lifts are unique through E |
| (DESC), (CF-1) | twist the counit ε^♮, since only one triangle is given | the unit is `inv` and the naturality cells of ε^♮ are `inv`, so the given triangle determines ε^♮ |
| Truncation | two fillers, from two derivations of the premise | joined by the next filler |
| Object marks | grpd_k on one of two ≈-related objects | the datum s_C, with ι ∘ s_C ≅ 1, is unique |

No rule tests literal equality or uses one witness at two types. The new (f) excludes both earlier tricks.

*Collapse test from the text:* no point of the empty object, no filler between arbitrary parallel cells, and no `inv` mark on an arbitrary cell was found.

## 4. Definitions that cannot be used as written

- **F1 (blocking).** (S-proj) and the marks allowed in FULL: §1.
- **F2 (blocking).** (c), and the action in context parameters: §2.
- **F3.** "Identities after it skipped" does not say whether a *composite* of identities, such as p = (q ; ι) ; (1 ; 1), is skipped. If it is not, Q2's statement that T satisfies (f) is false: with c(x) := o[x], p ≈ q ; ι, and o[p] has no evidence, because o has no action. Say "identities and composites of identities".
- **F4.** (U)'s second equation, 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b, is not a law between words. For two 1-cells and j = 0 its right side is a horizontal composite of two 2-cells, which §3's words do not include and the Gray variant does not define. Write the whiskered forms: 1_{f ∗₀ b} = f ∗₀ 1_b and its mirror image, and at the other cuts likewise.
- **F5.** "Level" is used in (SUB), object marks and §2.6 next to "dimension" and "hom-dimension", and is not defined.
- **F6.** (∂Dᵐ)° and (Dⁿ)° in §§2.6–2.7 are not defined.
- **F7.** §1.2 defines evidence for cells only. It should say whether an object mark can be met by its datum when a premise asks for a mark.
- **F8.** "A finite certificate of an infinite tower of inverses" needs one sentence on its form, since "checked structurally" is what makes evidence decidable.

F3–F8 are wording fixes. With F1 and F2 repaired, I know of no cheap answer to Q1 or Q2.

## 5. Re-read of the revision (PR 1939, with the edits of PR 1944), 2026-12-22

*Scope: the parts changed since the text tested above.*

**Verdict: NOT READY, for one missing condition in a rule that the revision added (R1).** F1–F8 are all repaired.

| Item | Result |
|---|---|
| F1 | Fixed. π(t; e) takes the evidence and is primitive only at neutral evidence, so π(f ; 1_y; conj) is a transport of π(f) and is joined to it. FULL takes property schemes only. R2 is closed |
| F2 | Fixed. The class question is gone, every choice in T is over a shape on a pasting context, and changes of a context parameter are defined |
| F3, F5–F8 | Fixed as asked |
| F4 | Fixed. 1_a ∗ⱼ b = 1_{a ∗ⱼ b} = a ∗ⱼ 1_b is a law between words |

**R1 (blocking). (SLOT-coh⊗) as written reverses every map.** Take Π := (X : ⋆), one object, and J the arrow. Then Π ⊗ J is (X₀, X₁ : ⋆, e : X₀ → X₁). Take the type X₁ → X₀.
- J's derivation is checked: it is a generator.
- Π is bare, so it is a planar pasting context, and it is the least one containing X.
- The two top faces of the type project to X and X, which have equal images.

So coh_{Π⊗J, X₁→X₀} is accepted, and at σ = (A, B, f) it is a map B → A for every f : A → B. This contradicts item 10.

The source has the missing condition. `slot-coherence.md` §2.1 takes A to be a cell type of dimension ≥ 2, that is, of cells between parallel maps. Theorem B also uses it, since its proof starts from faces in one hom-object of Π ⊗ J. The type X₁ → X₀ has objects as faces. So the rule in the note is sound, and only the short statements drop the condition. The statement in `spec/kernel-summary.md` §8 and the paragraph in spec §8.1 do not repeat it either, and should.

*Repair, for both (SLOT-coh) and (SLOT-coh⊗):* "The type is a type of cells between two parallel maps (dimension ≥ 2), never of maps between objects." For ⊗, also say that the generators (c, j) with c an object and j not an object are unmarked. The prompt gives no mark for them.

With that condition I found no other collapse in the rule: J realizes to a poset, so parallel maps of Π ⊗ J with equal projections are joined, and every cell over two non-objects is `inv`.

**R2 (closed by PR 1944).** PR 1939 did not say where a property scheme's evidence is unique. It has to be unique derivably in T: (FULL-mark) gives neutral evidence at c(p), so π(c(p); –) is a primitive term there, and for p ≈ p′ the two projections are joined in T only if uniqueness can be derived. PR 1944 says so.

The added condition of PR 1944 on (SLOT-coh⊗), that Π is the least subcontext containing the variables of the projected type, does not exclude R1: X occurs in the projection X → X.

With R1's sentence added, I have no further objection, and the prompt is ready to send.
