# Closed binder comparison: verification of the response, and what carries to the kernel

Ledger S79 (b′)/(c′)/(c″). This verifies the external response to the prompt [`archive/conjectures/answered/closed-binder-comparison-prompt-2026-12-22.md`](../archive/conjectures/answered/closed-binder-comparison-prompt-2026-12-22.md). The response has two parts:

- [`answered/closed-binder-comparison-analysis-2026-12-22.md`](answered/closed-binder-comparison-analysis-2026-12-22.md) covers Q1, Q3 and the low-dimensional clauses.
- [`answered/closed-binder-comparison-translation-2026-12-22.md`](answered/closed-binder-comparison-translation-2026-12-22.md) covers Q2.

This note says what holds for the signature the prompt displayed, and what carries over to the kernel's signature, closed BrepCoh over `Binder/Lift`'s `liftSig`. Thread CCB, 2026-12-22.

**Status.** The response was read and checked step by step at argument level by CCB, and §1 was independently reviewed on 2026-12-22 (sound; wording fixes applied). The kernel counterexample to the transfer, §2, is checked in Agda.

## 1. The response, for the displayed signature

The prompt displayed a smaller signature than the kernel's:

- β and β⁻ are given only on maps;
- η and η⁻ are given only on maps;
- Λ is given on bodies of every dimension;
- Q3's inverse laws are directed 3-cells, with no inverses of the laws;
- declared targets are allowed.

The response correctly reads the prompt this way. The prompt said "Λ on cells", but gave no β or η on cell bodies.

### Q1: no

**The counts.** The response works in a context with only object variables. Two counts are defined on 2-cells:

- L counts the exposed Λ₂ heads;
- B_r counts the forward β heads whose parameter context has length r.

Both counts are additive under strict pasting. The response proves that for every derivable 3-cell D : p ⇛ q, L(p) = L(q) and B_r(p) ≥ B_r(q).

I checked the rules of the displayed signature one by one:

- **Pure coherences.** These are the total strict composite of their arity, by the support argument of the response's §1, so both sides carry the same counts.
- **Λ₃.** Both faces are Λ₂ heads, so L agrees on the two sides and B_r is untouched.
- **The directed laws** β ∗ β⁻ ⇛ id, β⁻ ∗ β ⇛ id, and the η laws (η is not counted). These only remove heads. That stays true when the two factors are declared with different parameter lengths, as the response notes.

So the invariant holds for this signature.

**The counterexample.** The response builds a family b_r : g ; p ⇒ 1_A over (A). Each b_r is β with a parameter context of length r, with the faces declared fixed. All b_r have literally the same type and the same erasure, and B_r(b_s) = [r = s]. So no 3-cell b₁ ⇛ b_r exists. More generally, no congruence-form comparison exists over any fixed lower data. This refutes the β clause of Q1 for the displayed signature. The argument is sound.

### Q3: no, for κ

κ contains one exposed Λ₂(α), so L(κ) = 1. Any composite of κ with a candidate inverse d then has L ≥ 1, while the identity has L = 0. The argument is sound for the displayed signature, which has no rule relating Λ₂(1) to an identity and no β on 2-cell bodies.

### Q2: yes

The translation `I` inserts a parallel 1-cell comparison J(R, N) only where an instantiated β face R meets the representative N that its typing requires.

- R and N have literally the same type, C_P W → (C_P σ)_j.
- J is built from two β's that share one declared Λ head (when the target is a variable), or from η followed by η⁻ (when the target is a ∀).

I checked:

- the construction of J, which has type u ⇒ v for parallel u, v with equal erasure;
- the R = N test (the scan for model-dependent indices) and its stability under renaming;
- the Λ_n clause, which declares the already translated faces;
- the repair chain for the prompt's own example, which uses the ∀ branch with parameter lengths 2, 3 and 1.

The proof is clear in each clause I checked.

The response itself names two limits:

- β on higher bodies, where R and N become higher cells;
- model entries with higher attaching terms.

## 2. Q1's obstruction does not survive the kernel (checked)

In closed BrepCoh the count B_r is not invariant, and two such closures are related by a 3-cell. This is checked on one instance, with r = 4 over a context containing an arrow in `archive/agda/src/CaTTExp/Binder/LiftMixedLaw.agda`, by refl with the certified checker of closed BrepCoh.

**The setting.** Work over Γ := (A, X, x : A → X, Z), with U := ∀(Y, y : A → Y).Y and g := Λ_U(y). Let t₁ and t₂ be two closures of β_g at (X, x):

- t₁ is minimal, with parameters (A);
- t₂ is closed over all of Γ, with parameters (A, X, x, Z).

Both have literally the type g ; π_{(X,x)} ⇒ x and the same erasure, and they are different closed terms. This is the response's b₁ against b₄, up to the closed substitution X := A, x := 1_A, Z := A (valid by `liftSig-laws`, not run).

**Two kernel features break the invariant.**

1. A law former's output occurrences of β and β⁻ are nested occurrences of its result type. `Lift`'s declared targets can therefore give them different heads. `mixR` is lawR with its β declared t₁ and its β⁻ declared t₂, so it has type t₁ ∗ t₂⁻ ⇛ id. The response's directed laws also allow this mixing, and mixing alone only lowers B_r.
2. (DES) gives inverses of the laws. N₂ := linv(lawL at t₂) : id_x ⇛ t₂⁻ ∗ t₂ raises B₄ by one. The response's signature has no such cell.

**The chain.**

> t₁ ⇛ t₁ ∗ id ⇛ t₁ ∗ (t₂⁻ ∗ t₂) ⇛ (t₁ ∗ t₂⁻) ∗ t₂ ⇛ id ∗ t₂ ⇛ t₂

The steps are: unitor; N₂ whiskered; associator; mixR whiskered; unitor. The chain is built openly over placeholders as a pure CaTT term, then closed and substituted by the closed cells. The closed checker types it at exactly t₁ ⇛ t₂.

**Negatives.**

- The undeclared lawR has a different type.
- The chain with the undeclared law in place of mixR is rejected.

**The general form (argued, not built).** Let h₁, h₂ be two closures of one head that has an invertible partner and laws. If h₁ and h₂ have literally the same type, then h₁ ⇛ h₂ by the same five steps:

- the mixed law h₁ ∗ h₂⁻ ⇛ id;
- (DES)'s inverse of h₂'s other law;
- coherences.

The reverse direction is the same chain mirrored. The laws of these comparisons (4-cells, using (DES) inverses of 3-cell laws) are expected to follow the same way, but nothing is checked.

So in the kernel, at a head with a partner, comparison reduces to a declaration. This covers β, η, the cone cells and the BrepCoh pairs. The heads without a partner (∀, Λ, π) still need φ, θ and the ∀- and Λ-clause comparisons, which are built openly (PRs 1142–1147).

## 3. Q3's obstruction does not survive the kernel (checked openly; closed only at ℕ over ε)

In the kernel, Λ respects composition and identities. F : Λα ∗ Λα′ ⇛ Λ(α ∗ α′) and FI : Λ(id) ⇛ id are built in `Binder/BrepLamFunGen` from β on cells, η on 2-cells and Λ on 3-cell bodies, so the count L is not invariant there. The ∀-clause law LAW : cmp ∗ cmpI ⇛ id is checked in closed form at ℕ (`Binder/LiftForallLawClosed`, PR 1144), with L(cmp) = 1. That closed check is the degenerate case p = m = 0, a plain relabelling of the open term. Openly, θ's laws are checked on two instances (`Binder/LiftLamLawPar`, PR 1147).

These are not κ's laws themselves. κ is (g₁ ◃ β⁻_φ) ∗ assoc⁻ ∗ (θ ▹ π²), and its inverse is the reverse composite. Its laws follow from θ's laws and β's laws by cancellation from the middle out, the same pattern as the checked chains. That is argued here, not built. In closed form it needs θ's laws for two different closures T₁ ≠ T₂, which wait on step B.

## 4. Consequences for (b′) and step B

**Full-signature follow-up (2026-12-22, argument level).** *Verified in the kernel 2026-12-22, with repairs compared: [`closed-binder-translation-verification.md`](closed-binder-translation-verification.md). In closed BrepCoh as encoded, β on 2-cell bodies does not close, so the J_k of item 1 below for k ≥ 2 via β_k needs a repair first (R-b there); J₂ via η on 2-cells is checked (`LiftParallelJ2`).* The [translation analysis](answered/closed-binder-translation-full-analysis-2026-12-22.md) extends the response's Q2 to both dimensions of η, both law repairs, DES and the stated cone rule, with β on maps. On 2-cell bodies the instantiated side of the β cylinder may fail to type internally. In `Brep.BetaCyl`, `Lβ` pastes the body with a lower β. In `Binder/Lift`, `resM` lifts this result over the parameter and argument slots. The `reclose` branch of `liftTm` uses `needIn` and gives the new head zero targets. A declared head over P cannot specify an index depending on the formal model slots. Thus the target of a nested β and the explicit map in that paste can differ even with a repaired body in the enclosing index. See the [scope calculation](answered/closed-binder-translation-full-check-2026-12-22.py).

The [parallel comparison argument](answered/closed-binder-translation-full-comparisons-2026-12-22.md) uses β at each dimension and cancellation of common whiskers. It requires two already typed parallel terms. This leaves the general congruence question of §1 Q1 distinct from the full prompt. Step B still concerns changes of boundary. For the earlier Q3, the new grading also separates κ from a second repair in the displayed full signature, independently of counts of Λ heads.

1. **Parallel comparisons with typed inputs.** The dimension-two constructions also admit the following direct descriptions.
   - For k = 2 with target a ∀, J₂ comes from η on 2-cells. In the kernel's direction η_f : Λ(f ; π) ⇒ f, for γ = R and for γ = N, both η-cylinders Λ(γ ▹ π) ∗ η_{f₁} ⇛ η_{f₀} ∗ γ are formed with the abstracted 2-cell declared to one shared head Λ₂(R ▹ π). Their erasures are equal, so the declaration is accepted. η is invertible, so R and N are each related to η⁻ ∗ Λ₂(R ▹ π) ∗ η, hence to each other.
   - For k = 2 with target a variable, J₂ comes from β on 2-cell bodies with a shared declared Λ₂ head, as J₁ does from β on maps.
   - For arbitrary k the construction in the follow-up uses β on k-cells even at a ∀ target.
2. **The BrepCoh law formers.** A law's output mentions the raw β heads. Where the translation replaced β by b ∗ J, the translated law needs a repair: (b ∗ J) ∗ (J′ ∗ b⁻) ⇛ b ∗ (J ∗ J′) ∗ b⁻ ⇛ b ∗ b⁻ ⇛ id. The middle step is the closed loop cancellation J(R, N) ∗ J(N, R) ⇛ id. With the response's choice of J (h := Λ(u ; y) for the first argument u) this fails in closed syntax whenever the two closed indices of Λ_H differ: J(R, N) uses h_R and J(N, R) uses h_N, so the middle pair β_N(h_R) ∗ β⁻_N(h_N) has different endpoints and no law applies. The response cancels only after erasure. The fix is to take J(N, R) to be the literal reverse of J(R, N), sharing h_R. Then the pairs match by syntax, same-head laws apply, and the erasure is unchanged. *Checked on one instance, 2026-12-22* (`Binder/LiftLoopCancel`, compiled run `tools/agda-run/LiftLoopCancelRun.agda`, TTTTTTTTTTTTF): J(R, N) ∗ J′(N, R) ⇛ id_R in closed BrepCoh, by cancelling ρ ∗ ρ⁻¹ (coherence), β_N ∗ β⁻_N (lawR), β⁻_R ∗ β_R (lawL with its β⁻, β and R's Λ head declared) and ρ⁻¹ ∗ ρ (coherence) from the middle out, built as a pure 3-cell over placeholders (DimOneInv's `lawOf`) and substituted. The chain with the undeclared lawL is rejected. In this instance the response's choice coincides with the fix: `lift` recloses a binder body inside an index minimally, so Λ_H(R ; y) and Λ_H(N ; y) are the same closed term. The difference matters only when the two closed indices of Λ_H differ, which lift-built indices do not produce here (argued from how `lift` closes TelH's body, not probed; a hand-written Λ_H whose index contains R would differ).
3. **(DES) inverses and the cone rule.** The translation analysis §5 gives the argument for these cases. The cone uses common closed entry sources and translated squares.

## 5. Follow-ups (owned by CCB unless noted)

- **Agda for Q2's insertion in the kernel.** *J₁, variable branch: done on one instance, 2026-12-22* (`Binder/LiftParallelJ`, refl): over (A, X, x, Z), u := Λ_U(y) ; π_{(X,x)} closed minimally (N) and with Λ_U closed over the whole context (R); J(R, N) := ρ⁻¹ ∗ β⁻ ∗ β ∗ ρ over H := ∀(Y, y : X → Y).Y at (X, 1_X), with β⁻'s instantiated face declared to contain R's Λ head, has exactly the type R ⇒ N in closed BrepCoh; the chain with the undeclared β⁻ is rejected. The loop cancellation of §4.2 is checked too (`Binder/LiftLoopCancel`). *∀ branch: done on one instance, 2026-12-22* (`Binder/LiftParallelJAll`, refl): for the two closures g₄, gN : A → U of Λ_U(y), J := η⁻_{g₄} ∗ η_{gN} (η⁻'s f-occurrence declared g₄; the abstraction is shared because `lift` recloses its body minimally) has exactly the type g₄ ⇒ gN; with the undeclared η⁻ it does not. *The response's repair chain for the prompt's example: done 2026-12-22* (`Binder/LiftRepairExample`, refl): the two β's close and type, the forced middle 1-cells R₁ (U_S's head with parameters (A, S)) and R₂ ((A, S, S)) and the minimal closure N are three different closed terms of one type, the unrepaired composite is rejected, and β ∗ J(R₁, N) ∗ J(N, R₂) ∗ β⁻″ (∀ branch) is typed at exactly src(β) ⇒ tgt(β⁻″). Because `lift` recloses the abstraction's body minimally, the middle Λ is one closed term, and the shorter β ∗ η⁻_{R₁} ∗ η_{R₂} ∗ β⁻″ (one comparison R₁ ⇒ R₂ directly) is typed too. *J₂ (2-cells): done on one instance, 2026-12-22* (`Binder/LiftParallelJ2`, refl): the two closures γN (minimal) and γR (p = 4 head) of the 2-cell η⁻_g : g ⇒ Λ(g;π) are distinct closed terms of one type; J₂ : γR ⇛ γN := lawL⁻ ∗ (η⁻ ∗ ηγR⁻¹) ∗ (η⁻ ∗ ηγN) ∗ lawL, with ηγR the η-on-2-cell former whose γ occurrence is declared γR and ηγR⁻¹ its (DES) inverse, has exactly that type; the two η-cylinders share their source because `lift` recloses Λ(γ▹π) minimally; using ηγR in place of its inverse is rejected. Only η on 2-cells was needed (no β on 2-cell bodies) because both closures differ only at the head. The general J_k argument in §4 uses only map η.
- [Full translation prompt](../archive/conjectures/answered/closed-binder-translation-full-prompt-2026-12-22.md). See §4 for the dimension bound and the scope of the argument.
- **Step B.** Congruence with differing boundaries remains open in general.
- *Independent review of §1: done 2026-12-22.*
