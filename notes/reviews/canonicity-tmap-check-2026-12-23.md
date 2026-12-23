# Reading: `canonicity-algorithm.md` §7.7, evaluating p⟨h⟩ by the recursion tmap

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read: §7.7 (PR 3517), against `spec/kernel-summary.md` §6 (nat as contraction) and §11 (Determination), `morphisms-by-contraction.md` §§2, 3, 8, and §7.2 of the same note. Asked: does tmap cover every former that C can contain, does the witness exist in each case, and does the termination measure, with the depth of T, go down through nested structures and unfolded definitions? Argument level.*

## Verdict

**The design is right. Evaluating p⟨h⟩ through tmap is not circular, because ⟨h⟩ occurs only in the witness, which is checked and not evaluated. Five precisions are needed, and two of them change the text.**
- **T2.** tmap must be built from nat-*terms*, not from evc words.
- **T5.** The measure must be the size of the displayed term, not the depth of T.

With these, every case has a witness, and the recursion terminates.

| Question | Answer |
|---|---|
| Every former of C covered? | **Yes, with T1 and T4.** The grammar is K, X, μΔ′, ∀Δ′ and the linear N ×_P X. Cotensors, limits, homs at points and ⊤ are ∀Δ′, and ⊗, ⊔ and pushouts are μΔ′. A carrier with the `grpd_k` datum needs nothing: it is a property of the carrier μΔ′[B] or ∀Δ′[A], which already has it. Missing: a clause for the inner carriers of Δ′ (T1), and a case of the nat-recursion for ends that are themselves contraction terms (T4) |
| Witness in each case? | **Yes, once tmap is a term (T2).** θ_T(h) : 1⟨h⟩ ≡ tmap(T, h) is the rule at a type with source T(σ), which is over Γ, and target T(B). At 1_σ: the moves are ≡ to units by (nat-β), σ′_1 is joined to υ′[A] by (coh′), and (unit) gives [υ′] ≡ 1. Clauses 3–5 then follow by determination |
| Termination? | **Not with the depth of T as stated (T5).** It holds with the size of the term including its displayed type, taken after unfolding (B4) |

## T1. Inner carriers

tmap(μΔ′, h) needs, for each entry of Δ′, a map S′_e(A, Y) → S′_e(B, Y) with Y := μΔ′[B]. This is tmap of S′_e as an expression in the carriers of Δ, with the carrier Y of Δ′ held fixed. Y is not over Γ, so the clause tmap(K, h) = 1_K does not apply to it. Add:

    tmap(Y, h) = 1_Y          Y a carrier of an enclosing Δ′

The same clause is needed for a last Δ′ whose carrier W occurs in a target, as in a stream ∀(W, hd : W → X, tl : W → W). There tl's target is W, read at the apex ∀Δ′[A]. So "ρ′_h is the cone" should say "the structure": Δ′ need not be a cone.

## T2. tmap must be a term over Γ, Δ^σ

θ_T(h) is determination at the type 1⟨h⟩ ≡ tmap(T, h), so tmap(T, h) must be a kernel term at the generic h. As written, the cell entries of σ′_h and ρ′_h are moved along evc(nat_u(h)), which is a word. evc is defined at closed cells only, so at the generic h this is not a term.

**Fix.** Build tmap with the *term* that the recursion of §7.2 for nat_c constructs: h_d at an entry, pastings at composites, the coherence's own naturality, h's cells at [–], and the E5 cases. Apply evc only afterwards, at the closed h of the clause for p⟨h⟩. That recursion is already a term builder in §7.2, where its witness is determination, so this only says which of its two outputs tmap uses.

## T3. The base case at a cell component h_e

The note gives "c a cell component h_e: the unit cell of h_e". The moves here are along the morphism m : (σ, 1_σ) → (B, τ, h) of Δ^σ, not along h. That is why h_X has the base case 1_A ; h_X ≡ h_X. m's component at the entry h_e is not a unit cell. It compares (1_σ)_e, moved along m, with h_e. On the sheet, (1_σ)_e is the (nat-β) cell (S⃗(1) ; σ_e)⟨1_σ⟩ ≡ S⃗(1) ; σ_e. So the component is h_e composed with the moves of its two ends, (S⃗(1) ; σ_e)⟨–⟩ and S⃗(–) ; τ_e, along m restricted to the earlier entries. Its filler is a coherence (`theorem-r-new-packages-check-2026-12-23.md` §6, step 2).

So the base case is a coherence whose letters are those moves. Those moves are calls on earlier entries, so the order of the recursion is kept. Write it so.

## T4. Ends that are contraction terms

The ends of C are any terms, and on the sheet they often contain ⟨⟩ themselves. At a cell entry the type of h_e has the ends S⃗(h) ; u[τ], with S⃗(h) = 1⟨h⟩ at a source that is not a carrier. So clause 4 calls nat_a(h) at an end a that contains q⟨h⟩. The recursion of §7.2, with E5 and the two new base cases, has no case for c = q⟨k⟩.

**Fix.** Add the case

    nat_{q⟨k⟩}(m)  =  (nat-β)⁻¹ at k = 1, composed with the witness of clause 3 or 4 for q at k, moved along the nat-cells of k's components

This is the rule's own naturality, read through clauses 3 and 4. q is a proper subterm of the end, and k's components are subterms too. At k = h it is clause 3 or 4 for q, followed by (nat-β).

## T5. The termination measure

The note puts the depth of T first, before the size of the term. T4 breaks this. In clause 4 the call nat_a(h) may reach q⟨h⟩ inside an end a, or inside a term of T. The type of q has its own target T_q, which may be deeper than T: the grammar bounds the depth of T, but not that of the types of terms occurring in T. Then the recursive call for q starts with a larger first component.

**Fix.** Use as first component the size of the input term **including its displayed type C**, taken after unfolding. Precision 1 of `morphisms-by-contraction.md` §2 says that C is displayed in the term, so C_q, and with it T_q, is part of the subterm q⟨k⟩. Each call is then on a proper part:
- tmap on a source or target of an entry of Δ′, which is part of μΔ′ or ∀Δ′;
- nat on a subterm;
- the case of T4 on q, with C_q displayed inside it.

The other two components stay as they are. The calls to eval and evc that follow are on terms already in the input, or on the β entries and legs of lifts, as the note says.

*Nested structures.* tmap(μΔ′, h) calls tmap on the S′_e and T′_e, which are proper parts of μΔ′, and nat on the terms u, v inside Δ′, which are subterms. The lift [σ′_h] is then evaluated by the β of rec, whose calls are ordered by the second and third components (§7.2). So nesting is fine under either measure, as long as T4 does not occur. Under the corrected measure it is fine in every case.

*Unfolded definitions.* B4 unfolds opaque definitions once, before evaluation. Definitions are ordered, each mentioning only earlier ones, so unfolding terminates and gives a finite term. The measure is taken on that term. Evaluation never unfolds again: β cells and lifts are rules, not definitions. Unfolding also keeps the side condition. A covariant T contains an opaque object only as a K over Γ, and its unfolding is again over Γ, where tmap is 1. An opaque map inside a term of T becomes a term over the same context, where §7.2's recursion applies.

## T6. The linear case

tmap(N ×_P X, h) pairs the leg to N with (leg to X) ; h_X. For this to land in N ×_P B, the square must be filled. The filler is the pullback cell composed with h's component at the entry X → P, a cell σ_p ≡ h_X ; τ_p whose target is over Γ. One clause should name it.

## Owners

| Item | Owner |
|---|---|
| T1–T6 written into §7.7 | "Build comparison cells for closed binders", through the coordinator |
| The test of §7.7 (doubling on ℕ) | unchanged; it uses none of T1, T3 or T4. A second test with a cell entry whose ends are composites through S(h) would exercise T3 and T4 |
