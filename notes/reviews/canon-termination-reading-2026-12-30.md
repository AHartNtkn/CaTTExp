# Reading: termination of the canonical-form evaluator (`canonicity-algorithm.md` §8.5)

*2026-12-30, "Check kernel derivations and decidability". An independent reading of §8.5 against §§8.1 to 8.3 and 8.6, the code in `checker/src/canon/point.rs` and `con.rs` (main at the commit that has PR 4642), and sheet §§4 and 6. By hand. Nothing was run.*

## Verdict

**The program terminates on what it accepts, but §8.5 does not yet prove it.** I traced every recursive call of `run_con`, `pull_inputs`, `con_value`, `push_op` and `push_leg`, and each one decreases a measure that can be defined: (T-1 below) together with the computability relation of T-2 and T-3. The note states a different measure, and that one fails at clause 6. It also leaves two steps of Tait's method unwritten:
- (lift) from a first structure uses the (con) lemma at the morphism that is being proved computable;
- (lift) into a last structure needs coinduction.

One claim of §8.3 contradicts the sheet (S-1). Some refusals are missing from §8.6 (S-2).

## T-1. The induction on the target T fails at clause 6

§8.5 argues "by induction on the target T of C" and says that clause 6 is "the same statement at F". But F is an *input* of C, and nothing makes it smaller than T. For example, C = (F(y) ▸ y) has the target y of size 1, and F can be as large as one likes.

The code shows the measure that does work. `pull_inputs` is reached only when some input of C mentions the end. It replaces p⦃y, c⦄ by (p ∘ b⃗)⦃y, c⦄, whose inputs are fixed, so the next `run_con` takes the branch where `same` holds and never comes back. Each bᵢ = 1⦃u, c⁻¹⦄ has the displayed type (Fᵢ(y₀) ▸ Fᵢ(–)), with its input fixed and the target Fᵢ.

So the measure is lexicographic: first the number of inputs of C that mention the end, then the target, in the order of T-2.
- Clause 6 takes the first component to 0, and the target of bᵢ is an input of the old C.
- Clauses 4 and 5 keep the first component at 0 and go to a smaller target, or to a smaller value at the same structure.
- At a leg of a residual A\F whose input A mentions y, which (≡) allows (sheet: "at (≡) there is no condition on C"), `push_leg` gives a C with a dependent input, and then `pull_inputs` follows. The bᵢ there have the target A, which is part of T.

**Repair:** state this measure in §8.5, and say that clause 6 is used once, before the induction on T.

## T-2. "Induction on the value x" has to be induction on computability, and the (lift) case is circular as written

- **Values are not finite trees.** An argument of υ_sup at a source N\X is a closure, so "its arguments are smaller" has no syntactic meaning. Computability at a first structure has to be the *least* fixed point of the clause "υ_e(x⃗) is computable when the xᵢ are, each at its source". It exists because the grammar of §6 puts carriers only in open places, and A in A\F is over Γ, so the clause is monotone. Clause 4 is then induction on the derivation that x is computable. A point reached through an evaluation of an argument closure lies below x in this order.
- **(lift) from a first structure.** The β entry gives rec_σ applied to υ_e(x⃗) is ≡ σ_e(S(h)(x⃗)) with h = [σ], and S(h) is 1⟨h⟩ at a compound source. So evaluating rec calls (con) at (mor) with e = [σ] itself, and clause 3 then calls h_X = [σ] on points inside x⃗. The lemma of §8.5 assumes "e computable", which here is what is being proved.

  **Repair:** state the lemma relative to a point. If h_X is computable at every point below x, then x⟨h⟩ is computable. Prove "rec_σ is computable" by induction on the derivation for its argument.

## T-3. Last structures need a greatest fixed point and a coinduction step

"Every leg is computable" refers to the same structure, as with the tail of a stream, so it defines computability only as a *greatest* fixed point. With that reading, a computable closure is one whose every finite observation terminates in a computable value, and the program agrees: `con_value` returns a closure at a last structure or a residual and does nothing more.

But "each rule gives computable points from computable ones" does not cover (lift) *into* a last structure. Its legs give σ_d followed by F([σ]), and that contains [σ] again at new points. One needs the coinduction step: the set of the values of [σ] at computable points w together with the computable points is closed under legs. This is standard, but §2.6 does not have it, and §8.5 should say it.

"A finite list of legs is read" is right as a statement about one observation. It should say that termination is claimed per observation.

## Calls that I checked and that hold

- `run_con` makes at most one `pull_inputs` and then one `replace`. The `replace` runs a term whose inputs are fixed, so it takes the branch where `same` holds.
- `push_op` calls `con_value` only on the arguments of the operation, at the families (srcs ▸ insᵢ) whose insᵢ is a source of the nested signature. This decreases by T-2. Arguments that are slots, or whose type does not mention the end, are left alone.
- `push_leg` gives (d ∘ x)⦃e⦄, whose evaluation forces x by the outer induction. Its result is a closure again if the target of the leg is the same last structure.
- At a carrier, clause 3 is h_X or |c| after x, with no further (con). The coherence |refl| ≡ 1 used for the witness is closed.

## S-1. At (lift) the sheet does not ask that the sources of C are over Γ

§8.3 says: "At (lift) and (mor) the sources of C are over Γ, by the condition of (con), so clause 6 is needed at (≡) only." That holds for (mor), whose condition is "all its sources are over Γ, and its target is a covariant expression". For (unit), the sheet says: "There is no condition on C."

The program is safe: at (lift) with a dependent input, `pull_inputs` refuses with "(con) at a type of maps whose input depends on the endpoint". But the sentence is false, and the refusal is not listed.

**Repair:** correct the sentence, and either add the case to §8.6, or extend clause 6 to (lift), where the back map would be 1 contracted along h. That needs its own termination argument.

## S-2. Refusals missing from §8.6

Besides the four reasons listed, the code refuses with:
- "(con) at the target …", for any former other than a carrier or end, a first or last structure, ⊗ or a residual;
- "(con) at a point without an operation";
- the (lift) case of S-1;
- "an object that varies in (lift)", which is reported as an internal error, although by the sheet it is a refusal, since C at (lift) may build its target from h.

None of these affects termination. But §8.6 claims to list "the reasons that a closed point can meet".

## The rest

The three cases of (con) and their names match sheet §6. (mor) has the condition that the note uses. (≡) has none, and the program handles a dependent input there through clause 6 and the leg case of T-1. Inputs that depend on the cell c, and not only on y, are refused (§8.6, item 3).

| Item | Status |
|---|---|
| T-1 | write the lexicographic measure into §8.5 |
| T-2 | computability at first structures as a least fixed point; the lemma relative to a point; the (lift) case by induction on the derivation |
| T-3 | computability at last structures as a greatest fixed point, and the coinduction step for (lift) into them |
| S-1 | correct §8.3 on (lift), and list the refusal or extend clause 6 |
| S-2 | complete §8.6 |
