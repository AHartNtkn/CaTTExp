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

## Second reading: the rewritten §8.5, and the sketch in §8.7

*2026-12-30, after PR 4692.*

### §8.5: holds, with one change to the measure

T-2, T-3, S-1 and S-2 are written in correctly. The least and greatest fixed points are stated. The lemma is relative to points below p(v⃗). The case of [σ] from a first structure is by induction on the derivation, and the one into a last structure is by coinduction. §8.6 now lists the refusals.

**U-1. The order of the last two components.** The measure is (inputs that mention the end, target, value). It fails at an infinitary source.

Take T = μ(X; sup : (N\X) → X) and x = sup(f). Clause 4 goes to f at the source N\X, where the target is smaller and the value is the same. The case A\F then evaluates f at a point n and goes to (f at n)⦃e⦄ at the target X, that is, T again. So the second component goes *up*, from N\X back to T, while only the third goes down. The text says that this point "is below x", which is true, but the lexicographic order looks at the target first.

**Repair:** put the value before the target, as (inputs that mention the end, value, target), where the value is the point of the nearest enclosing first structure. Or, more simply, use induction on the derivation that the point is computable at T. That derivation already contains the steps through N\X, and every step of the lemma goes to a proper part of it. With either repair, every case of the proof goes through as written.

### §8.7: the order is the right kind, and the claim needs two conditions

The multiset order (Dershowitz–Manna) on the letters r^±1, ordered by their place in Δ, is well-founded. Step 4 removes the last letter r, and a recursive call may add any finite number of letters smaller than r. Several calls on g′, each with a smaller multiset, are fine. Duplicating g′ *across sibling calls* does no harm. Steps 2 and 3 treat o and c as atoms, not letters. So the start (z ; m, z ; f, z ▹ c) is cancelled at once, and M counts only the letters.

Two things decide whether the claim "the inverse data of r brings in only earlier letters" holds:

1. **r must not occur in its own over-data, except through its ends.** The sheet allows r ▹ El only "for an earlier cell r". But in Rocq the over-data of a cell entry is typed by `over_ctx (from_declaration es)`, and `from_declaration es` = S (index of the declaration) includes the declared entry itself. So a term w, c or i that uses r as a cell seems to pass placement. If e₀ or its inverse data contains the letter r, step 4 can meet r again with the same multiset. The proof has to say that r occurs there only through its ends, and Rocq should check it, or argue why `over_ctx` already excludes it.
2. **Linearity inside one word.** "Points whose words consist of g′ and letters before r" has to hold as *multisets*. A letter q > r may occur in g′, since a path may use letters in any order. If one recursive call could get a word that contains g′ twice in a single path, then q would occur twice, and the order would not go down. This is part of the invariant that §8.7 already names as missing ("g has a word", kept by every rule). Its statement should include: *the letters ≥ r in a new word are at most those of g′, with their multiplicity.*

The rest of the sketch is consistent with the code as described. Step 6 builds a closure and adds no letter. Step 5 moves s with a κ, which is not a letter of Δ.

| Item | Status |
|---|---|
| U-1 | put the value before the target in the measure of §8.5, or use induction on the derivation of computability |
| U-2 | §8.7: show that r occurs in its own over-data only through its ends, and check it in Rocq or argue that `over_ctx` excludes it |
| U-3 | §8.7: state the invariant with multiplicities for the letters ≥ r |

### Answer to U-2: Rocq excludes it

*2026-12-30, "Review the Rocq port".* There is no gap. `over_ctx k t` says that t is the weakening of a term by k variables, so t mentions none of the last k. In `from_declaration es` = S (index of the declaration) the declared entry is the last of these k. So w, c and the inverse data of r are terms over the entries strictly before r. The condition was added for S166, and the comment above `from_declaration` gives the reason.

- **Rocq:** `ok_over_value`, `ok_over_cell` and the two rules for first parts in `Places.v` ask it, for w, c and every inverse datum.
- **Native:** `check_star` in `starsig.rs` asks it for the whole value (`star_mentions`).
- **Sheet:** §6 said it for the value w of an operation, but not in words for the value ω of a cell. It does now.
- **Test:** r : z ≡ z where only the second inverse datum mentions r. That datum is moved along r in a constant type, so it has the right type. Both checkers accept it as a term, and both refuse the signature, native with the message that the value mentions r (vignette 217, and `own_letter` in `rocq/Tests/Refused.v`).
- **If it were allowed,** an entry over its own value would have no condition, and (lift) with (β) would make any two values equal (vignette 90 has the example F.E ≡ G.E).

*For the proof in §8.7.* The letters of e₀ and its inverse data are variables of Δ before r, and their types mention r's ends, which are terms over the entries before r too. In e₀[υ] each such variable becomes υ_q, with q before r. The terms υ_q contain Δ, and with it the entry r under its binders. So the letters have to be counted as components υ_q, and not inside Δ.

## Third reading: §8.8 (closed cells as words), and U-3

*2026-12-30, after PR 4706.*

### §8.8: holds, with one invariant to add

The claim is about finding the word, since every cell without a clause is a generator by definition. The clauses are consistent with (con) and (con-β):
- clause 2 is (nat) at the cell type with the sides moved by N_u and N_v;
- clause 3 is clause 2 at h = [σ] together with υ_r⟨[σ]⟩ ≡ σ_r;
- clauses 4 and 5 follow the same pattern.

The tests match: degree 2 gives r · r, and twice gives r⁴.

**Whiskering on the right is covered.** In c ▹ [σ], a letter x ; υ_r ; y with y = 1 becomes x ▹ (N_u ; σ_r ; N_v⁻¹), and every other letter stays a letter. That is one pass over the letters, and σ_r is a part of the term [σ]. "A composite of good maps is good" then carries this through h₁ ; h₂.

**V-1. Whiskering on the left needs an invariant.** "A generator, a variable, and a map without a clause are good, because the letter whiskered by the map is a letter" is false on the left for an operation υ_d. Clause 5 fires on a letter p⦃h⦄ when it is whiskered by υ_d on the left. It gives M_u ; (υ_d ▹ p) ; M_v⁻¹, and υ_d ▹ p again needs υ_d to be good on the left, now at the word of p.

That is an induction on the cell being whiskered, not on the map. It goes down only if the letters of the word of p are smaller than the letter p⦃h⦄. Words are not subterms: they contain N, M, σ_r and β cells from clauses. So the proof needs this invariant: *every letter of the word of a term t is built from proper parts of t* (it holds for each clause as written, since each one uses only parts). Then left whiskering by υ_d is by induction on the size of the letters. Please add it to the proof, and make the bullet on generators say "good on the right; on the left, by the invariant".

**The list of generators.** The list is fine as a list of what §8.7 refuses. Two families are missing from it:
- the inverse data l and r of an (eqv) whose arrow is not "from an arrow";
- the cells given by an Inv rule, whose E3 clauses of §7.2 are not implemented here.

If they are generators in `cell.rs`, list them. If not, say which clause takes them.

### U-3: no counterexample. A simpler route that makes the condition hold by construction

**The argument in §8.7 is sound as far as it goes.** Over the entries before r, E, X and p are variables. A loop at e ; p that does not go through g would have to come from a loop of e in E, and a generic E has none. Lifts λ along paths from e ; p are cells of E at e, and step 3 removes them by moving e. Closed loops at s ; x, from a fixed S, do not return to e ; p without g⁻¹. So a reduced word meets g only at its ends.

I tried to build a counterexample with "central" loops of E, of the form g · K · g⁻¹ · M · g with M a loop of e. It needs a loop of e in E, which an open E does not provide. So I have none.

**What is missing for a proof** is as §8.7 says: the evaluation at closed points has to follow the reduced word of the open term.

**A route that avoids the question.** Step 4 evaluates |e₀^±1| "at a point with the word g′". Instead, first finish the recursive call z′ := |i⁻¹|(e, s, g′), and then apply |e₀^±1| to the value |i|(z′). The witness is the congruence along (e, s, g′) ≡ |i|(z′), which the recursive call returns.

Then every path that e₀ reads off its input is z′ ▹ c′, an atom that step 3 cancels at once. So the words that e₀ reaches contain only letters of e₀, which come before r by U-2, together with words already inside the value z′. Those have been evaluated, so they are covered by the induction of §8.5 on computability at W.

U-3 then holds with g′ replaced by nothing, and M(g₁) < M(g) is immediate. The cost is that the paths inside values at W must already be words, which is the invariant at E and Pb that §8.7 lists as missing anyway. This is how the circle already runs: e₀ = |i⁻¹| ; s ; |i| never reads g′.

| Item | Status |
|---|---|
| V-1 | §8.8: add the invariant that the letters of the word of t are built from proper parts of t, and do the left whiskering by υ_d by induction on letters |
| V-2 | §8.8: list the (eqv) data l, r and the Inv-given cells among the generators, or name their clause |
| U-3 | no counterexample. Suggested: apply e₀ to the value \|i\|(z′) instead of to (e, s, g′), which gives U-3 by construction |

## Fourth reading: the termination proof of §8.7, and the new clauses of §8.8

*2026-12-30, after PR 4714.*

**Verdict.** The structure of the proof is right, and it is better than the multiset order. A point whose word has the largest letter r is ≡ to a point t whose path has only letters before r. So the induction is on that largest letter, and U-3 is no longer needed. Two points remain, one of them substantial (X-2).

**X-1. Say "largest", not "last".** ρ(g) has to be the letter of g that comes latest *in the order of the signature*, not the last letter in the word. The step for |e_j^±1| uses "r_j is r or before it" for *every* letter r_j of g, and that holds only for the maximum. With that reading, the three steps check:
- z ; |i′| is in 𝒞, since c′ is an atom;
- each |e_j^±1| keeps 𝒞, since its letters come before r by U-2 and its paths have words in the letters of e_j and of v, by V-1 of §8.8;
- the final |i⁻¹| at t is the induction hypothesis.

(Place 1 of the request holds, given V-1. A cell of X that §8.8 keeps as a generator gives no word, and then step 1 refuses.)

**X-2. "S and W are over Γ" is not given by the sheet.** Place 2 of the request rests on it. A value over a first entry d : S⃗ → X is a term of ⋆ over S⃗, of the form t ; G (sheet §8), and the source S⃗ is any covariant expression. It can contain carriers of Δ. The object W of the value can be the total object of the El of a carrier.

*The smallest example, in the kernel as it stands* (corrected wording; no universe rule is involved). The rules are a carrier over ⋆ (sheet §6, *Bases*), a first entry whose source is that carrier (§6, grammar), and the first form t ; G of a term of ⋆, with G := El of a carrier (§8):
```
Δ := ( X over ⋆;   c : ⊤ → X  over ℤ;   d : X → X  over El_X;   r : c ≡ c  over the successor of ℤ )
```
The value over d is El_X itself, through t := 1_X, so the fibre over d(x) is the fibre over x. Here the source of d is S = X, and the object of its value is W = E, the total object of El_X. Neither is over Γ. A path of the circle-like kind through d(c), such as (c ◃ r) followed by its image under d, puts a cell of X into s, which is a point of S = X. Base change along that cell then brings in the letter r.

Then base change moves s by a cell κ of S, and κ ▹ d can be a cell of X whose word contains letters, possibly r itself, since κ is read off "s ; d and a ; x are the same word". The same holds for paths inside points of W. Then 𝒞 (letters before r) is not kept.

**Repair:** either refuse values over an entry whose source, or whose W, is not over Γ, and add that to the refusals of §8.7, or say where `over.rs` already refuses it ("the base point of", "an object that is no pullback" and "a value of another family" may cover some of it). The other option is to extend the measure to the letters inside s and W, which needs a separate argument.

**X-3. The other ways to stop.** "A value, or a refusal" leaves out the step limit of §8.6 item 8, and internal errors. Neither of these is a gap in the argument, but the claim should say "apart from the step limit".

**§8.8, the new clauses.**
- **Clause 6** holds. |eqv(t, …)| ≡ t ≡ |c|, and cells of type ≡ with equal arrows are equal (vignette 218). It makes no recursive call except the search for c.
- **Clause 2 for composites.** Moving h_X left past each operation turns the source of that operation into S(h). That is h_Y only if the source is a carrier Y. At a compound source it is 1⟨h⟩, and the next step is no longer of the form "h_X before an operation". So N_u is defined when every operation after the first has a carrier as the source that the next one meets. Otherwise the side stays a generator. Please say so in the clause, or in the list of generators.

| Item | Status |
|---|---|
| X-1 | write "the letter of g that comes latest in the order of Δ" |
| X-2 | sources and W over Γ: enforce and list it as a refusal, or extend the measure |
| X-3 | add the step limit to the claim |
| clause 2 | say when N_u exists for composites |

## Fifth reading: active letters and condition (P)

*2026-12-30, after PR 4724.*

**Verdict.** Active letters are the right refinement. Places (1) and (2) of the request hold. Place (3) holds for the base point a, but **W needs a condition too** (Y-3).

**Y-1. Place (1) holds, for a simpler reason.** Every atom of κ ▹ d ends in the operation d, so no letter in it is active, whatever κ is made of. The list "β cells and the cells k of step 5" is also incomplete: when |e_j| is a map over S, its cell o : e_j ; pb ≡ pb (sheet §6, *Bases*: a cell of families is a map m with a cell o) becomes part of κ too. This is harmless, by the same reason. Suggested wording: "κ is a cell of S, so every atom of κ ▹ d ends in d and is not active".

**Y-2. Place (2) holds, given two refusals.** The only clause that rewrites "letter, then map" is clause 3 of §8.8. It fires only for a map out of the letter's own first structure. For a letter of Δ that is recursion out of a structure over ⋆, which is refused (§8.7). (con) at a signature over ⋆ is refused by `con.rs`, because `read` needs `sig_stars(b)` to be empty.

For a letter ℓ of another structure A, clause 3 replaces ℓ ▹ [σ] by σ_ℓ, which may hold active letters of Δ. But these are parts of a term: of g, where step 1 counts them before ρ(g) is taken, or of e_j, where U-2 puts them before r_j. Please name these two refusals in the proof, since the claim depends on them.

**Y-3. W needs a condition, or an argument.** "W needs no condition" does not follow. The value over an entry is t ; G (§8). For G := El_X and t not the identity, W is the pullback Pb(p, t) over X, and its points hold a path of X. The smallest case:
```
Δ := ( X over ⋆;  c : ⊤ → X over ℤ;  d₁ : X → X over El_X;  r : c ≡ c over the successor;  d₂ : X → X over d₁ ; El_X )
```
Here W for d₂ is Pb(p, d₁). A point z of it has a path z ▹ o : e ; p ≡ x ; d₁, which may hold active letters in its middle, r among them.

At a point over d₂ the input e is z ; m, and ρ(g) does not count the letters of z. The evaluation of e_j can reach |i⁻¹| for d₁ at z, or at a point made from z's path and letters of e_j, and its active letters may be ≥ r. Then the induction hypothesis is not available. That is the same obstacle that (P) avoids for S.

There are two repairs:
- extend (P) to the object of every value, so that W is not made from a pullback over X (in the example of X-2, W = E, so it holds);
- or define the level of a point as the largest active letter *anywhere in it*, nested paths included, and show that the term t that replaces (e, s, g) has a smaller level. That is the open case without (P), in another form.

| Item | Status |
|---|---|
| Y-1 | reword "what comes back in step 6": κ ▹ d ends in d |
| Y-2 | name the two refusals that place (2) needs |
| Y-3 | add W to (P), or give the argument with nested paths |
