# Comparing two translations of the kernel up to ≡

*2026-12-23, thread "Move the formalization to Rocq". Argument level. A first version was read by "Review the Rocq port"; the order on heads (§3), the case (coh′) (§4) and §5 were changed after that reading (§5 again later the same day, not yet read), and read again. For ledger S116 (e), and for the images left open in S129. The steps marked (R) are machine-checked at examples in `rocq/Core/ComparisonExamples.v`.*

## 1. The question

Let m and n be two maps from the terms of the kernel to its terms that commute with substitution and send typed terms to typed terms, as D does (`kernel_dual_ok`, `rocq/Core/ContractDuality.v`). When are mt and nt joined by a cell for every typed t?

Two cases are wanted.
- **D twice.** m = D ∘ D and n the identity. The two differ literally. D sends refl_u to refl_(Du), whose context lists the cells of a sphere in the standard order, so going there and back can exchange two parallel cells of the context (`ContractDualityExamples.v`, `twice`).
- **D on structures** (S129). D of a row's result and the result of the row at the dual index are two readings of one type, whose components are written with different ends (`structures-duality-d.md` §2).

mt and nt have types mA and nA, which are not literally equal, over the contexts mΓ and nΓ. So the comparison has to transport.

## 2. The comparison of contexts, types and terms

For a context Γ, define Γ̂ over mΓ. For each entry x : A of Γ it has three entries:

> x : mA,  x′ : nA′,  x̂ : T_A(x) ≡ x′.

Here nA′ is nA with each variable y replaced by y′. T_A takes a cell of type mA to one of type nA′:
- T_⋆(x) = x.
- For A = (t → u) over B, the ends of A have comparisons t̂ : T_B(mt) ≡ nt′ and û : T_B(mu) ≡ nu′. T_A(x) is T_B(x) composed with the inverse of t̂ in front and with û behind. The same for A = (t ≡ u).

As a term, T_A is one coherence of the first form for each shape of type. Its context is two spheres, the comparisons between them and a cell x in the first. Contraction of the comparisons leaves the disk with x on top. (R, for cells of dimension 1 and 2, and for ≡ in place of the top arrow.)

A comparison of t : A in Γ is a term t̂ : T_A(mt) ≡ nt′ over Γ̂. For a variable it is x̂. For a term F[s] it is F̂[ŝ], where F̂ is the comparison of F at its variables and ŝ consists of the ms, ns′ and the comparisons of the terms of s. So t̂ is defined by recursion on t, and it commutes with substitution on the nose. This is the shape of a parametricity translation, with ≡ as the relation. No uniqueness of the cells x̂ is used, because every term has one derivation up to the choice of premises, and no two comparisons of one term have to be matched.

What is left is F̂, for each head F with arity Δ and result R:

> F̂ : T_R(mF) ≡ nF′ over Δ̂.

## 3. One coherence for each head

Contract all entries x̂ of Δ̂. Each x̂ : T_A(x) ≡ x′ has at its right end the variable x′, which T_A(x) does not mention. For A = ⋆ both ends are variables, and x′ goes, as the later one. No type mA mentions a primed variable. So the contraction exists, it leaves mΔ in its order, and its substitution κ sends x′ to T_A(x) and x̂ to refl. Call κ the diagonal. In Rocq there is a limit: refl of a cell between multimaps in a middle gap is not typed yet, so there the contraction is refused (S127 (i)).

By (coh′), with the generic cell of type ≡ as pattern, a term over mΔ

> F° : (T_R(mF) ≡ nF′)[κ]

gives F̂ over Δ̂. The value F° may be any term, since it is an argument of the pattern. (R: `former_ok`, for H : (X, h : F X → X) ⊢ F X → X, where the comparison of the entry h contains the comparison of the former F.)

**Theorem (argument level).** If every row of the table has a value F° at the diagonal, then mt and nt are joined by t̂ : T_A(mt) ≡ nt′ over Γ̂, for every typed Γ ⊢ t : A.

*Proof.* t̂ and Γ̂ are built as in §2, from F̂ for the heads F that occur. F̂ itself uses the comparisons of the heads that occur in the arity and in the result of its row. These need not occur in the derivation of F[s]: the result of (coh-β) contains the (coh′) head. So the induction is on heads together with their indexes, by the order in which (G, j) comes before (F, i) when G at j occurs in the arity or the result of the row of F at i. An index is closed, so substitution changes no index, and the heads of a type A[κ] are those of A and of κ. The order is well founded, which is proved below. The kinds of row are:
- (coh) at i: the arity and result are parts of i. So are the heads in them, with smaller indexes.
- (coh′) at i: the same.
- (coh-β) at i: the heads are those of parts of i, (coh′) at the same i, and coherences refl in κ.
- (eqv) and its second name: the heads are coherences over spheres, and the second name has the first at the same index.
- An opaque definition: earlier ones.
- The structure rows: form, gen, lift, the lift cell, (nat), (unit) and the β-rows at one index occur in each other's types, with (nat) at the smaller indexes of earlier entries.

**The order is well founded for the whole table of the kernel (R).** `rocq/Core/KernelDecidable.v`, `kernel_falls`: there is a rank, a number computed from a head and its index, such that every head in the premises, the arity and the result of a row, also inside indexes, has a smaller rank than the row's own head, whenever the premises of the row hold. It was proved to decide typing, and it is the order used here. A coherence `coh` has no rank of its own; its comparison comes after those of the heads in its context and type, by size. In §6 there are two pairs of maps. The comparisons for (identity, identity) use only comparisons of the same kind, so they are built first, along the rank. Those for (D, row at the dual index) come after, along the rank of the row's head.

The coherences named for (coh-β) and (eqv) are over contexts of cells only, so their comparisons are single coherences of the first form (§4). ∎

A row may use the comparisons of its premises when it gives F°, since they are smaller derivations too. This is needed for rows whose index contains terms.

## 4. The values for the rule for ≡

- **(coh) at contexts and types built from variables and coherences.** Here m and n are assumed to send a coherence to a coherence, over a context that contracts to a pasting context. D ∘ D and the identity do this; an arbitrary pair of maps as in §1 need not. F° is a cell of type ≡ between two coherences over mΔ. Contracting the entries of type ≡ of mΔ leaves a pasting context, and the two sides become parallel terms built from variables and coherences. That they are parallel is not enough for a coherence ≡ between them: in D², f and g are parallel. The condition of the rule (`gray_coherence`, a hypothesis of `pure_eqv_ok`) asks that each side uses every variable and that the two sides have the same value. Both hold. F is an instance of (coh), so each side is a coherence over the whole context. In the coherence case its value is an identity, on the same boundary for both sides. In the operation case it is the whole diagram, for both sides. T only composes with cells of type ≡, whose values are identities. (R: `composite_ok`, which is even over all of Δ̂ at once.) For contexts with multimaps the same holds by the sheet's rule, which gives a coherence over a context with cells of type ≡ the value of its contraction. The Rocq table does not read this value yet for multimaps with a number of inputs other than one, so the check there is refused (S146).
- **(coh′).** Here m and n are assumed to send refl to refl, and the κ of a row to the κ of its image. D does this (`contraction_dual`). F̂ is built over Δ̂ directly. Let c : u ≡ y be an entry that the rule contracts. (coh-β) applies to mF where c is refl, and to nF′ where c′ is refl. At the diagonal only the first holds, since c′ is T(refl) there, which is joined to refl but not equal to it. So each side is contracted on its own.
  1. Contract c, with y := mu, and c′, with y′ := nu′. Both have a variable at the end y, y′. What is left of the comparisons of y and c is ŷ : T(mu) ≡ nu′ and ĉ : T(refl) ≡ refl, where T is transport along û and ŷ. Here û is the comparison of u, a term over the earlier entries.
  2. Replace ĉ by a cell k : û ≡ ŷ. Over variables a, a′, p : T(a) ≡ a′, b, b′, q : T(b) ≡ b′ and c : a ≡ b, c′ : a′ ≡ b′, the cells ĉ : T(c) ≡ c′ and the cells T(c)⁻¹ ; p ; c′ ≡ q determine each other (T(c) is transport along the comparisons at the ends of the type B, so at objects it is c): there are maps both ways, and ĉ comes back up to ≡. Each is one coherence of the first form. (R, at objects: `to_end`, `to_cell`, `round_trip`.) At c, c′ := refl and p := û the second type is joined to û ≡ ŷ (R: `around_refl`). So a term given for the ĉ that comes from k gives one for every ĉ. Later entries of Δ̂ may mention ĉ, and one instance moves them too: over k, ĉ and r : ĉ(k) ≡ ĉ, with the later entries after them, contract r. This leaves the later entries at ĉ(k), and k is contracted next. Then put the image of ĉ for k and the round trip for r, and the later entries stay as they were.
  3. Contract k, with ŷ := û. Now only the comparisons of Γ₀ are left. mF is at its κ and nF′ at its own.
  4. By (coh-β) both sides are joined to their patterns at mρ and nρ′. The patterns are coherences, compared by the case above, at the comparisons of the terms of ρ, which are premises. The type of this comparison is written with the comparison of refl_u, where step 3 has the ĉ that comes from k = refl. Both are cells T(refl_u) ≡ refl_u′ over u, u′ and û, a context that contracts to u, so they are joined, and the comparison is moved along that.

  Several contracted entries are taken one after another, in the order of the contraction.
- **(eqv).** Let c be the transported mF and c′ the reading nF′ at the diagonal, both of type t ≡ u, with the cells of the row's second name b : |c| ≡ t (transported) and b′ : |c′| ≡ t. Put q := b ; b′⁻¹ : |c| ≡ |c′|. The map from c ≡ c′ to |c| ≡ |c′| has an inverse on both sides (`Core/ArrowInverse.v`). Take F° to be the inverse image of q, so that |F°| ≡ q. That is the value for the first name. For the second name the two readings are b and b′, and T moves b along F°, which gives |F°|⁻¹ ; b ≡ q⁻¹ ; b ≡ b′. So the choice of F° through q is what makes the second value exist. In the type of the second value the first name occurs through F̂ at the diagonal, which is F° only up to (coh-β), so the value is moved along that cell too.

## 5. Heads that both maps keep

Let F be a head that m and n keep, with its index, so its arity Δ and result R are kept literally too. Then F° is not refl: at the diagonal, x′ is T_A(x) at comparisons that are refl, which is joined to x but not equal to it. This section builds F̂ from the entries of Δ, and not from F.

**Unit cells.** Let A be a type with a comparison t̃ : T_B(t) ≡ t for each end t of A over B, and a cell j_t : t̃ ≡ η(t). Then T_A, taken at these t̃, has a cell η_A(x) : T_A(x) ≡ x for every x : A, by recursion on the dimension of A. At ⋆, T is the identity and η_⋆(x) is refl. At A = (t → u) or (t ≡ u) over B it is one coherence: its context has the ends of B with their comparisons and joining cells, then t, t̃, j_t, u, ũ, j_u and x, and x is an argument. The joining cells take away the t̃, which leaves the disk. Which t̃ and j are used is part of η_A. "x̃ : T_A(x) ≡ x is joined to the unit cell" means that a cell x̃ ≡ η_A(x) is given, at the T_A of x̃. (R: `unit_joined` for ends that are objects, `unit2_joined` for ends of dimension 1. Without the joining cells the second is refused, `unit2_unjoined`. Higher dimensions are argued only.)

**Claim (argument level).** Let F be kept, and let every head G in Δ and R be kept and have a comparison Ĝ such that Ĝ at (x, x, x̃), with each x̃ joined to its unit cell, is joined to the unit cell of G. Then F has such a comparison F̂ too.

*Argument.* The comparisons t̂ of the terms t in Δ and R are the ones of §2, by recursion on t from the Ĝ. At (x, x, x̃) they are joined to unit cells: for G[s] by the assumption on Ĝ, at the comparisons of s. F̂ : T_R(F) ≡ F′ over Δ̂ is built by going through the entries of Δ, first to last.
1. Suppose that the earlier entries are at (x, x, x̃), joined to their unit cells. The ends of the type A of the next entry are terms over the earlier entries, so their comparisons are joined to unit cells, and there is θ := η_A(x) : T_A(x) ≡ x.
2. A cell x̂ : T_A(x) ≡ x′ and a cell w : x ≡ x′ determine each other (w = θ⁻¹ ; x̂), and x̂ comes back up to ≡. So it is enough to give the goal at the x̂ that comes from w. Later entries may mention x̂. They are moved too: over w, x̂ and r : θ ; w ≡ x̂, with the later entries after them, contract r and w together. (R: `trade_later`, `trade_back`, `trade_returns`, for a 1-cell with a later entry over its comparison.) This leaves x′ := x and x̂ := θ ; refl, which is joined to θ.
3. After the last entry the goal is T_R(F) ≡ F. The ends of R are terms over Δ, so their comparisons are joined to unit cells, and η_R(F) is the value.
4. F̂ at (x, x, x̃) is joined to the unit cell of F. There each w is joined to refl, and by (coh-β) each contraction gives back its value, moved along the cells between the two ways around. These are cells over x, θ, w and r alone, a context that contracts, so they are joined to refl. ∎

F itself is only an argument, in step 3. The heads in Δ and R come before F in the order of §3, so the claim is used by induction along that order. It is the order of §3, for the same heads. t̂ is still defined by recursion on t as in §2, so it commutes with substitution literally, also at F[s] where m and n differ on s.

R: `kept_ok` builds F̂ for H : (X, h : F X → X) ⊢ F X → X with F and H kept, with no value assumed. It takes a shorter way at the entry h: it contracts ĥ with h′ := T h, and then uses the cell h ≡ T h. `kept_twice` does it for H(X, H(X, h)) as one term. Part 4 is not checked.

(An earlier version of this section compared a term that both maps keep as a whole, without going into it. The result is joined to the comparison of §2 and not equal to it, so it does not have the type that a head over it needs. Found by "Review the Rocq port", with the later-entry check of step 2.)

The induction on the depth of the components in `structures-duality-d.md` §3, where the move for (unit) is dependent on the one for (nat), is this statement at its examples.

## 6. The two cases

**D twice.** For a context Γ whose types are built from variables, DDΓ = Γ literally, and the cells x̃ of §5 give T_A(DDt) ≡ t over Γ, where T_A is joined to the identity. If the type A contains only variables too, this gives DDt ≡ t. For the other contexts and types DDA and A differ in general, and the statement is the one with T_A. The statement "DDt ≡ t for every typed t" in S116 (e) is therefore not typed as it stands. The theorem is its correct form. For the kernel with the rule for ≡ alone it needs §4 only, with the planar case left open there. For the structure heads it needs their images (S129), since D ∘ D is defined only where D is.

**The images of S129.** Here the theorem is used before D is defined on the head. Let F be a row with arity Δ and result R, and let F′ be the row at the dual index, with arity Δ′ and result R′. DΔ and Δ′ list the same entries, and corresponding types differ by comparisons of smaller terms and, at ≡, by the order of the ends: at an entry or result of type ≡, D exchanges the ends and the row at the dual index does not, so T there includes the inverse, which is one coherence of the first form. At → no inverse is needed, because the row at the dual index is reversed as well. So T gives a substitution e : DΔ → Δ′ (each entry transported), and the image of F is T_R⁻¹(F′[e]), that is, F′[e] transported back along the comparison of the types DR and R′. When the type R is over objects, T_R⁻¹ is one coherence of the first form (R: `back_ok`), and so is the value at the diagonal, T_R(T_R⁻¹(y)) ≡ y at y := F′[e] (R: `cancel_ok`).

When R is over a type B whose cells move, T_R⁻¹ is not one coherence over the comparisons f̂ : T_B(f) ≡ f′ and ĝ : T_B(g) ≡ g′ of the ends of R. A cell z : f′ → g′ or z : f′ ≡ g′ becomes a cell between T_B(f) and T_B(g), and no contraction removes it (R: `back2_refused`; found by "Encode BREP β on cells and telescopes"). It is one coherence over comparisons that point the other way, f̃ : T_B⁻¹(f′) ≡ f, where f is the variable that goes (R: `back2_ok`, at → and ≡). The two kinds of comparison determine each other by coherences, and f̂ comes back up to ≡ (R: `orientations`, `hat_comes_back`). So:
- T_R⁻¹ is the coherence over f̃, g̃, at the f̃, g̃ that come from f̂, ĝ;
- over f̃, g̃ and z, with f̂, ĝ taken from f̃, g̃, the cell T_R(T_R⁻¹(z)) ≡ z is one coherence (R: `cancel2_ok`, at → and ≡);
- at the f̃, g̃ that come from the given f̂, ĝ, this cell is about T_R at the f̂ that comes back. It is moved to T_R at f̂ along the cells of `hat_comes_back`, by one use of (coh′) for each end. This last step is argued, not checked.

In every dimension the same is expected, by recursion on R. The checks are at dimension 2.

§5 is needed here too, at rows whose index holds terms (found by "Encode BREP β on cells and telescopes"; this note said the opposite before). Let C be a term or type that the index holds, over a context Ξ, as in (unit) and (nat).
- *Ξ has no component of a morphism at an operation or cell, or C does not use one.* Then the dual index holds D(C). One reading of C in the row is D(C) at the x, and the other is D(C) at the x′. They are compared by the pair (identity, identity) on u := D(C), which keeps every head, also the structure heads in u. So û is defined by recursion on u as in §2, from the Ĝ of the claim in §5, for the heads G of u.
- *C uses such a component.* It is a cell of type ≡, which D reverses and the row at the dual index does not. So D(C) is over DΞ, and the context of the row at the dual index is another one, Ξ′. The dual index has to hold C′ := D(C)[e′], where e′ : Ξ′ → DΞ turns each such component back. With D(C) itself the row at the dual index has an arity that is not a context, and with the component inverted it is typed. (Found and run by "Review the Rocq port" at (unit) with C := the type of the cell of (lift) at the successor over ℕ. An earlier version of this section missed it.) Now the readings are D(C) at the x and D(C) at e′(x′). This is again u := D(C) compared with itself by the pair (identity, identity), but at the two substitutions x and e′(x′). They are compared entry by entry.
  - If the ends a, b of the component x use no component that is turned, x̂ : T(x⁻¹) ≡ x′ gives T(x) ≡ x′⁻¹ by one coherence. This is enough for C := the type of the cell of (lift) at the successor, where only the component at zero is used.
  - If they do, x′ has the ends a″, b″ of the dual row, and e′(x′) needs the ends Da[e′], Db[e′], in which the earlier component is turned twice. So e′ also moves along cells m : a″ ≡ Da[e′] and k : b″ ≡ Db[e′]. Each end now has two comparisons: p : Da ≡ Da[e′] from the pair (identity, identity), which the type of the entry uses, and q : Da ≡ a″ from the pair (D, row at the dual index), which x̂ uses. Cells q ; m ≡ p, for both ends, are needed. With them the entry of ŝ is one coherence, and without them it is refused. **Open:** to build these cells. They say that comparisons compose: q compares D with the row at the dual index, m that row with D at e′, and p D with D at e′. This is expected for the comparisons of any three maps, head by head from the diagonal, by the induction along the entries as in part 4 of §5. The smallest example known is C := (h ≡ h) for h the component at the successor over ℕ.

  (R, for cells between objects: `turned_ok`, `turned_unjoined`, `turned_joined`; found by "Review the Rocq port".)

In both cases the comparison of u is put at a substitution ŝ, and by §2 this is literal. The rest of the row, for example the cells of (lift) that the row puts into C for its generic entries, is a further substitution, from the pair (D, row at the dual index). If two ends of a type come from the index and the row in different ways, their common base has to have one reading; this is not checked for each kind of row. That the images of the rows go through with this is not checked. The value does not have to be found by induction on the depth of the components either (observation of "Encode BREP β on cells and telescopes", which read §§5 and 6). The choices in the examples (invert a component, invert the result, move it) are T for the types that occur there. What has to be shown for each kind of row is only that DR and R′ are compared, that is, that the heads inside R have comparisons, and that these come earlier in the order of §3. That thread checks the order by computation on its example rows.

**State on the survey rows of S129** (`rocq/Core/StructuresDualGeneralTable.v`, by "Encode BREP β on cells and telescopes"). T_R⁻¹(F′[e]), with the comparisons found by recursion on terms, computed once per head, and the cancellation as the value, gives an image of the dual type at 22 of the 29 rows of the survey and at 5 of its 9 lift cells of last structures. Only the entries whose two readings differ are tripled. At the rows over the interval the base then does not move, so f̃ is not needed there. The lift cell at E3 and (nat-β) at E3 and at Q pass in separate runs. Over 38 rows the chains of the order of §3 have length at most 6 (computed for heads that occur as formers in arities and results).

**The four rows that are refused** are (nat-β) at Ep3, (unit) at C := the type of the cell of (lift) at the successor, and the cells of (lift) of the last structures at Ep2 and Ep3. The construction reports a variable against (nat) there. That pair comes from reading a type ≡ with its ends in the wrong order, one of the two orders that it tries. A comparison of a variable with (nat) is not needed. The order that is right stops at one of two other places (computed 2026-12-28 with a trace of the construction, which is not in the repository; the repairs are not yet in the construction).
- *Two whiskerings with exchanged ends* ((nat-β) at Ep3, the lift cells at Ep2 and Ep3). Write W(a, b, c) for the whiskering u ; c : u ; a ≡ u ; b of a cell c : a ≡ b, as the (coh′) term that a row uses. D reverses c, and the row at the dual index has the reversed entry. So the row at the dual index holds W(b, a, c), and the term to compare it with is D(W(a, b, c)). Paired argument by argument, the first asks a against b, at an entry that is not tripled, and this is refused. The two terms are over the same variables, a, b and c among them, and have the same type. They are compared as wholes: contract c. Both sides are then (coh′) at refl, and (coh-β) joins each to refl of u ; a. The composite of the two is the value. (R, for 1-cells a and b: `rocq/Core/ExchangedEnds.v`, `joined`. The two refl there are one identity coherence with its ends in two orders, and one more coherence joins them.) This is the case (coh′) of §4, where each side is contracted on its own, and it is the same exchange as in `twice` for D ∘ D. So for two (coh′) heads the pairing of the entries is not given by their places. If the arguments of one are variables that are the arguments of the other in another order, the comparison is over the common variables.
- *A component that is turned* ((unit)). The row puts the cell of (lift) at the successor for a component x of h. The other side is the inverse of a transported cell, from e′. These are not two readings of one head. Here the entry of ŝ is T(x) ≡ x′⁻¹, the one coherence made from x̂ : T(x⁻¹) ≡ x′, with x̂ the comparison of the lift cell with the lift cell at the dual index. That is the second case of the list above, with ends that use no turned component.
