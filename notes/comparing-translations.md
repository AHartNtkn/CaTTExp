# Comparing two translations of the kernel up to ≡

*2026-12-23, thread "Move the formalization to Rocq". Argument level. A first version was read by "Review the Rocq port"; the order on heads (§3), the case (coh′) (§4) and §5 were changed after that reading, and read again. For ledger S116 (e), and for the images left open in S129. The steps marked (R) are machine-checked at examples in `rocq/Core/ComparisonExamples.v`.*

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

**Theorem (argument level).** If the order on heads in the proof is well founded and every row of the table has a value F° at the diagonal, then mt and nt are joined by t̂ : T_A(mt) ≡ nt′ over Γ̂, for every typed Γ ⊢ t : A.

*Proof.* t̂ and Γ̂ are built as in §2, from F̂ for the heads F that occur. F̂ itself uses the comparisons of the heads that occur in the arity and in the result of its row. These need not occur in the derivation of F[s]: the result of (coh-β) contains the (coh′) head. So the induction is on heads together with their indexes, by the order in which (G, j) comes before (F, i) when G at j occurs in the arity or the result of the row of F at i. An index is closed, so substitution changes no index, and the heads of a type A[κ] are those of A and of κ. The order has to be well founded, and this is checked for each kind of row:
- (coh) at i: the arity and result are parts of i. So are the heads in them, with smaller indexes.
- (coh′) at i: the same.
- (coh-β) at i: the heads are those of parts of i, (coh′) at the same i, and coherences refl in κ.
- (eqv) and its second name: the heads are coherences over spheres, and the second name has the first at the same index.
- An opaque definition: earlier ones.
- The structure rows: form, gen, lift, the lift cell, (nat), (unit) and the β-rows at one index occur in each other's types, with (nat) at the smaller indexes of earlier entries. Their order isn't checked here; it belongs to S129.

The coherences named for (coh-β) and (eqv) are over contexts of cells only, so their comparisons are single coherences of the first form (§4). ∎

A row may use the comparisons of its premises when it gives F°, since they are smaller derivations too. This is needed for rows whose index contains terms.

## 4. The values for the rule for ≡

- **(coh) at contexts and types built from variables and coherences.** Here m and n are assumed to send a coherence to a coherence, over a context that contracts to a pasting context. D ∘ D and the identity do this; an arbitrary pair of maps as in §1 need not. F° is a cell of type ≡ between two coherences over mΔ. Contracting the entries of type ≡ of mΔ leaves a pasting context, and the two sides become parallel terms built from variables and coherences. That they are parallel is not enough for a coherence ≡ between them: in D², f and g are parallel. The condition of the rule (`gray_coherence`, a hypothesis of `pure_eqv_ok`) asks that each side uses every variable and that the two sides have the same value. Both hold. F is an instance of (coh), so each side is a coherence over the whole context. In the coherence case its value is an identity, on the same boundary for both sides. In the operation case it is the whole diagram, for both sides. T only composes with cells of type ≡, whose values are identities. (R: `composite_ok`, which is even over all of Δ̂ at once.) For contexts with multimaps the same is expected, but the planar condition on the two sides has to be checked.
- **(coh′).** Here m and n are assumed to send refl to refl, and the κ of a row to the κ of its image. D does this (`contraction_dual`). F̂ is built over Δ̂ directly. Let c : u ≡ y be an entry that the rule contracts. (coh-β) applies to mF where c is refl, and to nF′ where c′ is refl. At the diagonal only the first holds, since c′ is T(refl) there, which is joined to refl but not equal to it. So each side is contracted on its own.
  1. Contract c, with y := mu, and c′, with y′ := nu′. Both have a variable at the end y, y′. What is left of the comparisons of y and c is ŷ : T(mu) ≡ nu′ and ĉ : T(refl) ≡ refl, where T is transport along û and ŷ. Here û is the comparison of u, a term over the earlier entries.
  2. Replace ĉ by a cell k : û ≡ ŷ. Over variables a, a′, p : T(a) ≡ a′, b, b′, q : T(b) ≡ b′ and c : a ≡ b, c′ : a′ ≡ b′, the cells ĉ : T(c) ≡ c′ and the cells T(c)⁻¹ ; p ; c′ ≡ q determine each other (T(c) is transport along the comparisons at the ends of the type B, so at objects it is c): there are maps both ways, and ĉ comes back up to ≡. Each is one coherence of the first form. (R, at objects: `to_end`, `to_cell`, `round_trip`.) At c, c′ := refl and p := û the second type is joined to û ≡ ŷ (R: `around_refl`). So a term given for the ĉ that comes from k gives one for every ĉ. Later entries of Δ̂ may mention ĉ, and one instance moves them too: over k, ĉ and r : ĉ(k) ≡ ĉ, with the later entries after them, contract r. This leaves the later entries at ĉ(k), and k is contracted next. Then put the image of ĉ for k and the round trip for r, and the later entries stay as they were.
  3. Contract k, with ŷ := û. Now only the comparisons of Γ₀ are left. mF is at its κ and nF′ at its own.
  4. By (coh-β) both sides are joined to their patterns at mρ and nρ′. The patterns are coherences, compared by the case above, at the comparisons of the terms of ρ, which are premises. The type of this comparison is written with the comparison of refl_u, where step 3 has the ĉ that comes from k = refl. Both are cells T(refl_u) ≡ refl_u′ over u, u′ and û, a context that contracts to u, so they are joined, and the comparison is moved along that.

  Several contracted entries are taken one after another, in the order of the contraction.
- **(eqv).** Let c be the transported mF and c′ the reading nF′ at the diagonal, both of type t ≡ u, with the cells of the row's second name b : |c| ≡ t (transported) and b′ : |c′| ≡ t. Put q := b ; b′⁻¹ : |c| ≡ |c′|. The map from c ≡ c′ to |c| ≡ |c′| has an inverse on both sides (`Core/ArrowInverse.v`). Take F° to be the inverse image of q, so that |F°| ≡ q. That is the value for the first name. For the second name the two readings are b and b′, and T moves b along F°, which gives |F°|⁻¹ ; b ≡ q⁻¹ ; b ≡ b′. So the choice of F° through q is what makes the second value exist. In the type of the second value the first name occurs through F̂ at the diagonal, which is F° only up to (coh-β), so the value is moved along that cell too.

## 5. Heads that both maps keep

If m and n send F to F, over the same index, F° is not refl: at the diagonal, x′ is T_A(x) at comparisons that are refl, which is joined to x but not equal to it. So one more statement is proved beside the theorem. Take m = n, over Γ alone. For each entry x : A there is a comparison x̃ : T_A(x) ≡ x, and for each term t : A the comparison t̂ at x′ := x, x̂ := x̃ is joined to the unit cell η_t. Here η_t : T_A(t) ≡ t is the unit coherence, where T_A is taken at the unit cells of the ends of A; at an object it is refl.
- The cell x̃ exists by the statement for the ends of A. If the comparisons p, q of the ends are joined to their unit cells, transport along p and q is joined to the identity, by one coherence. (R: `unit_joined` for ends that are objects, `unit2_joined` for ends of dimension 1. Without the joining cells the second is refused, `unit2_unjoined`.)
- For a former F that is kept, F° can be chosen so that F̂ at (x, x, x̃) is joined to η_F. The pairs (x′, x̂ : T(x) ≡ x′) contract to (x, x̃) as well as to (T(x), refl), so a value at the first is moved to a value at the second. η_F at (x, x, x̃) is such a value, once T_R there is joined to T_R at the unit cells, which is the statement for the ends of R. What has to be proved is that this move and (coh-β) give back η_F. This is not written out.

The induction on the depth of the components in `structures-duality-d.md` §3, where the move for (unit) is dependent on the one for (nat), is this statement at its examples.

## 6. The two cases

**D twice.** For a context Γ whose types are built from variables, DDΓ = Γ literally, and the cells x̃ of §5 give T_A(DDt) ≡ t over Γ, where T_A is joined to the identity. If the type A contains only variables too, this gives DDt ≡ t. For the other contexts and types DDA and A differ in general, and the statement is the one with T_A. The statement "DDt ≡ t for every typed t" in S116 (e) is therefore not typed as it stands. The theorem is its correct form. For the kernel with the rule for ≡ alone it needs §4 only, with the planar case left open there. For the structure heads it needs the values at the diagonal, which wait for the images of S129, since D ∘ D is defined only where D is.

**The images of S129.** Here the theorem is used before D is defined on the head. Let F be a row with arity Δ and result R, and let F′ be the row at the dual index, with arity Δ′ and result R′. DΔ and Δ′ list the same entries, and corresponding types differ by comparisons of smaller terms and, at ≡, by the order of the ends: at an entry or result of type ≡, D exchanges the ends and the row at the dual index does not, so T there includes the inverse, which is one coherence of the first form. At → no inverse is needed, because the row at the dual index is reversed as well. So T gives a substitution e : DΔ → Δ′ (each entry transported), and the image of F is T_R⁻¹(F′[e]), that is, F′[e] transported back along the comparison of the types DR and R′. When the type R is over objects, T_R⁻¹ is one coherence of the first form (R: `back_ok`), and so is the value at the diagonal, T_R(T_R⁻¹(y)) ≡ y at y := F′[e] (R: `cancel_ok`).

When R is over a type B whose cells move, T_R⁻¹ is not one coherence over the comparisons f̂ : T_B(f) ≡ f′ and ĝ : T_B(g) ≡ g′ of the ends of R. A cell z : f′ → g′ or z : f′ ≡ g′ becomes a cell between T_B(f) and T_B(g), and no contraction removes it (R: `back2_refused`; found by "Encode BREP β on cells and telescopes"). It is one coherence over comparisons that point the other way, f̃ : T_B⁻¹(f′) ≡ f, where f is the variable that goes (R: `back2_ok`, at → and ≡). The two kinds of comparison determine each other by coherences, and f̂ comes back up to ≡ (R: `orientations`, `hat_comes_back`). So:
- T_R⁻¹ is the coherence over f̃, g̃, at the f̃, g̃ that come from f̂, ĝ;
- over f̃, g̃ and z, with f̂, ĝ taken from f̃, g̃, the cell T_R(T_R⁻¹(z)) ≡ z is one coherence (R: `cancel2_ok`, at → and ≡);
- at the f̃, g̃ that come from the given f̂, ĝ, this cell is about T_R at the f̂ that comes back. It is moved to T_R at f̂ along the cells of `hat_comes_back`, by one use of (coh′) for each end. This last step is argued, not checked.

In every dimension the same is expected, by recursion on R. The checks are at dimension 2.

So the open statement of §5 is not needed here. It matters only for heads that both maps keep, as for D twice. The value does not have to be found by induction on the depth of the components either (observation of "Encode BREP β on cells and telescopes", which read §§5 and 6). The choices in the examples (invert a component, invert the result, move it) are T for the types that occur there. What has to be shown for each kind of row is only that DR and R′ are compared, that is, that the heads inside R have comparisons, and that these come earlier in the order of §3. That thread checks the order by computation on its example rows.

**State on the survey rows of S129** (reported by "Encode BREP β on cells and telescopes" with PR 4009, `rocq/Core/StructuresDualGeneralRows.v`; not checked again here). T_R⁻¹(F′[e]), with the comparisons found by recursion on terms and the cancellation as the value, gives an image of the dual type at 22 of its 29 rows. Only the entries whose two readings differ are tripled. At the rows over the interval the base then does not move, so f̃ is not needed there. It fails at five: (nat-β) at the globes E3, Ep3 and EG, the cell of (lift) at E3, and (unit) at the type of a cell of (lift). Two rows did not finish: (nat-β) at Q and the cell of (lift) at EG. The globes are probably the case of a moving base above, which is not built for these rows yet. The order of §3 has no cycle over 38 rows, with chains of length at most 6. This was computed for heads that occur as formers in arities and results.
