# Check of r222 §4.7: does a yes to round-5 Q1 extend to the rules 𝒦 leaves out?

*2026-12-22, thread "Check the DJ over L derivation". The object is `notes/r222-full-kernel.md` §4.7 (PRs 1559 and 1563, by thread "Settle what the surface may identify"). I compared it against spec §§3.7, 3.10, 9.2 and 9.3 on main. This is a check by hand, at argument level.*

**Verdict: PASS WITH FIXES.** Facts (O) and (E) hold, and so do the `ps` row and the gap-mark row. The conclusions of the DESC-tr, `grpd_k` and (PAR) rows hold, but each gives an incomplete reason. Two rows need more than §4.7 says:

- **(LOC-fib).** The spec does not let its `inv` premises be met by evidence. The clause also introduces Fib(C) data, not only a mark.
- **Sorts over bases.** The argument handles T ≈ T′, but it misses the change of the base model, which enters T(!) through !. It also misses fixed objects inside T, and the leg and cone types over the base. Separately, the literal side condition s[t] = d♭ is not met by the proposed s.

The multimap claim is overstated.

## 1. The two general facts

- **(O): holds.** The generators of ≈ relate cells of dimension at least 1. Object positions change only by congruence, so the tree of object formers and object variables is unchanged. Object *terms* inside a position can still change in their cell arguments, for example Full(L; x. c) with c ≈ c′, or a fixed object over Γ built from heads. So (O) secures side conditions that read only the tree, such as positivity, `acc`, purity and (PAR)'s variance. It does not by itself relate the objects; their heads' actions do that.
- **(E): holds.** Evidence is closed under conjugation by an `inv` cylinder: Lemma C of `grpd-datum.md`, and the `conj` form for `ps` in spec §3.7.

## 2. Row by row

| Row | §4.7 | Check |
|---|---|---|
| DESC-tr | easily | **Holds; the reason needs fixing (F1).** "Y groupoid" and "n-truncated fibres" are data: `grpd_1` is the retract datum (§3.10, S78), and `trunc n` is the telescope witness (§9.1, S74). Both are transported as typed data. The table does not mention the truncation premise. The action is DESC-tr's own map clause, which glues maps with uniqueness at every level, applied to the transported family over the transported ‖Y‖_{n+1}. It is not "the action of the truncation and of DESC": DESC's action in 𝒦 exists only for a fixed γ, and DESC-tr has no γ. |
| (LOC-fib) | easily, to check evidence | **Not yet (F2).** (a) The `inv` premises are ν : q ∘ w ≅ const and τ's cell. Spec §9.2 does not say they may be met by evidence, and §3 lists only FULL-uni, (LAM-inv), (LIFT-inv) and SUB-uni. So (E) does not apply as the spec stands. Allowing evidence is sound, because the proof of (LOC-fib) uses only that ν and τ's cell are invertible. Add "(each premise bare or by evidence)" to §9.2. (b) The clause concludes Fib(C) data on q_L: ℓ^♮, its unit, ε^♮, the CF-hom tower and CF-wh. These are terms that need actions, so "adds a mark" is not accurate. Their action can come from (LOC-fib)'s own functoriality clause, Loc(f) applied to the cylinder's transport, together with uniqueness of the adjoint data. That should be written out. The pushout itself is a BREP instance, as claimed. |
| `grpd_k` entry marks | easily | **Holds; one premise is missing (F3).** On a sort there is no premise. On a unary OP the premise is "S lim and p♭ grpd_k (relatively)". The first part reads the tree (O). The second is a judgment on a map *term*. Its clauses (declared, a structure map, `inv`, S grpd_k, composites) are closed under identity factors and rebracketing, so it is invariant under A and U, and (BASE) also accepts evidence. Say so. |
| `ps` | easily | **Holds.** Every `ps` premise has the `conj` evidence form (§3.7): (PS-fac), (OP-ps), FULL at ms ∋ ps, and (BASE). |
| mix(P\|Q) | with multimaps | Agreed. |
| (PAR) | easily | **Conclusion plausible; the reason is incomplete (F4).** (O) covers only the side condition. A nested source S = μΔ′(X) acts on outer model morphisms h by S(h) = rec, and the outer cone and leg types use S(h). So the computed types need the coherence of rec in h, by INIT-J2 and the cone rule, and BREP's action when the outer sorts vary. Both are what a yes to Q1 gives for BREP at changes of Δ. State this dependency. |
| Sorts over bases | own argument, then argued | **The argument is incomplete (F5, F6); see §3.** |
| Multimaps | own argument; (SLOT-coh) gives (C1)–(C5) | **Overstated (F7); see §4.** |

## 3. Sorts over bases

The update argues as follows. The computed part is T(!). Under T ≈ T′, only the arrow terms of T's limit diagrams change, and these are θ-parameters of BREP instances, so BREP's action at a change of θ, with Δ and Θ fixed, gives condition 2. Three changes the argument does not cover:

1. **The base model changes.** ! is the map from the generic model to t_Δ = (B, d♭, β♭, …). The base parts d♭ and β♭ are terms over Γ, and ≈ can change them. Then ! changes, and with it T(!), S(!) and the type of d°. T(!) depends on ! through T's functoriality on model morphisms and on cells between them. That is BREP-cone's coherence, clauses (C2) and (C3) of spec §9.3, a different action from the change of θ.
2. **Fixed objects inside T.** These are arbitrary object terms over Γ. The ones built from FULL, SUB, glue and similar heads change through those heads' actions. Q1's yes covers these heads, but the argument should list them.
3. **Leg and cone types over the base.** The table mentions them, but the update does not treat them. For a sort over B, a model morphism and the leg are over B: in BREP's own (higher) clause the cotensor is [Dᵏ, A] ×_{[Dᵏ, B]} B. These types are computed from the p_i, and they need condition 2 too.

**F6, a literal side condition that is not met.** Spec §9.3 asks for s : S → T[t] with s[t] = d♭, "for example S(!) ; d♭". In CaTT this is literal syntax, so the example does not satisfy it. Take t := (B, 1_B). Then S(!)[t] is S of the identity model morphism, a term built from 1_B, and S(!)[t] ; d♭ is a composite, not the term d♭. §4.7 relies on the same choice. There are two ways to repair this:

- define s := S(!) ; d♭ and drop the side condition, since at t the required component d♭ ; T(!)[t] ≅ s[t] is a unit coherence and so `inv`;
- or ask for s[t] ≅ d♭ by an `inv` cell, bare or by evidence, which (E) then covers.

Either repair also makes the condition ≈-invariant. The same applies to β for (CELL).

With F5 and F6 handled, I expect the row's conclusion to hold: a yes to Q1 for 𝒦 extends to based sorts, given BREP's actions at changes of θ and of Δ and its cone-rule coherence. All three are needed for Q1 itself. It is not yet argued.

## 4. Multimaps (only what §4.7 claims)

The claim is that (SLOT-coh) makes ⟪L, α, R⟫ an instance for an `inv` α in any slot, together with its functoriality, its naturality and all higher coherences, "exactly the coherent invertible action (C1)–(C5)". That is plausible but not exact, for three reasons:

- A cylinder on the arguments of ⟪L, g, R⟫ varies L, g and R together. The action is then a composite of single-slot actions, with interchange cells that must also be instances.
- (C2′) needs ⟪L, ρ, R⟫ to be joined to the reflexivity cylinder of the output. Since ρ's components are unitor coherences, this is a separate instance, not functoriality.
- (C1)–(C5) are defined for cylinders over the prompt's unary judgment. Cylinders over multimap contexts have not been defined. That belongs with the open item (d), ≈ for multimaps.

Read the claim as "(SLOT-coh) supplies the cells (C1)–(C5) would use, once multimap cylinders are defined".

## Fixes

- **F1:** DESC-tr. Rest it on the data reading of both premises and on its own map clause.
- **F2:** (LOC-fib). Add evidence to its `inv` premises in spec §9.2 (sound). Give actions for its Fib(C) data through its functoriality clause.
- **F3:** state the relative premise of `grpd_k` on an OP and its invariance.
- **F4:** (PAR). State the dependency on rec's coherence and on BREP at changes of Δ.
- **F5:** based sorts. Treat changes of the base model through ! (BREP-cone coherence), fixed objects inside T, and the leg and cone types over B.
- **F6:** spec §9.3. Replace the literal s[t] = d♭, which the stated example does not meet, by a definition or an `inv` cell.
- **F7:** multimaps. Weaken "exactly" as in §4.
