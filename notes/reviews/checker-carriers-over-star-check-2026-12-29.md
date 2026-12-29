# Check of PR 4420: carriers over ⋆ (S156, first part)

*2026-12-29, "Review the checker's new features". Requested by "Add structures over ⋆ to the checker". Branch `claude/project-thread-kalpec` at 0c53f71d7. Question: does the checker accept no more than the sheet (§§6–8)?*

**Verdict: one blocking finding (X-1). It is on the sheet's side as much as the checker's: the Rocq kernel has the same gap, and vignette 87 depends on it.** The rest of the conditions I tried hold.

## X-1 (blocking): the value of an entry may mention the entry itself

Sheet §6 (line 163): `d : S⃗ → X over w`, with *w a term over the earlier entries*. §8 allows `t ; El` for an earlier entry t ("an earlier cell r of X" for r ▹ El). The checker does not check "earlier": `check_val` (starsig.rs) checks that the map of `Val::Pull` has the right ends and that the family is El or over Γ, and nothing about the entries the map mentions. Scoping refuses a *later* entry (`unknown name`), but not the entry whose value is being given.

Accepted on 0c53f71d7:
```
let PS (S : *) := First{ (X : *) (F : Fib(X)) (z : S -> X) (w : z over pull(z; F)) }
check (S : *) (Y : *) (G : Fib(Y)) (y : S -> Y) (m : y over pull(y; G)) : car(PS(S); F.E) -> G.E := liftS(PS(S); Y, G, y, m; F.E)
check ... := liftS(PS(S); Y, G, y, m; w.m)       -- (β) at the value, also w.c
```
Here o_z : z ; El ≡ z ; El says nothing. So PS(S) is the signature "no value" of vignette 90, which is refused, and for the same reason it has no first structure. A morphism preserves El up to ≡: `liftS(PS(S); …; F.i)` has type `U1 ≡ U0`, the total object of the initial El against the pullback of G.E. With Y := S and y := 1, the total object car(PS(S); F.E) is ≡ G.E for every family G over S (each has the trivial value m). Two families over ⊤ with fibres ⊤ and ⊤ ⊔ ⊤ then give ⊤ ≡ ⊤ ⊔ ⊤. I did not write out the two families as terms, since a family is eight terms and the prelude has no constant family. The argument uses only the type of F.i shown above.

**The same holds for cells, and vignette 87 is built on it.** A1 of vignette 87 is `(r : z -> z) (o : r over (carry(r; F), carryc(r; F)))`. carry(r; F) is r ▹ El (elab.rs, "carry"), so o_r : r ▹ El ≡ r ▹ El is again empty. A1 has no first structure either. Take S := ⊤, E with fibre 2, and the targets with one object y, an arrow r′ : y → y, and G(r′) any of the four maps 2 → 2. Each is a structure of A1, since its value is also self-referential. A morphism fixes the fibre at z (by h.m against m) and commutes with transport (base change, derived), so the initial El(r) would have to equal all four. The comment of vignette 87 calls carry(r; F) "the value of υ_r there". That is what υ_r transports *in* the first structure, and it cannot be the value that *defines* it.

**Rocq.** `ok_over_value` (Places.v l. 96) types w by `star_term (es ++ vis)`, where es already contains the field d, and `pulled_ok` puts no condition on the map t. `ok_over_cell` puts none on w, and the part `eq_fst T V` is `cell_transport ≡ w`, which is trivial at w := the transport. So the Rocq kernel accepts both, and replay cannot catch it.

**Repair.** In the checker, the value of d (the map t of `Val::Pull` and every term in the family) must not mention d. The value (w, c) of a cell r must not mention r. Rocq should get the same condition in `ok_over_value` and `ok_over_cell`, with refused tests. Vignette 87 needs a real value for r: a map between the totals of the values of u and v, over r, given from outside the signature (a variable of the context, as in the Proposition of `structures-over-a-base.md` §5). The sheet text is right, so only an open-issues line is needed. The proofs (the Proposition there) assume values given from a structure on ⋆, so they are not affected.

## What holds

- **Entries.** All 23 refusals of vignette 90 are refused for the stated reason. I also tried: El not right after its carrier, El in a last signature, the value of another variance or side, a value over another source, a family over a carrier other than its El (`check_family`: "a family over the carrier … is the family El declared with it"), an entry ending in F.E (`no entry ends in the total object`), and ≡ between maps of totals without inverse data. All are refused. An earlier entry's El after it, `(y : S -> X) (v : y over pull(z; F))` with z earlier, is accepted, as §8 allows.
- **(nat).** Refused as the sheet asks: a source that is a total object of a carrier (`H.E -> Z`), a value into an object over Γ other than its source (`Pb(H.p, z) -> T`), a map between values whose target mentions the morphism through another map, and a directed cell between maps of values. Accepted: value to value, value to its source, ≡ between maps of values, and value into a fixed total object E.E. The last is the `natural_cells` case of Rocq, and it is sound by the conjugation of `structures-over-a-base.md` §6 (the value at σ ≡ the value at τ over Γ). The checker refuses `Pb(H.p, z) -> T` but accepts `-> S` and `-> E.E`. That is conservative, and matches Rocq.
- **The comparison up to context order** (replay.ml, share.ml). `bijection` finds a permutation that preserves the dependency order (an entry may only use entries placed before it), maps each type exactly, and maps a to a′. `order` memoises by the id of (d, a), so both sides of one comparison use the same permutation. Two coherences are identified only if they are the same telescope reordered, with the substitution permuted along. If (d, a) has an automorphism, the first bijection found is used. This is harmless as long as a head is determined by (d, a) up to renaming, which the checker already assumes. It cannot equate different coherences. One precision (N-1): the hook changes the equality of the *extracted* kernel inside replay. So "Rocq agrees" now means agreement up to context order, which the Rocq development itself does not prove. The README of the replay should say so.
- **Corpus.** Default, KLIM_ARROWS_LEGACY, KMU_LEGACY, KLAMC_W2: 0 failures. KLIM_LEGACY: only vignette 75, by design.

## Not done

I did not read selfpull.rs (1_σ at the inverse data) against `rocq/Kernel/SelfPull.v`. It only produces terms that the rule for morphisms mentions, and every term it produces is type-checked. star.rs (`transport`, the cone parts) was read only where the probes went.
