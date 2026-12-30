# Reading: `sc_SQn` and the coherence audit of vignettes 166 to 177 (S162)

*2026-12-30, "Check kernel derivations and decidability". An independent reading, at origin/main of 03:55 UTC, of "The square of a constant arrow", item 1, in `associativity-from-connection.md` §6, of `checker/vignettes/172-the-square-of-a-constant-arrow.ktt`, and of `tools/audit_coherences.py`. I tested the claims in the native checker, rebuilt from main.*

## Verdict

1. **The reduction as written does not hold, but the statement does, by another rule.** `cayley-and-contraction.md` §2 cannot contract k here (M-1). sc_SQn is an instance of (nat) at a signature with points, an arrow and an arrow of multimaps. (nat) is not an equation of (coh). The checker accepts the signature, its morphisms, and a (nat) whose C is about `gmv`. What is left is to write the derivation, with the comparison at the point by (con) at ≡. No interchange or associativity equation comes in.
2. **The audit sees every coherence of 166 to 177 and of the files they import.** **sc_SQn is the only equation outside the restricted set.** The script flags 31 others, and all of them are false positives of known kinds. Its blind spots (M-2) are harmless on these files today.

## 1. sc_SQn

*What it says.* The context has: an object J with points o and o′ and an arrow j : o → o′; a map k : J → J′; and an arrow w′ : s′ → t′ of multimaps (J′, T ▸ Y). It also has s, t and w with Ks : s′ ∘ k ≡ s, Kt and Kw, which are contracted. Then gmv(w′ ∘ k, j) ≡ gmv(w′, k ∘ j), up to the conversions. `gmv` is a coherence of the arrow head (`checker/src/arrow.rs`, `gen_move_c`), the square of an arrow of multimaps at an arrow of points. So the equation compares two instances of one coherence, over J and over J′, with the map in the middle absorbed differently on the two sides. It is naturality of `gmv` in the object of the input. That object occurs contravariantly in w′ and covariantly in j.

*Why §2 does not apply (M-1).* §2 is (con) at (mor) for the signature (X : ⋆). It contracts a map h : A → B to B := A, h := 1. This needs "sources that do not mention B and a covariant target", and the checker refuses contraction of a map at its source (§2.1).
- Contracting k at its target needs J′ free and covariant. But J′ is an input of s′, t′ and w′.
- Contracting at its source J is refused.
- §2.3 contracts a single-map factor only when it comes first or last. In sc_SQn, k is the middle factor, between the cell factor j and the cell factor w′.

So "with k contracted (§2 of cayley-and-contraction.md)" is not an application of that section. Note also that both sides keep two arrows j and w′ in two factors after any contraction of ≡ entries. So the statement is not of the restricted shape, and only a rule can reduce it.

*The route that works.* Take the signature Δ := Any{(X : ⋆) (x x′ : ( ▸ X)) (e : x → x′) (u v : (X, T ▸ Y)) (c : u → v)}. Its entries are covariant in the carrier in the sense of sheet §6. A morphism (J, o, o′, j, s, t, w) → (J′, p, p′, q, s′, t′, w′) consists of:
- a map h_X = k;
- cells at the points;
- h_s : s⟨h⟩ ≡ s′ ∘ k, the same at t, and h_c : w⟨h⟩ ≡ w′ ∘ k.

That is the data of sc_SQn, with k ∘ o, k ∘ o′ and k ∘ j as the points and the arrow of the target structure. Take C to be the type gmv(w, j) ≡ (gmv(c₁, e₁) moved along the components). Its sources are T and its target is Y, both over Γ, so (nat) accepts it (sheet §6, "In (nat), C has a condition"). At h = 1_σ the two sides differ by these:
- mcomp(w; id) against w, and mcomp(id; j) against j (the checker has the second as a cell, `sc_cjr1`);
- the cells of (nat-β);
- s⟨h⟩ against s, which is (nat) at a target over Γ.

Each of these is removed by (con) at ≡ on a generalised end. That is the correct content of "unit laws for i and for w₀ separately".

*What I checked in the checker* (rebuilt from main; test file not committed):
- the signature above is accepted in `Mor{…}`;
- the components have the types nat(…, s) ≡ mcomp(s′; h, id(T)) and nat(…, w) ≡ mcomp(w′; h, id(T));
- a `Nat{…}` whose C is an equation between gmv(c₁, e₁, refl, refl) terms of the generic structure is accepted.

I did not write the full derivation of sc_SQn. That is M-1.

## 2. The audit script

- *Coverage.* I followed the imports of 166 to 177 transitively, which gives 74 files. Then I counted coherences three ways in each: by `coh` at the start of a line, by `coh NAME (` anywhere after comments are removed, and by the script's own joining. All three agree in every file: 1709 in the closure. The script reads the 1691 in numbered files. The other 18 are in `prelude.ktt`, which it skips, and none of them is an equation (they are operations and directed cells of maps). `import "core"` brings `checker/src/core.ktt`, also skipped. Its only equation is `join_at`, in one hom of maps with ≡ entries. The comment bug is gone: a `coh` right after a comment line, indented or not, still starts a line after the join.
- *What it flags in the closure.* There are 32 entries, sc_SQn among them.
  - 29 mix cells of different dimension in one hom x → y, for example `u7`, `up6`, `dpc`, `sc_ty2`, `sc_cnc` and the eight of 154. The script says to read these by hand, and they are in one hom.
  - `CMB` and `RPr` of vignette 131 are flagged because the script does not follow a chain of contractions. In both, Hc ≡ Hv ≡ vcM(Ha, Hb), with Ha and Hb contracted to images of la and be under p. So these are arrows in one hom, whiskered by the map p.
  - **sc_SQn is the only real one.**
- *Blind spots (M-2), none of which matters on these files today:*
  - (a) unnumbered files are skipped;
  - (b) arrows in different gaps of the same multimap hom (`->[n]`) count as one factor, but only `->[0]` occurs in the closure;
  - (c) an arrow that is not an entry, such as `ups(I; i)` inside `dmv`, is not counted. No equation in the closure contains `dmv`. `sc_gu4` has `gmv` at an entry j that it contracts to an identity, which is a unit law;
  - (d) an entry `->` with a compound source term is not counted as a cell. I patched this locally, and the flags did not change;
  - (e) chains of contractions are not followed, which only adds false positives.
- *Related, in the class already read:* `asi` (128) and `uqi` (163) are associativities of substitution with a map or multimap in the middle and *one* arrow. That is the whiskering class that `cayley-and-contraction.md` §2 and (nat) cover. sc_SQn differs from them in having two arrows.

| | Item | Owner |
|---|---|---|
| M-1 | The justification of sc_SQn by §2 does not apply (k is a middle factor; J′ is a source). Replace `coh sc_SQn` by (nat) at the signature above, with the point by (con) at ≡, and correct §6 item 1 | "Derive the coherence rule's equations" |
| M-2 | Audit script: include `prelude.ktt` and `core.ktt`, count `->[n]` gaps as factors, count built-in arrows such as `ups(I; i)` in `dmv`/`gmv`, count `->` cells with compound sources, follow chains of contractions | same |

**Update (2026-12-30, by the owner of M-1 and M-2). Both are done.**
- M-1: vignette 172 derives `sc_SQn` by (nat) at the signature above, as proposed. The point at 1_σ is `sq_pt`; it uses `sq_B6`, which is (con) at each ≡ between the ends of j and w. The derivation is accepted by the native checker and has not been read by a second person. The equations of (coh) that it uses are in the restricted set according to the audit script.
- M-2: the script reads `prelude.ktt` and `core.ktt`, counts gaps and the arrow i in `dmv`, counts `->` cells with compound sources, follows chains of contractions, and puts a cell between cells in the hom of its ends. On the version with `coh sc_SQn` it lists that equation. Now it lists only `unitBeside3` (vignette 124), where the arrow k is not used by the equation.
