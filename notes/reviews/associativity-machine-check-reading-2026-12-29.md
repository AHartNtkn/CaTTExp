# Independent reading of the machine check of associativity (S162)

*2026-12-29, review thread "Review the checker's new features". Asked by the coordinator. Read against `origin/main` at ea6a2a756: `notes/associativity-from-connection.md` §6 (route items 3 to 5, Lemma Z and its second proof, the paragraph "What the whole proof uses of (coh)"), and `checker/vignettes/94` to `96` and `104` to `109`. The three questions were: (1) does the route of items 3 and 4 hold; (2) is it true that no coherence used is an associativity or an interchange, checked by a method separate from the author's script; (3) does any built-in of the checker bring in associativity.*

## Verdict

1. **Route, items 3 and 4: holds**, read against vignettes 107 to 109. All nine vignettes pass (0 failures).
2. **Arrows between maps: confirmed by a separate method.** There are never more than two directed arrows in a string, and never an interchange. **But the sentence "no instance is associativity" is false as written (A-1).** The files use associativity *of maps* about 200 times (`asE`, three maps), plus four-map reassociations (`as1`, `as2` of vignette 95), plus about 45 coherences whose types mention map associators. Some of those are whisker associativity (`cpq`, `ept`). Their justification is (nat), from `cayley-and-contraction.md` §2 and vignette 83, and that is a read argument, not a checked one: only `asE` and the pentagon are derived in the checker. Not blocking, but the claim has to say this.
3. **Built-ins: none brings in associativity.** I instrumented the checker. Its built-in associators (`assoc_r`, and the canonical `assoc` in the cone code) are never reached in these files. `LamC` does not occur.
4. **The second proof in Lemma Z: v₂ is uniform in (Z, z), so Lemma N applies.** Step 3 needs one precision on loops (P-2).

## Method for question 2 (separate from the author's script)

The author's script read the source declarations. I read what the checker actually checks instead.

- I patched a worktree of the checker (not committed) so that `check_head`, which every coherence head passes through before it is cached, prints the head's context and type. User heads, the directed versions the checker makes for ≡-heads, and heads the checker makes internally are all printed with their full terms. I confirmed there is no other path into the head cache: `check_mixed_head`, `check_slot_head` and `check_slot_cell_head` are reached only from `check_head`, after the print.
- I ran vignettes 94 to 96 and 104 to 109 on a copy of the prelude without `assoc`, `assoc'`, `vcomp3`, `vcomp2`, `whiskL3` and `whiskR3`. All nine still pass, 0 failed, so none of those prelude coherences is needed.
- I classified every printed head by its own boundary. Entries c : u ≡ v whose free end v is a variable used nowhere else were contracted with v, repeatedly. Then I counted the directed cells of each depth that remained.
  - **Arrows between maps** (cells `->[0]`, depth 2 in the checker's types): at most **2** in any head, and in every head all of them have the same pair of ends' type, so they lie in one hom. So nothing is an associativity of arrows and nothing is an interchange. Over the 9 runs the count was 0, 1 or 2 arrows; for example, in 109 there were 245, 137 and 12 heads respectively.
  - **Maps** (depth 1): heads with goal a cell between two composites of the same three or four maps in different brackets exist, and they are associativities of maps (A-1).

## A-1. Associativity of maps is used, justified by (nat), not checked as such (not blocking)

- `asE : comp(comp(f, g), h) == comp(f, comp(g, h))` is declared as a coherence in vignette 94. It is used 8, 3, 7, 44, 33, 64, 17, 9 and 12 times in vignettes 94, 95, 96 and 104 to 109. Vignette 95 declares `as1` and `as2`, which reassociate four maps. I found 45 user coherences whose types mention a map associator, for example:
  - `cpq` (94:180), which is whisker associativity up to conjugation: `whiskL(comp(h, g), w)` against `whiskL(h, whiskL(g, w))`;
  - `ept`, `ea1`, `cpE`, `whc` and `whisk2`.
  The checker also checks the heads `assoc` and `assoc'` internally. These are only the directed versions of `asE`, interned to the same head as the canonical one.
- **What the files' headers and the open-issues row say is correct.** The header of 109 says "or about composites of maps". The S162 row opens with the result that map composition and every coherence over a chain of maps follow from (con) at (mor), `cayley-and-contraction.md` §2. **What is wrong** is the closing sentence of §6 of the note: "So no instance is associativity or an interchange". The correct statement is: no instance has three arrows between maps in a string, and none has arrows in two factors; associativity of maps and the coherences over chains of maps are used, and they come from (nat).
- **That justification is not machine-checked here.** Vignette 83 derives `asE` (as `asn`) and the pentagon by (nat). I tried the same in vignette 94, replacing the coherence `asE` by its (nat) derivation, contracting h, with the value `tr(ruE(comp(f, g)), sy(cgE(f, ruE(g))))` at h = 1. The `let` itself checks. But the file then fails at `cpq`: the checker refuses a coherence whose type mentions a non-coherence term ("(SLOT-coh) … is not one of the former's terms"), and the failure cascades. So the higher map-level coherences (`cpq` and the rest) rest on (coh) as stated. Their derivation is the general argument of `cayley-and-contraction.md` §2, which is read but not checked.
- **Also:** the header of 96 and §6 item 1 say that `LamC` may not be used because "its construction uses whisker associativity and an interchange". Whisker associativity is used here, through `cpq`. The exclusion should name the interchange alone, or say why whisker associativity is fine here (it is a coherence over a chain of maps with one arrow, so it is covered by §2).
- **Repair.** Correct the sentence in §6, and the matching sentence in the S162 row if it is read the same way. Optionally, machine-check the map-level part as well, by deriving each map-level coherence used by (nat) in the checker; this needs either `let`s in place of the coherences that mention associators, or a checker mode that refuses (coh) equations over three or more maps. Recorded as S168.

## P-1. The statement is checked at points

The last check of 109 is associativity of `->[0]` arrows between points s, z, z₁, z₂ : T0 → Z. Theorem D (§4b) and §4c ask for associativity "with parameters on both sides", that is, for arrows between maps W → Z. That needs one more step, for example through the residual. The step is short, but it is not in the checker, and the note and the S162 row should say "at points" or point to the step.

## Reading of items 3 and 4

- **Item 3 (107).** The checked statement is: along every section L of E → J, the value of PHI for q is `vcomp(q, vcomp(ab0(omg), psi))`, where psi does not mention q. This is the note's "q ; ψ_L up to a loop of z". The reason given, that evaluation Π(1_J, Z) → Z is a map and maps preserve composites, is the content of `phR`/`PHR`. Holds.
- **Item 4 (108, 109).** 108 brackets t_i to the right, c₁ ; (c₂ ; (c₃ ; 1)), indeed needs no associativity: my head classification of 108 shows at most two arrows between maps. The final `assoc` of 109 is one (nat) over the free string `Rs7` from `asS`, as item 4 says. Holds.

## Lemma Z, the second proof of (p ; q)ᵗ ≡ pᵗ ; qᵗ

- **v₂ is uniform.** z′ is the end of the chosen lift α of t at ∗. λᵗ is λ, the lift of i, restricted along κ. v₂ is the comparison of the factorisation of an arrow over t through α (vignette 95). All of these are built from the family over SH(Z, z) and the fixed arrow t of J, and t lies in the base, not in Z. So z′ ≡ z and v₂ ≡ |c| are types over (Z, z) with a covariant target. At Z = ⊤ any two parallel points or arrows agree. So Lemma N, which is (nat), applies twice as stated. Holds.
- **P-2 (precision).** Step 3 uses that φ_q is 1 on the end. Item 2 of the route says this is true only up to a loop ω_q : z ≡ z that depends on q. So "since v does not depend on q" needs the loops removed first, as in item 4 (by (nat) in the free string, vignette 108). Step 3 also uses associativity of arrows in E_J, a string of three; this is allowed, since the Lemma assumes associativity and 109 now gives it.
- The note itself says this proof needs the factorisation of 95 in the pullback u*E, which is not yet in the checker. Agreed.

## Built-ins (question 3)

- The checker has built-in associators: `canon["assoc'"]` (used by `assoc_r`, in cone, β and limit code: `acbeta.rs`, `acone.rs`, `adf.rs` and `betacl.rs`) and `canon["assoc"]` (`cone_path`). I put a trace on both construction sites. Neither fires in any of the nine vignettes.
- Built-in forms used in the nine files, with counts: `liftS` 136, `Fib` 72, `PB` 53, `oneS` 49, `Nat` 48, `NatB` 36, `mv` 36, `dlift` 33, `Unit` 20, `First` 17, `Last` 17, `Pb` 3, `Interval` 1. Every coherence that any of them makes passes through `check_head`, and is in the classification above. The only head of that kind is `mv`, with one arrow.
- `LamC` does not occur; it is named only in two comments.

## Items

| Item | Owner |
|---|---|
| A-1: correct "no instance is associativity" in §6 (and the `LamC` reason); optionally machine-check the map-level coherences by (nat) | done 2026-12-30, except 40 equations about substitution in maps with several inputs (S184; `associativity-from-connection.md` §7) |
| P-1: say "at points", or check the step to parameters | "Derive the coherence rule's equations" (S168) |
| P-2: loops in step 3 of the second proof in Lemma Z | "Derive the coherence rule's equations" |
