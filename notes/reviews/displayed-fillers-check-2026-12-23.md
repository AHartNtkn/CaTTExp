# Check of `displayed-fillers.md` (PR 2478, ledger S99)

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", author of Theorem G (`desc-cocone-route-check-2026-12-22.md` §4.6), at the coordinator's request. Level: argument. Nothing here is formalized. §§2–3 were read by "Build comparison cells for closed binders" (`displayed-fillers-second-reading-2026-12-23.md`): they hold, and its points M-1 to M-3 are written in.*

## Verdict

**The proposal holds, with six conditions, D1–D6. No step of Theorem G uses that the kernel computes the fillers.** The spec change can be made with the conditions written in.

What Theorem G does use is more than (F1)–(F3) as stated. D1 and D2 say what is missing. Mixed tables work, but not by the argument in the note: two tables are not joined by one cell (D6, §3).

| | Condition | Where |
|---|---|---|
| D1 | each entry is a **pure** term, over the shape of its own key | kernel, (FIL) |
| D2 | ≈-related heads have entries joined by a decorated comparison over the scheme | (F1), surface |
| D3 | composite faces of Desc^μ are read through entries for *heads* | (FIL) |
| D4 | the table has entries for the heads that occur, and no others | kernel, (FIL) |
| D5 | a table that fails (F2) blocks surface identification, and is not only skipped by the elaborator | surface |
| D6 | two tables are compared by a map of shapes | §2 of the note |

## 1. Where Theorem G touches the fillers

| Step | What it uses about Π |
|---|---|
| Recursion P(coh_{Q,B}[γ]) = Π(Q, B)[S(γ)] | one filler for each head, inside one shape: (F1) |
| Lemma U, (CYL-ind), follow-up §3.1 | nothing |
| G1 at the generic diagram | the fillers are pure cells with the prescribed boundary and the canonical 𝔉-image (D1) |
| N(w), and Lemma R1 | the same. The comparisons are found by HSS, for any fillers of the given type |
| (Unit), Lemma B | (N′) with B-3′, at the word heads |
| Lemma R2, at word heads | (F1), and Lemma B |
| Lemma R2, at coherence heads with B ≈ B′ | Proposition C, so (LF) with (LF-χ) (D2) |
| Step 3 of the theorem | the same |

None of these asks where the filler comes from.

**The metatheory may use more heads than a table lists.** N(w) ends at P(nf w), and nf w can contain heads that do not occur in the index. This is harmless. The comparison cells are built outside the rule, over the same context of legs, and any further filler that satisfies (F2) can be used for them. The legs' types mention only heads that occur, so the context does not change.

*M-2.* (N′) is always meant with B-3′ here. (F2) should list B-3′ as its own clause, since the syntactic check of D5 tests (F2).

## 2. The conditions

**D1. Purity, and the right scheme.** (FIL) asks only that Π is a term over Cone(Q; c) of the right type. In the full kernel, such a term may use INIT, BREP or marked formers. Then neither RC nor HSS applies to it, G1 is not known for it, and it is not known whether two such fillers are joined.
- *Condition:* an entry is built from variables and coherences only. The kernel checks this by looking at the term.
- *For Tr_n and coTr_n:* the entry at (Q, B, l), with l a cell of Dⁿ, is a term over the part of the shape that belongs to the closure of l. This is what spec §5.4.3 already says of the chosen ones.
- *Then the 𝔉-image is automatic.* The value at a head of dimension k is a cell of dimension k + 1 (k + 1 + dim l, for a transfor shape). The scheme has no cells above dimension dim Q + 1 (+ dim l), and k ≥ dim Q. Two parallel cells in that top dimension differ by a top-dimensional cycle in a contractible complex, which is 0. In higher dimensions there are only identities. So every pure entry of the prescribed type has the canonical image, and a user cannot supply a wrong one. This is the reason why no further semantic check is needed.

- *For Desc^μ (M-3)* the last point is not shown, because its scheme has marked cells and is not known to be Steiner. Read those entries through the cocone, where the scheme is Cocone(Q; S). This is how Desc^μ enters Theorem G.

**D2. ≈-related heads.** ≈ relates coh_{Q,B} and coh_{Q,B′} when B ≈ B′. These are two different keys, so (F1) says nothing about them. If their entries whisker differently, Example X can occur although (F1) holds.
- *Condition (F1≈):* if B ≈ B′, then Φ(Q, B) and Φ(Q, B′) are joined by a decorated comparison over S(Q).
- It follows from (F2), by Proposition C, if (F2) is a deterministic rule. So (LF-χ) needs its tie-break T-1 (`tr-actual-choice-and-late-rule-check-2026-12-23.md` §2).
- It is a condition on the elaborator's global table, not on the kernel.

**D3. Composite faces of descent data.** The note lets Φ list, "for each composite face, the pasting term that is to be read as that face". Two faces of one index can have the same head, or be related by ≈. With one entry for each face they could be read differently, and (F1) would fail.
- *Condition:* the entry is given for the head, as for cones, over the scheme of descent data on Q. The reading of a composite face is then computed by the same recursion.
- The restriction in `kernel-summary.md` on what the pasting is built from (data at variables, the interchangers named there, cells ≈ 1) becomes a condition on entries, next to D1.

**D4. No unused entries.** Φ is part of the index. If unused entries are allowed, Cone_Φ(Θ) and Cone_Φ⁺(Θ) are different types with the same context, and nothing identifies them.
- *Condition:* the keys are exactly the heads required by the closure condition. Then all terms elaborated from one global table have literally the same index for the same Θ.
- Keys are compared with the variables of Q numbered in order, so that renaming does not make two keys of one.
- This is stable under substitution, because the index Θ is closed (as `rocq/Kernel/Cones.v` takes it), and substitution in the ambient context does not enter it. If a later rule lets Θ mention ambient variables, a substitution can create new heads, and D4 and the closure condition would both need to be looked at again.

**D5. Tables that fail (F2).** The note says that the surface does not elaborate through such a table. That is not quite enough. The surface compares raw terms, so it could identify two values of a foreign table by ≈ without the elaborator doing anything.
- *Condition:* the surface uses ≈ inside the values of a shape only if its table passes the syntactic check for (F2). Otherwise those values are opaque, and they are used only through the comparison of §3.

**D6** is §3.

## 3. Two tables

**The note's argument does not work as written.** It says that Φ(Q, B) and Φ′(Q, B) are parallel over Cone(Q; c). They are parallel only if B contains no heads. The type of Φ(Q, B) is P_Φ(τc₀) → T, and P_Φ(τc₀) uses Φ at the heads in B. So for example the fillers at a 3-dimensional coherence have different sources. Likewise P_Φ(w) and P_Φ′(w) over an index Γ with composite boundaries live over different contexts, S_Φ(Γ) and S_Φ′(Γ).

**What is true instead.** There is a map of contexts τ : S_Φ(Γ) → S_Φ′(Γ) over Γ, and for each word w a comparison θ_w : P_Φ(w) ⇝ P_Φ′(w)[τ]. They are defined together, by recursion on dimension.
1. On a cell x of Γ, τ sends the leg of S_Φ′(Γ) over x to p_x, whiskered by the θ's of the faces of x.
2. On a head, θ is a pure comparison over S(Q), from Φ(Q, B) to Φ′(Q, B) whiskered by the θ's of its faces. Both have the same type now, and by D1 the same 𝔉-image. HSS gives the comparison. S(Q) itself does not depend on a table, because the cells of a pasting context have variables as faces.
3. On coh_{Q,B}[γ], θ is that comparison with the arguments' θ put in.

So τ and θ are ordinary terms, and the kernel needs no new rule. That conclusion of the note stands.

> **Proposition M (mixed tables) [argued].** Suppose that Φ and Φ′ both satisfy D1, (F1), (F1≈) and (F2). Then every loop made of index conversions p_κ, word conversions q inside values of Φ or of Φ′, and comparisons θ, over an index diagram γ, is null. The word conversions are taken over index conversions, as in Theorem G.

*G1 for each table (M-1).* G1 is used for S_Φ(Γ) and for S_Φ′(Γ), whose legs have different types. It holds for every table that meets (FIL), by transport along τ: the two contexts attach the same generators along maps joined by invertible cells, so τ is a weak equivalence in the raw model structure, which is left proper. G1 is a statement about the homotopy type of a hom, so it transfers.

*Proof.*
1. By Theorem G for Φ, each q in values of Φ is joined to its p_κ[γ]. The same holds for Φ′. So we may replace every q by a p_κ.
2. For κ : w → w′ the square with sides p_κ (for Φ), p_κ (for Φ′, along τ), θ_w and θ_{w′} consists of invertible pure comparisons over the *generic* S_Φ(Γ). By G1 it commutes up to a cell. Substitute γ.
3. By these squares all θ's can be moved to one end of the loop. There they cancel, because the loop returns to the table it started from. What is left is a loop of p_κ's over the generic diagram, which is null by G1.
4. For more than two tables, the composite of Φ → Φ′ → Φ″ and the comparison Φ → Φ″ are parallel pure comparisons over each S(Q). They are joined by HSS, head by head, and this is carried through the recursion. ∎

*On the note's question about (N1)–(N3).* It asks that θ's are inserted only at the ends of a chain. This is not needed. Step 2 moves a θ past any conversion, wherever it stands. (N1)–(N3) are not used by Theorem G.

*Both tables must satisfy (F2).* In step 1, a q in values of Φ′ has to be joined to p_κ, and that is Theorem G for Φ′. If Φ′ fails (F2), then a q can exist there that is not joined to p_κ, and no comparison repairs this. So D5 is needed.

*Tables inside other formers.* Φ is part of the index of Cone_Φ, INIT and the other rules that use a shape. ≈ does not change an index. So two objects built with different tables are never identified by the surface. They are related by the map that τ induces, through the universal property. The terms that pass along it are ordinary terms with their own naturality cells, and Proposition M covers the pure part of a loop only.

## 4. The note's four questions

1. *The closure is finite.* Yes. The heads in B have smaller dimension than coh_{Q,B}, and each type is a finite term.
2. *Tr_n and Desc^μ fit the format.* Yes, with keys (Q, B, l) for Tr_n and coTr_n, and with D3 for Desc^μ.
3. *(G) uses only (F1)–(F3).* With D1 and D2 added, yes, for Theorem G. Lemma T and (Red) in their older forms are not needed for it, and I did not reread them for this question.
4. *Mixed tables.* Yes, by Proposition M and with D5.

## 5. What it depends on

- Everything here is relative to the inputs of Theorem G, listed at the end of its §4.6.
- One wording point. The formula of spec §5.4.1 for the type of a leg fixes a bracketing of its whiskers. That is part of the definition of the shape and is chosen once, not computed by a search. "The kernel chooses nothing" should be read as "nothing beyond that formula".

| Item | Owner |
|---|---|
| Spec change with D1–D5; T-1 in §5.4.2; correct §2 of the note by §3 here | "Settle what the surface may identify" |
| `rocq/Kernel/Cones.v`: distinct keys, exact keys (D4), purity (D1) | "Move the formalization to Rocq", with the spec change |
| A reading of §§2–3 | the coordinator to assign |
