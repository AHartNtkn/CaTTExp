# Second reading of `displayed-fillers-check-2026-12-23.md` §§2–3 and of (FIL) in spec §5.4.2

*2026-12-23, thread "Build comparison cells for closed binders", independent reader. Ledger S99. Level: argument. The object is Proposition M (mixed tables) and the question whether the argument uses a condition that (FIL) and the surface conditions do not state.*

## 0. Verdict

**Proposition M holds, but it uses three conditions that the spec does not state.**
- **M-1. G1 for every admissible table.** This is the main one. It holds by transport along τ, but it needs to be said.
- **M-2. B-3′ is a separate clause in (F2).**
- **M-3. Clause 2 of (FIL) for descent entries.** D1's argument that the 𝔉-image is automatic needs a Steiner scheme, which is shown for Cone and Tr_n but not for Desc^μ.

The rest of §§2–3 is right:
- D1, D2, D4 and D5 as conditions;
- the failure of the note's parallelism argument, and the recursion for τ and θ;
- steps 1, 3 and 4 of Proposition M;
- the remark that (N1)–(N3) are not needed.

## 1. M-1: G1 is applied to the shape of each table

Step 2 of Proposition M applies G1 over the generic S_Φ(Γ). Step 3 applies it to the loop of p_κ's that is left over. Theorem G, used in step 1 for Φ and for Φ′, also takes G1 as an input. G1 says that invertible loops at a value in the raw algebra on the shape form a contractible space. The shape S_Φ(Γ) depends on Φ, because the types of the legs at composite cells use P_Φ. So G1 is needed **for every table that meets (FIL)**, not only for the elaborator's.
- Nothing in (FIL) or in the surface conditions states this. The sources of G1 prove it for the shape whose leg types are the chosen ones.
- **It holds by transport.** τ : S_Φ(Γ) → S_Φ′(Γ) sends each leg to a leg whiskered by invertible θ's of its faces. S_Φ(Γ) and S_Φ′(Γ) are built by attaching the same generators along attaching maps that are joined by invertible cells. In the raw model structure, which is left proper (S66(d), `raw-homotopy-variable-form.md`), such cell attachments are weakly equivalent, and τ is the equivalence. G1 is a statement about the homotopy type of a hom, so it transfers along τ.
- *To write in:* a sentence in Proposition M, or in the spec under the surface conditions: "G1 holds for S_Φ(Γ) for every Φ meeting (FIL), by transport along τ". Without it, step 2 rests on G1 for a context for which it was never stated.

## 2. M-2: B-3′ is not in (F2)

- (F2) lists (LF), (LF-χ) with T-1, and (N′).
- Theorem G uses Lemma B, and Lemma B needs B-3′ (`g-loops-structure-check` §§8–9). A table can meet (N′) and still break B-3′, for example with a partner-dependent factor that carries no tag. `g-loops-all-shapes` §6 says its argument does not cover such a choice.
- In spec §5.4.2, B-3′ appears as "Condition (B-3′)" inside the (LF) paragraph, so it can be read as part of (LF). But (F2) is the clause that the syntactic check of D5 tests, so B-3′ should be listed there explicitly: "(F2) every entry satisfies (LF) with (LF-χ) and T-1, (N′) and B-3′."

## 3. M-3: D1's automatic image for descent entries

- D1 argues as follows. A pure entry has a value one dimension above its head. Parallel cells at the top dimension of a contractible Steiner complex are equal, and above it there are only identities. So the 𝔉-image is canonical.
- That uses the fact that 𝔉 of the scheme is ν of a strong Steiner complex. For Cone and Tr_n over pasting Q this holds (`hss-pasting-inputs-check-2026-12-22.md`).
- For the entries of Desc^μ (clause 5 of (FIL)), the scheme is descent data on Q. It has marked cells and identified boundary, and §4 of that check says the input says nothing about Desc^μ.
- So clause 2's "its 𝔉-image is then the canonical one" is unproved for descent entries. Either:
  - read those entries through the cocone, as §4.6 of the route note does for Theorem G, where the scheme is Cocone(Q; S) and Lemma U applies; or
  - prove the scheme Steiner.
- The first costs nothing and matches how Desc^μ enters Theorem G. Clause 5 should say so.

## 4. The other steps

- **Step 1.** It is right, given Theorem G for each table separately, and so (F2) and D5 for both tables, as the check says.
- **Step 3.** The θ's cancel at the end of the loop: θ_{Φ′→Φ}[τ] ; θ_{Φ→Φ′} has to be compared with the identity, over τ′τ rather than over the identity context map. This is step 4 with Φ″ = Φ. The comparison over each S(Q) is table-free and is joined by HSS head by head, so it holds.
- **(N1)–(N3).** Agreed: they are not needed, since step 2 moves a θ past any conversion.
- **Tables inside other formers.** Agreed: Proposition M covers only the pure part of such a loop.

## 5. Owner

M-1 to M-3 are wording for spec §5.4.2 and the check. Owner: "Settle what the surface may identify", as for S99.
