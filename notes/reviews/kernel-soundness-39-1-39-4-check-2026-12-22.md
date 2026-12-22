# Check of kernel-soundness §39.1 (nested sources) and §39.4 (marks other than `inv`)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the coordinator's request. Subject: PR 1651's §39.1 and §39.4, with PR 1657's `mix` row. "A" is `homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`. By hand, argument level; nothing here is machine-checked.*

## 0. Verdict

- **§39.1: the conclusion holds, one of its three claims is false.** Nested sources can be glued. But the displayed source is not cartesian along change of algebra (§1 has a counterexample in posets). A §3 does not need it: a forward comparison is enough, and that exists.
- **§39.4: the approach is right, but the lemma is not proved as stated, and the table is not complete.** Condition (c) is the wrong condition, one condition is missing, and (d) is too narrow. With the repaired conditions (§2):

| Mark | Verdict |
|---|---|
| `ps` | **holds**, relative to the open clause check of `marks-soundness.md` §12 in C |
| `mix` | **holds.** `conj` alone does not give (d); with `cut` and the row (×-out) it does (§3) |
| `grpd_k` | **holds**, with (d) proved here from the datum. It needs one rule clarification: FULL-uni must accept a datum as evidence. The clause (T-init) is open, as for `trunc` |
| `trunc n` | (a), (b), (d) **hold.** (c) is **open** for the primitive clauses (T-init) and (O-pd) |
| `linv_p` | (a), (d) **hold**, and (b) holds for the relative reading, so S82 D4 can have a clause of form (M3) (§3) |
| user schemes | **not covered as claimed.** Repleteness is not enough; (d) needs a rule (§3) |

## 1. §39.1, nested sources

**False: "cartesian along change of algebra" (statement and check 3).** Let Δ′ have a sort Y, points a, c : ⊤ → Y, a map i : X → Y, and cells a! ⇒ i and i ⇒ c! marked `ps`. This is a (PAR) signature, and μΔ′(X) is the pseudo join ⊤ ⋆ X ⋆ ⊤. Take
- M = ⟦D¹⟧ = {0 → 1}, so μΔ′(M) is the poset a < 0 < 1 < c;
- the displayed carrier U = {0} ⊂ M, which is right, so S′(U) is a < 0 < c;
- f : M₀ = ⊤ → M picking 1, so μΔ′(M₀) is a < 1 < c.

The pullback of S′(U) along μΔ′(f) is the intersection {a < c}. But f*U = ∅, so S′(f*U) is the discrete {a, c}. The arrow a → c of the pullback comes from the composite through 0, which μΔ′(M) identifies with the one through 1. So the pullback of the displayed initial algebra is a displayed algebra, but not the initial one.

**What A §3 needs.** Its last bullet asks for cartesian change of base on **targets**. On sources it asks only for the forward comparison S′(f*U) → S′(U) over G(S f), and for more only at a marked *operation*, whose source is `lim`. The forward comparison is displayed recursion: the pullback of S′(U) along G(μΔ′(f)) is a displayed Δ′-algebra, because Δ′'s targets are cartesian, and the initial one maps to it. So check 3 should end at "displayed recursion over μΔ′(f)", which is what the PR 1550 check says.

**The other checks.**
1. *Accessibility:* holds. U ↦ (U, S′(U)) is left adjoint to the projection from pairs, and the carrier functor on pairs is accessible.
2. *Functoriality:* holds. One correction: the parameters are the whole displayed earlier telescope and not only its carriers, since cell boundaries and diagrams in Δ′ may use outer operations. A strong map compares them by its structure cells.
3. See above.
4. *Marks:* holds. An operation-level `grpd_k` is excluded in the same way as `inv`. Marks *inside* Δ′ are allowed, and they use the induction hypothesis with §39.4.
5. *Transport:* holds. Transporting Δ′'s own marked entries uses (d) of §39.4 for their marks.
6. *Spans:* holds. The apex source is the apex sort of the initial many-sorted Δ′-algebra on the span. Its outer sorts still occur only in sources, and Δ′'s targets become finite limits of inner sorts at the vertices. So it is a (PAR) source again.

## 2. §39.4, the lemma

**(c) is the wrong condition.** The proof says that soundness in C "supplies the displayed property at each concluding clause". That works for a clause about cells, applied to the displayed cells. It does not work for a clause about an object former. The displayed part of μΔ, or of a colimit, is a displayed initial algebra or a right reflection over a syntactic output. It is not that former applied in C, so soundness in C says nothing about it. The condition should be:

- **(c′)** every clause concluding m is sound **in the gluing**: from premises that hold on triples it gives the displayed property over the syntactic conclusion.

There are three ways to get it, and they cover every clause except two:
1. *Cellwise clauses* ((INV⇒PS), (OP-ps), `conj`, and `mix`'s target, source, closure and intro clauses). Apply the C-argument to the displayed cells. Each displayed premise is absolute, by (e) below.
2. *Clauses computed by a term.* Since S74 and S78, `grpd_k`, `linv_p` and `trunc n` are notation for data, and most of their clauses are derived rules that compute the data. Those are terms, so the gluing interprets them, and the displayed data gives the displayed property. This covers (T-lim), (T-hom), (T-exp), (O-colim), the entailments and (O-init-g) without ⊗ sources.
3. *(O-init-g) with ⊗ sources at k = 1.* Let κU₀ be the displayed groupoid core of the initial algebra U₀, over the syntactic groupoid GM₀. The constructors restrict to κU₀, because the sources stay in the class (Cat₀ is closed under ⊗ and colimits, and the right reflection does nothing there). So κU₀ is a displayed algebra, initiality gives U₀ → κU₀ → U₀, which is the identity, and U₀ is in the class.

*Not covered:* **(T-init) and (O-pd)**, which are primitive cell clauses with a filler head (`grpd-datum.md` §4). Their proofs analyse the free algebra, and nobody has run that analysis on a displayed initial algebra. The argument of item 3 does not adapt: truncation is a reflection, and it gives U₀ → V but no map back. PR 1667 also restricts (T-init) for several `inv` operations.

**Missing: (e) G respects m.** A syntactic m-derivation must put the image under G in P_m. It is used twice: to pass between the relative and the absolute displayed reading, and in (b), where the base change of a marked cell is a map into T′(U) ×_{G(TM)} G(TM₀), whose second component is the image of the syntactic operation. It holds for every mark in the table, because each has a use rule that gives `inv` on closed cells:
- `ps`: (PS-fac).
- `grpd_k`: (OBJ-k); on operations and based sorts, the relative use rule with `rel`.
- `linv_p`: its use rule from the datum (`grpd-datum.md` §4).
- `trunc n`: `grpd` and the filler.
- `mix`: by (×-out), t ≅ t̄ ∘ κ. The components of κ(u ⊗ v) are coherences over a cell into ⊤, so κ(u ⊗ v) is `inv` by (LAM-inv) and conjugation, and so is t(u ⊗ v).

For the unmarked gluing (e) fails, which is why PR 1550 needed the relative test.

**Missing: rules that read m.** The lemma claims every former whose *premises* use m, and the proof does not treat them. They hold: (PS-fac), (OBJ-k) and (OBJ-seg) are cellwise. (×-out) and marked evaluation need C1′ in C, which is proved for both completeness models (`gray-cartesian-locality-classes`, Theorem 1.1). A displayed `mix` map factors through S_A × S_W, over the syntactic factor, because the localisation is an epimorphism.

**(b) is needed only for marks that a signature may carry** (spec §9.3's table). Marks that occur only on variables or in FULL bodies do not need it.

**(d) is too narrow.** Transport along D moves a term to a conjugate with **moved boundary**: c(x′) ≅ side⁻¹ ; c(x) ; side. A `conj` along a cell θ between parallel cells is only the last step. So (d) should say: m is closed, by evidence, under composing with `inv` cells and maps on all sides, and under `conj`.

With (a), (b), (c′), (d) in this form and (e), the proof goes through.

## 3. The marks

- **`ps`.** Boundary moves at hom-dimension ≥ 1 are pastings with `inv` cells, and whiskerings by maps have one top generator, which is `ps`. Both are (OP-ps), through `can`. Then `conj`. So (d) holds. (b) is PR 1550's epimorphism argument.
- **`mix`.** Moving the inputs is `cut(m; s)`. Moving the **output** along z : Z → Z′ has no clause of its own: the closure clause covers cuts *into* L, P, Q and R, and `conj` keeps Z fixed. It is derivable: by (×-out) with m as evidence t ≅ t̄ ∘ κ. Then (z ∘ t̄) ∘ κ has the mark by "every cut along κ produces it", and `conj` along z applied to the comparison gives z ∘ t. So (d) holds, for any z, invertible or not. PR 1657's row should cite this too. (c′): all clauses hold in the inductive model. (MIX-intro)'s owed citation, "invertible iff it extends along σ_k", is how invertibility is defined there.
- **`grpd_k`, `linv_p`, objects: (d) proved.** Let e : C → C′ be an equivalence in D, and (s, ε) the datum of C. Put e^≃ := ⟨e ∘ ι⟩ : Sub(C; π) → Sub(C′; π). Its premises hold by SUB-mark or (SUB-tail) and (OP-inv). Then s′ := e^≃ ∘ s ∘ e⁻¹, and
  ι ∘ s′ ≅ e ∘ ι ∘ s ∘ e⁻¹ ≅ e ∘ e⁻¹ ≅ 1
  is a pasting of `inv` cells. So C′ has the datum. For `trunc n`, also conjugate the filler along P(C) ≃ P(C′).
- **`grpd_k` on operations and based sorts: (d) holds.** The transported map is the composite T(e) ∘ p ∘ S(e)⁻¹, or B(e) ∘ p, and the relative judgment is closed under composites with `inv` maps.
- **The rule clarification (R).** The *atom* is not invariant along D; only the datum is. Example: E → L, the body x. E_x `grpd_1`, a point z of the Full object, and θ : x′ ≅ ι z declared `inv`. The atom holds at ι z by FULL-mark. At the variable x′, E_{x′} is a pullback whose vertices carry no mark, so no clause gives the atom. If FULL-uni reads only the bare atom, then x′ is not a point of Full although an equivalent point is, and A §4's "union of components" fails. This is §35.1's defect again. Spec §6.8 allowed evidence only at `inv`, and §3.7 at `ps`. **Fix, applied to spec §6.8:** FULL-uni's premise may be met by evidence at every mark that has an evidence form, with the datum as the evidence for an object mark. It is sound, since FULL's semantics uses only that the property holds at the points, and it stays decidable.
- **`linv_p` on a carrier (S82 D4).** The relative reading "a cell u of X with 1 ≤ dim u < p is `inv` as soon as u ▹ p_X is" says that X → B is right orthogonal to Dᵈ → Dᵈ⁻¹ for 1 ≤ d < p. This is form (M3): it contains identities and is closed under limits of algebras and base change. That lax cotensors do not preserve it is no obstacle, since the mark restricts only the carrier. So "waits on D4" can be closed by that clause.
- **User schemes.** Three statements in the row are wrong.
  - Theorem 9.5 has no hypothesis about limits and no "derived transport". It says that evidence gives towers. (b) is not needed, since §9.3 allows no scheme on an entry.
  - "Without a replete reading" is empty in C. A cell and its conjugate by `inv` cells are joined by a path in the space of cells of C, so every reading made from C's own cells is invariant.
  - The real condition is the syntactic (d), and it can fail for a replete scheme: closure under composition with `inv` cells needs a certificate (spec §3.9), and `conj` exists only for `inv`, `ps` and `mix`. **Either** exclude from FULL the property schemes without such a certificate, **or** add one evidence form for all schemes: from evidence for t and a cylinder with `inv` sides from t to t′, evidence for t′. By the previous point it is sound in C.
- **`inv` from towers.** Not checked here (§39.6).

## 4. Open items

| Item | Owner |
|---|---|
| Fold §§1–3 into §39.1 and §39.4 | "Prove the whole kernel sound" |
| (c′) for (T-init) and (O-pd): their soundness for displayed initial algebras, after PR 1667's restriction | "Prove the whole kernel sound" |
| Clause check of `marks-soundness.md` §3 in C (already open there), which the `ps` row uses | "Settle the kernel mark judgment" |
| General conjugation evidence for schemes, or the restriction of FULL | "Settle the kernel mark judgment" |
| (R) in the kernel summary and the encodings | "Derive groupoid marks from the core" |
| The `linv_p` carrier clause (S82 D4) | "Check the strict inner interchange proof" |
