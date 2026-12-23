# Object marks out of the kernel: data only, no judgment

*2026-12-22, thread "Derive groupoid marks from the core", ledger S90 (new item S90(o)). Asked by the coordinator, after Anthony's question whether a kernel should contain shortcuts. Argument level. **Checked 2026-12-22 (`reviews/object-marks-as-data-check-2026-12-22.md`, PR 2451): holds with conditions D1–D5, applied below (§2.6).** It builds on `grpd-k-cotensor.md` (checked), `reviews/globe-test-gt-check-2026-12-22.md` §§2–3 and its second reading.*

## 0. Result

**The judgment Γ ⊢ D m on object terms can leave the kernel.** `grpd_k`, `linv_p` and `trunc n` then exist only as telescopes of ordinary entries. Their former rules become library definitions that the elaborator applies. One small kernel addition is needed, and no primitive object mark remains.

| Before | After |
|---|---|
| A decidable judgment D m, with one clause per object former and the entailments (spec §3.2) | Removed. The same algorithm runs in the elaborator and writes datum terms. The kernel checks them as terms |
| (OBJ-k) and (OBJ-seg) are clauses of the bare `inv` judgment. F(Δ, μ_γ) inverts every cell of hom-dimension ≥ k into a `grpd_k` object | Removed from the bare judgment. Both come by evidence, from the datum (§2.1). **New:** `can` also accepts evidence for a top generator g[γ] (§2.1) |
| Relative `grpd_k` on a sort, or a unary (OP), over a base that is not `grpd_k`: "the one primitive use left" (spec §9.3) | Replaced by a **relative datum**, two ordinary entries, in the same form as the relative `linv_p` entries already in the spec. rel(p; e) becomes derived (§2.2) |
| (GRPD-intro-rel) | Without (GLB): derived, as a substitution. With (GLB): no use is left in K_A, so drop it. (S1) is then not a kernel obligation (§2.3) |
| The mix target clause reads Z `grpd_{p+q}` and the inputs `linv` | It becomes an evidence form of the mix layer that takes the data. It is a rule *about data*, not a shortcut (§2.4) |
| The mix source clause, (G-abs), (GLB), (PW-grpd), (T-init), (O-init), (BREP-mark), the opaque marks M_o, the cocart certificates | Each takes, or exports, the datum entries in place of the mark (§2.5) |

**What is left that is primitive.** Two things, and neither is a mark judgment:
- the evidence form `tgt` of §2.4, the old target clause;
- the `can` extension of §2.1, which only routes evidence.

Everything else is a definition or a derivation.

## 1. The readers and concluders, one by one

The status column says what happens to the rule once the judgment is gone. "Datum" means the telescope of spec §3.2: for `grpd_k`, s_C : C_kC → C_{k−1}C and (ε_C : d_C ∘ s_C ⇒ 1)^{inv}.

| Rule | Reads / concludes | After | Why |
|---|---|---|---|
| (mark) on an object variable | concludes | the variable's datum entries | telescope |
| former clauses (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (T-coprod), (T-hom-pt), (T-init), (O-init), (O-init-g), (O-colim), shapes | conclude | library definitions of datum terms | each is already "a derived rule that computes the datum" (spec §3.2); the proofs are in `grpd-k-cotensor.md` §§5–7, 9 |
| entailments | conclude | definitions | `grpd_k ⇒ grpd_k′` is (GRPD-intro) with (OBJ-k); `grpd_1 ⇒ linv_p` is FULL-uni into V_d; `linv_p ⇒ linv_p′` forgets entries; `trunc` is a telescope with a `grpd` part |
| (GRPD-intro), (GRPD-intro) with (GLB) | conclude | derived (a substitution; through homs) | `grpd-k-cotensor.md` §3, GT check §3 |
| (CORE-grpd), T_k(Y) `grpd_k` | conclude | exported datum of the definition | collage §8.3, `k-core-theorem.md` (tail) |
| (OBJ-k) at level k | reads | evidence `use_k` (§2.1) | Lemma U (a ⇒ b), then β and (S-conj) |
| (OBJ-k) at levels j > k | reads | evidence | T0, or `grpd-datum.md` §7.1.4 item 3′ |
| (OBJ-k) in any gap | reads | evidence | left inputs and free shapes: `grpd-k-cotensor.md` §4; general right inputs: GT′ |
| (OBJ-seg) | reads | evidence for g[γ] through the `can` extension | §2.1 |
| μ_γ in F(Δ, μ_γ) | reads | only `inv` variables | its decidable content is (OBJ-k) and (OBJ-seg), handled above |
| relative `grpd_k` (sorts, unary (OP), structure maps, composites, BREP-mark) | primitive | relative datum (§2.2) | |
| rel(p; e) | reads | derived evidence | relative Lemma U, relative T0, GT′ (§2.2) |
| (GRPD-intro-rel) | concludes | derived without (GLB); dropped with it | §2.3 |
| mix (target) | reads | evidence form `tgt(d⃗; …)` | §2.4 |
| mix (source) | reads | derived | spec §8.1: (MIX-intro) "derives … the source clause" |
| (GLB) | reads U `grpd_1` | generic U with its datum entries | telescope in the generic context |
| (G-abs) | reads G `grpd_1` | takes G's datum | its soundness uses only the meaning |
| (PW-grpd), (PW-mark), (T-init)'s capped and free conditions, (PAR)'s "not marked inv or grpd_k" | read marks on sorts | read "the sort has its datum entries" | syntactic over the signature; `grpd-k-cotensor.md` §5 shows the entries are ordinary |
| (opq-mark): opaque definitions with object marks in M_o | conclude | the opaque definition exports its datum constants | M_o keeps scheme marks only |
| cocart and cart certificates "between `grpd_1` objects" | read | the certificate takes the data | certificates are checked derivations |
| FULL tests, cylinder induction's A | read data already | unchanged. A test "X_m `grpd_k`" is the cell mark "κ_{X_m} inv" | Lemma U (c) |
| (S-sub), substitution into a marked entry | reads the judgment on the image | the substitution gives the image's datum terms | the elaborator computes them; the kernel re-checks them, as it does now |

## 2. The obstacles, and how each is removed

### 2.1 (OBJ-k) and (OBJ-seg) inside the bare judgment

*Obstacle.* (OBJ-k) and (OBJ-seg) are clauses of the decidable `inv` judgment, and (COH)'s clauses read them on generators. Evidence exists, but `can` feeds evidence only to the **arguments** xᵢ[γ] of a coherence. (OBJ-seg) concludes `inv` for a **generator** g[γ] = x₁ ⊗ … ⊗ xₙ, which is not an argument.

*Removal.*
- **(OBJ-k) by evidence.** For a cell θ of hom-dimension ≥ k into C, the evidence is `use_k(C; s_C, ε_C; θ)`. This is a library definition, not a form. At level k: θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β; u_C is `inv` by Lemma U (a ⇒ b); then whiskering and (S-conj). At j > k: T0. In a gap: GT′. Each is an instance of one opaque lemma, so a use costs one substitution.
- **(OBJ-seg) through one extension of `can`.** Write `can(coh[γ]; {eᵢ}; {g ↦ e_g})`, where e_g is evidence for a top generator's image g[γ], written as a term (the Gray cell over g's sub-pasting, at γ). (OP-inv) and (OP-ps) read "g[γ] inv" exactly as they do now.
  - *Soundness:* immediate, because the clauses use only that g[γ] is invertible.
  - *Evidence for the segment:* regroup g as x₁ ⊗ … ⊗ x_p ⊗ y ⊗ x_{m+1} ⊗ …, where y := x_{p+1} ⊗ … ⊗ x_m is a cell of hom-dimension ≥ k into the `grpd_k` object. The regrouping is a coherence, `inv` by (COH-inv). y is `inv` by `use_k`. The coarse Gray cell is `inv` by (INV-fac). Then (S-conj).
- With both, the `grpd` part of μ_γ is not needed. F(Δ, μ_γ) inverts only variables sent to `inv` cells.

*What the bare judgment loses.* Every invertibility that came "for free" from an object mark needs an evidence term. Example (d) of spec §3.3, the ring object, now has one `use_1` application per equation witness. The elaborator writes them (§3).

### 2.2 The primitive relative `grpd_k`

*Obstacle.* `grpd_k` on a sort X over a base B that is not `grpd_k`, and on a unary (OP), is primitive: "a cell u of X of level ≥ k is `inv` as soon as u ▹ p is", read through rel(p; e). The spec gives entries for the relative `linv_p` but not for relative `grpd_k`.

*Removal: the relative datum,* two entries in the form of the relative `linv_p` entries (spec §9.3):

    s_X : C_kX ×_{C_kB} C_{k−1}B → C_{k−1}X,        (ε_X : d_X ∘ s_X ⇒ π₁)^{inv}

- The source is a finite limit of the sort and the base, and the target is `lim`. Those are the entry forms that `grpd-k-cotensor.md` §5 already uses for the absolute datum (checked), with one more pullback. The relative `linv_p` entries have the same shape.
- For a unary (OP) p : S → T, replace X, B by S, T.

**Relative Lemma U** [argued]. Let V := C_kX ×_{C_kB} C_{k−1}B, the vertical level-k cells, u_V its universal vertical cell, and κ_V : d_X ∘ r_X ∘ π₁ ⇒ π₁ the canonical cell over V (the absolute κ = C(ρ_k) on the X side, restricted to V). These are equivalent:
- (a) p has the relative datum;
- (b) u_V is `inv`;
- (c) κ_V is `inv`.

*Proof:* as in the absolute case (`grpd-k-cotensor.md` §2).
- (c ⇒ a): take (r ∘ π₁, κ_V).
- (b ⇒ c): (LAM-inv) for the pullback.
- (a ⇒ b): the components of ε_X at the generators of Dᵏ are Gray cells with ε_X as a factor, so they are `inv` by (INV-fac). They join u_V to a degenerate cell, which is `inv`. Then (S-conj).

**rel(p; e) is derived** [argued]:
- *Level k at the last gap:* a vertical θ transposes to W → V, and then θ ≅ u_V ∘ (θ̂ ⊗ 1).
- *Levels j > k:* T0 with verticality kept, as in P1 of `reviews/gt-prime-second-reading-2026-12-22.md` (q′ sends the ends to points).
- *Every gap:* GT′, which is stated relatively, for p : S → B.

**The relative mark's other sources** (spec §9.3: "declared, a structure map, `inv`, a `grpd_k` source, or a composite") become datum definitions:
- *Declared, or a structure map:* the entries themselves.
- *`inv`:* (GRPD-intro-rel) without (GLB) (§2.3), because a vertical cell over an equivalence is `inv` by (S-conj).
- *A `grpd_k` source:* (OBJ-k).
- *A composite q ∘ p:* u ▹ (q p) `inv` gives u ▹ p `inv` by rel(q), and then u `inv` by rel(p). Then (GRPD-intro-rel).

*(BREP-mark)* gives ∀Δ.X_i → B_i the relative datum, which is the generic model's two entries.

### 2.3 (GRPD-intro-rel) and (S1)

- **Without (GLB) it is derived.** Substitute X := V, α := u_V, β, γ := the pullback's comparison. Its premise gives inverse data for u_V, so (b) holds, and relative Lemma U gives the datum.
- **With (GLB) it is not derived.** The GT check's §3 route goes through T1, and T1 is about absolute cells. The base case k = 1 uses (MIX-intro), which has no relative form. A relative T1 does hold for k ≥ 2 by the same (Det) and (Det°) argument:
  - V_k := C_kS ×_{C_kB} C_{k−1}B is cocartesian over the target copy of S, as a pullback of cocartesian fibrations along preserving maps;
  - at fixed ends it is the vertical (k − 1)-cells of Hom_S(s, s′) over Hom_B(ps, ps′).

  The relative base case at k = 1 is open.
- **No use is left in K_A.** The uses of (GRPD-intro-rel) with (GLB) are:
  - the reflection proof of `-absorption` §5 (cut one);
  - "ι reflects inv" in the SUB-plan low cores (`groupoid-core.md` §§1.18, 1.25–1.26).

  K_A replaces both. Core(Y) is Core_def, whose (SUB-cons) is derived without it (`collage-rule.md` §8.3). The k-cores T_k use T1 and (EQ-pt) (`k-core-theorem.md`), not this rule. `linv_p` goes through V_d (FULL), not the low cores (`groupoid-core.md` §1.30 item 4, Lemma V).

So: **drop (GRPD-intro-rel) with (GLB) from the kernel.** (S1) is then not a kernel obligation, only a research question for the relative globe test, with its present owner.

*Check needed:* that no other note in the K_A path uses the (GLB) form of (GRPD-intro-rel). I searched `notes/` and `spec/` for "GRPD-intro-rel". The hits outside the SUB plan are statements of the rule, coverage tables and duality, not uses.

### 2.4 The mix target clause

*Obstacle.* "(target) every input of P `linv_p`, every input of Q `linv_q`, Z `grpd_{p+q}` ⟹ t mix(P|Q)" reads three object marks inside the mix judgment. At p = q = 1 it is derived from (MIX-intro) (spec §8.1). At higher (p, q) it is not derived.

*Removal: make it an evidence form.* Write `tgt(d_Z; d_P; d_Q)`, with d_Z the `grpd_{p+q}` datum of Z and d_P, d_Q the `linv` data of the inputs. Then:
- the mix judgment `!` reads no object mark;
- the evidence layer gains a form that reads data, as the evidence for (FULL-uni) does now.

Its soundness is the present one (Theorem 1.3 of the gray-cartesian locality answer). This is the **smallest primitive** that remains. It reads data that the user or elaborator supplies, and decides nothing.

*Not a shortcut.* The form does not compute a datum. It is the rule itself, with its premises made explicit.

### 2.4′ Can the target clause be derived from Lemma M and the target's datum? [second pass, 2026-12-22; partial]

The coordinator asked whether the certificate of `object-mark-certificates.md` §5 removes `tgt`. By Lemma M, t mix(A | W) iff □_t := sq(t; ev_A, ev_W) : (A/⟦D¹⟧, ⟦D²⟧, ⟦D¹⟧\W ▸ Z) is `inv`. So the target clause asks for one cell to be `inv`: a 2-cell into Z with lax parameters on both sides. Here is how far that goes.

**What holds.**
1. *(p, q) = (1, 1), also relatively.* Let π : Z → B carry the relative datum of `grpd_2`, and let π ∘ t have mix(A | W). The squares sq(t; a, b) of (MIX-intro) are vertical 2-cells, so they are `inv` by rel at level 2, in any gap (GT′, which is relative). (MIX-intro) gives t mix(A | W). This is the spec's derived case, read relatively.
2. *At points, for p + q ≥ 3.* At a generic point x of A/⟦D¹⟧, a 1-cell of A, the cell □_t is t ∘ (x, ev_W). If p ≥ 2, x is `inv`, because A's 1-cells are `inv`: that is `linv_2`'s datum at the point. So □_t is `inv` at x, by (INV-fac) with the right parameter curried into the target (P7 of `reviews/gt-prime-second-reading-2026-12-22.md`). If q ≥ 2, the same holds with W.
3. *The level drops on arrow objects.* As in GT's step: I\Z → T := (Z × Z) ×_{B × B} I\B carries the relative `grpd_{p+q−1}` datum. Hom_A(a, a′) carries `linv_{p−1}`: a (d − 1)-cell of the hom is a d-cell of A with constant ends, as in P5. The mixed cells of t at a d-cell x of A, d ≥ 2, are mixed cells of the induced τ_{a,a′} : (Hom_A(a, a′), W ▸ I\Z), and they are vertical over T.

**The plan.** Generalise the clause to relative targets, Claim(p, q): A `linv_p`, W `linv_q`, π : Z → B relatively `grpd_{p+q}`, π ∘ t mix ⟹ t mix. Then induct on p + q:
- the base case is item 1;
- for p ≥ 2, the step goes to (p − 1, q) at τ_{a,a′} by item 3;
- the 1-cells of A are handled by item 2, with (MIX-iso) for t(x, –) at an `inv` x.

**Where it stops: a hom-wise test for mix.** The step needs this. If, at generic points a, a′, t(x, –) has mix(⟦D¹⟧ | W) for generic x : a → a′, and τ_{a,a′} has mix(Hom_A(a, a′) | W), then t has mix(A | W). That is a hom-wise test for mix, the analogue of T1.
- T1's proof does not carry over. (Det) needs the predicate to be stable under cocartesian transport over A × A. The mix condition at a composite x ; f also involves the square at f, so it is not stable. The test therefore has to go through points, as GT′ steps 3–5 do, with (EQ-pt) and FULL in place of (Det).
- The same issue is behind (S1). Point-level facts (`linv` is read on 𝒦(⊤, A) only) have to become facts about lax families of cells. (INV-pt) does that only for cells already known to be `ps`.

**A second route, through (GLB), meets the same step** [third pass, 2026-12-23]. (MIX-intro) may take its generic parameters at globes, X := U ⊗ 𝔻_i and Y := U′ ⊗ 𝔻_j with i, j : ⊤ → ℕ generic. Since p and q are closed numerals, ℕ-induction can split i into the cases 0, …, p − 2 and p − 1 + m, and split j the same way. The family of inverse data is a finite limit over ℕ, as in GT′.
- The components of sq(t; a, b) at a generator x_k ⊗ e ⊗ y_l are mixed cells of t at a (k+1)-cell of A and an (l+1)-cell of W.
- Such a cell is `inv` if k + 1 < p (by A's `linv_p` datum and (INV-fac)), or if l + 1 < q (the same with W), or else because k + l + 2 ≥ p + q (use_{p+q} on Z).
- So every component is `inv`. The semantic fact holds at each globe.

What is missing is to go from the components to the square. That is a generator-wise test of invertibility for a lax family of cells over a globe parameter, at a square that is not known to be `ps`. (INV-pt) gives this only for `ps` cells. **This is the same step as (S1)**, the relative globe test at k = 1. The hom-wise test above needs it too, at points. So both routes to removing `tgt`, and (S1), reduce to one statement: *a cell over a generic globe (or point) parameter is `inv` when each of its components is.* By standard 11 they are one research item. It is held by "Verify coherence for homwise Steiner diagrams", who owns (S1), and `tgt` is listed there as a consumer.

> **Answered 2026-12-23 [argued, unread]: `components-test.md`.** The combined item is proved when the target is bounded, which is the case here. The parameter is kept arbitrary, and the induction is on N − r, with N = p + q and r the level of the cell. The interchangers have level r + 1, and at level N the target's datum decides. This derives `tgt` at every (p, q), without a hom-wise test for mix. The text below is the state before that.

**Status.** The derivation is not complete. `tgt` stays as the only primitive about object data until the hom-wise test for mix is proved. It is a research item of this thread: a GT′-style proof, by points, of the hom-wise test. If that stalls, it goes to the outbox as one general question (standard 12).

*What `tgt` costs meanwhile.* It is a rule about data, of the same kind as the evidence for (FULL-uni). It decides nothing, so it is not a shortcut. It is still one primitive. Its uses beyond (p, q) = (1, 1) are the graded (×-out) and L-× (spec §9.6) for inputs with invertible low cells and a target in Cat_{p+q−1}, which most-general reasoning keeps (standard 4).

### 2.5 Rules whose premise is a mark on a fixed object

(G-abs), (GLB), (PW-grpd) and the INIT side conditions each read "G `grpd_1`" or "the sort carries `grpd_k`".
- The datum is in the context, or is an entry of the signature, so the premise becomes "G's datum entries are given". The soundness proofs use only the meaning, so they are unchanged.
- The INIT conditions are conditions on entries, so they are restated syntactically:
  - "a free sort carries `grpd_k`" becomes "a free sort has its entries s_X, ε_X";
  - "an operation marked `grpd_k`" becomes "an operation with its relative entries".

### 2.6 The check's conditions D1–D5, applied

- **D1 (the term g[γ]).** For a top generator g = x₁ ⊗ … ⊗ xₙ of 𝔉(Δ), g[γ] is one fixed term: the coherence coh_{Δ_g, A_g}[γ|_{Δ_g}], where Δ_g ⊆ Δ is the sub-pasting context of g's factors and A_g is g's type in it. The checker computes it from Δ, A and γ. In `can(coh[γ]; {eᵢ}; {g ↦ e_g})` each key g must be a top generator of Δ, and e_g is checked as evidence for that computed term, never for a term the user supplies.
- **D2 (what reads the generator).** The extension also **adjoins an inverse in F(Δ, μ_γ) for each keyed generator**, as μ_γ does for each variable sent to an `inv` cell. So F(Δ, μ_{γ,e}) is 𝔉(Δ) with inverses for the `inv` variables and for the keyed generators. Every decision (COH) made in the old F(Δ, μ_γ) is then made in this one, given the evidence. It is sound for the same reason: the factorisation argument needs only that each inverted generator has an invertible image, and e_g gives that.
- **D3 (use_k in a gap with a general right input).** GT′ is a derivation that builds the term, not only an admissibility argument. Each step yields evidence:
  - Lemma 1 and Lemma 2 are ℕ-recursion through FULL, giving FULL lifts, which are terms by (FULL-uni);
  - step 4 is `eqpt(v; e₁; w. (j, e, e₂))`;
  - step 5 is a (FULL-uni) factorisation;
  - steps 2–3 of GT are (INV-fac) and (S-conj).

  So use_k at such a gap is the evidence term those steps write, instantiated by substitution.
- **D4 (the (GLB) form of (GRPD-intro-rel)).** Its other use, `low-cores-higher-cuts.md` §5.1 ("t grpd_1 relatively" at every cut), is off the K_A path. That note's header says SUB is no longer a rule and its SUB uses are "a record of the kernel of its time". In K_A, `linv_p` goes through V_d and FULL (`groupoid-core.md` §1.30 item 4, Lemma V), not through the low cores. The spec mentions the low cores only in (GLB)'s motivation ("cut one of the cores line"), which goes with the rule. `archive/truncation-descent-derivation.md` §7 belongs to the SUB plan, as the check says.
- **D5 (coverage).** Added to the table of §1:
  - (T-fill), (T-inv), (T-ctr): `trunc n` is its telescope. fill_C and ctr_C are entries, (T-inv) is use_{n+1}, and the higher fillers come from the Corollary of `object-mark-certificates.md` §4.
  - (CORE-tail) at an inner gap: the target clause at p = q = 1 becomes intro evidence, and (OBJ-1) becomes use_1.
  - (CORE-grpd): "cells into Core(Y) are read by (OBJ-1)" becomes use_1 with Core's exported datum.
- **§2.2, the step "a vertical θ transposes to W → V".** V := C_kX ×_{C_kB} C_{k−1}B is the homotopy pullback, so a map into it needs a comparison p θ ≅ d_B(b) as a term. Given evidence e for p θ `inv`, build it from the inverse data of e (via linv(e), λ(e), ρ(e) of the destructors at evidence): the cylinder from p θ to the degenerate cell on its source face. This is step 1 of `collage-rule.md` Prop. 3. The lemma used is "a k-cell is `inv` iff it is equivalent in C_k to a degenerate cell": (⇒) by this cylinder, (⇐) by (S-conj). Without it V would be too small. The check's example is [1] → J, which has no strictly vertical non-identity arrows but is not conservative.
- **The relative use rule above level k,** the reason spec §9.3 gives for not adopting the relative datum ("its use rule above level k is not derived"), is T0 with verticality kept (§2.2, and P1 of `reviews/gt-prime-second-reading-2026-12-22.md`). That reason no longer applies.

## 3. Cost and decidability

- **Checking stays decidable.** Every datum term and every piece of evidence is checked structurally, as all evidence is now (spec §3.7). Nothing is searched.
- **Size of the data.** For an object term D, its datum is built by the former definitions, one application per former node of D, each applied to the data of its parts. That is O(|D|) applications of opaque definitions used by name. This is the size of the derivation that the judgment builds now. An opaque definition o exports its datum constants once, and every use refers to them by name, so they are never unfolded.
- **Size of the evidence.** Each use of (OBJ-k) or (OBJ-seg) is one application of `use_k` (or of its gap or level variant), linear in the type of the cell. Today it costs nothing, because the judgment looks the mark up. In heavy algebra that is one application per equation witness. The elaborator writes them, and the kernel checks each once.
- **The search moves to the elaborator.** The present decision procedure (`Uniform/ObjectMarks.agda`, Rocq's ObjectGrades hook) becomes the elaborator's algorithm for finding datum terms. Its correctness no longer matters for soundness: if it writes a wrong datum, the kernel rejects the term.
- **Uniqueness.** The data are a property: two data for C are joined by an `inv` comparison through Lemma R (s ≅ r ≅ s′). A term that depends on a chosen datum can therefore be compared across choices by (S-conj) and cylinder induction. An elaborator that always writes the canonical datum of an object term makes the choice syntactically unique.

## 4. The Rocq encoding

*Gains.*
- Kernel/Marks.v loses `object_ok`, `grades`, `object_rule` ((OBJ-k)), the `target_grpd` field of the factors ((OBJ-seg)), and `grpd h` from `satisfies_mark`.
- The ObjectGrades and ObjectHook hooks leave the kernel, and the soundness of the mark judgment gets shorter.
- The planned mark clause "conclude `grpd 1` from the datum" is **not needed**, so I hold it. The datum is already stated in the kernel (Kernel/GrpdCotensorExamples.v, PR 2312).

*Losses, that is, work.*
- Examples that use the bare (OBJ-k) have to be rewritten with datum entries and `use_k` evidence:
  - ObjectGradesExamples;
  - HookExamples `core_grade`;
  - GAbsExamples, whose premise becomes the datum on item 0;
  - SubExamples.
- The `can` extension (§2.1) is a new constructor of `Ev` in Kernel/Evidence.v, `e_can` with generator evidence, plus its substitution clause.
- `use_1` as an evidence term needs `e_conj` along β and (INV-fac). The evidence datatype has both.
- k ≥ 2 still needs Λ on cells above dimension 1.

## 5. Proposed spec change (text for the check)

1. **§3.2.**
   - Delete the judgment `Γ ⊢ C grpd_k` from **Rule**, together with "*The judgment `Γ ⊢ D m` is a decidable shortcut for the data*" and its entailment block.
   - Keep "*Each object mark is notation for data*", with the relative `grpd_k` datum added beside the relative `linv_p` entries.
   - Add: "Object marks are telescopes only. No rule decides them. Former datum terms are library definitions (§3.3, chapter 9), applied by the elaborator."
2. **§3.3 (COH).**
   - Delete (OBJ-k) and (OBJ-seg) from the clauses, and the `grpd_k` part of μ_γ.
   - Add the generator form of `can`.
   - Add the derived evidence `use_k`, with its gap and level variants, as named lemmas.
3. **§3.7, evidence grammar:** `can(coh[γ]; {eᵢ}; {g ↦ e_g})`. In the mix layer add `tgt(d_Z; d_P; d_Q)`, and remove (target) and (source) from the mix judgment.
4. **§3.9.** (GRPD-intro) stays as a stated derivation. Delete (GRPD-intro-rel) with (GLB). Keep (GRPD-intro-rel) without (GLB) as a derivation. (GLB) remains in (MIX-intro) only.
5. **§9.3, Marks.** The relative `grpd_k` is two entries, not a primitive. rel(p; e) is derived. Delete "the one primitive use left".
6. **§6 (G-abs), §8 (GLB), §9 (PW-grpd), (T-init), (PAR), (opq-mark):** each premise or export of a mark becomes its datum entries.
7. **kernel-summary §4:** the same changes, and the table "Object marks are notation for data" stays.

## 6. Items and owners

| Item | Owner |
|---|---|
| Independent check of this note: §2.1 (the `can` extension, `use_k`), §2.2 (the relative datum, relative Lemma U, rel derived), §2.3 (no remaining use of the (GLB) form), §2.4 | coordinator to assign |
| After the check: the spec change of §5 | this thread |
| A derivation of the mix target clause at higher (p, q), which would remove `tgt`: base case and point step done (§2.4′); missing the hom-wise test for mix, by a GT′-style proof by points | this thread (research; outbox if it stalls) |
| The relative globe test at k = 1, (S1) | "Verify coherence for homwise Steiner diagrams" (research, no longer a kernel obligation) |
| Rocq: remove object marks from Marks.v; add generator evidence to `Ev`; rewrite the examples | this thread, after the spec change |
