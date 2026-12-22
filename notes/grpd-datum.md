# `grpd_k` and `linv_p` as data: the retract datum over SUB's cores (ledger S78(a)–(c))

*Thread "Derive groupoid marks from the core", 2026-12-16. Follows `primitive-audit.md` §2, which found that the object marks `grpd_k` and `linv_p` are definable from SUB. This note writes the derivations out, settles the BREP carrier question, and records what the kernel and checker adopt.*

Markers: **[proved here]**, **[sketch]**, **[cited]** as in `universe-free-principles.md`. "inv" without qualification is the bare mark judgment of spec §3.3; "inv by e" is the evidence layer of spec §3.7, whose destructors (the t⁻ˡ, λ_t of an evidenced cell) follow ICaTT without equations.

## 0. Summary

- **Definition (§1).** `(C : ⋆)^{grpd_k}` is the telescope `C : ⋆, s_C : C → C^{≃k}, (ε_C : ι ∘ s_C ⇒ 1_C)^{inv}`, where C^{≃k} := Sub(C; [], …, []; inv) is SUB's k-core. `(C : ⋆)^{linv_p}` is the same over the p-low core C^{lp} := Sub(C; [inv], …, [inv]; ∅). No object atom occurs on the right.
- **SUB's own clause.** (SUB-grpd) is restated as the cell clause (SUB-tail): when τ = inv, a cell of 𝒦(W, Sub(L; π)) of level > n is `inv`. It is sound by the citation (OBJ-k) already uses (§2).
- **(OBJ-k) is admissible from the datum (§3).** A cell θ of 𝒦(W, C) of level j ≥ k gets explicit inverse data in the evidence layer. The proof is two lemmas (C, conjugation; WR, whisker reflection, by induction on the whisker dimension) applied to the Gray naturality cell of θ against ε_C. Status: **proved for all j** (2026-12-22, S78(a1)): written out for j ≤ 2; for j ≥ 3 the two boundary shapes it needs (Lemma B for the Gray cell θ ⊗ ε_C, and the interchanger K of Lemma WR) are both read off the closed-form cylinder formula for D¹ ⊗ Dʲ (Ara–Maltsiniotis Prop. B.1.6), which is the Leibniz formula the side condition uses. Independently checked (CORRECT WITH FIXES, applied; §10).
- **The other rules (§4).** (GRPD-intro) is SUB-uni at 1_C. The entailments are SUB-uni at ι or at 1_C. `linv_p`'s use rule is SUB-mark plus the same conjugation. (O-init-g), T-init-grpd and (O-colim) compute the datum [sketch, as before]. The per-former clauses produce it through (GRPD-intro).
- **It is the right notion (§5) [sketch].** The datum is a property, and it holds exactly when C ∈ Cat_{k−1} (respectively, C's cells of dimension < p are invertible).
- **Kernel form (§6).** As for `trunc n` (S74, K16): the atom stays as a decidable shortcut. Each of its rules is one of the derived rules of §4, so a derivable atom comes with a computed datum. The bare substitution rule keeps the atom check, so stability under substitution is untouched. A substitution whose image has only a datum goes through the evidence layer's (S-sub), where §3 transports (OBJ-k) judgments; (OBJ-seg) and time slots are not yet covered there. (T-init) and (O-pd) become cell clauses instead of atom clauses.
- **BREP carriers (§7).** Adding the inv-profile SUB objects to BREP's target class looks workable [sketch]: a carrier datum becomes two ordinary constructors of the bound context, and BREP-mark loses its object half. It needs five additions (§7.1), three of them found by the independent check. Until they are written out and checked, the spec keeps the carrier mark (Option B) as a primitive, its only remaining use as one. Owner: this thread, S78(a3).
- **(DES-inv) (§8).** The audit's claim that `t⁻ˡ inv` is admissible through inv-intro does **not** hold as stated: the evidence needs ρ_t's inverse to be `inv`, which needs (DES-inv) or evidence one dimension up, without end. (DES-inv) stays a closure rule, and the spec and the audit say why.

*Independent check (2026-12-16, subagent review of the first draft): PASS with fixes. Its eight required fixes are applied: Tθ is `inv` by evidence, not bare (§3.3; later corrected: it is bare by the tail's use rule read through composites, which the cross-check found the Agda kernel already does); WR needed an induction (§3.1); the Proposition's status is j ≤ 2 proved, j ≥ 3 modulo boundary shapes; datum-only substitution moved from the bare rule to (S-sub) (§6); (T-init) and (O-pd) become cell clauses (§4); the (DES-inv) admissibility claim is withdrawn (§8); BREP Option A needs three more additions and is not adopted yet (§7); (O-init-g) with colimit sources is open (§4).*

## 1. Definition

Notation as in spec §6.9. For k ≥ 1, the **k-core** is C^{≃k} := Sub(C; [], …, []; inv) with k − 1 empty levels (n = k − 1), and ι : C^{≃k} → C. For p ≥ 1, the **p-low core** is C^{lp} := Sub(C; [inv], …, [inv]; ∅) with p − 1 levels marked `inv`. "Level" means hom-dimension: a cell of 𝒦(W, C) of level j is a term t with hd(t) = j and 0-target C.

```
(C : ⋆)^{grpd_k}  :=  C : ⋆,   s_C : C → C^{≃k},   (ε_C : ι ∘ s_C ⇒ 1_C)^{inv}
(C : ⋆)^{linv_p}  :=  C : ⋆,   s_C : C → C^{lp},   (ε_C : ι ∘ s_C ⇒ 1_C)^{inv}
```

Write T := ι ∘ s_C : C → C. Postcomposition with T is an operation on every hom 𝒦(W, C), and ε_C is a transformation T ⇒ 1_C. For a map f : W → C write ε_f := f ▹ ε_C (the whiskering, a cell of 𝒦(W, C) of level 1). It is `inv` by (INV-fac), because ε_C is `inv` and is the only positive factor.

## 2. (SUB-tail) replaces (SUB-grpd)

```
(SUB-tail)   τ = inv,  θ a cell of 𝒦(W, Sub(L; π)) of level > n   ⟹   θ inv
```

for every object W. This is (OBJ-k) at the object Sub(L; π) and nowhere else. It is a clause of the bare judgment (spec §3.3), decided by reading the 0-target of θ.

**Soundness [cited].** Semantically Sub(L; π) with τ = inv lies in Cat_n: its cells above level n are invertible by construction (spec §6.9, semantics). Cat_n is an exponential ideal for the lax hom (Campion, Thm 3.14, as spec §3.3 already cites for (OBJ-k)), so 𝒦(W, Sub(L; π)) ∈ Cat_n and its cells above level n are invertible. This is the soundness argument of (OBJ-k) itself, read at Sub. It does not use Lemma L in either direction. (The thread "Get the groupoid core by comprehension" pointed out that `groupoid-core.md` §2.2 reached the same conclusion through (SUB-grpd) and (OBJ-k). The direct route above needs only Sub ∈ Cat_n.)

**The atom on Sub becomes a lemma.** Sub(L; π) with τ = inv carries the `grpd_{n+1}` datum: s := ⟨1_{Sub}⟩ : Sub → Sub^{≃(n+1)} by SUB-uni at h := 1_{Sub}, whose tail premise (a generic level-(n+1) cell of 𝒦(X, Sub) whiskered by 1 is `inv`) holds by (SUB-tail) and (INV-fac). ε := ε_{1_{Sub}} : ι ∘ ⟨1⟩ ⇒ 1, `inv` by SUB-uni.

## 3. (OBJ-k) from the datum

### 3.1 Two lemmas of the evidence layer

All cells in this subsection live in one hom ω-category H = 𝒦(W, C). Composition at dimension m of H is written ;ₘ (diagrammatic order), and ; without index is ;_{j−1} for j-cells. Every associator, unitor and interchanger used is a coherence over a pasting context inside one hom: a suspended plain-CaTT coherence whose two sides use every variable. It is in the coherence case, so it is `inv` by (COH-inv). A whiskering of a cell e by fixed cells of lower dimension, or a composite of cells e₁, …, e_r of top dimension, is an operation-case coherence whose top generators are the e_i, so it is `inv` by (OP-inv) when each e_i is `inv` (by evidence, through `can`, when an e_i is `inv` only by evidence).

**Lemma C (conjugation) [proved here].** Let X : a → b be a j-cell of H, and let P : p → a and P′ : b → q be j-cells and B : p → q a j-cell, all composable at dimension j − 1. Let N : P ; X ; P′ ⇛ B be a (j+1)-cell. If N, P, P′ and B are `inv` (bare or by evidence), then X is `inv` by evidence, with explicit data:
```
s  := P′ ; B⁻ˡ ; P            l : s ; X  ⇛  1_b
s′ := P′ ; B⁻ʳ ; P            r : X ; s′ ⇛  1_a
l  :=  P′;B⁻ˡ;P;X  ⇛  P′;B⁻ˡ;P;X;P′;P′⁻ʳ  ⇛  P′;B⁻ˡ;B;P′⁻ʳ  ⇛  P′;P′⁻ʳ  ⇛  1_b
         (ρ_{P′} whiskered, inverted)  (N whiskered)       (λ_B whiskered) (ρ_{P′})
r  :=  X;P′;B⁻ʳ;P  ⇛  P⁻ˡ;P;X;P′;B⁻ʳ;P  ⇛  P⁻ˡ;B;B⁻ʳ;P  ⇛  P⁻ˡ;P  ⇛  1_a
         (λ_P whiskered, inverted)    (N whiskered)    (ρ_B whiskered) (λ_P)
```
with associators and unitors between the steps. Each step is a whiskering of an `inv` (j+1)-cell, or the inverse of one (its (DES) inverse, `inv` by (DES-inv)), and l and r are composites of such steps. So l and r are `inv` by (OP-inv), and X is `inv` by inv(X; s, s′, l, r; e_l, e_r), where e_l, e_r are `!` when every input is bare-`inv` and `can`-evidence otherwise. If X is on the target side, N : B ⇛ P ; X ; P′, apply the lemma to N⁻ˡ, which is `inv` by (DES-inv). The same holds with P or P′ omitted (an identity, removed by a unitor). When P′ or P is `inv` only by evidence, the inverted step needs the inverse of the evidence's ρ or λ to be `inv`, which the evidence layer does not supply in general (§8). In the uses below P and P′ are always bare-`inv`, and only B and the conclusion are evidenced. ∎

*The two-out-of-three it encodes.* B ≅ P ; X ; P′ with B, P, P′ invertible forces X invertible. The bare judgment does not have this rule (it would break decidability, spec §3.7), which is why the derivation lives in the evidence layer.

**Lemma WR (whisker reflection) [proved by induction; K's boundary shape from the cylinder formula, below].** Let X be a j-cell of H and w a bare-`inv` (m+1)-cell with m + 1 < j, whiskerable onto X at dimension m, on the right or on the left. More generally, let X′ be X whiskered at dimensions m, m+1, …, j − 2 by bare-`inv` cells, on either side at each dimension. If X′ is `inv` (bare or by evidence), then X is `inv` by evidence. The statement covers both sides at once because the cylinders below whisker on alternating sides.

*Proof, by downward induction on the lowest whisker dimension m, from m = j − 2, with the induction hypothesis covering left and right whiskers at every dimension > m.* Peel the outermost whisker first. For a right whisker by w at dimension m: Let ρ_w : w ;ₘ w⁻ʳ ⇛ 1 (from (DES)). Y := (X ;ₘ w) ;ₘ w⁻ʳ is `inv` (a whiskering of an `inv` cell). Y is related to X ;ₘ (w ;ₘ w⁻ʳ) by the associator cylinder (a coherence-case cylinder of the same shape as K below), so Lemma C and the induction hypothesis, which peels the associator's whiskers at dimensions > m, make X ;ₘ (w ;ₘ w⁻ʳ) `inv`. The pseudo interchange of X with ρ_w inside H is a coherence-case (j+1)-cell K, the naturality cell of X along the invertible transformation "whisker by w ;ₘ w⁻ʳ ⇒ whisker by 1" induced by ρ_w. Its two sides have the shape of Lemma B one dimension up: one side is X ;ₘ (w ;ₘ w⁻ʳ) composed at j − 1 with one interchange j-cell R, and whiskered at dimensions m + 1, …, j − 2 by lower interchange cells of ρ_w with faces of X; the other side is X ;ₘ 1 composed with R′ and whiskered in the same way. Every interchange cell is a coherence-case term with an `inv` argument, so it is `inv`. Then:
- that side is `inv` (by (OP-inv), with X ;ₘ (w ;ₘ w⁻ʳ) evidenced through `can`);
- Lemma C along K gives "X ;ₘ 1 whiskered at dimensions m + 1, …, j − 2" `inv`;
- the induction hypothesis (whiskers at dimensions > m) peels those whiskers;
- X ;ₘ 1 is related to X by the unitor cylinder (below), whose sides whisker X only at dimensions > m, so Lemma C and the induction hypothesis give X. A left whisker is the mirror image, with the same induction hypothesis.

At m = j − 2 there are no whiskers above m, R and R′ are the whiskerings ∂^±X ;ₘ ρ_w, and the argument is three uses of Lemma C (associator, K, unitor). ∎

*The boundary shape of K (S78(a1), closed 2026-12-22).* Take ρ′ : v ⇛ v′ generic, an (m+2)-cell between (m+1)-cells v, v′ that are whiskerable onto X at dimension m, and substitute v := w ;ₘ w⁻ʳ, v′ := 1 afterwards. The pasting context is Dʲ glued along t_m X = a to the m-source of D^{m+2} (with v, v′ : a → a′); the substitution a′ := a, v := w ;ₘ w⁻ʳ, v′ := 1_a, ρ′ := ρ_w is legal. Whiskering by ρ′ is a transformation (– ;ₘ ρ′) : (– ;ₘ v) ⇒ (– ;ₘ v′) between the ω-functors – ;ₘ v, – ;ₘ v′ : H_m(s_m X, a) → H_m(s_m X, a′) on the iterated homs. In the strict homs of 𝔉 (spec §2.5) its component at a j-cell X with j > m + 1 is an identity, by interchange. The two sides of that identity are the source and target of the principal cell of the cylinder of X along the transformation, and the cylinder formula below (the one behind Lemma B) gives them. Each side has exactly two j-cells: X ;ₘ v or X ;ₘ v′, and one component R or R′ at a face of X. The other cells are components at lower faces, whiskered at dimensions m + 1, …, j − 2. The kernel is weak inside a hom, so K is a term between two parallel terms: its sides are parallel because R, R′ and the lower components are the same construction at the faces of X, by recursion on dimension. K is over the pasting context of X and ρ′, uses every variable on both sides, and has equal strict images (both collapse to (X ;ₘ v) ;_{m+1} (t_{m+1}X ;ₘ ρ′) = (s_{m+1}X ;ₘ ρ′) ;_{m+1} (X ;ₘ v′)), so it is coherence-case and `inv` by (COH-inv), which survives the substitution. The components at (m+1)-faces u are u ;ₘ ρ_w, operation-case and `inv` by (OP-inv) since ρ_w is bare-`inv` by (DES). The components at faces of dimension ≥ m + 2 are coherence-case and `inv` by (COH-inv). So R is of the first kind when m = j − 2 and of the second when m < j − 2. The unitor cylinder is the cylinder of the unitor transformation (– ;ₘ 1_a) ⇒ id over the pasting context of X alone; it is coherence-case, its components are unitors, and it has the same shape with y = X. The associator cylinder between (X ;ₘ w) ;ₘ w⁻ʳ and X ;ₘ (w ;ₘ w⁻ʳ) is likewise. The independent check found that a first version of this lemma applied Lemma C directly at every m, which is only right at m = j − 2.

### 3.2 The Gray naturality cell of θ against ε_C

Let θ be a j-cell of H = 𝒦(W, C), j ≥ 1, from f to g at dimension 0. The Gray cell N_θ := θ ⊗ ε_C (θ before ε_C: W → C → C; spec §3.1) is a (j+1)-cell of H, the image of the top generator of Dʲ ⊗ D¹. It is `inv` by (INV-fac): its factor ε_C has positive dimension and is `inv`. The same holds for N_x := x ⊗ ε_C at every face x of θ.

**Lemma B (the boundary of N_θ) [proved for all j: the cylinder formula for D¹ ⊗ Dʲ, cited below; checked by hand for j ≤ 3].** Each side of N_θ is a pasting composite in H with exactly two j-dimensional cells: on one side T θ (the image of θ ⊗ e₀, i.e. the whiskering θ ▹ (ι ∘ s_C) by the single 1-cell term ι ∘ s_C) and N_{∂^σθ} for one sign σ; on the other side θ (the image of θ ⊗ e₁, θ ▹ 1) and N_{∂^{−σ}θ}. In each, the cell T θ or θ is whiskered only by cells N_y = y ⊗ ε_C with y a face of θ of dimension ≤ j − 2 (ε_f or ε_g at dimension 0).

*Reason.* In Dʲ ⊗ D¹ the boundary formula ∂^α(x ⊗ y) = ∂^α x ⊗ y ∪ x ⊗ ∂^{±α} y gives the two j-cells listed. Every other cell of a side either is a face of θ ⊗ e_i (in the closure of that top cell), or a face of ∂θ ⊗ ε_C (in the closure of the other top cell, which includes both copies ∂θ ⊗ e₀ and ∂θ ⊗ e₁), or one of the cells y ⊗ ε_C that connect the e₀ layer to the e₁ layer. The whiskers of θ ⊗ e_i are the cells of the last kind. Checked by hand:
- j = 1: N_θ : Tθ ; ε_g ⇛ ε_f ; θ, up to orientation (the lax direction is fixed by the order θ before ε_C and does not matter below).
- j = 2, θ : α ⇛ β: the sides are (Tθ ;₀ ε_g) ;₁ N_β and N_α ;₁ (ε_f ;₀ θ).
- j = 3, θ : μ ⇛ μ′ : α ⇛ β: the sides are ((Tθ ;₀ ε_g) ;₁ N_β) ;₂ N_{μ′} and N_μ ;₂ (N_α ;₁ (ε_f ;₀ θ)), up to the order of the two j-cells.

*General j (S78(a1), closed 2026-12-22).* The generators of 𝔉 have their boundary by the Leibniz formula of Steiner complexes (spec §2.5), and for D¹ ⊗ Dʲ that formula is known in closed form. A map c : D¹ ⊗ Dʲ → Y (an oplax j-cylinder, Ara–Lucas's convention) is the same as j-cells x, y and (k+1)-cells α^±_k = c((01) ⊗ ∂^±_k d), 0 ≤ k ≤ j, with α^−_j = α^+_j, such that
```
α^ε_k :  α^+_{k−1} ∗_{k−1} α^+_{k−2} ∗_{k−2} ⋯ ∗_1 α^+_0 ∗_0 x^ε_k   →   y^ε_k ∗_0 α^−_0 ∗_1 ⋯ ∗_{k−1} α^−_{k−1}
```
for ε = ± and 1 ≤ k ≤ j, where x^ε_k is the k-dimensional ε-face of x (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, Mém. SMF 165 (2020), Prop. B.1.6, stated as in Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal*, TAC 35 (2020), §1.13). The kernel's generator order (θ before ε) is the odd dual of this one: on Steiner complexes x ⊗ y ↦ y ⊗ x is an isomorphism (K ⊗ L)^op ≅ L^op ⊗ K^op with op reversing odd-dimensional cells, so Dʲ ⊗ D¹ ≅ (D¹ ⊗ Dʲ)^op. It swaps e₀ and e₁, and ± at odd dimensions. So in the kernel x = θ ▹ 1 and y = Tθ, with left and right whiskers alternating by parity; the hand checks at j = 2, 3 above are written in Ara–Lucas's orientation (at j = 1 the kernel form N_θ : ε_f ; θ ⇛ Tθ ; ε_g matches vignette 24's `ich`; at j = 2 it is N_α ;₁ (Tθ ;₀ ε_g) ⇛ (ε_f ;₀ θ) ;₁ N_β). At k = j the formula is Lemma B, α^±_{j−1} = N_{∂^±θ} and α^±_i = N at the i-faces. Each side has exactly two j-cells (x and α^+_{j−1}, or y and α^−_{j−1}), and x and y are whiskered only by the lower α_i at dimension i ≤ j − 2. The duality does not change this shape. *Term form.* This is a statement about images in 𝔉; Lemma C needs a term. N_θ is the operation-case coherence over ΣDʲ ∨ ΣD¹ whose type is the cylinder form, with the components N_y in that type defined the same way by recursion on j. Its two sides are parallel because the typing of the formula holds syntactically under that recursion, their images are ∂^±τ, and both use every variable, so the coherence exists. It is `inv` by (INV-fac), or by (OP-inv) and (INV-fac) if the kernel's canonical type for the generator is a different parallel choice. The recursive form of the same data, a cylinder as a pair of 1-cells plus a cylinder in the hom, is Lafont–Métayer–Worytkiewicz's Definition 9 (*A folk model structure on omega-cat*, Adv. Math. 224 (2010)). Their proof that reversibility transfers along reversible cylinders, by recursion into the hom and left/right division by a reversible cell (their Lemma 5), is the strict counterpart of §3.3 with Lemma WR as the division step.

### 3.3 The derivation

**Proposition (OBJ-k from the datum) [proved for all j, with Lemma B and K's shape from the cylinder formula (cited); written out for j ≤ 2].** Let C carry the `grpd_k` datum, W any object, θ a cell of 𝒦(W, C) of level j ≥ k. Then θ is `inv` by evidence. The evidence is a fixed finite term for each j.

*Proof.*
1. s_C ∘ θ (the whiskering θ ▹ s_C) is a cell of 𝒦(W, C^{≃k}) of level j ≥ k = n + 1. It is `inv` by (SUB-tail).
2. (θ ▹ s_C) ▹ ι is `inv` by (INV-fac) (its one positive factor is `inv`). The Gray generator θ ⊗ e₀ instantiates to T θ = θ ▹ (ι ∘ s_C), a whiskering by the single term ι ∘ s_C, whose 0-target is C, so neither (INV-fac) nor (OBJ-k) at the core applies to it. It is bare-`inv` by the tail's use rule, which reads a whisker α ▹ v with v = ι or a composite ending in ι (spec §6.9; Agda's integrated kernel, `Binder/Sub.subMarksOf`, and the native checker's `sub_mark`). The rule is sound because the associator (θ ▹ s_C) ▹ ι ⇛ θ ▹ (ι ∘ s_C) is coherence-case and `inv`, so T θ is conjugate to an `inv` cell (Lemma C with P, P′ omitted at j = 1; for j ≥ 2 an associator cylinder plus Lemma WR, which the use rule makes unnecessary). The first version of this note said T θ was `inv` only by evidence. The native↔Agda cross-check showed that the Agda kernel already judged it bare-`inv`, and the native checker now agrees (ledger S78; vignette 24, line 82).
3. N_θ and every N_y are `inv` by (INV-fac) (§3.2).
4. By Lemma B, the T side of N_θ is a composite of T θ whiskered by cells N_y and one cell N_{∂θ}. Every piece is `inv` (T θ bare at j = 1 by the tail's use rule; at j ≥ 2 the whiskered T θ is bare when the term hook reads it and by evidence otherwise), so the T side is `inv` by (OP-inv), through `can` where a piece is evidenced.
5. By Lemma B the other side is P ; X ; P′, where X is θ whiskered by cells N_y, and P, P′ are the cell N_{∂θ} and an identity, in some order. Lemma C (with B := the T side, using N_θ or N_θ⁻ˡ by orientation) gives X `inv` by evidence.
6. X is θ ▹ 1_C (the image of θ ⊗ e₁, `whiskR(θ, id(C))`) whiskered at dimensions 0, …, j − 2 by bare-`inv` cells N_y, on both sides. Peeling them off with Lemma WR (highest dimension first) gives θ ▹ 1_C `inv`.
7. The cross-object unitor cylinder between θ ▹ 1_C and θ (vignette 24's `uconj` at j = 1) is coherence-case with the same shape, so Lemma C and Lemma WR give θ `inv`. ∎

At j = 1 step 6 peels nothing; at j = 2 step 6 peels one whisker at m = 0 = j − 2, the base case of WR. So j ≤ 2 uses only Lemma C, Lemma B at j ≤ 2 (checked by hand) and the base case of WR. For j ≥ 3 the steps are the same, with Lemma B and WR's K read off the cylinder formula of §3.2.

At j = 1 step 6 is empty and step 5 is the direct conjugation θ ≅ ε_f⁻¹ ; Tθ ; ε_g. Written out by Lemma C with P := ε_f, P′ omitted and B := Tθ ; ε_g: θ⁻ˡ := (Tθ ; ε_g)⁻ˡ ; ε_f and θ⁻ʳ := (Tθ ; ε_g)⁻ʳ ; ε_f. Every structure cell of the evidence is a composite of (DES) projections of ε_f and N_θ, the evidence-layer projections of Tθ ; ε_g, their whiskerings, and coherences.

**What the proof uses.** (SUB-tail), (INV-fac), (OP-inv), (COH-inv), (DES), (DES-inv), and inv-intro of the evidence layer. It does not use the `grpd_k` atom anywhere, and it does not use Lemma L: the invertibility of the naturality cells N_y is (INV-fac), a syntactic clause whose soundness is Lemma 2.1 of `invertibility-markings.md`.

**(OBJ-seg).** Its premise is a block (p, m] of a Gray generator whose dimensions sum to ≥ k and that lands in C. Semantically it is sound by the same reading (the block is a cell into C ∈ Cat_{k−1}, then Lemma 2.1). In the evidence layer: the block composite is a cell of 𝒦(W′, C) of level ≥ k, which is `inv` by evidence by the Proposition, and g[γ] is related to the nested Gray cell G(G(…), block) by a coherence of L, so Lemma C finishes **[sketch]**. The coherence between the single head and the nested one is the step not written out. The kernel keeps (OBJ-seg) as a shortcut (§6), so this affects only how it is justified, not what is derivable.

**Time slots (chapter 8).** (OBJ-k) read at a time slot in an inner gap of a multimap cell is the same statement with C/Z′ in place of C. The datum gives s_C ∘ – on multimaps, but SUB-tail at an inner gap (a cell into Sub over a multimap type) is not yet a stated clause. Open as S78(a2) (§10); the semantic soundness of the gap reading is unchanged (C/Z′ ∈ Cat_{k−1}).

## 4. The other rules, derived

**(GRPD-intro) [proved for all k, as the Proposition].** Premise: Γ, X : ⋆, α a generic level-k cell of 𝒦(X, C) ⊢ inverse data for α. SUB-uni into C^{≃k} at h := 1_C has no level premises (the k − 1 levels are empty) and the tail premise "(1_C ∘ α) inv". Since 1_C ∘ α ≅ α by a unitor (a conjugation at every boundary level, so for k ≥ 2 it uses Lemma WR), Lemma C turns (GRPD-intro)'s inverse data into the tail premise's evidence. The output ⟨1_C⟩, ε_{1_C} is the datum. So (GRPD-intro) is a substitution into SUB-uni, as (TRUNC-intro) became a substitution in S74. SUB-uni's premises are mark judgments in an extended context; here the premise is met by evidence (this is addition (ii) in §7.1's list; SUB-uni's premises are mark judgments today, so this is a spec change, made in spec §6.9).

**Entailments [proved here].**
- `grpd_k ⇒ grpd_{k′}` (k ≤ k′): c := ⟨ι⟩ : C^{≃k} → C^{≃k′} by SUB-uni at h := ι. The tail premise asks that ι ∘ α be `inv` for a generic level-k′ cell α of 𝒦(X, C^{≃k}). That holds by (SUB-tail) (k′ ≥ k) and (INV-fac). The levels k … k′ − 1 of the target profile are empty. Then s′ := c ∘ s_C and ε′ := (ε_ι ▹ s_C) ; ε_C : ι′ ∘ c ∘ s_C ⇒ ι ∘ s_C ⇒ 1, `inv` by (OP-inv).
- `grpd_1 ⇒ linv_p`: SUB-uni into C^{lp} at h := 1_C. Its level premises ask that 1_C ∘ α be `inv` for a generic j-cell α of C (a cell of 𝒦(⊤, C)), 1 ≤ j < p. Each is the Proposition of §3 at k = 1, by evidence.
- `linv_p ⇒ linv_{p′}` (p′ ≤ p): SUB-uni into C^{lp′} at h := ι : C^{lp} → C. Its premises are (SUB-mark).
- The entailments involving `trunc n` are unchanged: `⋆^{≤n}` is the telescope (C, s_C, ε_C, fill_C) with the `grpd_{max(n+1,1)}` datum in place of the atom.

**`linv_p`, use [as the Proposition, at W = ⊤].** For a cell θ of 𝒦(⊤, C) of dimension 1 ≤ d < p: s_C ∘ θ is a d-cell of 𝒦(⊤, C^{lp}), so (θ ▹ s_C) ▹ ι is `inv` by (SUB-mark), and so is T θ, since SUB-mark's term hook also reads a whisker by a composite ending in ι. Steps 3–6 of §3.3 at W = ⊤ give θ `inv`. This is `linv_p`'s reading (on C's own cells), and SUB-mark is likewise stated only at 𝒦(⊤, –).

**(O-init-g), T-init-grpd [sketch, as `groupoid-core.md` §3.1].** For Δ as in (O-init-g) (X unmarked, the fixed objects of the sources carrying the `grpd_k` datum, ⊗ only at k = 1), put a model structure on (μΔ)^{≃k}. An operation o : S(X) → T(X) of the generic model gives o′ := ⟨o ∘ S(ι)⟩ : S((μΔ)^{≃k}) → T((μΔ)^{≃k}) by SUB-uni. Its tail premise asks that cells of level ≥ k of 𝒦(Y, S((μΔ)^{≃k})) become `inv` after o ∘ S(ι). Such a cell is, up to η of S's limit, a tuple of cells into the fixed objects (`inv` by the Proposition) and into (μΔ)^{≃k} (`inv` by (SUB-tail)). So it is `inv` by (LAM-inv) and Lemma C, by evidence. rec gives r : μΔ → (μΔ)^{≃k}, and ι ∘ r is a model endomorphism of μΔ, so ε : ι ∘ r ≅ 1 by INIT-J2. The datum is (r, ε). With ⊗ at k ≥ 2 the mixed cells of a tensor are not covered, which is the existing restriction. The "tuple up to η" step covers sources that are limits of X and fixed objects. T-init also admits colimit sources; there a cell of 𝒦(Y, S(core)) is not a tuple, and the step needs an (O-colim)-style argument (the source's colimit legs factor through the core by SUB-uni, and couni assembles the factorization). Not written out: S78(a4).

**(O-colim) [sketch].** For S = colim^μ_Γ[γ] with every object vertex `grpd_k` and every positive-dimensional variable of Γ marked by μ: each vertex leg factors through S^{≃k} by SUB-uni (the vertex's cells of level ≥ k are `inv` by the Proposition, and whiskering by the leg keeps them `inv`). The μ-marked gluing cells are `inv`, so the factored legs form a cocone into S^{≃k}, and couni gives s_S. The composite ι ∘ s_S is compared with 1_S by couni's uniqueness on cells, which gives ε_S.

**Per-former clauses** ((T-lim), (T-hom), (T-exp), (T-unit), (T-coprod) at `grpd_k`) are admissible through (GRPD-intro) (S51(d)). They now produce the datum by SUB-uni at 1.

**(T-init) and (O-pd).** Since S74 these two clauses conclude, under their side conditions, a `grpd_{max(n+1,1)}` mark and a filler head. They are facts about particular objects (ℕ is a set), not derived from other rules (`trunc-definable.md` §5.2, §7). With the datum they become **cell clauses** of the bare judgment, like (SUB-tail): under (T-init)'s side condition, a cell of 𝒦(W, μΔ) of level ≥ max(n+1, 1) is `inv`; under (O-pd)'s, the same for ⟦Γ′⟧. The datum is then SUB-uni at 1, whose tail premise these clauses discharge (bare). So object-level invertibility enters the kernel through cell clauses only. The independent check found that a first version of this note missed these two clauses.

## 5. It is the right notion [sketch]

**The datum is a property.** For the k-core, ι_* : Map(W, C^{≃k}) → Map(W, C) is a monomorphism of spaces (an inclusion of components) for every W. A map into C^{≃k} is a map into C satisfying a condition on cells (spec §6.9, semantics). An equivalence between two such maps lies in C^{≃k} because its naturality cells at level ≥ k are invertible (an invertible transformation has invertible naturality cells, `grpd-locality.md` §9.3′ Q1 in its proved direction). So the space of pairs (s_C, ε_C : ι ∘ s_C ≃ 1_C) is the fibre of a monomorphism over 1_C, which is empty or contractible. The same holds for C^{lp}: the naturality cells of an equivalence at levels < p are invertible too.

**It holds exactly for C ∈ Cat_{k−1}.** If C ∈ Cat_{k−1}, then C^{≃k} → C is an equivalence, so the datum exists. Conversely, C^{≃k} ∈ Cat_{k−1} (by (SUB-tail)'s soundness), and a retract of an object of Cat_{k−1} lies in Cat_{k−1}, because Cat_{k−1} is reflective, hence closed under retracts. That is `grpd_k`'s semantic reading. For `linv_p`: the datum holds iff C's cells of dimensions 1 … p − 1 are invertible, its reading.

**So the old atom and the datum have the same models.** Every place where the atom's semantics was used (soundness of (OBJ-k), (OBJ-seg), (O-init), BREP-mark, DESC-tr's base condition) reads the same class of objects.

## 6. Kernel form

This follows the pattern adopted for `trunc n` (S74; `kernel-checker.md` K16).

1. **Declarations.** `(C : ⋆)^{grpd_k}` is notation for the telescope of §1. The elaborator introduces s_C and ε_C as context variables (implicit at the surface).
2. **The atom is a shortcut.** The judgment Γ ⊢ D grpd_k of spec §3.2 stays, decidable and syntax-directed, with its rules read as the derived rules of §4. A derivable atom therefore comes with a datum, which a producer computes and the kernel re-checks (trust policy S62). Its leaves are: a variable's own datum, ⟨1⟩ and ε_1 at a Sub object (§2), SUB-uni at 1 for (GRPD-intro), the per-former lemmas, and (O-init-g)/(O-colim) by §4.
3. **(OBJ-k) and (OBJ-seg) stay as clauses of the bare judgment**, reading the atom. (OBJ-k) is admissible from the datum by §3 (in the range the Proposition covers), so where it is used the atom only abbreviates evidence. (OBJ-seg) is admissible only at sketch level, and the time-slot reading not yet (S78(a2), (a5)); until those are done the atom is not a pure abbreviation there.
4. **Substitution.** The bare substitution rule is unchanged: a substitution into a `grpd_k` entry needs the atom on its image D, and supplies D's computed datum for s_C, ε_C. So the bare judgment stays stable under substitution (spec §3.2, `md-subst`), and terms such as t⁻ˡ built by (DES) stay well typed. An image D with only a datum (s, ε given as terms, ε `inv` bare or by evidence) is substituted through the evidence layer's (S-sub) (spec §3.9): a bare `t inv` derived at C through (OBJ-k) is transported to evidence for t[σ] by §3, and (DES) terms on it become the evidence layer's destructors. This is an elaboration, not a syntactic substitution, and it is defined only for derivations whose atom uses are (OBJ-k) in the range of §3. Derivations using (OBJ-seg) or the time-slot reading at C are not transported until S78(a2), (a5) close. The independent check found that the first version of this point allowed datum-only substitution in the bare rule, which breaks stability.
5. **(SUB-grpd) is replaced by (SUB-tail).** The atom `Sub(L; π) grpd_{n+1}` is the derived shortcut of §2.
6. **Grpd_k is no longer a built-in scheme.** Its (S-∀) instance (OBJ-k) and its witnessed intro (GRPD-intro) are §3 and §4.

**What leaves the trusted base.** The object-atom family as a primitive, except BREP's carrier mark until §7.1's additions are checked. Spec §3.2's decision procedure, entailment table and `Uniform/ObjectMarks.agda` stay as the shortcut's decision procedure. They are now justified by §4 rather than taken as rules. Object-level invertibility enters the kernel only through cell clauses: (SUB-tail), SUB-mark, (T-init), (O-pd), A1, C1′ and the mark clauses of (COH) reading `inv` arguments (plus BREP's carrier mark, §7). SUB becomes load-bearing: it cannot be dropped unless Conjecture C (outbox `groupoid-core-definability.md`) derives the core from the mixed-variance formers, in which case the datum goes through that derivation.

**Decidability.** Unchanged. The bare judgment has the same clauses and the same substitution rule. The evidence-layer substitution (point 4) is a typing check plus an `inv` check (bare, or evidence checked structurally).

## 7. BREP carriers marked `grpd`

Today INIT instances such as S¹ = μ(X : ⋆^{grpd}, b, l) and ‖A‖_n use a carrier mark, and BREP-mark gives μΔ the carrier's object marks. With the datum, a carrier X : ⋆^{grpd_k} is X with two more variables s_X : X → X^{≃k} and (ε_X : ι ∘ s_X ⇒ 1_X)^{inv} in the bound context.

### 7.1 Option A: the k-core in the positive target class [sketch; recommended, not yet adopted]

Add to the target condition of positive contexts (spec §9.3): **Sub(X; π) for an inv-only profile π** (every ms_j and τ a sublist of [inv]), applied to an object satisfying the target condition.

- *Covariant.* A map F : X → Y sends cells marked `inv` to `inv` cells, so it restricts to Sub(X; π) → Sub(Y; π) by SUB-uni at F ∘ ι. Its premises are (SUB-mark), (SUB-tail) and (INV-fac).
- *Preserves limits.* A cell of a limit is invertible iff each of its components is (spec §3.3, (LAM-inv) semantics, step 2). So the cells of lim X_i carrying `inv` at level j are exactly the tuples of such cells, and Sub(lim X_i; π) ≃ lim Sub(X_i; π). For the k-core this is also because it is a right adjoint (the coreflection onto Cat_{k−1}).
- *Accessible.* The k-core is a right adjoint between presentable ∞-categories (Cat_{k−1} ⊂ Cat_ω is coreflective, `groupoid-core.md` Prop. N2), hence accessible (Lurie, HTT Cor. 5.5.2.9: a functor between presentable ∞-categories is a right adjoint iff it is accessible and preserves limits) **[cited, recall]**. For a general inv-only profile, invertibility of a cell is witnessed by a small diagram, so Sub(–; π) preserves κ-filtered colimits for κ large enough **[sketch]**.
- *Models.* By §5 the datum on a carrier is a property, and so is a model morphism's structure at s_X and ε_X (a path in a contractible space). So the models of Δ + (s_X, ε_X) form the full subcategory of models of Δ with carrier in Cat_{k−1}, which is exactly what the carrier mark meant. BREP's soundness theorem then applies unchanged, and μ(Δ + datum) is the old μ(X : ⋆^{grpd_k}, Δ).
- *The generic model's datum.* By BREP the generic operation o_μ at s_X lands in ∀Δ.X^{≃k}, which must be compared with (μΔ)^{≃k}. The comparison is ⟨h⟩ by SUB-uni at h := ∀Δ.ι : ∀Δ.X^{≃k} → ∀Δ.X = μΔ. Its tail premise is that h ∘ α be `inv` for a generic level-k cell α into ∀Δ.X^{≃k}. Up to the (C1) naturality cell of Λ, h ∘ α is Λ on cells of the body ι ∘ (π_{X,Δ} ∘ α), and π_{X,Δ} ∘ α is a cell into X^{≃k} of level ≥ k, `inv` by (SUB-tail). So the Λ-cell is `inv` by (LAM-inv), and h ∘ α is `inv` by Lemma C along the (C1) cell, by evidence (the (C1) step is itself a sketch). The datum is s_μ := ⟨h⟩ ∘ o_μ and ε_μ := (o_μ ▹ ε_h) ; ε_gen, where ε_gen is the generic model's cell at ε_X (`inv` by BREP-mark's operation marks) and ε_h : ι ∘ ⟨h⟩ ⇒ h is SUB-uni's.
- *So BREP-mark loses its object half.* "∀Δ.X_i carries the object marks of X_i" is now a consequence: μΔ's datum is the generic model's (s_μ, ε_μ). BREP-mark keeps only operation marks (`inv`), which are cell marks.

**What A needs.** (i) The target-class entry. (ii) SUB-uni premises met by evidence, which (GRPD-intro) needs anyway (§4); spec §3.7 lists "the premises of the propagation rules" among the places evidence is used. (iii) The same entry in the cone-target condition, or ∀Δ.X^{≃k} cannot be formed. (iv) Positivity must allow ι (a structure map of the target former, not an operation of Δ) in the boundary of the cell variable ε_X. (v) The (C1) step written out. (iii)–(v) were found by the independent check. All are decidable syntactic checks; their soundness is the sketch above.

### 7.2 Option B: keep `grpd` as a BREP-mark on carriers

The carrier mark stays, restricted to generic models. It keeps one use of the atom as a primitive. It needs nothing new, but the object mark would not leave the kernel.

### 7.3 Comparison and decision

| | A: Sub in the target class | B: BREP-mark on carriers |
|---|---|---|
| object atoms left as primitives | none | `grpd_k` on BREP carriers |
| new kernel content | target-class and cone-target entry; ι in cell boundaries; SUB-uni premises by evidence | none |
| S¹ = μ(X : ⋆^{grpd}, b, l) | constructors s, ε beside b, l; same initial object | as today |
| ‖A‖₀ = μ(X : ⋆^{grpd}, g, sq) | the same, with (s, ε) inside the `⋆^{≤0}` telescope | as today |
| soundness | BREP's theorem plus §5 (sketch) | as today |

A removes the last primitive object mark at the cost of a target-class entry (in positive contexts and cone targets) and the ι-in-boundaries allowance, whose soundness is the standard fact that the core is a limit-preserving accessible right adjoint. Nothing found argues against it, and it is the more general design. It is not adopted yet only because additions (iii)–(v) were found in review and are not written out. Until then the spec keeps B, and S78(a3) owns writing A out, checking it, and adopting it. **Checker:** the native checker keeps `(X : *^{grpd 1})` on carriers as the surface form of the two constructors. It does not elaborate them, because its SUB slice has only n = 0 and SUB-uni there cannot take evidence premises (§9). This is listed as S78(a3).

## 8. (DES-inv)

`primitive-audit.md` §3 claimed that `t⁻ˡ inv` is admissible through inv-intro. The independent check showed that the argument does not close. For t⁻ˡ, inv-intro needs a left and a right inverse with `inv` structure cells. The left one is t with λ_t (`inv` by (DES)). The right one needs a cell t ; t⁻ˡ ⇛ 1 (or similar), and every such composite uses the inverse of ρ_t or of λ_t. That inverse's own `inv` mark is (DES-inv) at ρ_t, or evidence one dimension up, which needs the same again. Evidence terms are finite and `inv` is full invertibility (every level), so the regress has no finite evidence term. (DES-inv) therefore stays a closure rule of Inv, as spec §3.3 says. Whether it is admissible by another route is open, and probably false for a finite evidence language (compare the incompleteness results of spec §3.7). The spec's wording is kept, with a pointer here, and `primitive-audit.md` §3 is corrected. Lemma C uses (DES-inv) as a rule.

## 9. Checker (S78(a), this thread)

The native checker (K19 in `kernel-checker.md`):
- (SUB-tail) as a cell clause: a cell of level > n into Sub(L; …; inv) is `inv`, read from the 0-target. The object atom on Sub stays derivable (the shortcut of §2), so substitutions into `grpd 1` entries are unchanged.
- A declared `(C : *)^{grpd 1}` in a `check`/`let` context also introduces s_C : C → Sub(C; ; inv) and ε_C : s_C ; ι ⇒ id_C (marked `inv`) as implicit variables, as K16 does for `fill_C`.
- Vignette `24-grpd-datum`: §3 at j = 1 as kernel terms, for an object with the datum and **no** atom, with negative controls.
Datum-only substitution (§6.4) is an evidence-layer elaboration, which the checker does not implement. The default telescope elaboration of declared `grpd 1` objects is not done yet (S78(a3)).

## 10. Open items (ledger S78)

- **(a1)** Closed 2026-12-22: Lemma B and WR's K for all j from the cylinder formula (§3.1, §3.2), which closes the Proposition and (GRPD-intro) for all j. Still open as a confidence check, not a gap: (a1′) a checker vignette at level 2 (`24-grpd-datum` is level 1). Independent check 2026-12-22: CORRECT WITH FIXES (image vs term form of Lemma B, orientation, the components of K, associator and unitor cylinders, WR on both sides, the final θ ▹ 1 ⇛ θ step); all applied.
- **(a2)** SUB-tail and the datum at an inner gap of a multimap cell (chapter 8's reading of (OBJ-k) at time slots). Owner: this thread.
- **(a3)** BREP carriers: write out §7.1's additions (iii)–(v), get them checked, adopt Option A in spec §9.3; then the checker (SUB tails above level 1 for k ≥ 2 cores, carriers with the datum as constructors). Owner: this thread.
- **(a4)** (O-init-g) with colimit sources (§4). Owner: this thread.
- **(a5)** The (OBJ-seg) evidence derivation (§3.3), so that (S-sub) can transport it. Owner: this thread.
- **(b)** Agda: done. `Locality/GrpdDatum.agda` (Lemma C, `obj-k` from a core datum, `datum-of-grpd`, non-vacuity: ℤ/2 has the datum, the walking arrow has none; 1-truncated, level 1). `Binder/SubTail.agda` (SubOnly's cell judgment with the grpd atom withheld from Sub: `cellT-same`, `markT-⊆`, `no-atom`) and `Binder/SubTailExamples.agda`. (b′) done 2026-12-22: SubTail's kernel embeds into SubOnly's (`Binder/TypingMono`, so it is a restriction of it), and has MarkVar, MarkSub, MarkRen and the substitution theorem `tm[]T` (independent honesty review: PASS WITH NITS, nits applied). The key step is that a non-Sub term with a grpd mark stays non-Sub under substitution: a variable's grpd mark comes from an entry grpd_j or trunc_j, σ's premise there is a markT judgment, and no Sub occurrence has a trunc mark.
- **(e)** (a′): moved to S78(e), thread "Audit kernel primitives for missed definitions".
- **(d)** Standing: a thread adding a former re-checks `primitive-audit.md` §4.
