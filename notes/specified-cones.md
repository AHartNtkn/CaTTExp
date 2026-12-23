# Specified cones, cocones and transfor shapes; the free object as a lax colimit of the point

*Design and proof note, 2026-11-18. Thread "Define canonical cone constructions" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbLYSyekUerAT8DpXZFBCtrp`). Ledger items **B5** and **B6** of `open-issues.md`. Agda: `archive/agda/src/CaTTExp/Cones.agda` (constructions) and `archive/agda/src/CaTTExp/ConesExamples.agda` (machine checks).*

*Markers. **Proved**: a complete paper argument is written here. **Machine-checked**: the certified checker of `CaTTExp.Check` returns a typing derivation at Agda typechecking time. **[cited]**: taken from a cited source and not re-proved. **[recall]**: from background knowledge, not re-checked against the source (listed for G1). **[conj]**: open, with the attempt recorded.*

---

## 0. Summary

The printed CaTT_lim cone judgment admits non-canonical cones (`conjectures/lax-colimit-of-point.md`), and its `ctrf` rules reject the intended cone morphisms (`archive/catt-lim-formalization.md`). `limits-representables.md` §4.1(1) therefore asks for shapes given by **functions** of the diagram context. This note supplies them.

| Result | Scope | Status |
|---|---|---|
| **Specified cone** `Cone(Γ; c)` (Def. 2.1): a total function, Mikhail's Thm 3.3 formula | every **globular** Γ (each variable's boundary is a variable: all pasting contexts, loops, parallel cells) | **proved** (Lemma 2.2); machine-checked on 12 shapes up to dimension 4 |
| It is one of the cones Mikhail's printed (KE) admits | globular Γ | **proved** (Prop. 2.3); machine-checked by our (KE) checker; the CaTT_lim thread also reports its `cone?` accepts all 12 (run on its side, not a test in this repository) |
| Its strict free ω-category is the Ara–Maltsiniotis join `c ⋆ Γ` | globular Γ with a Steiner (loop-free) basis | **proved**, modulo the join's sign convention [recall] (Prop. 2.5) |
| **Specified cocone** `Cocone(Γ; c) := O(Cone(OΓ; c))`, O reversing odd dimensions | globular Γ | **proved**; the closed formula (Def. 3.1) equals the dual syntactically (machine-checked by `refl`) |
| **Transfor shapes** `Tr_k(Γ; c)`: iterated cylinder of the cone in the projection direction (transfor index first, `Dᵏ ⊗ Dᵐ`); cocone transfors by duality (diagram index first) | globular Γ, dim Γ ≤ 1: all k | **proved** with plain CaTT coherences only (Thm 4.3); machine-checked k = 1, 2, 3 |
| | globular Γ, dim Γ = 2 | k = 1: **proved** from an interchange and associators over pasting contexts, machine-checked (cone and cocone) on 3 shapes. k ≥ 2: sketched by the same method (§4.3) |
| | globular Γ, dim Γ ≥ 3 | **proved at argument level** (§9): the lifts are N fillers, and N holds at every depth (C1, settled S9). Agda: dim Γ ≤ 2 only |
| **Cones over non-globular Γ**: recursion through substitutions, one family of universal cells `Π(Q, B)` | Γ whose non-variable boundary terms are 1-dimensional | **proved** (Prop. 5.2); machine-checked on `τ : f ∗₀ g ⇒ h` |
| | Γ whose non-variable boundary terms are built by `∗₀`, `∗₁` and identities from cells of dimension ≤ 2 | **defined in Agda for all such terms** (`ConeT.cone`, §5.2 "Two-dimensional boundaries"), cocones by duality (`coconeT`); checked, with (KE) for cones, on eight shapes: the vertical composite, the unit `α ∗₁ 1_g`, both whiskers, the horizontal composite, and three with nested operands |
| | arbitrary Γ | **proved at argument level** (§9): N^cone in every dimension (B19, settled S9). Cocones by O. Transfor shapes Tr_k and coTr_k over every finite Γ (§9). Agda: boundaries of dimension ≤ 2 (`ConeT`), dimension 3 for some shapes (`ConeRC`); the rest is KERN's (B19 Agda, B22) |
| **B6, level 0**: a Γ-family of elements gives a cocone over the constant point diagram (`φ`) | every globular Γ, every dimension | **proved** (Prop. 6.2); machine-checked on all 12 shapes |
| **B6, equivalence**: `φ`, `ψ` and invertible homotopies `ψφ ≃ id`, `φψ ≃ id` | globular Γ of dimension ≤ 1 (graphs) | **proved** (Thm 6.3); machine-checked on 6 graphs |
| | dimension 2 | ψ and `ψφ ≃ id`: **proved**, machine-checked on 9 shapes (§6.4). `φψ ≃ id`: **proved on paper** using BMOSV depth 1 [cited] (Prop. 6.5); its cylinder is machine-checked, its top component is not |
| | dimension ≥ 3 | reduced to transport along unit coherences (§6.4) [conj] |
| B6 Step B (cocone morphisms vs family morphisms) | graphs, level 1 | φ↑ and ψ↑ constructed on paper from coherences over pasting contexts (§6.5); homotopies open |

**What "machine-checked" means here.** Each construction is an Agda function producing CaTT syntax. For each listed shape the certified checker returns a typing derivation. The general statements (for every Γ in the class) are paper proofs. They reduce to the checked generic cases by *locality* (§7): every construction is assembled from its value on disks Dᵐ by substitution. So the checks on D⁰–D⁴ plus substitution admissibility (A1, proved in Agda in `CaTTExp.Subst`, PR #20) cover all globular Γ of dimension ≤ 4. The step from disks to Γ is a paper argument; it is not itself formalised (S5).

---

## 1. Setting

- **CaTT** as in `conjectures/naturality-arbitrary-depth.md` §1, with de Bruijn levels as in `archive/agda/src/CaTTExp/Syntax.agda`. Composition order is diagrammatic (`conventions.md` §1).
- **Binary composites.** For an n-cell u and an m-cell w with `∂⁺_k u = ∂⁻_k w`, `u ∗_k w` is the composition coherence over the pasting context of an n-disk and an m-disk glued along a k-disk. Its boundary is computed componentwise: for `j > k`, `∂^α_j(u ∗_k w) = ∂^α_j u ∗_k ∂^α_j w`, where a factor of dimension ≤ j is left unchanged; and `∂⁻_k(u ∗_k w) = ∂⁻_k u`, `∂⁺_k(u ∗_k w) = ∂⁺_k w`. These hold syntactically (BMOSV §2; in Agda, `binC` computes the coherence's type by exactly this rule, and the checker confirms it).
- **Globular context.** Every variable has type `⋆` or `a →_A b` with a, b *variables*. All pasting contexts are globular, and so are contexts with loops (`f : x → x`) and parallel cells.
- **Diagram = context.** As in `limits-representables.md` §1, a diagram of shape Γ is a substitution into Γ; the cone over the generic diagram is a context extending Γ.
- **Layout** (shared with `Lim/Repaired.agda`, checked equal there): Γ's variables, then the apex c, then one projection per variable of Γ, in Γ's order.

---

## 2. The specified cone

### 2.1 Definition

**Definition 2.1.** For globular Γ, `Cone(Γ; c)` extends Γ by `c : ⋆` and, for each variable t of Γ in order, a variable p_t:

```
p_x : c → x                                                   (dim x = 0)
p_t : p_{τt}  →  p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t)))      (dim t = m ≥ 1)
```

Write `S_t := p_{τt}` and `T_t` for the right-hand side; for an object x put `S_x := c`, `T_x := x`. Examples:

```
f : x → y      p_f : p_y ⇒ p_x ∗₀ f
α : f ⇒ g      p_α : p_g ⇛ p_f ∗₁ (p_x ∗₀ α)
θ : α ⇛ β      p_θ : p_β → p_α ∗₂ (p_f ∗₁ (p_x ∗₀ θ))
```

This is the cone of Mikhail's Thm 3.3, lax at the vertices (`limits-representables.md` §1 orientation). It is a function of Γ: no choices are left.

### 2.2 Well-typedness

**Lemma 2.2.** For globular Γ, `Cone(Γ; c)` is a well-formed context. Moreover `S_t, T_t : S_{σt} → T_{τt}` for every t of dimension ≥ 1.

*Proof.* Induction on the position of t. For `1 ≤ j ≤ m+1` put

```
V⁽ʲ⁾_t := p_{σʲt} ∗_{m−j} ( p_{σʲ⁺¹t} ∗_{m−j−1} ( … (p_{σᵐt} ∗₀ t)))      V⁽ᵐ⁺¹⁾_t := t,
```

so `T_t = V⁽¹⁾_t`. Each V⁽ʲ⁾_t is an m-cell.

*Claim: for 2 ≤ j ≤ m+1, `V⁽ʲ⁾_t : V⁽ʲ⁻¹⁾_{σt} → V⁽ʲ⁻¹⁾_{τt}`, and the composite defining V⁽ʲ⁾_t is well formed.* Downward induction on j. For j = m+1 this is `t : σt → τt`. For j ≤ m, the factor `p_{σʲt}` has dimension `m−j+1 ≤ m−1`, so by the boundary rule `∂^α V⁽ʲ⁾_t = p_{σʲt} ∗_{m−j} ∂^α V⁽ʲ⁺¹⁾_t = p_{σʲ⁻¹(σt)} ∗_{(m−1)−(j−1)} V⁽ʲ⁾_{σt} = V⁽ʲ⁻¹⁾_{σt}` for α = −, and likewise for α = + using `σʲt = σʲ⁻¹(τt)` (globularity, j ≥ 2). Composability: iterating the claim, the (m−j)-dimensional source of `V⁽ʲ⁺¹⁾_t` is `V⁽¹⁾_{σʲt} = T_{σʲt}`, which is the target of `p_{σʲt}` by the induction hypothesis on earlier variables.

For j = 1 both factors of `T_t = p_{σt} ∗_{m−1} V⁽²⁾_t` have dimension m = (m−1)+1, so `T_t : ∂⁻p_{σt} → ∂⁺V⁽²⁾_t = S_{σt} → V⁽¹⁾_{τt} = S_{σt} → T_{τt}`. Finally `S_t = p_{τt} : S_{τt} → T_{τt}`, and `S_{τt} = S_{σt}` (both are `p_{σ²t} = p_{στt}` when m ≥ 2, and both are c when m = 1). So `S_t` and `T_t` are parallel and the type of p_t is well formed. ∎

**Machine check.** `ok (ConeOf.cone Γ)` for DiskEx 0–4, the loop with a 2-cell, the loop with a 3-cell, two parallel 2-cells, cospan, parallel pair, endo-arrow, composable pair.

### 2.3 It is one of Mikhail's cones

**Proposition 2.3.** For globular Γ, every projection of `Cone(Γ; c)` satisfies the printed (KE) conditions of Mikhail Def. 3.x (`limits-representables.md` §2.1): τCond on the source, σCond on the target, and `t ∝ T_t`.

*Proof.* For an object x: `FV(c) = {c}`, `FV(x) = {x}`, x ∝ x, and the unions are empty. Let dim t = m ≥ 1 and write `cl(u)` for the downward closure of a variable.
- *Selected projections.* For a variable y of Γ, `y ∝ τ(p) = T_z` forces dim z = dim y and y to occur in T_z at top dimension; the only Γ-variable of dimension dim z in T_z is z. So y selects exactly p_y.
- *Source.* The variables of `τt : ∂X` are `cl(τt)`, so `U_τ = ⋃_{y ∈ cl(τt)} FV(p_y : T_{p_y}) = cl(p_{τt})`, since the type of p_u mentions p_{τu} and p_{σu}. And `FV(S_t : A) = FV(p_{τt} : A) = cl(p_{τt}) ∋ c`. Equal.
- *Target.* Likewise `U_σ = cl(p_{σt})`, and `FV(T_t : A) = cl(t) ∪ {p_{σᵏt}}_k ∪ their closures = cl(t) ∪ cl(p_{σt})`. Equal.
- *Linearity.* t occurs once in T_t, in the innermost composite, at top dimension, and every enclosing composite has exactly one argument (the inner composite, of dimension m) containing it. ∎

**Machine checks.** `KE.okConeAll` (ours) holds for every shape. Independently, the CaTT_lim formalisation thread reports that it ran its certified recogniser `cone? printedLin`, and the strict multiplicity-one variant, on all 12 shapes: all accepted, and where its own `coneC` applies (dimension ≤ 2) the two cones are syntactically equal. That cross-check was run in that thread's workspace; it is not a test in this repository.

**Non-vacuity.** Our checker rejects a cone whose `p_f` forgets f, and *accepts* the researcher's non-canonical cone over the loop (`ConesExamples` §6): that is exactly why a construction, not the judgment, is needed.

### 2.4 Locality

**Remark 2.4.** For a variable t of dimension m, let `χ_t : Γ ⊢ χ_t : Dᵐ` classify t. Then `Cone(χ_t) : Cone(Γ; c) ⊢ Cone(Dᵐ; c)`, sending c ↦ c, the disk variables to their χ-images, and `p_u ↦ p_{χ_t(u)}`, is a substitution, and the type of p_t is the type of p_top in `Cone(Dᵐ; c)` pushed along it. So `Cone(Γ; c)` is well formed as soon as every `Cone(Dᵐ; c)` with m ≤ dim Γ is, by substitution admissibility. The machine check on D⁰–D⁴ thus covers every globular Γ of dimension ≤ 4, by A1 (`CaTTExp.Subst`).

### 2.5 Steiner check

**Proposition 2.5.** Let Γ be globular whose free strict ω-category is generated by a strongly loop-free Steiner basis (e.g. a pasting context). Then the computad `Cone(Γ; c)` presents `ν(c ⋆ λΓ)`, the Ara–Maltsiniotis join of the point with Γ, with p_t ↦ `c ⋆ t`.

*Proof.* In chains, a binary composite contributes the sum of its top-dimensional factors, and whiskering by lower-dimensional cells contributes nothing in top degree. So `[T_t] = t + p_{σt}` and `[S_t] = p_{τt}`, giving

```
d(p_t) = t + p_{σt} − p_{τt} = t − p_{dt},       d(p_x) = x − c.
```

This is the join differential `d(c ⋆ y) = y − c ⋆ dy` (with `d(c ⋆ y) = y − c` in degree 0) **[recall: AM, *Joint et tranches*, §6, sign convention]**. The join of strongly loop-free bases is strongly loop-free **[recall: AM, same]**, so by Steiner's theorem `ν(c ⋆ λΓ)` is freely generated by its atoms, and each atom ⟨c ⋆ t⟩ has as source and target the unique cells with the chain data above (support determines cells: `conjectures/steiner-support-determines-cells.md`, solved for this case). S_t and T_t are cells of the free strict ω-category on the computad with exactly these chain data, so the generators match the atoms with matching boundaries. ∎

---

## 3. The specified cocone

**Definition 3.1.** Let O reverse the cells of every odd dimension. On the syntax used here O is structural: a type of n-cells has source and target swapped when n is odd, and a composite `u ∗_k w` has its factors swapped when k+1 is odd (Benjamin–Markakis, arXiv 2402.01611). Put

```
Cocone(Γ; c) := O(Cone(OΓ; c)).
```

Unfolding, with `u₀ = t` and `u_{k+1}` the source of u_k if dim u_k is even and its target if odd:

```
q_x : x → c
q_t : q_{σt} → E_t          (dim t odd)          E_t = X_{m−1},  X₀ = t ∗₀ q_{u_m},
q_t : E_t → q_{τt}          (dim t even ≥ 2)     X_j = X_{j−1} ∗_j q_{u_{m−j}} (j even),  q_{u_{m−j}} ∗_j X_{j−1} (j odd)

f : x → y      q_f : q_x ⇒ f ∗₀ q_y
α : f ⇒ g      q_α : q_f ∗₁ (α ∗₀ q_y) ⇛ q_g
θ : α ⇛ β      q_θ : q_α → (q_f ∗₁ (θ ∗₀ q_y)) ∗₂ q_β
```

The closed formula (`CoconeOf.cocone`) and the dual (`dualCtx (ConeOf.cone (dualCtx Γ))`) are **syntactically equal** on every shape (machine-checked by `refl`). Well-formedness follows from Lemma 2.2, since O preserves well-typedness of these expressions.

**Why the odd dimensions.** Every cocone cell must run from its σ-side to its τ-side, so that the constant instance is the suspension with *no* opposites (§6). A cell of dimension n+1 over an n-cell runs σ → τ in `O_J(Cone(O_JΓ))` exactly when one of n, n+1 lies in J. That holds for all n iff J alternates, and `q_x : x → c` needs 1 ∈ J. Mikhail's suggestion (reverse 1-cells only, J = {1}) gives a cocone whose constant instance is Σ of Γ with **every dimension ≥ 2 reversed**.

**Agreement with the limit-metatheory table** (`limits-metatheory.md` §8.2, colim row): `q_f : q_x ⇒ D f ; q_y`. Matches.

---

## 4. Transfor shapes

### 4.1 Cylinders

For a context K and an up-closed set Y of its variables, `K↑Y` keeps each variable outside Y and replaces each x ∈ Y by `x⁻, x⁺, x↑ : a_x → b_x`, with Lemma 1 of `conjectures/naturality-arbitrary-depth.md`:

```
a_x = ( … ((x⁻ ∗₀ (τⁿx)↑) ∗₁ (τⁿ⁻¹x)↑) … ) ∗_{n−1} (τx)↑
b_x = (σx)↑ ∗_{n−1} ( … ((σⁿ⁻¹x)↑ ∗₁ ((σⁿx)↑ ∗₀ x⁺)) … )
```

with unaffected factors omitted, and `x↑ : x⁻ → x⁺` for objects. For an arrow, `f↑ : f⁻ ∗₀ y↑ ⇒ x↑ ∗₀ f⁺`, which is `Ff ; α_y ⇒ α_x ; Gf`: the D¹ ⊗ (−) orientation of `conventions.md` §3.1 (transfor index first). When K's boundary terms are composites, their lifts `w↑` are needed. Here only the **depth-0 rule** is used: if every affected variable of `u ∗_k w` has the composite's own dimension, then `(u ∗_k w)↑ = u' ∗_k w'`, where `u' = u↑` if u is affected and `u⁻` otherwise (likewise w'). This is the coherence over the pasting context `Q↑Y` (Q the glued disks), which is again a pasting context (a raised disk), so no conjecture is involved.

For globular K and all of Y, `K↑Y` is the Gray cylinder `D¹ ⊗ K`. Machine-checked on all 12 shapes.

### 4.2 Transfors

**Definition 4.1.** `Tr₁(Γ; c) := Cone(Γ; c)↑{p_t}` (the diagram and the apex are fixed). `Tr_{k+1}(Γ; c) := Tr_k(Γ; c)↑{newest variables}`. Each `Tr_k` has one top variable per variable of Γ.

Over `f : x → y`:

```
Tr₁:  m_x : p⁻_x ⇒ p⁺_x,   m_f : p⁻_f ∗₁ (m_x ∗₀ f)  ⇛  m_y ∗₁ p⁺_f
Tr₂:  μ_x : m⁻_x ⇛ m⁺_x,   μ_f : m⁻_f ∗₂ (p⁻_f ∗₁ (μ_x ∗₀ f))  →  (μ_y ∗₁ p⁺_f) ∗₂ m⁺_f
```

These are the `Dᵏ ⊗ Dᵐ` shapes of `limits-metatheory.md` Theorem A (transfor index first), with apex not duplicated and each cone variable copied with its type renamed.

**Definition 4.2 (marking).** `marked(Tr_k)` is the set of all comparison variables over positive-dimensional variables of Γ, at every level (for Tr₂ over an arrow: m⁻_f, m⁺_f, μ_f). The cone projections themselves stay unmarked. This is the P set of the repaired rules (`limits-representables.md` §4.1(2)). Under L only those over *marked* diagram generators are marked (`limits-metatheory.md` §5.3); that is a filter on the same list.

**Cocone transfors.** `coTr_k(Γ; c) := O(Tr_k(OΓ; c))`. Over an arrow this gives

```
m_f : m_x ∗₁ q⁺_f  ⇛  q⁻_f ∗₁ (f ∗₀ m_y),
```

which is exactly the **diagram-index-first** colimit row of `limits-metatheory.md` §8.2 (`m_x;q′_f ⇛ q_f;(Df◁m_y)`). So the two Gray orders that L needs come out of one construction plus a duality *of shapes*. (Duality of *derivations* is not a symmetry of L, §8.3 there; dualising a context is harmless.)

### 4.3 Which shapes exist unconditionally

**Theorem 4.3.** For every globular Γ of dimension ≤ 1 and every k ≥ 1, `Tr_k(Γ; c)` and `coTr_k(Γ; c)` are well formed, using only the depth-0 rule.

*Proof.* The boundary terms of the cone variables are variables and `p_x ∗₀ f`. At level 1, Y = {p}: the only composite, `p_x ∗₀ f`, has affected factor p_x of its own dimension 1, so its lift is `m_x ∗₀ f`. Inductively, the types at level k contain only variables and binary composites in which the level-k variables (the new Y) occur as factors of the composite's own dimension (`m_x ∗₀ f`, `p⁻_f ∗₁ (m_x ∗₀ f)`, `m_y ∗₁ p⁺_f`, …). For Γ of dimension ≤ 1, the level-k variable over an object has dimension k and the composites in level-k types have dimension k too, so the depth is always 0. Lemma 1 (with the support fact (7) of the researcher response) gives well-formedness. ∎ Machine-checked for k = 1, 2, 3 (cone and cocone) on point, arrow, cospan, parallel pair, endo-arrow, composable pair.

**Dimension 2 (B18).** Over a 2-dimensional Γ, Tr₁ needs two lifts that the depth-0 rule does not give. Both are built from coherences over pasting contexts, so no conjecture is needed.

- *Whisker.* For `t = p_x ∗₀ α` with `α : f ⇒ g : x → y`, the required type is `(p⁻_x ∗₀ α) ∗₁ (m_x ∗₀ g) ⇛ (m_x ∗₀ f) ∗₁ (p⁺_x ∗₀ α)`. Its support `(c, x, p⁻_x, p⁺_x, m_x, y, f, g, α)` is the pasting context `D² ∨₀ D²`, and both sides are full, so the interchange coherence `xc(m_x, α)` inhabits it.
- *Paste.* For `t = u ∗₁ w` with u, w affected 2-cells (here `u = p_f`, `w = p_x ∗₀ α`), write `a_u = u⁻ ∗₁ L(τu)`, `b_u = L(σu) ∗₁ u⁺` and likewise for w, where L is the lift and `τu = σw`. Then

  ```
  t↑ := asL(u⁻, w⁻, L τw) ∗₂ (u⁻ ∗₁ w↑) ∗₂ asR(u⁻, L σw, w⁺) ∗₂ (u↑ ∗₁ w⁺) ∗₂ asL(L σu, u⁺, w⁺)
  ```

  runs from `(u⁻ ∗₁ w⁻) ∗₁ L(τw)` to `L(σu) ∗₁ (u⁺ ∗₁ w⁺)`, which are exactly `a_t` and `b_t`. Here asL and asR are the associator of three 2-cells and its reverse.

**All levels (B18).** Over a 2-dimensional Γ every level needs lifts of the terms the previous level produced, and these include the coherences above. Four rules suffice, all of them coherences over pasting contexts or composites of such. Write n for the dimension of the term t being lifted, L for the lift, u⁻ and u⁺ for the two renamed copies, and call a term *clean* when it contains no moving variable. A lift L(u) : a_u → b_u where a_u = u⁻ ∗_{n−1} L(τu) and b_u = L(σu) ∗_{n−1} u⁺ (a factor is left out when its boundary is clean) whenever u's boundaries below n − 1 are clean.

- **(R0) Depth 0.** `t = u ∗_j w` with j < n − 1, u moving of dimension n with clean boundaries, w clean: `t↑ = u↑ ∗_j w⁻` (and its mirror).
- **(RW) Whiskering through a moving boundary.** As in R0, but u's (n−1)-boundaries may move (its lower ones are clean) and dim w < n. Then

  ```
  t↑ := dist⁻¹(u⁻, Lτu; w) ∗ₙ (u↑ ∗_j w⁻) ∗ₙ dist(Lσu, u⁺; w)
  ```

  where `dist(a, b; w) : (a ∗_{n−1} b) ∗_j w → (a ∗_j w) ∗_{n−1} (b ∗_j w)` is the full coherence over two n-disks glued along an (n−1)-disk, with the disk of w glued along a j-disk (mirrored for `w ∗_j u`). Since τu has clean boundaries, R0 gives `L(τt) = L(τu) ∗_j w⁻`, so a_t = (u⁻ ∗_j w⁻) ∗_{n−1} (Lτu ∗_j w⁻) is the source of the first factor. The middle factor runs from a_u ∗_j w⁻ to b_u ∗_j w⁻, and the last factor ends at b_t. First found in the Tr₂ check: `m_f ∗₁ (p_x ∗₀ α)` in the type of m_α has the moving 3-cell m_f, whose target `m_y ∗₁ p⁺_f` moves too, so R0 would have given the wrong source.
- **(RP) Paste, in every dimension.** `t = u ∗_{n−1} w` with u and w of dimension n, boundaries below n − 1 clean, and a moving (n−1)-boundary only on a moving factor. The formula of the Tr₁ paste above, with asL and asR the associators of three n-cells along (n−1)-cells (full coherences over three n-disks glued along (n−1)-disks), and every factor whose lift is absent left out. The typing chain is the same as at n = 2.
- **(RC) Coherence (naturality in maximal arguments).** `t = c[σ]` with `c = coh_{Q,B}` over a pasting context Q, where every moving σ(x) is at a maximal variable x of Q and has clean boundaries. This also covers a composite `u ∗_j w` with a moving factor below dim t, read as the composition coherence over its glued disks. Let Y′ be those maximal variables. Then Q↑Y′ replaces each x ∈ Y′ by `x⁻, x⁺, x↑ : x⁻ → x⁺`, a disk one dimension up, which is again a pasting context. Inside it, a_c and b_c are computed by these same rules (inside Q every moving variable is maximal with variable boundaries). Define

  ```
  t↑ := coh_{Q↑Y′, a_c → b_c}[σ↑],    σ↑(x⁻) = σ(x)⁻, σ↑(x⁺) = σ(x)⁺, σ↑(x↑) = σ(x)↑, σ↑(y) = σ(y)⁻.
  ```

  This is a coherence in the full case. Every x ∈ Y′ occurs in σc and in τc: both are full if c is a full coherence, and x is a factor of both if c is a composite. Every rule keeps the lifts of the moving factors, so the lift of a term containing x contains x↑, and x↑'s type contains x⁺. Also c⁻ contains every other variable. Its type is a_t → b_t by stability under substitution: each rule's side conditions mention only dimensions and cleanness, and σ↑ sends moving variables to moving terms with clean boundaries and the others to clean terms, so lifting commutes with σ↑. For `p_x ∗₀ α` this gives the interchange of Tr₁.

**Theorem 4.4.** For every globular Γ of dimension ≤ 2 and every k ≥ 1, `Tr_k(Γ; c)` and `coTr_k(Γ; c)` are well formed. Only coherences over pasting contexts are used, and no conjecture.

*Proof.* Tr₁ is the case treated above: the lifts are R0, RP at n = 2, and RC on `p_x ∗₀ α`. Assume Tr_k is well formed. Let Y_k be its top variables, so Tr_{k+1} = Tr_k↑Y_k. We show that every lift this needs is given by a rule whose side conditions hold. Lemma 1 then gives well-formedness, as in Theorem 4.3.

*Dimensions.* A top variable over x ∈ Γ has dimension k + 1 + dim x ≤ k + 3, so the types of Tr_k contain only terms of dimension ≤ k + 2. A moving term has dimension ≥ k + 1, since composites and coherences are at least as high as their arguments. Hence every boundary of dimension ≤ k is clean, and the conditions "boundaries below n − 1 clean" of RW and RP hold for every term of dimension ≤ k + 2.

*Which terms move.* The renamed copies are clean, so only the lifts produced at level k contain Y_k. Their composites are of three kinds:
- the composites along n of the factors of an RW or RP chain: both of dimension n + 1, all moving. This is RP's case.
- the whiskers `u⁻ ∗_{n−1} w↑`, `u↑ ∗_{n−1} w⁺`, `u↑ ∗_j w⁻`: the moving factor has the composite's dimension and the other is lower. This is R0's case or RW's.
- the coherences of RC, RP and RW. Their moving arguments are level-k lifts L(e) of terms e whose boundaries were clean at level k − 1 (RC's condition; for RP and RW, the arguments are L(τw), L(σw), L(σu), L(τu), whose boundaries lie below n − 1). Such an L(e) runs e⁻ → e⁺, which is clean at level k, so RC applies.

Inside the coherences of RC, the same three kinds occur, together with the base types: composites of Q's variables in the associators, the distributivities and the composites. Their moving variables are maximal with variable boundaries, so they fall under R0, RP and RC. The cocone follows from `coTr_k(Γ) = O(Tr_k(OΓ))`, since O_odd preserves well-formedness. The dual of a coherence over Q is the coherence over OQ, which is again a pasting context: its tree is Q's with the children reversed at even depths, and we relist it in Dyck order. ∎

**Machine-checked.** `ctrf 1` and `coctrf 1` on D², the loop with a 2-cell, and two parallel 2-cells (refl, in `ConesExamples`). The cocone case uses the O_odd duals: the dual of `xc(u, w)` is `xc(w′, u′)`, and the dual of asL is asR. Since B18, `ctrf 2` and `coctrf 2` on the same three shapes are well typed under the certified checker. This is checked by `refl` for the loop in `CaTTExp.ConesTr2Slow`, about 25 minutes per check and not imported by `Everything`, and for all six by the compiled run `tools/agda-run/ConesTr2Run.agda`, the same checker compiled by Agda's GHC backend. `ConesExamples` records by refl that the six are defined, and that `ctrf 1` over D³ is not (depth 2, C1). `ctrf 3` over D² is built but not checked. The top type sizes are 47, 841 and 31 263 expression nodes at k = 1, 2, 3, because every level re-pastes the previous chains through associators. So the explicit check stops at k = 2, and every k is covered by Theorem 4.4.

**Dimension ≥ 3** needs Conjecture N at depth `dim Γ − 1`, for **nested whiskerings only** (composition constructors). This is a much narrower instance than general N. It is recorded under C1 (`archive/conjectures/answered/naturality-arbitrary-depth-r6-2026-11-18.md`).

### 4.4 "Horns are cones" (`limits-metatheory.md` §5.3): an orientation finding

That note conjectures `Tr_n(Γ) = Cone(Dⁿ ⊗ Γ)[π]` up to unit coherences. Already for Γ a point and n = 1, the cone over `D¹ ⊗ x = (x⁻ —x↑→ x⁺)` has `p_{x↑} : p_{x⁺} ⇒ p_{x⁻} ∗₀ x↑`, which collapses to `p_{x⁺} ⇒ p_{x⁻} ∗₀ id_x`. That is a transfor from the **+** cone to the **−** cone, the reverse of Tr₁'s `m_x : p⁻ ⇒ p⁺`. The reason is that lax cone cells over a 1-cell run from the target's projection to the source's. So the statement needs `(D¹)^op`, or the reversed transfor direction, in the first factor. Since `D¹ ⊗ Γ` for 1-dimensional Γ has composite boundaries of dimension 1 only, its cone exists by Prop. 5.2. A full syntactic comparison for graphs is therefore within reach; it is follow-up S4.

**The arrow, worked out (B23).** Let `J = (+ —j→ −)` and let `J ⊗ Γ` have, for each variable t of Γ, copies t⁺, t⁻ and a cell t↑ = j ⊗ t. With the Steiner sign `∂(j ⊗ f) = ∂j ⊗ f − j ⊗ ∂f` (`conventions.md` §2, Steiner Example 3.10; so `∂⁺(j ⊗ f) = (∂⁺j ⊗ f) ∪ (j ⊗ ∂⁻f)`), for `f : x → y` this gives

```
x↑ : x⁺ → x⁻        f↑ : f⁺ ∗₀ y↑ ⇒ x↑ ∗₀ f⁻.
```

The cone over this context exists by Prop. 5.2: its only composite boundaries are 1-dimensional. Its cells are

```
p_{x↑} : p_{x⁻} ⇒ p_{x⁺} ∗₀ x↑
p_{f↑} : P(x↑ ∗₀ f⁻) ⇛ P(f⁺ ∗₀ y↑) ∗₁ (p_{x⁺} ∗₀ f↑),
```

with `P(a ∗₀ b) = (p_b ∗₁ (p_a ∗₀ b)) ∗₁ κ`. Now substitute π: `t^± ↦ t`, `x↑ ↦ id_x`, and `f↑ ↦` the unit coherence `f ∗₀ id_y ⇒ id_x ∗₀ f`. Up to unitors and the κ's:

- `p_{x↑}` becomes `p⁻_x ⇒ p⁺_x ∗₀ id_x ≅ p⁺_x`, matching `m_x : p⁻_x ⇒ p⁺_x`;
- `p_{f↑}` becomes `p⁻_f ∗₁ (m_x ∗₀ f) ⇛ m_y ∗₁ p⁺_f`, matching `m_f`.

With the other orientation of f↑ (that is, `D¹ ⊗ Γ`), the 2-cell runs the other way. So the corrected statement is `Tr₁(Γ) ≃ Cone(J ⊗ Γ; c)[π]` with J pointing from the + end to the − end, which is `(D¹)^op ⊗ Γ`. For graphs the generators correspond one to one, and their types agree up to the unitors and κ's. Turning this into an equivalence of contexts needs comparison 3-cells between parallel 2-terms with equal strict images. Theorem A of `relative-coherence.md` (RC(2) in every context) supplies those. The two-sided homotopies are not written out; that is B23's remainder.

---

## 5. Cones over arbitrary contexts

### 5.1 The recursion

For non-globular Γ, the type of p_t mentions `P(u)`, the cone cell over the *term* u, for u among the boundaries of t. Extend p to all terms by recursion on terms, with the induction order corrected by the researcher (`naturality-arbitrary-depth.md`, response §4.2: lower-dimensional lifts first, then the filler, then same-dimension structural recursion):

```
P(x)              := p_x
P(coh_{Q,B}[γ])   := Π(Q, B)[Cone(γ)]
```

- `Cone(γ) : Cone(Γ; c) ⊢ Cone(Q; c)` sends q ↦ γ(q), c ↦ c, p_q ↦ P(γ(q)). It is well typed because `T_q[Cone(γ)] = T_{γ(q)}` (binary composites and boundaries commute with substitution).
- `Π(Q, B)` is a cell of `Cone(Q; c)` (Q a pasting context, hence globular, so this cone is Def. 2.1) of type `P(τc₀) → T_{c₀}`, where `c₀ = coh_{Q,B}[id]` and T is the nested whiskering of Def. 2.1 with P in place of p. Lemma 2.2's computation shows that this type is well formed once P is defined on the boundary of c₀.

So **cones over arbitrary Γ exist iff every `Π(Q, B)` exists**. This is the cone form of Conjecture N, posed as `N^cone` in `archive/conjectures/cone-over-coherences.md`. It is Mikhail's Conjecture 3.6 made precise.

### 5.2 The 1-dimensional case

**Proposition 5.2.** `Π(Q, B)` exists for every 1-dimensional coherence. Hence `Cone(Γ; c)` exists for every Γ whose non-variable boundary terms are all 1-dimensional (e.g. `τ : f ∗₀ g ⇒ h`, and `D¹ ⊗ Γ` for any graph Γ).

*Proof.* A 1-dimensional coherence is either an identity (coherence case over a point) or the composite of a chain `x₀ → … → x_m` (composition case). For the identity, `Π : p_x ⇒ p_x ∗₀ id_x` is the full coherence over `(c, x, p_x)`. For a chain, put

```
Π := p_{f_m} ∗₁ ((p_{f_{m−1}} ∗₀ f_m) ∗₁ ( … ∗₁ (((p_{f_1} ∗₀ f_2) ∗₀ …) ∗₀ f_m))) ∗₁ κ,
```

where step i whiskers `p_{f_i}` by `f_{i+1}, …, f_m` (left-nested). Consecutive steps compose, and the last ends at `(…(p_{x₀} ∗₀ f₁) …) ∗₀ f_m`. κ is the full coherence over the chain `c → x₀ → … → x_m` from that left-nested composite to `p_{x₀} ∗₀ comp(f)`: both sides use every variable of the chain. ∎

**General construction in Agda (2026-11-20).** `ConeT.cone` implements P for 1-dimensional terms: `P(id_x) = ru(p_x) : p_x ⇒ p_x ∗₀ id_x`, and `P(a ∗₀ b) = (P b ∗₁ (P a ∗₀ b)) ∗₁ a1L(p_X, a, b)`, where ru is the unitor and a1L the associator of 1-cells, both coherences over pasting contexts. `coconeT` is its O_odd dual. On globular Γ they equal `ConeOf.cone` and `CoconeOf.cocone` by `refl`. Both are machine-checked (and the cones also against (KE)) on the bubble `σ : 1_x ⇒ 1_x`, on the homotopical base `μ : a ∗₀ a ⇒ a`, on `τ : f ∗₀ g ⇒ h`, and on `β : (f ∗₀ g) ∗₀ k ⇒ 1_x ∗₀ e`. These are the cones that the weakly read limit bases need (`design-decisions.md` §2.6, B25).

**Two-dimensional boundaries in Agda (2026-11-21).** `ConeT.P` now also covers 2-terms built by `∗₀`, `∗₁` and identities. Every case is a vertical composite of whiskered coherences over pasting contexts, so no search or relative-coherence witness is needed (the search-free route of `relative-coherence.md` §0). Write X for the source object and `p_X` for its projection.

- `P(1_f) = ru2(P f) ∗₂ (P f ∗₁ wi(p_X, f))`, with `ru2 : a ⇛ a ∗₁ 1` and `wi : 1_{u ∗₀ f} ⇛ u ∗₀ 1_f`.
- `P(a ∗₁ b) = P b ∗₂ (P a ∗₁ (p_X ∗₀ b)) ∗₂ asL(P f, p_X ∗₀ a, p_X ∗₀ b) ∗₂ (P f ∗₁ dw(p_X, a, b))`, with `dw : (u ∗₀ a) ∗₁ (u ∗₀ b) ⇛ u ∗₀ (a ∗₁ b)`.
- `P(a ∗₀ α)` (a a 1-cell) is a chain of seven 3-cells: `P α`, an associator, the interchange `xc(P a, α)`, two associators, the naturality `na : ((u ∗₀ a) ∗₀ α) ∗₁ a1(u, a, g) ⇛ a1(u, a, f) ∗₁ (u ∗₀ (a ∗₀ α))` of the 1-cell associator, and a final associator, each whiskered by the 1-cell associators so that the chain ends at `P f ∗₁ (P a ∗₀ f) ∗₁ a1L(p_X, a, f) ∗₁ (p_X ∗₀ (a ∗₀ α))`.
- `P(α ∗₀ b)` is the mirror chain of six 3-cells, using `dr : (a ∗₁ b) ∗₀ u ⇛ (a ∗₀ u) ∗₁ (b ∗₀ u)` and the naturality `nr` in the middle variable.
- `P(α ∗₀ β)` transports the cone cell of `(α ∗₀ σβ) ∗₁ (τα ∗₀ β)` (built by the three cases above) along `hx : (α ∗₀ σβ) ∗₁ (τα ∗₀ β) ⇛ α ∗₀ β`: `P(α ∗₀ β) = P(…) ∗₂ (P(σ(α ∗₀ β)) ∗₁ (p_X ∗₀ hx))`.

The new auxiliary cells `ru2, wi, dw, dr, na, nr, hx` are coherence-case coherences over pasting contexts (`dwC`, `drC`, … in `CaTTExp.Cones`). `ConesExamples` §11 builds the cone over a 3-cell θ whose source is each of `α ∗₁ β`, `α ∗₁ 1_g`, `a ∗₀ α`, `α ∗₀ b` and `α ∗₀ β`. The checker accepts all five cones, and so does (KE). Three further shapes have nested operands: `(α ∗₁ β) ∗₀ b`, `(a ∗₀ a′) ∗₀ α` (whiskering by a composite 1-cell), and `1_f ∗₀ (α ∗₁ β)`. These pass as well. So P is defined on every such term and checked on eight. Scope: P is defined on 2-terms written with the binary composites and identities of `Ex`, which is how the limit bases write composite boundaries; an arbitrary 2-dimensional coherence `coh_{Q,B}[γ]` is not an `Ex` term and is covered by the paper proof only. Boundaries of dimension 3 return `nothing`. **Cocones (2026-11-21).** `coconeT` covers the same terms. O_odd pairs each auxiliary cell with a dual: `dw ↔ dr`, `ru2 ↔ ru2r`, `wi ↔ wir`, `na ↔ naD`, `nr ↔ nrD` and `hx ↔ hxD`. Each of the five new duals is a coherence over a pasting context. The cocones over all eight shapes type-check.

**Every dimension, from an RC oracle (2026-11-21).** `CaTTExp.ConeRC` implements the reduction of round 1 (`conjectures/answered/cone-over-coherences-2026-11-18.md` §2–3) as a function of an oracle `rc : Ctx → Ty → Tm → Tm → Maybe Tm` for relative coherence. P(u) is a projection for a variable. If u has identity strict image, P(u) is one rc cell `P(τu) → T(u)`. Otherwise u = a ∗_k b, and P(u) is the strict lift `P b ∗_{k+1} (P a ∗_k R_k(t_{k+1} b))` followed by face-by-face transport to `P(τu) → T(u)`, with `T(u) = R_m(u)`. Each gluing first corrects the lower faces of its right factor and then inserts one rc cell. Oracle answers enter as `raw` terms, and the checker re-checks every cone context, so the oracle is untrusted. `firstMiss` returns the first unanswered query, which is how oracle tables are built.

**Dimension 2 through this route (2026-11-21).** The RC thread's certified table `Generated/RCConeTwo` (12 answers, from RC(1) and Theorem A) is layered over `rc1`. With it, `ConeRC` builds the cones over all eight 2-dimensional shapes of `ConesExamples` §11, and the checker accepts them (`notes/rc-generator.md`; thread RC). `ConeRCTwoKE` runs (KE) on the same eight cones, and it passes (5.8 min). Cocones use the table `RCCoconeTwo` (PR #386). These heavy modules are not imported by `Everything.agda`, following the other generated tables. Dimension ≥ 3 is pending the descent in the RC thread.

**Dimension 3 through this route (2026-11-21).** The certified table `Generated/RCConeThree` (thread RC, PR #391) closes the 3-dimensional unitor `θ : α ⇛ α ∗₂ 1` and the vertical composite `θ : α ∗₂ β ⇛ γ` (`ConeShapesThree`). Their cones pass the checker (`Generated/RCThreeCones`) and (KE) (`ConeRCThreeKE`). The horizontal composite of two 3-globes (`Horiz3`) needed the descent; it is constructed as of 2026-11-26 (below, "Horiz3 constructed"). **Cocones (2026-11-22):** the certified table `Generated/RCCoconeThree` (3 entries, built by `tools/rc_loop.py` from main's oracle) closes `CoconeRC` over the same two shapes, and the checker accepts both cocones (`CoconeRCThree`). **Horiz3 attempt (2026-11-22):** `ConeRCS` (opt-in, so the existing tables stay valid) first rewrites a horizontal composite `a ∗_k b` with both factors above dimension k+1 as the vertical composite `(a ∗_k s_{k+1}b) ∗_{k+1} (t_{k+1}a ∗_k b)` of whiskers, transports its lower faces onto those of `a ∗_k b`, and compares the two with one filler. As of 2026-11-22, with the RC thread's loop cancellation (#415), the loop answers 18 queries and stops at round 19. After normalizing, the two sides are t = [E(x14), E′(x6), 22 caps] and u = [E(x14), 22 caps, E″(x6)]: the action of x6 sits on opposite sides of the same cap block, which differs by x4 versus x5. Matching them is naturality of the caps (whiskered Theorem A cells) in x4 against x6. That is depth-two naturality on a partial cylinder (Conjecture N), which belongs to the unbuilt part of the descent. Transporting P(u″) straight onto T(u), without the comparison cell R_m(w), is worse: it stops at round 15. A first cone-side restructure (2026-11-23, `ConeRCS` only) builds the factors of every lift with their top faces left raw, so that all top-dimensional caps are made once by the enclosing lift's final transport. This gets past the round-19 query: the loop now answers 20 queries. Round 21 has the same shape one level down. One event is applied before a block of transport caps on one side and after it on the other, and the oracle has no answer for that. Three further orderings stop no later: a raw split cone composed once with the comparison (20 queries), no split (4) and splitting only in dimension 3 (8). `tools/rc_loop_exe.py` runs the same loop with a driver compiled by Agda's GHC backend. It reproduces `RCConeThree` exactly, and a Horiz3 round that the type-checking normalizer did not finish in 2 h takes seconds.

**What every failure has in common (2026-11-23).**

*Source.* Every failed Horiz3 query comes from a face transport of a lift u = a ∗_k b: either the comparison of t_m W₀ with T(u) = R_m(u), or the same comparison one level down. The target tower R_m(u) contains the face cones P(s_j u), for j > k, of the composite faces s_j u = s_j a ∗_k s_j b. Each of those cones is itself a lift, built as P(s_j u) = transport(W₀(s_j u)), so its events are interleaved with the caps of its own transport. The source t_m W₀ contains instead the towers T(a) and T(b) of the factors, with the same events but without those caps. The query therefore moves top-dimensional events across the caps of a lower lift.

*A first fix that fails.* One could record each lift's transport data Λ(x), meaning the caps with P(x) = Λ(x)[W₀(x)], and reuse it one level up. This does not remove the problem. Λ(x) is not a cell W₀(x) → P(x), because the two are not parallel. Inserting the face caps into the source tower still means moving them past the events of a and b, so it is the same naturality.

*The general statement.* In every dimension, what is needed is that a lift's transport caps be natural in the events above them. That is depth-two naturality of RC fillers on cone contexts, Conjecture N restricted to join contexts c ⋆ Q. Mathematically it is settled. N holds at every depth: S9, since c ⋆ Q is strong Steiner, RC_id(∞) holds there by r8 Response 18, and r9 Response 15 constructs it (`relative-coherence.md`, status table). What is missing is the executable construction: the RC oracle (`tools/rc_oracle.py`, `rc_heur.py`) answers none of the naturality squares. Every cone-side ordering tried leaves at least one such crossing, because T(u) is fixed by the definition of the cone. Dimension 2 needed no crossing (the hand-built `hx`); Horiz3 needs one.

**Executable cap naturality (2026-11-23, `tools/rc_nat.py`).** The naturality lift t↑ is built, partially, by the structural recursion of `conjectures/naturality-arbitrary-depth.md` §3. The tool is not total: it raises `NoFiller` on a lower-dimensional Y-whisker inside a layer and when an RC connector is missing, and `nat_op` covers only coherence-only tops. There is one filler per coherence shape, asked in that coherence's own small cylinder context Q↑Y (Proposition R). For compositions, the filler is the layered composite of the generators' lifts, and each layer is c with one slot widened. `nat_op` gives the oplax squares (σc)↑ ∗ c⁺ → c ∗ (τc)↑ that move an event forward past a cap. `rc_nat_selftest.py` checks it on a whisker, an associator and a 3-dimensional cap.

On the Horiz3 round-21 query, the event is x10 : x8 → x9, and the first block of 25 caps on t is u's block renamed by x8 ↦ x9. All 25 squares build, and the sweep moves the event across the whole block. The 25 squares of the second block also build. Two comparisons remain:
- **[Eτ, Eb] against [Ec, (σc₁)↑].** This is a pure interchange of the independent 3-cells x10 and x16. It is answered by `rc_nat.square` of Eτ along x16 at x15, in under a second (found by the RC thread). The general rule: if t = [f, g] and u = [g′, f′], with f′ equal to f with y replaced by τ(e) for a context cell e : y → ·, the answer is the square of f along e at y. The RC thread wires this into `rc_heur` as an interchange step.
- **t's second cap block against u's (renamed).** The two blocks have the same boundary and identity image, but they are different Theorem A caps over the composite face, so they do not correspond cap by cap. That is RC for a coherence-only comparison, the descent proper (RC thread, S20 stage 4), not cap naturality.

So the cap-naturality and interchange parts of Horiz3 are executable, and Horiz3 now waits only on S20 stage 4.

**Horiz3 constructed (2026-11-26).** Queries are counted from 1 here. With the RC thread's top-rank step (PR #634, `tools/rc_top.py`) the 21st query is answered, and `rc_top.rec` answers the 22nd to 25th. All 25 queries were printed by the compiled Agda driver. After the 25th answer, the Python mirror of `ConeRCS` (`tools/cone_rcs.py`, below) asks nothing further and returns a cone context of 31 entries over the 15-entry diagram, using every one of the 25 table entries. The Agda driver has not run that last step to completion. Each of the 25 answers type-checks at its query in the Python kernel (`infer(G, w) == arr(A, t, u)`, at most 137 s each). A Python `check_ctx` of the whole 31-entry context did not finish in 2 h, so the context as a whole has no check yet. The Agda DAG certificate is meant to be that check.

The compiled Agda driver could not get there. Computing the 24th query took 14 min, the 25th took 85 min, and the run that would have taken the step after the 25th answer was stopped after more than 55 min. The cause is in `Cones`: `tyE`, `ev` and `==Tm` walk expression trees without memoization, and `tyF` on a binary composite recurses into both factors and then into the composite of their faces, so the cost grows exponentially with the nesting depth of the transports. `tools/cone_rcs.py` is a clause-by-clause Python mirror of `ConeGenS`, the `Cones` evaluator (`tyE`, `ev`, `binC`, `idC`) and `rc1` (`GraphFillerTotal.fill₁`), with hash-consed expressions and per-node memos. It trusts nothing and only computes queries. Its queries equal the Agda driver's on all 25 Horiz3 queries (`tools/cone_rcs_loop.py --check`), and each takes at most about 10 s. It omits Agda's fuel. The independent review measured the depth Agda's fuelled evaluators would need on Horiz3 (at most 52, against `fuelOf K` ≥ 81), so on Horiz3 the fuel is never exhausted. `tools/cone_rcs_loop.py` runs the whole loop on the mirror, with `rc_top.rec` as the oracle. The Agda certificate of the cone needs the same sharing on the Agda side. That belongs to the thread "Build a sharing-aware Agda checker" (G6), which has the table and the context. Neither the DAG certificate nor a tie to `ConeRCS.cone` exists yet.

**Ownership (2026-11-23).** CONE builds the executable cap-naturality step for join contexts c ⋆ Q. RCGEN takes general N within the descent work (S20 stage 4) after that, using this case as its template.

The oracle is being built in its own thread: RC(1), then Theorem A, then the r9 Response 15 descent. With no oracle, the module rebuilds the globular cones. With RC(1) (`rc1`, the filler of `GraphFillerTotal`), it builds the cones over 1-dimensional term boundaries, and (KE) accepts them. On the eight 2-dimensional shapes it stops at a query of dimension 2, as it should (`ConeRCExamples`). Cones over boundaries of dimension ≥ 2 by this route are therefore pending the RC(2) and RC(n) oracles. Until then, the hand-built cells above cover dimension 2. **Cocones (2026-11-21).** `CoconeRC` gives cocones through the same route by O_odd duality. It runs the cone construction on the dual diagram Γ*, and asks the oracle each query in the dual context, which is a prefix of the cocone of Γ itself. A filler `a → b` of dimension r + 1 is asked there as `a* → b*`, or as `b* → a*` when r + 1 is odd. Its answer enters as `rawD w a b`, whose dual `rawF` evaluates to w. So the oracle only ever sees cocone contexts, and no core term is dualized. With no oracle it gives the specified cocones on the 12 globular shapes, syntactically. With RC(1) it gives cocones over the 1-dimensional term boundaries that the checker accepts. On the 2-dimensional shapes it stops at a 2-dimensional query. A cone built with the plain `ConeRC` still has no dual (`raw` is refused by `dualOK`).

**Machine check.** `ConesExamples` §9 builds the cone over `x, y, z, f, g, h, τ : f ∗₀ g ⇒ h` with `P(f ∗₀ g) = (p_g ∗₁ (p_f ∗₀ g)) ∗₁ κ`. The checker accepts it, and so does (KE).

**Dimension 2.** For a full 2-dimensional coherence `c : a ⇒ b` over a chain, `P(b)` and `P(a) ∗₁ (p_{x₀} ∗₀ c)` are parallel 2-terms of the cone with the same strict image, so RC(2) (`relative-coherence.md` Theorem A) gives `Π`. For the composition case, the researcher response (`conjectures/answered/cone-over-coherences-2026-11-18.md`, verified) settles dimension 2 completely. The vertical composite is the elementary chain of the conjecture file. The horizontal composite `α ∗₀ β` has an explicit RC-free chain of eight 3-cells: `p_β`, then `p_α ∗₀ g′`, three coherences over pasting contexts, and reassociations. Its strict image is `c ⋆ (α ∗₀ β)`. In general, RC(1..n) on all join contexts `Cone(Q; c)` implies N^cone through dimension n, composition case included. The proof is a strict lift followed by face-by-face transport, and its key lemma is that every RC witness in `c ⋆ Q` strictifies to an identity. **Dimension 3** therefore reduces to RC(3) on join contexts. The smallest case is `Cone(D²; c)`, the unitor case (round 2 answered, with an explicit unitor 4-term: `archive/conjectures/answered/cone-over-coherences-r2-2026-11-18.md`; round 3 answered, RC(3) for `Cone(D²; c)`: `archive/conjectures/answered/cone-over-coherences-r3-2026-11-18.md`; round-4 prompt `conjectures/answered/cone-over-coherences-r4-2026-11-18.md`).

**Round 2** (`archive/conjectures/answered/cone-over-coherences-r2-2026-11-18.md`, verified). The unitor `α ⇛ α ∗₁ 1_g` over D² has an explicit 4-term, built from generic schemes for `P(1_f)` and `P(α ∗₁ β)` plus six auxiliary coherences. Its strict image is `1_{p_α}`. A cut translation gives `RC(r+1, Cone(ΣQ; d)) ⇒ RC(r, Cone(Q; c))`, so RC(n) on join contexts alone gives N^cone through dimension n. Correction to round 1: `c ⋆ Q` has a unique 0-sink, the last vertex of Q. The real obstruction is a discarded column carrying `p_x`, as in `p_x ∗₀ α`. Round 3 (`archive/conjectures/answered/cone-over-coherences-r3-2026-11-18.md`, verified) settles RC(3) on `Cone(D²; c)` and proves the support lemma supp(πt) = supp(t) in every context. The round-4 prompt is `conjectures/answered/cone-over-coherences-r4-2026-11-18.md`.

---

## 6. B6: the free object is the lax colimit of the point

### 6.1 Setting

Let ⊤ and c be objects. The **constant cocone** `𝒦(Γ)` is `Cocone(Γ; c)` with the diagram substituted by the constant diagram `x ↦ ⊤`, `t ↦ id^{dim t}_⊤` (well typed for globular Γ):

```
q_x : ⊤ → c,     q_f : q_x ⇒ id_⊤ ∗₀ q_y,     q_α : q_f ∗₁ (id²_⊤ ∗₀ q_y) ⇛ q_g,  …
```

The **family context** is the suspension `ΣΓ = (⊤, c, s_x : ⊤ → c, s_f : s_x ⇒ s_y, s_α : s_f ⇛ s_g, …)`. Its substitutions are Γ-families of elements of c (`limits-representables.md` §5.1). The question (`lax-colimit-of-point.md`, "What remains") is whether `𝒦(Γ) ≃ ΣΓ`. Here ≃ means substitutions both ways and cylinder homotopies (§4.1, with ⊤ and c fixed) from each composite to the identity, all of whose components are invertible.

### 6.2 A family is a cocone, in every dimension

**Proposition 6.2.** For every globular Γ there is `φ : ΣΓ ⊢ φ : 𝒦(Γ)` with `φ(q_x) = s_x` and, for dim t = m ≥ 1,

```
φ(q_t) := coh_{D^{m+1}, A → B}[χ_t],
```

where `A → B` is the type of q_t pushed along φ (already defined below t), computed generically in `D^{m+1} = ΣDᵐ`, and χ_t classifies s_t.

*Proof.* `coh_{D^{m+1}, A→B}` is a valid **operation** (composition-case coherence) if `Var(A) = ∂⁻D^{m+1}` and `Var(B) = ∂⁺D^{m+1}`. By induction, φ(q_u) uses exactly `cl(s_u)`. The source side of q_t's type is built from `q_{σt}` (or `q_{σt}` composed with W_t) and the target side from `q_{τt}` (or W_t composed with it). W_t involves only q's of iterated boundaries of dimension ≤ m−2 and identities on ⊤, all in both `cl(s_{σt})` and `cl(s_{τt})`. So each side uses exactly the closure of s_{σt}, respectively s_{τt}. ∎

For example `φ(q_f) = U(s_f)` with `U : a ⇒ id_⊤ ∗₀ b` the unary operation over D². No unitor is needed. **Machine-checked** (`PhiAll.okφ`) on all 12 shapes, up to the 4-disk and the loop with a 3-cell.

### 6.3 Graphs: the full equivalence

**Theorem 6.3.** For every globular Γ of dimension ≤ 1, `𝒦(Γ) ≃ ΣΓ`. Explicitly:

- `ψ : 𝒦(Γ) ⊢ ψ : ΣΓ`: `s_x ↦ q_x`, `s_f ↦ q_f ∗₁ λ_{q_y}`, with `λ_w : id_⊤ ∗₀ w ⇒ w` the unitor (full coherence over D¹).
- `H : ΣΓ ⊢ H : ΣΓ↑Y` with `H⁻ = ψφ`, `H⁺ = id`: `H(s_x↑) = id_{s_x}` (note `ψφ(s_x) = s_x`), and `H(s_f↑) : (U(s_f) ∗₁ λ) ∗₁ id_{s_y} ⇛ id_{s_x} ∗₁ s_f`, the full coherence over the disk of s_f.
- `H′ : 𝒦 ⊢ H′ : 𝒦↑Y` with `H′⁻ = φψ`, `H′⁺ = id`: `H′(q_x↑) = id_{q_x}`, and `H′(q_f↑) = c₁ ∗₂ c₂ ∗₂ (q_f ∗₁ c₃) ∗₂ c₄`:

  ```
  c₁ : U(q_f ∗₁ λ) ∗₁ (id_⊤ ∗₀ id_{q_y})  ⇛  (q_f ∗₁ λ) ∗₁ λ⁻¹        full coherence over D², u ↦ q_f ∗₁ λ
  c₂ : (q_f ∗₁ λ) ∗₁ λ⁻¹  ⇛  q_f ∗₁ (λ ∗₁ λ⁻¹)                          associator over three vertical 2-cells
  c₃ : λ ∗₁ λ⁻¹  ⇛  id_{id_⊤ ∗₀ q_y}                                     full coherence over D¹, whiskered by q_f
  c₄ : q_f ∗₁ id  ⇛  id_{q_x} ∗₁ q_f                                     full coherence over D², u ↦ q_f
  ```

Every component is an identity, a coherence, or a vertical composite of whiskered coherences, hence invertible (Benjamin–Markakis–Sarti, arXiv 2406.12127: coherences are invertible, and invertibles are closed under composition and whiskering [cited]).

*Proof.* The point needing care is that `𝒦` is not a pasting context: q_f's target is the composite `id_⊤ ∗₀ q_y`, so no single coherence over a pasting context can compare `φψ(q_f)` with `q_f`. Every pasting context mapping into 𝒦 sees that target as a variable. The proof isolates q_f by inserting `λ ∗₁ λ⁻¹`. Each of c₁–c₄ is a coherence over a genuine pasting context (D², three vertical 2-cells, D¹) whose substitution sends the relevant variable to `id_⊤ ∗₀ q_y` as a whole. The lifts in `𝒦↑Y`, namely `(id_⊤ ∗₀ q_y)↑ = id_⊤ ∗₀ q_y↑`, are depth 0. Typing is then a computation, carried out once for Γ = D¹. For a general graph Γ, every component over f is the D¹-component substituted along the map classifying f (locality, §7). ∎

**Machine-checked** (`ConstPoint.okφ/okψ/okH/okH′`) on point, arrow, cospan, parallel pair, endo-arrow and composable pair. A non-vacuity check: the naive identification `q ↦ s` is *not* a substitution `ΣΓ → 𝒦`.

**Consequence for R-B.** For graphs, "maps out of the lax colimit of the point are Γ-families" holds at level 0: families give cocones (φ), cocones give families (ψ), and the round trips are invertibly homotopic to the identity. Together with the colimit rule's J1/J2, this derives R-A's level-0 rule for graphs: the map `⟦Γ⟧ → C` from a family, and the invertible cells saying it restricts to the family.

### 6.4 Dimension 2: ψ and H (B20)

**Proposition 6.4.** For every globular Γ of dimension ≤ 2, ψ extends to `ψ : 𝒦(Γ) ⊢ ψ : ΣΓ`, and there is a homotopy `H : ψφ ≃ id` on ΣΓ with invertible components.

- For a 2-cell `α : f ⇒ g` over `x → y`, the constant cocone has `q_α : q_f ∗₁ (id²_⊤ ∗₀ q_y) ⇛ q_g`, and ψ(s_α) must run from `q_f ∗₁ λ` to `q_g ∗₁ λ` (λ = λ_{q_y}). Put

  ```
  ψ(s_α) := (q_f ∗₁ κ′) ∗₂ asR(q_f, id²_⊤ ∗₀ q_y, λ) ∗₂ (q_α ∗₁ λ),
  κ′ : λ_w ⇛ (id_{id_⊤} ∗₀ w) ∗₁ λ_w      (full coherence over D¹, at w = q_y).
  ```

  The trick is the one from Theorem 6.3: q_f's target is a composite, so q_f is isolated by whiskering, and every coherence used lives over a pasting context (D¹, or three vertical 2-cells).
- `H(s_α↑) : (ψφ(s_α) ∗₁ id_{s_y}) ∗₂ H_g ⇛ H_f ∗₂ (id_{s_x} ∗₁ s_α)` is the full coherence over the disk around s_α. That disk is ΣD² = D³, a pasting context, and both sides use all of its variables. This is the same argument as for H_f, one dimension up. The argument does not depend on the dimension, so H exists in every dimension once ψ does.

**Machine-checked** (`ConstD2.okψ`, `ConstD2.okH`) on D², the loop with a 2-cell, two parallel 2-cells, and the six graphs.

**The cocone-side homotopy H′.** The cylinder `𝒦↑Y` is built and well typed for these shapes (machine-checked). The lift of `id²_⊤ ∗₀ q_y` is the reversed interchange, and the lift of `q_f ∗₁ W` (W := `id²_⊤ ∗₀ q_y`) uses the paste rule of §4.3. The remaining component is a 4-cell

```
H′(q_α↑) : (φψ(q_α) ∗₁ E) ∗₂ H′_g  ⇛  Paste[H′] ∗₂ (id_{q_x} ∗₁ q_α),        E := id_⊤ ∗₀ id_{q_y},
```

between parallel 3-terms of 𝒦. Here `Paste[H′]` is the paste-rule lift of `q_f ∗₁ W` with H′ substituted: three associators, `H′_f`, and the reversed interchange at `id_{q_y}`.

**Proposition 6.5 (paper; uses BMOSV depth 1 [cited]).** H′(q_α↑) exists, so `𝒦(Γ) ≃ ΣΓ` for every globular Γ of dimension 2.

*Proof.* Write `A = ψ(s_f)`, `B = ψ(s_g)`, `Θ = ψ(s_α) : A ⇛ B`. Then `φψ(q_α) = U₃(Θ)`, where U₃ is the operation over D³ from Prop. 6.2. Also `H′_g = c₁(B) ∗₂ c₂(g) ∗₂ (q_g ∗₁ c₃) ∗₂ c₄(g)`, as in Theorem 6.3.

*Step 1: move q_α to the right.* Five 4-cells, each a coherence over a pasting context, applied by substitution and whiskered:
1. `(U₃(Θ) ∗₁ E) ∗₂ c₁(B) ⇛ c₁′(A) ∗₂ (Θ ∗₁ λ⁻¹)`. Both sides are full 3-terms over D³ (Θ a 3-disk), and `c₁′ : (U(a) ∗₁ W) ∗₁ E ⇛ a ∗₁ λ⁻¹` is a full coherence over D².
2. Distribute `− ∗₁ λ⁻¹` over the three ∗₂-factors of Θ. This is a coherence over three 3-disks glued along 2-disks, with a 2-disk attached along a 1-disk.
3. Naturality of the associator in its first argument: `((q_α ∗₁ λ) ∗₁ λ⁻¹) ∗₂ c₂(g) ⇛ asL(q_f ∗₁ W, λ, λ⁻¹) ∗₂ (q_α ∗₁ (λ ∗₁ λ⁻¹))`. This is a coherence over a 3-disk with two 2-disks attached. The source 2-cell of the 3-disk is sent to the composite `q_f ∗₁ W` as a whole.
4. Interchange of the 3-cells q_α and c₃ along a 1-cell, over `D³ ∨₁ D³`.
5. Naturality of c₄ in its 2-cell argument, over D³.

This gives `LHS ⇛ X ∗₂ (id_{q_x} ∗₁ q_α)`, where X is a 3-term in which q_α does not occur. Its ingredients are c₁′(A), `(q_f ∗₁ κ′) ∗₁ λ⁻¹`, `asR(q_f, W, λ) ∗₁ λ⁻¹`, `asL(q_f ∗₁ W, λ, λ⁻¹)`, `(q_f ∗₁ W) ∗₁ c₃`, `c₄(q_f ∗₁ W)` and the distributivity cell.

*Step 2: compare X with Paste[H′].* X and `P := Paste[H′]` are parallel 3-terms of the sub-context `𝒦(D¹) = (⊤, c, q_x, q_y, q_f)`. That context is equivalent to `ΣD¹ = D²` by Theorem 6.3, via (φ, ψ, H, H′). Pushed along φ, `X[φ]` and `P[φ]` are parallel 3-terms of the pasting context D², and both are full, since `q_f ↦ U(s_f)` uses every variable. So a coherence `Z : X[φ] ⇛ P[φ]` exists, and `Z[ψ] : X[φψ] ⇛ P[φψ]` lives in 𝒦(D¹). It remains to connect T with `T[φψ]` for `T = X, P`. The 3-terms X and P have depth-1 naturality cells `T↑` in `𝒦(D¹)↑Y`: they are built from 2-dimensional variables in 3-dimensional coherences. These exist by BMOSV's depth-1 theorem [cited], carried to arbitrary contexts by substitution (`conjectures/naturality-arbitrary-depth.md` §3, "Consequence", with Lemma 2 as corrected in the researcher response). Substituting the graph homotopy H′ gives `T↑[H′] : (T[φψ] ∗ boundary lifts) ⇛ (boundary lifts ∗ T)`. Since `∂X = ∂P`, the boundary lifts are the same for both. So `X ⇛ X[φψ] ⇛ P[φψ] ⇛ P` after whiskering by the common invertible boundary lifts, using that coherences, H′ and the lifts are invertible (Benjamin–Markakis–Sarti [cited]). Whiskering by `id_{q_x} ∗₁ q_α` and composing with Step 1 gives H′(q_α↑). ∎

**Status.** Step 1 consists of explicit coherences. Step 2 uses BMOSV depth 1 [cited] in a non-pasting context. Neither step is machine-checked: H′ in dimension 2 is not in the Agda. Dimension ≥ 3 needs ψ by transport along invertible spheres (`lax-colimit-of-point.md`, "What is known"), then the same two steps with depth `dim Γ − 1` lifts, which is Conjecture N.

**Update 2026-12-14 (LSF, `limits-free-soundness.md` §11).** B6 at level 0 now holds for every globular Γ in every dimension, by a general lemma (Lemma G there): φ sends each generator to a term with strict image its partner, and ΣΓ is free on a globular set, hence homotopical. ψ follows by one-rank lifting and the homotopies by Proposition T. Step B holds at every level for loop-free Steiner Γ (§11.4 there). The explicit witnesses above remain the dimension-≤ 2 instances.

### 6.5 Step B (B21): the maps at level 1, for graphs

Step B compares higher cocone morphisms over the constant diagram with family morphisms. At level 1, the constant instance of `coTr₁(Γ)` is the cylinder of 𝒦 in the direction of the q's. Because cocone transfors put the diagram index first (§4.2), its top cells run `m_x ∗₁ q′_f ⇛ q_f ∗₁ (id_⊤ ∗₀ m_y)`. That is the cylinder `𝒦↑Y` of §4.1 with its new top cells reversed. The family side is the cylinder `ΣΓ↑Y` with the same orientation. An equivalence at level 1 needs `φ↑`, `ψ↑` and homotopies between the cylinders. All the constructions below work for either orientation, by reversing the invertible cells used.

**φ↑ and ψ↑ for graphs (paper).** Both extensions need one new naturality cell each, and neither needs a conjecture:

- **ψ↑ over f** needs the lift of `q_f ∗₁ λ_{q_y}`. This is the paste rule of §4.3, applied to `q_f↑` and `λ↑`. Here `λ↑ : λ⁻ ∗₁ (id_⊤ ∗₀ w↑) ⇛ w↑ ∗₁ λ⁺` lives in the context `(⊤, c, w⁻, w⁺, w↑)`, which is the pasting context D², and both sides are full. So λ↑ is a coherence.
- **φ↑ over f** needs the lift of `U(s_f)`, where U is the unary operation `a ⇒ id_⊤ ∗₀ b` over D². Its variables a and b are 1-dimensional inside a 2-dimensional operation, which is depth 1. Lift it by **transport along an invertible cell**. Let `κ : U(u) ⇛ u ∗₁ λ⁻¹_b` be the full coherence over D², and write `v = u ∗₁ λ⁻¹_b`. Then
  ```
  U↑ := (κ⁻ ∗₁ (id_⊤ ∗₀ b↑)) ∗₂ v↑ ∗₂ (a↑ ∗₁ (κ⁺)⁻¹)
  ```
  runs from `U(u)⁻ ∗₁ (id_⊤ ∗₀ b↑)` to `a↑ ∗₁ U(u)⁺`, which are exactly a_U and b_U. Here `v↑` is the paste-rule lift of `u ∗₁ λ⁻¹`, using `λ⁻¹↑`, a coherence over D². κ⁻ and κ⁺ are κ at the minus and plus copies, and (κ⁺)⁻¹ is the reverse coherence. Every factor is a coherence over a pasting context or a cylinder variable. So U's depth-1 naturality is elementary, and BMOSV is not needed here.

**What remains for Step B at level 1:** the homotopies `ψ↑φ↑ ≃ id` and `φ↑ψ↑ ≃ id` on the cylinders. Their components over objects and arrows are lifts of H and H′ (Theorem 6.3). Those are 3-cells comparing the composites above, and they should follow by the same two-step method as Prop. 6.5. Levels k ≥ 2 iterate. None of this is machine-checked: φ↑ and ψ↑ need U and λ as constructors of the Agda expression language, which they are not yet.

## 7. What the Agda checks cover

- `Cones.agda` builds everything as CaTT syntax through one primitive, `binC k u w` (a coh over the glued-disk tree, with its type computed by the boundary rule of §1), plus, for the lifts of the cylinder (§4.3), a generic coherence `ch Q B ms` over any pasting context Q given as an expression context (the coherence rule raises Q at its moving maximal variables and recomputes the type there by the same construction), associators `asCh` and distributivities `distCh` in every dimension, and the O_odd dual of `ch`, which relists the dual pasting context in Dyck order. The constructions are **total functions**: `cone`, `cocone`, `susp`, `constCocone`, `CylOf.cyl`, `ctrf`, `coctrf`, `dualCtx`, `PhiAll.φ`, `ConstPoint.{φ,ψ,H,H′}`.
- `ConesExamples.agda` runs the certified checker on: 12 globular shapes (D⁰–D⁴, loop + 2-cell, loop + 3-cell, two parallel 2-cells, cospan, parallel pair, endo-arrow, composable pair); cones, (KE), cocones, suspensions, constant cocones, Gray cylinders, φ on all 12; ctrf and coctrf k ≤ 3 and the B6 equivalence on the six graphs; ctrf and coctrf k = 1 on the three 2-dimensional shapes (D², loop + 2-cell, two parallel 2-cells), and that k = 2 is defined on them (its typing: `ConesTr2Slow` by refl for the loop, `tools/agda-run/ConesTr2Run.agda` compiled for all six); the non-globular cone. It also has negative tests: an ill-typed context, a (KE)-violating cone, the depth boundary (`ctrf 1` over D³ is undefined), and the naive identification.
- **Locality** (Remark 2.4, and the same argument for the cylinder, the cocone, φ and the B6 components) reduces each general statement to its generic case on disks Dᵐ, by substitution. So, for the classes stated, the checks are proofs modulo substitution admissibility. A1 is proved in Agda (`CaTTExp.Subst`); the reduction itself and the general (all-dimension) statements are the paper proofs above.
- **Not formalised:** a general Agda proof of Lemma 2.2 for all m (it needs typing lemmas for `binC` over arbitrary glued trees). This is follow-up S5.

---

## 8. Open items from this note

Ledger IDs in `open-issues.md`: S1 = B20, S2 = B21, S3 = B18, S4 = B23, S5 = B22; N^cone = B19.

| ID | Item | Owner |
|---|---|---|
| S1 | B6 in dimension ≥ 2. Dimension 2: proved (ψ, H machine-checked; H′ on paper, Prop. 6.5). Remaining: H′(q_α↑) in Agda (needs depth-1 lifts of 3-terms in a non-pasting context), and dimension ≥ 3 (ψ by transport, then N at depth dim Γ − 1). | this thread |
| S2 | B6 Step B for graphs. φ↑ and ψ↑ at level 1 constructed on paper (§6.5). Remaining: the level-1 homotopies, levels k ≥ 2, and an Agda check (needs U and λ in the expression language). | this thread |
| S3 | Depth-1 lifts in `CylOf`. **Done** (B18, HEADS): Theorem 4.4, Tr_k and coTr_k over every globular Γ of dimension ≤ 2 for every k, by the rules R0, RW, RP, RC of §4.3; machine-checked k ≤ 2 on the three 2-dimensional shapes (k = 2 by the slow refl module for the loop and the compiled run for all six). | HEADS |
| S4 | "Horns are cones" for graphs: compare `Tr₁(Γ)` with `Cone((D¹)^op ⊗ Γ)[π]` up to units, using Prop. 5.2. | this thread |
| S5 | General Agda proof of Lemma 2.2 (typing of `binC` on glued trees), removing the dependence on per-shape checks. | this thread |
| — | N^cone in dimension ≥ 3, reduced to RC(n) on join contexts (smallest case `Cone(D²; c)`; round 2 answered, `archive/conjectures/answered/cone-over-coherences-r2-2026-11-18.md`; round 3 answered, RC(3) for `Cone(D²; c)`: `archive/conjectures/answered/cone-over-coherences-r3-2026-11-18.md`; round-4 prompt `conjectures/answered/cone-over-coherences-r4-2026-11-18.md`), and N at depth ≥ 2 for nested whiskerings (part of C1). | C1 owner (naturality thread); this thread keeps attempting |

## 9. B5 closed at argument level (2026-12-16)

*Thread "Re-scope stale limits ledger rows". The CONE thread is finished, and B5's "Remaining" list was written before C1 was settled (S9). This section checks each remaining item against the later results.*

| B5 remaining item (as listed) | Now | Source |
|---|---|---|
| Tr_k over globular Γ of dim ≥ 3: "needs C1 at depth dim Γ − 1, nested whiskerings only" | **settled.** The lifts in Tr_k are N fillers over local shapes that are cylinders Q↑Y of pasting contexts (strong Steiner). Conjecture N holds at every depth for every pasting context and every up-closed Y, by structural recursion (C1, settled S9, from relative-coherence r8 Response 18 and r9 Response 15, verified). So Tr_k(Γ; c) is well formed for every globular Γ and every k, by a specified (search-free) recursion | C1 row; `relative-coherence.md` §0, §7.15 |
| Non-globular Γ in general (B19, N^cone) | **settled.** The join c ⋆ Q of a pasting context is strong Steiner (Ara–Maltsiniotis 1607.00668, Cor. 6.21), so RC holds and is constructed on every Cone(Q; c), and round 1's reduction gives every Π(Q, B). With §5.1's recursion, Cone(Γ; c) exists for every finite Γ. Cocones: Cocone(Γ; c) := O(Cone(OΓ; c)); O is a duality of CaTT contexts and terms, so this is defined for every Γ | B19 row (S9) |
| Transfor shapes Tr_k and coTr_k over non-globular Γ | **settled.** Tr_{k+1} = Tr_k↑{newest} (§11.11, REV), and the newest variables are up-closed. Every context's partial cylinder exists by recursion on term structure: (coh_P[δ])↑ = (coh_P↑Y)[δ↑], which needs N only over P↑Y with P a pasting context (`naturality-arbitrary-depth.md` §3, "Consequence (any context)"; C1, S9). The preimage of an up-closed set under δ is up-closed. Cone cells use N^cone (B19). The lifts also exist with any globular sum S in place of Dᵏ, under the cell-by-cell lift convention (`limits-free-soundness.md` §12.4 notation, using the ◁-argument of §11.11, reviewed in §12.6) | `limits-free-soundness.md` §11.11, §12.1 (presupposition of B17), §12.6 |
| "Checked against the Steiner Gray product" | **done.** For Steiner Γ the cone is the Ara–Maltsiniotis join (Prop. 2.5). For transfors the orientation was recomputed from the Steiner tensor differential: B17-o (`limits-free-soundness.md` §12.1) for Tr₁ and §12.2 for coTr₁. For higher (n, k) both sides are the same Steiner differential (§11.11's Q_n, REV-checked) | `limits-free-soundness.md` §12.1–12.2 |
| General Agda typing proof (B22) | **not part of B5.** Separate row B22, owner KERN | B22 |
| Agda for boundaries of dimension ≥ 3 | **not part of B5.** Part of B19's row, owner KERN (the Horiz3 certificate is G6's) | B19 |

**Specified, not searched.** limits-representables §4.1(1) asks for shapes given by *functions* of the diagram context. Every ingredient above is a structural recursion: Def. 2.1 and §5.1 for cones, the cylinder recursion for Tr_k, and r9 Response 15 for the RC and N fillers. No filler is found by search. So the cone, cocone and transfor shapes are specified for every finite CaTT context, **on paper**. The executable RC procedure is still partial and is tracked elsewhere (`rc-generator.md`; B19's layer-2 note). B4-g's composites (`limits-free-soundness.md` §12.4) are found by search, but they are operations, not shapes, so they are outside B5.

**Scope.** This covers the CaTT (P) core. Under L the shapes are the same contexts, and their role in the rules is B7's. The soundness questions where P and L differ (B4-g for L, owner LFC) are not part of B5.

**Verdict.** B5 is closed at argument level. Its row moves to `closed-issues.md`. The Agda work it pointed to is tracked on B19 and B22 (KERN).
