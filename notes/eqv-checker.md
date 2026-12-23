# The ≡ layer in the native checker

*2026-12-23, ledger S101 (checker side). By "Build a runnable kernel checker and dogfood proofs". Builds the kernel without marks of `kernel-without-marks.md` §1.1 and `kernel-without-marks-rules.md` §1 in `checker/`. Against the Rocq encoding `rocq/Equiv/` (branch of "Settle the kernel mark judgment"). Experimental: the layer sits beside the marks, and no current rule reads it.*

## 1. What is built

| Rule (N §1.1) | Checker | Surface |
|---|---|---|
| t ≡_B u, any type B | `Ty::Eqv(B, t, u)`; `check_ty` asks t, u : B | `t == u` |
| (refl) | `Tm::Refl(a)` : a ≡ a | `refl(a)` |
| (ind) | `Tm::EqInd(m, false, d, b₀, c₀)` : A[b₀, c₀], with d : A[a, refl_a] and c₀ : a ≡ b₀ | `ind{ (b : B) (c : a == b) \| A }(d; b₀, c₀)` |
| comp | `Tm::EqInd(m, true, d, a, refl_a)` : ind(A; d; a, refl_a) ≡ d | `comp{ … \| A }(d)` |
| (path), path° | `Tm::Path(t, w, false/true)` : a ≡ b, and \|path(t; w)\| ≡ t | `path(t; w)`, `pathO(t; w)` |
| witness `coh` | t is a coherence term in the coherence case | `coh` |
| witness `cmp` | t is a comparison cell: β (all forms), η, cone, DES, cut ε, the descent square, FULL's ε and E (liftE) | `cmp` |
| witness `data(s, s′; l, r)` | s, s′ : b → a, l : s ; t ≡ 1_b, r : t ; s′ ≡ 1_a, both ≡-cells (P12) | `s, s', l, r` |
| witness `lift(i)` | t = lift(F; u; u′; θ) at FULL, i = (c, d) : Inv(θ) | `lift(c, d)` |
| \|c\| := ind(a → b; 1_a; b, c) | `eqv_abs` | `abs(c)` |

- **The motive is closed.** A is stored with b, c as de Bruijn variables of one binder level, so b, c are fresh, a, B, d, b₀, c₀ cannot mention them, and α-equivalent motives are one node (hash-consing). Substitution goes under the binder.
- **A is not ⋆** (P9). It is checked at fresh variables b : B, c : a ≡ b.
- **Nothing computes.** Two terms are equal only if they are the same node.
- Vignette 49 (43 items, 9 negative controls) has each rule and each witness. Vignette 50 builds sym, trans, ap of comp, the computation of sym and \|·\| at refl, and the unit \|c\| ; \|c⁻¹\| ≡ 1 of the inverse of \|c\| by ind, with its comparison at refl.

## 2. Not built yet, in order

1. **Witnesses `const` and `glb`.** The checker has no (A1), (C1′), (a′), (CONN) or (GLB) yet, so there is nothing for them to witness. They come with those rules.
2. **The toolkit, as terms.** Generic builders at every dimension: sym, trans, ap_F for an operation F, \|refl\| ≡ 1, \|trans(c, e)\| ≡ \|c\| ; \|e\|, and path(κ; coh) for a coherence κ that the filler finds. Vignette 50 has them at dimension 1 as `let`s.
3. **Elements of Inv(t), written by the elaborator** (rules note §6, "finding the element"). A procedure `inv_ev(t)` with the case split of the present `inv_raw`, returning (c, d) : Inv(t):
   - a hypothesis marked `inv`: its entries (item 4);
   - (COH-inv): (path(t; coh), pathO(t; coh));
   - comparison cells and lifts: the witnesses `cmp` and `lift`;
   - (OP-inv), a coherence h[σ] in the operation case whose top cells are invertible. Transport each top cell t_x along d_x to \|c_x\|, then ind on c_x (into the telescope Inv, N §1.1). At refl, \|refl\| ≡ 1 by comp. Then h[σ′] with identity tops is joined to an identity by a coherence-case term κ, so Inv(h[σ′]) is (refl, \|refl\| ≡ 1 ≡ h[σ′]);
   - inverses (DES, `inv_l`): \|c⁻¹\| with the unit and counit of vignette 50, generic;
   - grpd_k objects: the datum (s, ε) as ≡-data, with (9a) of E32.
4. **Marked hypotheses as three entries** (rules note §1): (x : a → b)^{inv} becomes x, c_x : a ≡ b, d_x : \|c_x\| ≡ x, under a flag, so that the vignettes run in both forms.
5. **Then the marks go.** The mark judgment, `has_mark`, the evidence grammar of K28 and (CYL-ind) are replaced by item 3, and every vignette is checked again. (S-proj) and (DES) become the inverse of item 3.
6. **FULL at Π = Inv(c₁(x)), …** (N §1.2), the fibration types and (FIB-coind) (rules note §3), and the labels on signature entries (rules note §2).

(U-⊔) over ⊤ ⊔ ⊤ and T-hom-pt (`t-init-terms-plan.md`) need items 3 and 6 for the cocartesian evidence. Lemma S needs item 3 at the core.
