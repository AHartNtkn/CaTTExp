# Second reading: (T-init) with `inv` operations of several inputs

*2026-12-22, thread "Check the DJ over L derivation". The object is §7 of `reviews/spec-collapse-audit-2026-12-22.md`, by "Verify coherence for homwise Steiner diagrams" (PR 1637). Script: `t-init-several-inputs-check-nf.py`, the rewriting system of Step 2 with exhaustive enumeration of shallow normal forms.*

**Verdict: GAP.**
- **Holds:** the reductions, Step 1 and Step 4, and the K(ℤ, 2) stage computation.
- **Fails:** Step 2 is false as soon as there are **two `inv` operations of arity ≥ 2**, and so Step 3's equaliser step fails. This is exactly the motivating case, X² ≃ X together with X³ ≃ X.
- **Proved:** with a single `inv` operation the proof goes through.
- **Open:** the claim itself is neither proved nor refuted for two or more operations. (T-init)'s soundness at such Δ therefore rests on no checked argument.

## 1. What holds

- **Reductions.**
  - (O-init-g) gives a space, and the base parts make the inv sources X^r.
  - The T-models are closed in algebras under sifted colimits, because finite products commute with them in spaces. So L exists and commutes with filtered colimits.
  - The Adámek tower X_{k+1} = L(S′(X_k)) computes μΔ, with n-types closed under filtered colimits.

  **Correct.**
- **The K(ℤ, 2) stage.** A = K(ℤ, 2), P = A² ⊔_A A³ along the diagonals. By Mayer–Vietoris, using H_odd(A) = 0:
  - H₂(P) has rank 2 + 3 − 1 = 4;
  - H₄(P) has rank 3 + 6 − 1 = 8;
  - P is simply connected, so a 2-type with this H₂ would be K(ℤ⁴, 2), with H₄ of rank 10.

  **Correct.** So the tower stage is not a 2-type, and an argument for the colimit is needed, as the section says.
- **Step 1, and the free set model.**
  - The rules c_{j,i} d_j(p) → p_i and d_j(c_{j,1}p, …, c_{j,r}p) → p terminate, since size decreases.
  - They are confluent. The two overlaps (rule 1 over rule 2, and rule 2 over a d_j-argument) close.
  - So T(n) is the set of normal forms. I accept Step 1's claim that the localisation of a set is this set.
- **Step 4.**
  - d_j is an equivalence L(A)^r ≃ L(A) over π₀, so the part over d_j(u) is the product of the parts over the u_i.
  - Every part is non-empty, because π₀ L(A) = L(π₀ A). So each factor is a retract.
  - Every u is built from generators by d's and c's.

  **Correct**, given that the parts over generators are n-types.

## 2. Step 2 fails for two operations of arity ≥ 2

Take binary d₁, d₂ (or d₁ binary and d₃ ternary; the same term works). Let
```
t = c_{2,0}( d₁( c_{1,0} d₂(x, y),  c_{1,1} d₂(z, w) ) ).
```

- **t is a normal form.** The head c_{2,0} meets d₁, not d₂. The arguments of d₁ are c_{1,i} of *different* terms. So t is a normal form with variables x, y, z, w. Since T(4) is the set of normal forms, t depends on y in the free model: t ≠ t[y := y′].
- **No Z^K model sees y or w, for any K.**
  - d₁(c_{1,0}p₀, c_{1,1}p₁) at m ∈ ι_{1,i}K is p_i(m).
  - So t(k) = p_i(ι_{2,0}k), with i such that ι_{2,0}k ∈ ι_{1,i}K.
  - Since p₀(ι_{2,0}k) = x(k) and p₁(ι_{2,0}k) = z(k), t reads only x and z.

  The script checks this on one K: ℕ, with d₁ split by parity and d₂ by k mod 4 ∈ {0,1} versus {2,3}. So these models do **not** separate normal forms. The case split in Step 2 is the reason: it covers "a top d" and "no d at all", but not a c over a different d.
- **The corollary is false too.** Identify z := x and w := y. The inner d₁ contracts, then c_{2,0} d₂(x, y) → x. So identifying variables makes t independent of y, although t depended on y.

## 3. Step 3's equaliser fails

Work in the part over x_s, with A connected. Take two maps (4, t) ⇉ ({a, b}, a):
- f = (x, y, z, w ↦ a, b, a, b), with f_* t = a;
- g = everything ↦ a, with g_* t = a.

Both are checked by the script. They differ at y. An equalising h : (k, r) → (4, t) needs h_* r = t. Renaming never adds variables, so h hits y, and f h ≠ g h. So **the index category over x_s is not cofiltered**, and Step 3 gives no filtered colimit.

It is also not repaired by passing to the terms all of whose variables are visible. No such term maps to (4, t), because renaming preserves what is read. So the phantom objects are part of the colimit.

**Whether the colimit is still an n-type is open.** The diagram now has coequaliser-shaped gluings, A² ⇉ A⁴ by (a, b) ↦ (a, b, a, b) and (a, b) ↦ (a, a, a, a). Gluings of this shape are what makes free groups on spaces untruncated, but nothing here shows that they do so in this case.

## 4. What the argument does prove

**With one `inv` operation d of any arity, the proof is correct.**
- Normal forms are d-trees with c-words of variables at the leaves, with no subtree d(c₁p, …, c_rp). There is no c over d.
- Both bullets of Step 2 then cover every case, and Z^K for K ≅ r × K separates normal forms by minimal trees.
- Step 3 and Step 4 follow.

**Script results.** On normal forms of depth ≤ 2 in three variables (342 for d₁ alone, 2271 for d₁, d₂, 160548 for d₁, d₃), renamings lose no variables and there are no collisions. The counterexample above has depth 4. So shallow enumeration misses it, and the script is not evidence for the general case.

## 5. Owners

1. **Repair or refute** (T-init) for two or more `inv` operations of arity ≥ 2.
   - Author: "Verify coherence for homwise Steiner diagrams".
   - Suggested route: compute L(A) as |T(A_•)| levelwise, using sifted colimits, and test A = S¹ at n = 1 on the component of x.
   - Under standard 12 this becomes an outbox prompt if it does not progress. The general form: for a finitary theory of equivalences X^{r_j} ≃ X in spaces, does the free model functor preserve n-types?
2. **Ledger S82.** Until item 1 is settled, (T-init) at such Δ is unproved. The single-operation case is proved.
