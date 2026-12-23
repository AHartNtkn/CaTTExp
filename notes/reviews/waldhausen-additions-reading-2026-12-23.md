# Reading: Corollary 10a and Lemma N of `k-theory-additivity.md` (2026-12-23)

*Thread "Check the strict inner interchange proof", at the coordinator's request. These are the parts that the reader of §4a added (`waldhausen-additivity-check-2026-12-23.md`, PR 3807), so they needed another reader. I wrote the rest of §4a. Argument level.*

## Verdict

| Text | Result |
|---|---|
| Hypotheses of Theorem 13 (W-3, W-4) and their consequences | **right.** Both were missing from my version |
| Corollary 10a | **holds** |
| Lemma N | **holds**, with one line added at n = 0 (N-1) |

## 1. Theorem 13

- x → T(f) is in W if f is: x → T(f) → y is f, and p is in W. ✓
- (x → y) → (x′ → y) is a cofibration at each place, as it is the identity at y. So T(x → y) → T(x′ → y) is one, by exactness and the definition of cofibrations of E(C). ✓
- *In S_m C.* x_j ∪_{x_i} T_i → (x_j ∨ y_j) ∪_{x_i ∨ y_i} T_i is the push-out of y_i ↣ y_j along y_i → T_i → x_j ∪_{x_i} T_i. ✓ Exactness for the cofibration f_i → f_j gives the other half. ✓ T(f) is in S_m C, since T is exact: its quotients are the T(f_{ij}). ✓
- T(f) := y, if all arrows are cofibrations: x ∨ y → y is a cofibration, and p is the identity. ✓

## 2. Corollary 10a

- *C(k) is as in the setting.* A push-out of chains at each place has its arrows in W by the gluing axiom, and it is the push-out in C(k), since the arrows of C(k) are all natural maps. 0 → c is a cofibration at each place. ✓
- *S_n C(k).* An object is a chain of k arrows of S_n C. The arrows at the quotients a_{jk} are in W as soon as those on the first row are, by the gluing axiom for a_{ik} ↢ a_{ij} → 0. So "in W at each place" is right and asks nothing more. ✓ The same for E(C(k)).
- *Natural in k.* The faces compose arrows of W, so closure under composition is what is needed. The equivalence of Theorem 10 is (s, q), which is natural. ✓

## 3. Lemma N

- *The pullbacks exist:* w_{aa} → x_{aa} is vertical, so step 1 of Theorem 1b applies to w_{aa} ×_{x_{aa}} x_{ab}. The result is vertical over x_{ab}, and x_{ab} → x_{bb} is vertical, so w_{bb} → x_{bb} is vertical again. ✓
- *Determined by vertex 0:* w_{0a} ×_{x_{aa}} x_{ab} = w₀₀ ×_{x₀₀} x_{0a} ×_{x_{aa}} x_{ab} = w₀₀ ×_{x₀₀} x_{0b}, by the cartesian square of x at 0 ≤ a = a ≤ b. ✓
- *The variable z:* z enters only through w₀₀ → z₀, and transport along z₀ → z_b is composition. ✓
- *Segal and n = 1.* ✓ For n = 1 an element of D₁ is a span with vertical second leg, which is an arrow of L_S.
- **N-1.** At n = 0, D₀ is Core(M), and the nerve of N is Core(L_S). L_S is defined with its objects only merely among the x, so this needs a line: L_S → L is monic, and so is g : Core(M) → Core(L) (step 5 of Theorem 1b). So j : Core(M) → Core(L_S) is monic, and it merely hits every object, so it is an equivalence. Written in.
- For T = Δ × [1] this gives naturality for the functors between the B_n, which Lemma 9 uses. ✓

Nothing is left from this reading.
