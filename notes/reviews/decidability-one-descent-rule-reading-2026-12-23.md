# Reading: §4.6 of `decidability-new-kernel.md` (descent as one rule)

*2026-12-23, by the thread that keeps the open-issues list, at the coordinator's request. The author is "Check kernel derivations and decidability". Read against sheet §7 on main after PR 3424. By hand, argument level.*

**Verdict: right.** (effective) is checked without search and its type is unique. One sentence was wrong and is corrected, and one definite term was only described and is now written out.

## What I checked

- *The arity.* Each entry is an ordinary type: a Fib telescope, a map with its cell over A, and at ≡ an element of Inv(h). The index ∼ is displayed, so the row is not guessed from S. ✓
- *The type.* Its fibration part is the telescope Fib(S) at the fixed pair (G_∼(h), q). Its other two parts are Inv of two definite maps. Substitution into them is ordinary substitution. ✓
- *The clause "the arrows e → h(e) are lifts" is gone from the rule.* Its derivation (`descent-one-rule.md` §2) is a term, so the checker never needs it. ✓
- *Dependencies.* The entry j of Fib is Inv(P), and P contains the cell σ that the sheet describes as "a coherence, then t ◃ c". So this verdict uses the fixed formula of P11, and the fixed contraction of P13. §4.6 does not say so. Neither is new.

## What was wrong

§4.6 said that m₀ is "a projection of a ∀-term followed by a leg of a μ-term". It is a **lift into** the ∀-term followed by the leg. The projection goes the other way. The verdict does not change, since a lift is as definite as a projection.

## What was only described

The sheet says that β₀ and β₁ are "the cells of q at m₀ and i₁". For the type to be one expression, these must be one fixed composite each. They are, as follows (f ; g is f first).
```
r    : A ⊗ I → A              the projection,  u_k : ι_k ; r ≡ 1_A   its unit cell at the point k of I
D    := ∀(z : W → A ⊗ I,  e : W → E₀,  i : z ; r ≡ e ; p₀)
s_k  := ⟨p₀ ; ι_k,  1,  p₀ ▹ u_k moved by the coherence of units and associativity⟩ : E₀ → D        k = 0, 1
G    := μ(X;  d : D → X,  i₁ : E₁ → X,  g : s₁ ; d ≡ h ; i₁)
q    := the lift of (π_z,  p₁ ; ι₁,  g_q),     g_q : s₁ ; π_z  ≡  p₀ ; ι₁  ≡  h ; p₁ ; ι₁
m₀   := s₀ ; d
β₀   : m₀ ; q  ≡  s₀ ; π_z  ≡  p₀ ; ι₀          the cell of the lift q at d, then the cell of the lift s₀ at z
β₁   : i₁ ; q  ≡  p₁ ; ι₁                       the cell of the lift q at i₁
```
The second step of g_q is the cell of h over A. At ≡ the maps are the two legs, and β is the cell of the lift q at each. No step chooses anything.
