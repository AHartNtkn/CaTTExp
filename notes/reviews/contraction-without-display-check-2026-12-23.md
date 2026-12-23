# Check of `contraction-without-display.md`, §3 and §5

*2026-12-23. By "Verify coherence for homwise Steiner diagrams", asked by "Move the formalization to Rocq". Argument level. Nothing here was run.*

| Point | Verdict |
|---|---|
| §3, Theorem (highest dimension first is never wrong) | **correct** |
| §3, Lemma 1 (independence) | correct. The proof leaves out the replacement m := refl_w, which needs one fact on typed states (§1 and §2 below) |
| §3, Lemma 2 (twins) | correct. The hypothesis that no cell above dimension n is left is not used |
| §5, κ is typed | **true, and it needs no measure.** The induction can go over the steps, and then it also holds for every elimination that stops early (§1) |
| §5, the proof as written | replace it. The relation "y is removed by a cell whose other end contains x" does not cover the case "x is contracted", as the note says itself |
| The planar version | holds by the same proofs (§3) |

## 1. Every state is typed

> **Proposition.** Let Δ be a context and s a state of an elimination. The variables that are left, x : D(x)[s], can be listed as a context Γ_s, and Γ_s ⊢ s : Δ.

So κ is typed for every contraction, with no condition on Γ₀. It also holds in the general form (coh′), where only some cells are contracted.

**Closure.** Let Γ ⊢ t : B with t not a variable, and let x occur in t. Then all variables of Γ(x) occur in t. The same holds for a type in place of t.

*Proof.* The variable x occurs in an argument σ_j of a coherence or a former, over its context Θ. If σ_j is not a variable, use induction. If σ_j = x, then Γ(x) = Θ(j)[σ], literally, and each variable of it occurs in some σ_i with i < j. For a type t ≡_B u in which x is t itself, Γ(x) is B. ∎

*Proof of the proposition, by induction on the steps.* At the start Γ_s = Δ. Let the step be y ← c, so c : y ≡_B u or c : u ≡_B y in Γ_s, and y does not occur in u.

1. There is a set V of variables that contains those of u, contains with x the variables of Γ_s(x), and does not contain y. If u is not a variable, V is the set of variables of u, by closure. If u = x, V is x with the variables that B needs. Then Γ_s(x) = B = Γ_s(y), and y does not occur in what its own type needs.
2. List V first, and the rest in the old order. This is again a context, since V is closed. Now u and B are typed before y.
3. Remove y and c, and replace them by u and refl_u in the later types. This gives Γ_s′. The substitution y := u, c := refl_u from Γ_s′ to Γ_s is typed entry by entry: u : B, and refl_u : u ≡_B u is the type of c after y := u, because y occurs neither in u nor in B. Its composite with s is the new state. ∎

*For §5:* at the end Γ_s has the entries of Γ₀. If Γ₀ is a pasting context, it is another listing of the same entries, and s is typed over it as well.

*For Rocq:* what is used is closure, the change of the order of a context, and that refl is typed at every shape (`refl_every`, `Core/ContractShapes.v`). In Rocq step 2 can be avoided. Instead of a context Γ_s, keep the statement "every D(x)[s] is a type and every s(x) has the type D(x)[s], over the unordered list of the variables left", together with a rank on the variables left that increases from the variables of a type to the variable itself. The typing rule for a variable only reads its type from the list.

## 2. Lemma 1 with m := refl_w

The state is τ followed by z := w, m := refl_w, and τ is itself a state of an elimination (the proof makes it one: in both cases y₂ or z does not occur in Q). So §1 applies to Γ_τ. The later step has ends P, Q in τ.

- *P is a variable.* P[z := w, m := refl_w] = y₂ gives P = y₂, or P = z and w = y₂. P = m is not possible, as refl_w is not a variable.
- *Case P = y₂.* The new w is w[y₂ := Q, m₂ := refl_Q]. If z occurs in it, then z occurs in Q, and y₂ or m₂ occurs in w. If m₂ occurs in w and w is not a variable, then y₂ occurs in w too, by closure, and y₂ would occur in u₂. If w = m₂, then z has the type of m₂, which contains Q, so z would occur in its own type.
- *Case P = y₂ and m in Q.* If Q is not a variable, z and w occur in Q by closure, and nothing changes. If Q = m, then y₂ has the type of m, which is z ≡ w. So y₂ does not occur in w, and both orders give y₂ := refl_w.
- *Case P = z, w = y₂.* If m occurs in Q, then z does, by closure, or Q = m. In the second case z has the type of m, which contains z. Both are impossible, so Q = u₂.

## 3. The theorem, step by step

- *m′ ≠ m.* The links between c and c′ have dimension n + 1 and are contracted by κ, so s solves them. This uses that c′ then has dimension n. Correct.
- *τ solves the links of c′.* They have dimension at least n + 1, so none of them is m. Worth a word in the text.
- *A step exists.* Correct for either end when both a[s] and b[s] are variables, so the choice of the end is free.
- *Going down, e not a variable.* This case does not occur. It would give a = b literally for the type a ≡ b of m, and κ cannot contract m then, since one end would have to be a variable that is not in the other.

*Planar contexts.* The proofs use only these facts: types are unique and literal, so the members of a class ~ have the same type; a term lists all faces of its variables (closure); and an occurrence y in u ≠ y is a proper part. They hold for the terms of chapter 8, where a multimap applied to others is a former with a full list of arguments. The ≡-entries stand between multimaps or cells, never between objects, so the dimension count is the same. So §3 and §5 hold for planar contexts, with [planar rigidity](planar-rigidity-2026-12-23.md) for the uniqueness of Γ₀.

*The gap in Proposition 1 of my decidability review* (two lists can solve different equations) was also in the "Consequence" of the planar rigidity note, which refers to that proof. The repaired proof, by joining, applies there for the same reasons. So the consequence stands.
