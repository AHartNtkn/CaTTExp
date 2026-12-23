# Check of `ind-without-marks.md` (the induction rule for t ≡ u, S101)

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. Read against `kernel-without-marks.md` §1.1 (revised) and `rocq/CylinderMoves.v` as on main.*

**Verdict: the rules hold. The proof of Proposition 3 does not, and its headline says too much. A corrected model is in §3. Four smaller points are in §§1, 2, 4.**

| Claim | Verdict |
|---|---|
| One inverse is enough in (inv) (Prop. 2) | **holds** |
| Substitution needs no side condition (§1.3) | **holds**, with one condition on certificates to keep (I1) |
| Variables that depend on b, c (Prop. 1) | **holds** on paper; `ind_in` is not on main yet (I2) |
| One entry is enough (§2) | **holds** |
| \|·\| is derived (§3.1) | **holds**; name the gap for multimaps (I3) |
| refl cannot be derived (§3.2) | **not quite** (I4). Keep the rule |
| A may be ⋆ | harmless and useless (I5) |
| (coh≡) needed in every dimension (Prop. 3) | conclusion "no bound is enough" **holds, by another model**. "Every dimension" is false as each single dimension (I6, I7) |
| (coh≡) can go at types over ≡ | **holds** |

## 1. One inverse (Prop. 2)

Two inverses to one: s ≡ s ; 1 ≡ s ; (t ; s′) ≡ (s ; t) ; s′ ≡ 1 ; s′ ≡ s′. The steps are unit and associativity cells (witness `coh`) and whiskered ≡-cells (ind). None uses (inv), so there is no circle. Then t ; s ≡ t ; s′ ≡ 1. The derived rule has the same comparison |path| ≡ t, because t is the same.
- Two paths from the same (t, s) with different l, r both have coercion ≡ t, so `co_lift` joins them.
- `Inv_prop` uses the rule with two inverses, which is available as derived.
- A single inverse is not a property. So as a *hypothesis* the two-sided form is still the one to declare, as `kernel-without-marks.md` §1.1 says.

## 2. Substitution, and variables after the entry

- Only A is under the binder, a and B are over Γ, and nothing in the premises asks for the absence of something. So [σ] commutes with ind and comp on the nose. The two places where ind is restricted are stable too. Types of coherences are over their own context. A substitution for Γ brings no sort of Δ into a BREP body.
- **I1.** One condition stays, and belongs to certificates: ind counts as complete, so no instance of a certificate that is being defined occurs in A, d, c₀, or the evidence of a marked entry. It is stable. §1.1 should say it.
- **I1′.** "The opacity bit is no longer needed" and "nothing is asked of formers inside A" drop a condition that the present kernel has: there no part of A that depends on b or c may be a gap mark. With ≡ the gap marks are data, *except* the label `mix` on the diagram of A\ᵐC. A motive that mentions A(b)\ᵐC(b), or [⟦D¹⟧, E(b)]^♮, is accepted by (ind) and refused by (CYL-ind). Semantically it is an instance of (Core) for a labelled diagram: the marked cones are replete, so I expect no problem, but the soundness row has to say it. It also matters for conservativity (`kernel-without-marks-conservativity-check-2026-12-23.md`, C1).
- **Proposition 1.** The proof is right. θ⁻ is a fixed parameter, the motive depends on (b, c) alone, and the last move, along shift_c(θ⁻) ≡ θ, uses §2. §2 does not use Proposition 1 (`ext_bind` has no motive with a function), so the order is sound. For Θ with a fibration structure on an entry, the last move is along an entry whose two ends carry their own evidence, which is the clause on marked entries. This answers §6 item 4.
- **I2.** `ind_in`, `ind_in_kappa`, `ind_snd` are cited as Rocq names. On main, `CylinderMoves.v` does not have them. Say "in a pull request" until they are there.

## 3. (coh≡) in every dimension

### 3.1 What is wrong with the proof

The model of the note reads *all* cells above dimension 1 as paths. Then it has no value for the operation case. Take four composable arrows and a 3-cell Φ : α → α′ in the last place. Let t be ∂⁻ with one side of the pentagon composed on, and u be ∂⁺ with the other side. Then ⟦t⟧ = ∂⁻ and ⟦u⟧ = ∂⁺, so CaTT's operation case gives a 3-cell t → u. At Φ = 1 a path t = u would make the two sides of the pentagon equal, but they differ by 2. The same goes for the coherence-case *arrows*, which §3.1 of the note keeps in every dimension. So the model does not interpret the core with either set of rules. This is what §6 item 3 asked about.

### 3.2 A model that works

> **Proposition 3′ [argued].** For every m ≥ 1 there is a model of ≡, refl, (ind), all of CaTT's (coh) with values in arrows, in both cases and every dimension, (path) from inverse data, and (path) with the witness `coh` for cells of dimension ≤ m + 1, in which some coherence of dimension m + 2 is not invertible.

*Construction, m = 1.* K := K(ℤ, 2), and Hom(p, q) := ℕ × (p = q) as in the note, with ≡ the identity type everywhere. For 1-cells, t → u is t = u. **From dimension 3 on, put**

    (x → y) := { k ∈ ℕ | k = 0 implies x = y }.

- *These are sets with decidable equality.* The 2-cells between two 1-cells are empty or a ℤ-torsor, and above that everything is a subset of ℕ.
- *Dimension 2.* Contract the 2-variables, which are paths. The two sides are then words in 1-cells with the same strict image, and a path is chosen for them: the usual one, multiplied by ω for the associator.
- *Dimension n ≥ 3.* The value of coh_{Δ, t→u} is Σ k_x + [t ≠ u], where x runs over the variables of Δ of dimension n, and [t ≠ u] is 1 if the values of t and u differ and 0 if not. It is 0 only if t = u, so it is always a cell t → u. In the coherence case there is no such x.
- *(path) from inverse data.* s ; t has value k_s + k_t + […]. If s ; t ≡ 1, this is 0, so k_t = 0 and t comes from a path. |c| is the transport of 1_a, whose value is 0. So |path(t)| ≡ t.
- *The witness `coh` in dimension 2* holds since 2-cells are paths.
- *The pentagon at (1,1,1,1)* is an arrow with k = 1, because the sides differ by δω = 2. It is not invertible, and the two sides are not ≡.

For general m use K(ℤ, m + 1), paths up to dimension m + 1, the sets above from dimension m + 2 on, and a cochain ω of degree m + 2 on ℕ, zero when an argument is 0, that is not a cocycle. For even m the choice ω(1, …, 1) = 1 is not enough, since the two outer terms cancel at (1, …, 1). Take ω(2, 1, …, 1) = 1 there. ∎

So **no bound on the dimension of the witness `coh` is enough,** as the note says, and the pentagon is a good example.

### 3.3 But no single dimension is needed

**I7.** With the arrows of the coherence case kept, the witness in dimension n + 1 gives it in dimension n. Let κ : t → u be a coherence of the coherence case, κʳ : u → t the reversed one. κʳ ; κ → 1_u and κ ; κʳ → 1_t are again in the coherence case. With their `coh` witnesses, κ has inverse data (κʳ; l, r), so path(κ; data) exists. So `coh` could be restricted to dimensions above any N. What is needed is that it is there in arbitrarily high dimensions. The heading "needed in every dimension", and the row "No" in §0, should say: *no bound is enough; the rule is wanted in all dimensions because it is uniform, and not because each is independent.* The model of 3.2 agrees with this: there `coh` fails in every dimension ≥ m + 2.

### 3.4 At types over ≡

Right. For p, q : a ≡ b, |p| ≡ |q| gives p ≡ q by `co_lift`, and the same holds one level up, since p ≡ q → |p| ≡ |q| is an equivalence (`co_lift_full`). So every comparison of ≡-cells reduces to arrows, in every dimension.

## 4. The basic rules

- **I3.** For multimaps, |c| := ind(a → b; 1_a; b, c) has to name the gap in which a → b and 1_a are read. Every gap is allowed.
- **I4.** *refl.* An ind at a motive that does not mention c needs no refl in its statement. For p : t ≡ u take the constant motive (t ≡ u) with base p over some entry that has a refl, and get X with comp : X ≡ p. Now use ind at B := (t ≡ u), a := X, motive b ≡ p, base comp, end (p, comp). This gives an element of p ≡ p. So an element of p ≡ p is derivable at types over ≡. It does not replace the rule: (ind) at a motive that mentions c needs a canonical refl_a in its premise, and stating the rule in two steps for this would be worse. **Keep refl at every type.** The claim "refl has to be a rule" should say "to state (ind)".
- **I5.** *A = ⋆.* The motive ⋆ is constant, so ind(⋆; F; b, c) can be replaced by F, and comp by refl_F. This replacement commutes with substitution. So allowing ⋆ adds nothing, against P9 and the open item in `kernel-without-marks.md` §1.1, and excluding it loses nothing. **Exclude it.** The same holds for a multimap type whose inputs depend on (b, c): compose d with the moved inputs and output. *(The author reached the same conclusion while this check was written: PR 2622, `canonicity-without-marks.md` Prop. 4.)*
- *§6 item 1.* With arrow coherences kept, the only types of coherences in the spec that would need an element of ≡ are those with a projection of an invertible cell, which the present exception allows and which no use has. A type that mentions the inverse data of a pure κ can be served too: the data is a contractible telescope with the point (κʳ, coherences), the type at that point is pure, and the cell moves along the contraction.
- *`path` with the witness `coh`* is decidable and stable under substitution, since it reads the head and the side condition over Δ only.

## 5. For the encoding

Encode refl at every type, ind at cell types (not ⋆), comp and path° as formers, and one witness `coh` with no bound on the dimension. (inv) can take one inverse or two. Nothing in this check changes the rules.
