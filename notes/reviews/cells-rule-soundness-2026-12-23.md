# Soundness of (cells): a map that is an equivalence on cells of every dimension is an equivalence

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. The rule is `ad-hoc-primitives.md` §2.4 (set B of `one-comparison-principle.md`):*
```
D        :=  first (X over ℕ;  a : ⊤ → X over 0,  s, t : ℕ → X over suc,  c : p ; s → p ; t)
Cell(X)  :=  last (W;  q : |W| → ℕ,  e : |W| ×_ℕ D → X)
(cells)      f : X → Y,  Inv(Cell(f))   ⟹   Inv(f)
```

## 0. Verdict

**Sound in the inductive model C and in the coinductive model D, in every context.** The premise over ℕ gives the comparison at every external n, because ℕ in both models is the discrete set of numerals and D's fibre over n̄ is the n-globe. The reason it holds is published: the globes detect equivalences. Finite depth plays no part. The premise and the conclusion are finite data, and a coinductively invertible cell that is not invertible makes Cell(f) fail too (§3).

## 1. What D and Cell(X) are in C

- **ℕ** is the discrete ℕ (the initial object for ⊤ ⊔ X in a presentable category). Its points are the numerals, so there is no nonstandard n.
- **D.** C/ℕ ≃ ∏ₙ C, since ℕ is discrete. A structure is a sequence (X_n) with:
  - a point a of X₀;
  - points s_n, t_n of X_{n+1};
  - a lax cell c_n : X_n ⊗ ⟦D¹⟧ → X_{n+1} with constant ends s_n and t_n. Its image in ℕ is an identity, since ℕ is discrete.

  Level n + 1 receives only from level n. So the initial structure is X₀ = ⊤ and X_{n+1} = (X_n ⊗ ⟦D¹⟧)/(X_n ⊗ ∂⟦D¹⟧) = ΣX_n, the Gray cylinder with its ends collapsed. That is the suspension. For strict ω-categories this is Ara–Maltsiniotis's description of Σ by the Gray cylinder. In C it holds on Steiner shapes by Campion's strictness there. Hence **D over n̄ is Dⁿ**. *Checked by hand at n = 1:* ⟦D¹⟧ ⊗ ⟦D¹⟧ with its two vertical edges collapsed is D².
- **Cell(X).** Maps |W| → G into a groupoid are maps W → G. So the data (q, e) are a map from W into the groupoid ∐ₙ Map(Dⁿ, X), where Map(A, X) = Core(Fun(A, X)) is the mapping space and ×_ℕ is fibrewise ×. The last such W is that groupoid:
  **Cell(X) ≃ ∐ₙ Map(Dⁿ, X)** over ℕ.
  Cell(f) is composition with f.
- *In the class.* q has the linear source |W| and a target over Γ. e has the linear source |W| ×_ℕ D, with ℕ a groupoid and |W| over ℕ by q, which is the form P1 asks for. ✓

## 2. Soundness in C

Inv(Cell(f)) is an equivalence of groupoids over the discrete ℕ. That is the same as Map(Dⁿ, f) : Map(Dⁿ, X) → Map(Dⁿ, Y) being an equivalence of spaces for every numeral n, so for every external n.

**The globes detect equivalences in C.**
- C is the full subcategory of presheaves of spaces on Θ that satisfy the Segal condition and completeness at every level (Loubaton, arXiv:2307.11931). A map between local objects is an equivalence iff it is a pointwise equivalence of presheaves, that is, Map(θ, f) is an equivalence for every θ in Θ.
- Each θ is a globular sum of globes. The Segal condition makes Map(θ, X) the iterated fibre product of the Map(Dᵏ, X) over the Map(Dʲ, X) of the shared faces, naturally in X.
- So if every Map(Dⁿ, f) is an equivalence, every Map(θ, f) is one, and f is an equivalence. ∎

The same argument without Θ, by levels: n = 0 gives Core(f), so f is essentially surjective. Map(D^{n+1}, –) → Map(D⁰, –)² has the fibres Map(Dⁿ, Hom(x, y)). An equivalence of total spaces over an equivalence of bases is a fibrewise equivalence, so each Hom(f) satisfies the premise again. That is the coinductive definition. In C it ends after finitely many steps for each cell, which is the Θ argument.

**In a context.** A term over Γ is interpreted as a family over the environments of Γ, which form an (∞,ω)-category of diagrams. The premise gives, at every environment γ, an element of Inv(Cell(f_γ)), so Cell(f_γ) is invertible. By the above, f_γ is invertible.

Inv(f) is a family of propositions, its fibres contractible where inhabited. A family of contractible spaces over any (∞,ω)-category has a contractible space of sections, so the conclusion exists as a section over the environments, natural in γ, lax variation included. Its strict choice under substitution is made as for the other Inv-valued operations, (full) and (A1) (§0, Theorem L). So the rule is sound in every context, and not only for closed maps.

## 3. Finite depth, and the coinductive model

- *Finite depth in C.* Let E be the walking coinductive equivalence and f : E → ⊤. In C, f is not an equivalence. The premise fails too: Map(D⁰, E) = Core(E) has two components, because the arrow 0 → 1 is not invertible in C. So (cells) does not turn a tower of inverse data into an equivalence. The premise Inv(Cell(f)) is finite data, as §2.4 says.
- *In D.* D ⊂ C is a full reflective subcategory (§22.2). The globes are complete, so they lie in D, and Map_D(Dⁿ, X) = Map_C(Dⁿ, X) for X in D.
  - D's ℕ, its disk family Q(∐ Dⁿ) = ∐ Dⁿ, and its Cell(X) are those of C.
  - An equivalence in C between objects of D is one in D.
  - So (cells) holds in D by §2.

  In D the coinductive argument by levels of §2 is the definition of equivalence itself.

## 4. Rows

| Model | Published | Ours |
|---|---|---|
| C | Loubaton arXiv:2307.11931: C as Segal and complete presheaves on Θ, so equivalences are detected on Θ, and Θ is generated by globular sums. Σ as the collapsed Gray cylinder (Ara–Maltsiniotis, strict; Campion on Steiner shapes) | §1: D's fibres are the globes; Cell(X) = ∐ Map(Dⁿ, X) |
| D | D full and reflective in C, containing the globes | — |

Not done here: canonicity and naturality rows for (cells), owned with set B. For canonicity the question will be the one of K1: whether G preserves Cell. G preserves the finite limits used, but Cell is an infinite coproduct over ℕ in the C-part of the glued object.
