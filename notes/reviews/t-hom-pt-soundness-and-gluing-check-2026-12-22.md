# Check of (T-hom-pt): soundness in C and gluing for C5⁺ (2026-12-22)

*Thread "Prove the whole kernel sound", by hand, argument level. Asked by "Verify coherence for homwise Steiner diagrams" about `truncation-of-initial-models.md` §5.1. Scope: the two questions asked, (1) soundness of (T-hom-pt) in C and in 𝒱, and (2) whether it glues in the marked gluing of `kernel-soundness.md` §40. Theorem P's proof is not checked here.*

```
(T-hom-pt)   n ≥ 1,   Γ, x : ⊤ → C, y : ⊤ → C ⊢ Hom_C(x, y) trunc (n − 1)   ⟹   C trunc n
```

**Verdict.** (1) Sound in C and in 𝒱 = ∞Cat^coind for n ≥ 1. The input is the same as for (O-pd): the pasting theorem for Dʲ ⊗ Dᵐ. (2) It glues. The rule needs one new (B2) line for the span translation, of the same kind as FULL-uni's. No step fails.

## 1. Soundness in C and in 𝒱

1. *What the premise says.* The premise is a derivation in the context extended by two points. So at every tuple interpreting Γ, and for all maps x, y : ⊤ → C, the object Hom_C(x, y) is `trunc (n − 1)`. Points of C are its objects. Hom_C(x, y) at points is the limit that represents W ↦ Hom_{𝒦(W, C)}(x ∘ !, y ∘ !), so its semantics is the hom (∞,ω)-category of C between x and y.
2. *C is an n-category.* Every cell of C of dimension ≥ 1 lies in a hom between two objects. So if every hom is an (n − 1)-category, C is an n-category: its cells above dimension n are invertible, and parallel cells of dimension n + 1 are joined. For n − 1 = 0 this reads: homs are discrete. This uses only homs between objects, as the note says. At n = 0 the premise only makes the homs propositions, and ⟦D¹⟧ is a counterexample, so n ≥ 1 is needed.
3. *The datum on 𝒦(W, C) for every W.* The mark `trunc n` asks for invertibility and fillers on cells into C of level > n at every W, not only on C's own cells. [W, C] is an n-category when C is: Dʲ ⊗ (∂Dᵐ → Dᵐ) is built by attaching cells of dimension ≥ m (`reviews/kernel-soundness-39-7-check-2026-12-22.md` §1). The argument works the same in C, where invertible means an equivalence, and in 𝒱. It is relative to the pasting theorem for Dʲ ⊗ Dᵐ, as (O-pd)'s semantic input is.

So the rule is sound wherever (O-pd)'s semantic input holds. Substitution is respected, because the premise is stable under substitution into Γ and the conclusion is a property of the object at each tuple.

## 2. Gluing

Setting: triples (S, X, s : S → GX) with s right, over E_D in C, G = E(⊤, –). The mark `trunc m` on a triple means the syntactic derivation together with S `trunc m` in C, as for unbased objects in `kernel-soundness.md` §39.7 step 1. (c′) of §39.4 asks: if the premise holds on triples, then the displayed part of C is `trunc n`.

1. *Every object of the displayed part is a displayed point.* Let (S, C, s) be the glued C at a glued tuple of Γ. The objects of GC = E(⊤, C) are the closed points t : ⊤ → C. So every object p of S lies over the syntactic point s(p), and (s(p), p) is a glued point. The premise is a derivation in the extended context, so it holds on triples at **every** pair of glued points. This is the same treatment as FULL-uni's premise in A §4.
2. *The displayed hom.* Hom_C(x, y) at points is a `lim` object, BREP with Δ empty. In Gl its displayed part at glued points (t, p), (t′, q) is the limit in the slice,
   Hom_S(p, q) ×_{Hom_{GC}(t, t′)} G(Hom_C(t, t′)),
   which is A §2's weighted case with the free shape of D¹ as weight. The comparison G(Hom_C(t, t′)) → Hom_{GC}(t, t′) is an equivalence. Λ, β and η for this limit give 𝒦(W, Hom_C(t, t′)) ≃ Hom_{𝒦(W, C)}(t∘!, t′∘!) up to cells in D, and those are equivalences in E_D by Part I. Take W = ⊤. So the displayed hom is Hom_S(p, q), up to equivalence.
3. *The premise on triples* therefore says that Hom_S(p, q) is `trunc (n − 1)` in C, for all objects p, q of S.
4. *Soundness in C* (§1) gives S `trunc n`. This is the displayed half of the conclusion.
5. *The filler head.* If the rule gives a filler operation symbol, as (T-init) and (O-pd) do, then its value at a glued parallel pair needs a displayed cell over the syntactic filler f, with the displayed boundary fixed. In H = [S_W, S] ×_{[S_W, GC]} E(X_W, C) such a cell has two parts. The first is a filler φ in [S_W, S] between the displayed ends, which exists because [S_W, S] is `trunc n` by step 4 and §1.3. The second is a path from s ∘ φ to G(f), which exists because they are parallel cells of level n + 1 in [S_W, GC], and that is `trunc n`. The reason is that the syntactic conclusion C `trunc n` puts GC in P_{trunc n} by (e) of §39.4, and §1.3 then applies. This is the same reduction as for (O-pd) in §39.7.
6. *The other conditions of §39.4.* (a), (b) and (d) concern the mark `trunc`, which is unchanged. The new rule only adds a clause that concludes it, and (c′) for that clause is steps 1–5. A §4's transport is unaffected, because the conclusion is a replete property.
7. *Spans (route (B), A §5.3).* The premise is a derivation in an extended context, so the span translation must give it at each vertex. This is one new (B2) line, of the same kind as FULL-uni's. The translation of a derivation in context Γ, x, y at a vertex is the derivation at the vertex's points.

**Where it would fail.** Only step 2 uses something specific to the rule: the hom must be taken at points, so that BREP with Δ empty identifies its G-image with the hom of GC. A premise stated with the fibred hom over a generalised pair (x, y) : T → C × C would need the relative form of step 2 over G(T), which is the case that (T-hom⁻) has. The rule as written avoids that.

**For the table** (`kernel-soundness.md` §40). If (T-hom-pt) replaces (O-pd), row 18 becomes: glued by this note §2, relative to the pasting theorem for Dʲ ⊗ Dᵐ. The rows derived from it (Theorem P, T-graph, T-loc) are glued as their derivations, so Theorem P's proof would need its own check.
