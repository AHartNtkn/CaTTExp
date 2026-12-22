# Independent check of (G-abs), abstraction over the points of a groupoid (truncation-from-homs §8.4)

2026-12-22, thread "Check kernel derivations and research answers". By hand, at argument level, against spec §3.3 (marks judged at each instantiation; (INV-pt); (GLB); (GRPD-intro-rel)), §9.2 (FIB-tr), DESC, LOC, and §8.4 of `truncation-from-homs.md`.

## The rule as I read it

```
(G-abs)   Γ ⊢ G grpd_1,   Γ ⊢ Y → G,   Γ ⊢ P → Y,      G, Y, P not mentioning g
          Γ, g : ⊤ → G ⊢ t_g : a section of P_g → Y_g        (P_g, Y_g the pullbacks along g)
          ⟹  Γ ⊢ abs(t) : a section of P → Y,   and   Γ, g ⊢ β_t : abs(t)|_{Y_g} ⇒ t_g,  inv
```

## Verdict

**(G-abs) is sound and collapses nothing that I could find. With S64(b′)(ii) it gives (T-hom-pt) finitely, so it could replace that rule.** Before it is adopted, three repairs are needed. A fourth item is a precondition on the kernel's semantics.
- **R1, LIFT form.** As written, abs(t) and β_t are chosen cells with a β-law and no η-law. That is the "primitive inverse with no law" shape. It breaks surface conservativity (spec §6.8, "Why η is not a primitive"), and it leaves two abstractions of one family unjoined (the r7 reading §6).
  - State instead: **LIFT** (ch. 7 §7.1) for the restriction R : Sect(P → Y) → Sect_{Γ,g}(P_g → Y_g), s ↦ s|_{Y_g}. abs(t) is then the LIFT₀ filler, β_t its comparison, and LIFT₁ gives uniqueness. This is the same move as (FIB-tr) in lift form.
- **R2, the side condition.** G, Y and P must not mention g, as in (INV-pt). Without it P_g is ill-typed.
- **R3, the second use in Proposition Q.** The object of invertible cells s(a(x)) ≃ x must be taken in the *marked* cotensor [D¹, X]^♮ restricted to `inv` points, and the result read through (INV-pt).
  - With the lax Inv(X) = Full([D¹, X]; inv), a section is a lax cell whose components are invertible. That is not an `inv` cell: the Inv(Y) square of spec §6.8 is a counterexample.
- **The precondition.** Point 1 below.

## 1. Statement and soundness

**What "at a generic point" means.** The worry is that a family chosen point by point, with no coherence between the points, does not extend. In the kernel that cannot happen.
- A *term* in context Γ, g is interpreted on the space of instantiations of (Γ, g). That is an ∞-groupoid, and paths in it are the `inv` cells between instantiations. So the term is coherent along every such cell, at every level.
- Syntactically this is (d)-transport (§39.4): every term former is invariant along `inv` cells.
- The kernel has no former that chooses at each point separately: no case split on points, no choice of a path between two points.
- The *marks* are judged at each instantiation (spec §3.3, GRPD-intro-rel paragraph), but the premise of (G-abs) is a term, not a mark.

**Why grpd_1 is exactly what is needed.**
- For G grpd_1, the space of points of G is G itself. So the premise is a section over G of the family g ↦ Sect(P_g → Y_g).
- In Cat_ω, Y → G is a cocartesian fibration, since every isofibration over an ∞-groupoid is one. Pulling back along it preserves the colimit G ≃ colim_{g∈G} ⊤, so Y ≃ colim_g Y_g.
- Hence Sect(P → Y) ≃ lim_g Sect(P_g → Y_g), and R is an equivalence. The answer's argument (§8.4) is right.
- For G = D¹ the space of points is {0, 1}, which is not G, and the counterexample in §8.4 stands.

**A non-empty Γ.** The argument works per instantiation γ, with G_γ, Y_γ, P_γ. The limit is natural in γ, so abs(t) is a term in Γ.

**Substitution.** Both the premise and the conclusion are stable under σ : Δ → Γ. g is discharged, so it is never substituted. Under R1 the filler is an operation symbol, so it is stable under substitution.

## 2. Collapse tests

- **BG, nontrivial loops.** Let G = BZ, for example the localisation of the free loop, which is grpd_1. Let P = b ↓ G → G be the universal cover, with fibre Hom_G(b, g).
  - (G-abs) would turn a term ⊤ → Hom_G(b, g) at generic g into a section of the universal cover, and there is none.
  - No kernel term at generic g gives a path b → g, since that would be a contraction. (T-hom-pt) gives fillers only between *parallel* cells of dimension ≥ 2, at n ≥ 1, and never a 1-cell between two points.
  - The terms one can write, t(g) = g (the diagonal of G × G → G) and t(g) = b (constant), abstract to the expected sections.
  - **Standing constraint.** Any future rule that gives a path between points at a generic point, for example from connectedness, would collapse together with (G-abs). This belongs on the ledger as an interaction note.
- **θ̂ and lax cells.** G must be grpd_1, so D¹ and D² are excluded. Y and P are unrestricted, which is sound by §1.
- **(INV-pt).** It is a mark rule and (G-abs) is a term rule. They meet in R3, where (INV-pt) is used as intended.
- **(GLB) and (GRPD-intro-rel).** Their generic groupoid U is an object variable. (G-abs) is about the points of a given G.
  - A (G-abs) term over Core(Y) can meet GRPD-intro-rel's premise, the inverse data at U ⊗ 𝔻_n, but both rules are sound in the same reading, so the combination is too.
  - GRPD-intro-rel's choice of a lift z ≃ q x is premise data, not a pointwise choice made by a rule.
- **(FIB-tr).** Over a groupoid base every cell is pseudo, so tr ≅ ℓ^♮ by (tr-ps). Nothing new arises.
- **DESC and LOC.** DESC builds fibrations from descent data, and (G-abs) builds sections. A fibration P built by DESC over a groupoid G has sections exactly when the data has coherent sections, which is what the premise supplies. LOC produces groupoids such as BZ, covered above.

## 3. Admissible or derivable?

- **Admissible for G presented by points and invertible cells**, finitely, for example the localisation of a finite computad. Sect(P → Y) is then a finite limit over the pieces. The premise gives t at the generator points by substitution, and along each generator cell it gives the transport cell by (d)-invariance of t. That is descent data, and DESC or the limit gives the section.
  - For BZ it is one point and one loop cell. With no relations, no higher datum is needed.
- **Not derivable at abstract G** (Core(C), Full, limits) by any route I found.
  - "G as the colimit over itself" is a colimit indexed by G, so it is not finite.
  - BREP's bound context gives a limit over instantiations, but comparing it with Sect(P → Y) is (G-abs) itself.
  - So the content is at abstract G, as with (INV-pt). I did not show it is not derivable.

## 4. Does it give (T-hom-pt) finitely?

**Yes, at argument level, with R3 and S64(b′)(ii).**
1. **Proposition Q.** G := Core(C) × Core(C) is grpd_1. At point variables (x, y), the premise of (T-hom-pt) gives Hom_C(x, y) (n − 1)-truncated with its filler. That gives an inverse b_g of r_g : E_g → B_g, where E_g = [∂Dⁿ⁺¹, Hom] and B_g = [Dⁿ⁻¹, Hom].
   - The first (G-abs), at P := the homotopy fibre object of r over B, gives s with r s ≃ 1.
   - The second, at P′ := Full([D¹, E]^♮; inv) over E (R3), gives a pseudo cell s r ⇒ 1 that is `inv` at points, so it is `inv` by (INV-pt).
2. **Target variable.** Cocartesian detection: DESC₀, one pushout over Core and (INV-pt). This is finite.
3. **Source variable.** Cartesian detection is step 2 under D_{2,3,…}. It needs S64(b′)(ii), the dual of DESC's gluing, and the mirror of cof over D¹ from the same.
4. **The filler.** The inverse of r is a term, because the transports in the descended fibrations are DESC terms. Its filler gives `trunc n`.

So **(T-hom-pt) can be replaced by (G-abs), once S64(b′)(ii) closes.** (G-abs) mentions neither truncation nor homs, and it serves any construction over a groupoid base. For example, it gives the mapping-object uses of Proposition Q with no mapping object.

## 5. C5⁺, as a sketch

With R1, (G-abs) is a head with a universal property stated by LIFT, like DESC, FULL-lift and (FIB-tr). A §1 applies:
- **Displayed solution.** Take the semantic inverse of R̃ in the gluing. That needs R̃ to be an equivalence for the glued groupoid G̃, i.e. descent over the points of G̃.
- **Why that holds.** The semantic component is Cat_ω's descent (§1). The syntactic component is the rule itself. The glued premise at the point variable is read over the glued comprehension, as in rows 33 and 48.
- **The criterion's relative form** is the same as row 48's: an equivalence in the fibre over the syntactic image.
- **(d).** The fillers are inverses of an equivalence, so they transport.
- **What a row needs written:** descent of sections over the points of a glued grpd_1 object, relative to the syntactic image. I see no obstruction.

## Owners

R1–R3 and the §8.4 text go to "Verify coherence for homwise Steiner diagrams", the proposer. Adding the rule, with its C5⁺ row, goes to "Prove the whole kernel sound". S64(b′)(ii) belongs to "Extend classifiers and fibration colimits".
