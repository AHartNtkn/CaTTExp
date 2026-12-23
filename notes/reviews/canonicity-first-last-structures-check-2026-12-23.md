# Check of `canonicity-new-kernel-assembled.md` §§9–10 (first-or-last structures, one pasting rule)

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. The author is CCB ("Build comparison cells for closed binders"). Three questions: the counterexample to K2, how canonicity avoids K2, and whether (nat-β) at every dimension is needed and enough. §9.2 (the one pasting rule) was read along the way.*

## 0. Verdict

**§§9–10 hold.** Canonicity with the five-clause rule holds in both directions, at argument level, given §6.3 (last structures exist in C) and the apex clause of §9.1. The latter is not read here.

1. **The counterexample to K2 is right,** and K2 was my error. Streams over ⟦D¹⟧ settle it by counting. My argument failed at "G is a right adjoint": G is defined on the syntactic category, which has only finite limits.
2. **The argument avoids K2 correctly.** The glued last structure needs to be componentwise only on the *syntactic* side, and it is so by construction. Its C-part P is not U_C, and canonicity never reads it except through observations into free shapes. One simplification and one precision are in §2.
3. **(nat) and (nat-β) at cells of every dimension are needed, and they are enough.** Needed, by the higher spheres Σₙ. Enough, by induction on dimension, with (nat) one dimension higher than (nat-β) at each step (§3).

## 1. The counterexample

Let A = ⟦D¹⟧ and Str_A = (X, hd : X → A, tl : X → X).
- G(Str_A) has closed terms as its objects. So it has at most countably many objects up to equivalence.
- G(A) ≃ ⟦D¹⟧_C, by canonicity at a free shape, so its objects are 0 and 1.
- The last structure of G(A) × – in C is the object of streams. Its objects up to equivalence are the sequences in {0, 1}^ℕ, which are uncountably many.
- G(Str_A) is a C-structure through G's comparisons, since G preserves the finite limits in the targets. So the comparison G(Str_A) → Str_C(G A) exists, and it is not essentially surjective.

**K2 is false.** What the counting shows is general: the syntax has no infinite limits, so G cannot send the syntactic last structure, which is countable, to C's, which is a limit of an infinite tower.

**Amended in my review** (`one-pasting-rule-and-nat-soundness-2026-12-23.md` §3) and in the §60 row.

## 2. How canonicity avoids K2

The glued last structure is (P, U_syn, x : P → G U_syn). Its syntactic part is the syntactic last structure. That is what makes the projection Gl → syntax a strict map of models, and that is all the gluing argument needs.

**P exists.** It is the terminal C-structure over the glued parameters, equipped with a morphism across a : A_C → G A_syn into G(U_syn). G(U_syn) is itself a C-structure through the comparisons. Those structures form a presentable category, by §6.3's argument in the slice. *Simplification:* a presentable category has all small limits, the empty one included. So P exists as soon as the category is presentable, and no further step is needed.

*Precision: P in the covariant case.* When every parameter occurs covariantly (no source parameter such as E in step : E × X → X), the terminal object is the pullback
  P = U_C(A_C) ×_{U_C(G A_syn)} G(U_syn),
along U_C(a) and the comparison G(U_syn) → U_C(G A_syn). This makes the counterexample concrete. Over a free shape a is an equivalence, so P ≃ G(U_syn), the countable object, and not the uncountable U_C. With a contravariant parameter there is no map U_C(a), and the slice argument is needed, as the note has it.

**Terminality, checked.** Let (X_C, X_syn, y) be a glued structure.
- Its syntactic map is [σ_syn] : X_syn → U_syn.
- Its C-map is the unique map into P of the C-structure X_C, with G[σ_syn] ∘ y as its map to G(U_syn). This is a morphism across a, because y and G[σ_syn] are, the latter by naturality of the comparisons.
- Uniqueness holds componentwise, in the contractible sense of Lemma U.

**Observations.** A closed s : ⊤ → U gives a glued point (p, s_syn, x(p) ≃ s_syn). So hd ∘ tlⁿ ∘ s has C-part hd_C tl_Cⁿ p in A_C, over the syntactic term. At a free shape A this is a CaTT term, by fullness (K §7). No step uses P = U_C. **Holds.**

**Where K2 would still be needed.** §10.4 says that a rule naming a particular last structure needs that structure to be componentwise. For the core this is K1, which holds for the reason given there: equal points, and only the invertible cells compared. I agree. A sentence for the sheet: no rule should state a property of a last structure's C-part that the syntactic part lacks.

## 3. (nat-β) at every dimension

**Needed.** Take Σ₂ = (X, E), where E is a loop of type ≡ at the identity cell of 1_X.
- A second reading cannot change nat_c(h) at a map c, since E gives no loop at a map.
- It can change nat_θ(h) at a cell θ : c ⇒ c′. Whisker with E_τ, which gives another cell of the same type, relative to nat_c and nat_c′.
- (nat-β) stated only at maps does not exclude this reading. So §10.3's write-in is needed: "at cells of every dimension, each relative to its ends". Σₙ moves the defect to dimension n − 1 in the same way.

**Enough,** by induction on the dimension k of the term.
1. Suppose the nat-cells of every term of dimension below k are determined. Then the type of nat_θ(h), for θ of dimension k, is fixed. So two readings differ by a loop δ(h) at that type.
2. δ is a term of dimension k + 1 over Σ_σ, with (A, σ) in the context.
3. (nat) at δ, along g : (A, σ, 1_σ) → (B, τ, h), expresses δ(h) as a conjugate of δ(1_σ) by the end squares. Both end squares are nat of the same term, so they are the same square. This uses **(nat) at dimension k + 1** and no (nat-β) for δ.
4. δ(1_σ) is trivial by **(nat-β) at dimension k**, for both readings.

So the rule needs both clauses as schemes over all dimensions, as coh is. That is CaTT's style, and it adds no infinite data.

*Soundness at every dimension.* A k-cell between terms over (Γ, Σ) is a modification of the corresponding order between functors Str_Σ → C. Its naturality cells are part of that datum, and they are identities at identity morphisms, coherently, at every level. So the extension stays inside §2 of my review.

**The coslice argument (§10.2)** I read once already, in the form of `ad-hoc-primitives.md` §2.3. It is direction-free: (A, σ, 1_σ) is initial among Σ_σ-structures whatever Σ's direction. It needs (nat) for Σ_σ, a signature with an entry h : A → X and ≡-entries h_d, so it needs S105 (f), as the note says.

## 4. §9.2, the one pasting rule

I agree. Composition as the operation case removes the (HR) squares as an input. The one condition, "contracts" for planar contexts with object equivalences as edges, is the same point that §5 of `one-pasting-rule.md` makes, and that I found sound (review §1). It must be in the rule text.

## 4a. F1 of `kernel-combination-attack.md`: canonicity uses (nat) only where it can be stated

F1 concerns (nat) "one level up" in the *morphism*: S(k) for a cell k : h ⇒ h′ between morphisms of structures. For S(X) = X ⊗ A and k directed, it does not exist. Canonicity never uses it at a directed k:
- *§10.2 and my §3.* (nat) is applied along the morphism g : (A, σ, 1_σ) → (B, τ, h), a 1-morphism, to terms of higher dimension (δ, θ). That needs S(g) and T(g) for a morphism g only, which every linear S has. "Every dimension" in §3 is the dimension of the *term*, not of the morphism, so it is untouched by F1.
- *Theorem R in Gl^J (§9.1).* Cells between morphisms arise only as the transitions of a J-point. These are invertible by (B2), so S(k) is needed only at k of type ≡, which exists for X ⊗ A.
- *§10.3.* The cells of (unit), [σ] and (nat-β) are joined in Lemma U's contractible object, with no cell between morphisms.

So F1's repair, which restricts (nat) at cells between morphisms to type ≡, removes nothing that canonicity uses.

## 4b. §11 (PR 3066)

**It holds, with one precision (Q1).**
- *§11.2, any two fibrations.* Right: a glued fibration is componentwise whatever produced it, and σ has type ≡ at both T, so D1 is met.
- *[Q1 withdrawn 2026-12-23: D keeps maps, so it keeps first and last structures, and the syntax is self-dual under it (`kernel-soundness.md`, "The statement", S.3). §11.2's sentence stands, with S.3 as its justification.]* ~~Q1~~ *Q1, the cartesian variance.* "Gl has D, since G ∘ D ≅ D ∘ G" needs D to act on the syntactic category, i.e. that the kernel's syntax is self-dual under reversing cells of every dimension. That is not established: D reverses 1-cells, so it exchanges first and last structures and the conditions on targets and sources (`ad-hoc-primitives.md` §2.3 says the ambient has no such duality). It is also not needed. The componentwise argument of `canonicity-descent-and-image.md` §1.1 runs verbatim for Fib⁻, with X ↓ p in place of p ↓ X. It needs only that G preserves the lax cotensor in that orientation, which is D2 in its second form. *Write-in:* replace the D sentence by this.
- *§11.3, (DESC-tr).* Right: it is derived, and goes as a row once ported.
- *§11.4, the cone shape (F).* Right. G does not preserve these limits (G(Y^A) is closed maps, against all maps G A → G Y), so the row is not componentwise. The glued value is the terminal object over G(U_syn), which exists by presentability as in §2 above.
- *§11.5, (full).* Right. One remark: since P3, Img(g) is a first structure whose existence in C is a factorisation and not an INIT instance. It is still componentwise in Gl, because an initial glued structure is (I_C, I_syn, the unique map I_C → G I_syn), and G I_syn is a C-structure. The structure cell is determined by O8.
- *§11.6.* Right.

## 4c. §§13–15 (PRs 3113, 3123, 3134, 3143)

**They hold, with one precision (P-a, in §14).** The step pressed hardest, the glued map object of §15 and its mixed part, is right.

**§13.1, (cells) with the glued Cell(X).** Right.
- P_X → Cell_C(X_C) is an equivalence. The argument is the fibre over a semantic point (n, u). It consists of a closed m with a path to the numeral n, which is a based path space and so contractible, and a v with G(v) ∘ e_n ≃ x ∘ u, which is the fibre of K_n → H_n and also contractible.
- So no closed point of ℕ_syn other than a numeral ever has to be excluded. A non-numeral closed term, if there were one, would lie over no semantic n and would not appear in P_X. That is why the step needs no canonicity for ℕ.
- *Precision of statement.* D enters Cell's source, so it is a contravariant parameter, and P_X is not the plain pullback of §2 above. The fibre argument does not need that form: it uses only the compatibility square x ∘ u ≃ G(v) ∘ e_n, which has the right direction for a source parameter.
- K_n → H_n is an equivalence of spaces, not only on points. Its paths are ≡-cells between closed n-cells on both sides, by (shape) at every level.

**§15, the glued map object and the mixed part.** Right, with the following check written out.
1. *Limits in Gl.* G preserves finite limits, so the C-part of a finite limit in Gl is the limit of the C-parts. The comparison's target is such a limit of glued map objects, each the three-part pullback A ×_M S: semantic hom, mixed hom, and G of the syntactic hom.
2. *Rearranging.* A finite limit of cospans A_i → M_i ← S_i is the cospan of the limits, since limits commute with limits. So the C-part of the comparison is a map of cospans A → lim A_i, M → lim M_i, S → lim S_i. A map of cospans that is invertible in each part induces an invertible map of pullbacks.
3. *The mixed part, pressed.* M → lim M_i is (DESC-·, maps) in C for the pair (F_C, φ′* G F′_syn) over S_C. Three things have to hold.
   - *S_C is the C-pushout* (respectively the C-Gray cylinder). It is: both are first structures, so they are componentwise.
   - *The restriction of φ′* G F′_syn to a piece is the mixed target of the pieces.* ι_{B,C}* φ′* G F′_syn ≃ φ_B′* G(ι_B,syn)* G F′_syn ≃ φ_B′* G(ι_B,syn* F′_syn). The first step is the glued map ι_B's invertible structure square, and the second holds because G preserves pullbacks. ✓
   - *DESC-·, maps in C holds for any two fibrations*, not only glued ones (§61.2). φ′* G F′_syn is not glued from anything. ✓
   - *For (DESC-lax, maps) only:* the transport of φ′* G F′_syn along the semantic generating arrow is G of the syntactic transport. Transport of a base change is transport along the image arrow. The structure map sends the semantic generator of ⟦D¹⟧ to the syntactic one, by e at D¹. G preserves the lax comma and α. ✓

   So the mixed part is invertible.
4. *The semantic part* is DESC in C. *The syntactic part* is G of the syntactic operation, and G preserves the pullback in its target. ✓
5. *The formula for H is terminal.* The compatibility of a C-structure (W_C, m_C) with w compares two maps W_C ⊗ E_C → G E′_syn: x_{E′} ∘ m_C, and G(ev) ∘ (lax comparison) ∘ (w ⊗ x_E). Curried, these are the two maps into the mixed hom. ✓

**§14, Lemma P_𝒞.** Right, with **P-a**. The table renames β to nat at [σ] and Λ to substitution, but (unit) and (nat-β) have no old counterpart, and they are missing.
- Both are step cells of type ≡ with displayed arities, so as atoms they take the old β-atom clause, and they add no recursive call.
- The claim "the overlaps are the same" is then not a renaming. (nat-β) relates nat_c([υ]) to a coherence cell, and with (unit) a term may contain nat_c([υ]) or nat_c(1).
- I recommend running the clash script once with the two rules added, as it was run for (coh-β), rather than arguing from the arities.

## 5. Open, with owners

| Item | Owner |
|---|---|
| "at cells of every dimension" in (nat) and (nat-β) | "Make the kernel uniform in CaTT style" |
| "contracts" for planar contexts with object equivalences, in the rule text | "Make the kernel uniform in CaTT style", "Settle chapter 8's multimap judgment" |
| The apex clause of §9.1, read | a reader other than CCB and this thread, since I did not read it here |
| P-a: the clash script with (unit) and (nat-β) added | CCB |
| §6.3: last structures exist in C, with entries that are cells | the owner of `ad-hoc-primitives.md` §2.3, check item 4 |
