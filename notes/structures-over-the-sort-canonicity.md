# Soundness in open contexts and canonicity for first structures over ⋆

*2026-12-27, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** by "Check canonicity of the closure rule" (`reviews/structures-over-the-sort-canonicity-check-2026-12-27.md`): it holds relative to S107, with S-1 to S-4 written in. The rules are those of `structures-over-the-sort.md` §1. The strength reading (`reviews/structures-over-the-sort-strength-reading-2026-12-27.md`) is called **SR**.*

## 0. Outcome

| Statement | Status |
|---|---|
| Soundness when the objects over Γ vary along J (§3) | argued. It is the proof for C, with another object in the place of V |
| Canonicity, closed instances (§4) | argued, relative to the inputs of S107 |
| Canonicity, open instances (§5) | argued. They use a base that is a short list (k : B; W : ⋆; v : W → D_k), and this is derived from the base ⋆ |

The strength reading needs a part of the same list for another reason: a carrier over an object and over ⋆ at once (SR, E-2). The same derivation covers it.

One construction does all the work, the object M of §2. In C it is V. In diagrams it is the universe of Hofmann and Streicher. In the gluing it is the U_c of `universe-as-last-family-canonicity.md` §3.

## 1. Setting

C is the category of ω-categories. κ is d-good for the depth d of the signature, above the parameters and above the size of the syntax (SR, Theorem 3). V classifies the families with κ-small fibres. Fun is the cartesian function object. A map B → V is a family. A map B → Fun(I, V) is a map of families over B.

**What a first structure over ⋆ needs from a model.** The proof of `structures-over-the-sort.md` §4 uses three facts:

- **(a)** an object M with a family El_M that classifies the small families of the model;
- **(b)** the value of an entry is small when its arguments are small;
- **(c)** first structures with an ordinary base M exist.

Given these, the first structure over ⋆ is the one with base M. For any structure (Y, F), the full part Y′ on the small fibres is again a structure by (b), and every morphism lands in it, since El ≡ h ; F.

Below, (a) to (c) are shown for diagrams and for the gluing.

## 2. The object M

Let G : 𝒮 → C preserve finite limits. A glued object is (X_c, X_s, X_c → G X_s). A glued family over X is a family F_s over X_s, a family F_c over X_c, and a map of families F_c → G F_s. Fix X_s with a family El_s, and put D := G El_s over G X_s. Its fibres need not be small in what follows; if they are not, read the target of v in a larger V.
```
M      :=  the object of triples (k : G X_s,  L : V,  v : L → D_k)
El_M   :=  the family with fibre L
```
An arrow (k, L, v) → (k′, L′, v′) is an arrow k → k′ with a map L → L′ and a commuting square over the transport of D.

> **Lemma 1.** A map X_c → M over G X_s is the same as a small family L over X_c with a map of families L → D over X_c → G X_s. So (M, X_s) with (El_M, El_s) is the terminal one among the glued families with small semantic part over (X_s, El_s).

*Proof.* This is the universal property of the comma object, with that of V. ∎

> **Proposition 2.** Let (X_s, El_s) be a syntactic structure of a signature Δ over ⋆. Then (M, X_s) is a glued structure of Δ, over the syntactic one, for every Δ whose entries are d : S⃗ → X over w, cells over given ω, and "X full in ⋆". If Δ also asks that X is a groupoid, take Core(M) for M.

*Proof.*
- *Entries d over w.* Let S_c be the semantic part of the source at (M, X_s). The value w is fixed, so it is formed from families of the model and from El. So w has a glued value over S_c: a family w_c, small by (b), with a map w_c → G w_s ≃ G(d_s ; El_s). By Lemma 1 that is a map d_c : S_c → M over G d_s, and El_M pulled back along it is w_c.
- *Cells over ω.* An arrow of M is an arrow k → k′ with a map over it. Take G of the syntactic cell, and ω_c. If the cell is of type ≡, so are both parts. This uses that the schema declares every cell with its ω. *[2026-12-28: this covers arrows only. For a cell of dimension ≥ 2 the cells of M are pseudo in the fibre, and ω_c need not be. It holds for the repaired rule of PR 4263, where every directed entry over ⋆ is an arrow over a larger base (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]*
- *Full in ⋆.* The semantic part of [I, –] at (M, X_s) is the object of arrows of M. The semantic part of Arr(M, X_s) consists of two points of M, a syntactic map g_s from El_s at k to El_s at k′, and a map L → L′ over it. Since X_s is full in ⋆ in the syntax, g_s is the same as an arrow k → k′. So the two agree, and d, d′ are the comparison and its inverse. ∎

Since M is itself a structure, the first structure of the model maps to M. For a universe it is a full part of M:

> **Corollary 3.** For U of `structures-over-the-sort.md` §3, U_c is the full part of the triples (k, L, v) that the entries generate.

## 3. Diagrams: soundness in open contexts

The terms are natural in the carriers of a signature, so the rules are interpreted in Fun(J, C) for the shapes J of `theorem-r-proof.md`. There the objects over Γ are diagrams whose arrows are any maps.

**(a).** A family over a diagram B gives for b in B_j a fibre F_{j′} at the image of b, for each j → j′, with maps between them. So put
```
V_J(j)  :=  Fun(j/J, V),      with the family whose fibre at a functor is its value at 1_j
```
> **Lemma 4.** Natural maps B → V_J are the families with small fibres over the diagram B.

*Proof.* A family over the diagram B is a family over each B_j with maps along the arrows of J. That is one family over the total ∫B → J. And ∫B is the coend of B_j × (j/J). So the maps ∫B → V are the natural maps B_j → Fun(j/J, V). ∎ For J = (0 → 1), V_J is Fun(I, V) → V, the M of §2 for G = 1.

For sets this is the lifting of a universe to presheaves (Hofmann and Streicher).

**(b).** The fibre of w at j is computed in Fun(J, C). It is a finite end over j/J of formations, for example for Fun(El_a, El_b) a natural family of maps. κ-small objects are closed under these. For a first structure over ⋆ inside w, use induction on the depth, with a smaller good cardinal (SR, Theorem 3 (a)).

**(c).** V_J is an object of Fun(J, C), which is presentable. So this is the existence of ordinary first structures there.

So (form), (lift) and (unit) hold in Fun(J, C), with no condition on the objects over Γ. *This closes the case that was open.* Earlier the constant diagram V was used, and it classifies only the families that do not vary along J.

**(nat).** Two things are needed (Theorem R, the row of first structures): restriction to an end face U ⊆ J and the constant-diagram functor p\* preserve first structures over ⋆.

- *End faces.* V_J restricted to U is V_U, since j/J lies in U for j in U. It remains that restriction has a right adjoint on structures. For the vertex r outside U, a structure Y over U is extended by the triples of §2, with G the limit over the arrows r → u: a point k of the limit, a small L, and maps L → F_{k(u)}. By Lemma 1 this is the right adjoint on carriers over V_J. An entry d has at r the value (d at the u, w_r), as in Proposition 2. So it is a structure, and restriction is a left adjoint on structures. It preserves first ones.
- *Constant diagrams.* The parameters are constant. The right adjoint of p\* takes the limit of Y and the part where the diagram of fibres consists of equivalences. That part is full, since Fun(J, V) has V as a full part, J having a contractible nerve. It is closed under the entries: at arguments with constant fibres and constant parameters a *fixed* value is constant. So p\* is a left adjoint on structures too.

The same proof gives p\* for every projection J × K → J: take the limit along K, and the part where the fibres do not vary along K.

*Where "fixed" is used:* at the end faces, for constant diagrams, and in step 3 of §4. For w := X the last step fails.

*(nat) at ⋆,* for a fixed w along a morphism h: both structures give a family over the arrow h whose fibres do not change. So w does not change, by induction on E (`reviews/structures-over-the-sort-check-2026-12-27.md` §1).

## 4. The gluing: closed instances

Let Δ be closed. Let (X_s, El_s) be the syntactic first structure.

**(form).** Take M of §2 for it. The semantic part of Δ relative to X_s is a signature in C with base M:
- a source S⃗ at a carrier Y → M is the semantic part of S⃗ at the glued object (Y, X_s). It is covariant in Y. For K\X it is the pullback of K_c\Y and G(K_s\X_s) over K_c\G X_s. For a fixed object El_a beside the carrier, K_c is the small L at a. For Core it is Core(Y), by K1;
- the entries lie over the maps d_c of Proposition 2, and over the ω_c.

Let X_c be its first structure, and El_c the family pulled back from M. X_c exists: the sources commute with κ-filtered colimits, since κ is above every L.

**(lift), (unit).** Let ((Y_c, F_c), (Y_s, F_s)) be a glued structure over ⋆.
1. The syntactic morphism h_s : X_s → Y_s is unique, with El_s ≡ h_s ; F_s.
2. Let Y¹ be the pullback of Y_c and G X_s over G Y_s. With X_s it is a glued structure over the syntactic X_s. For the entries: at arguments in Y¹, the value of d in Y_c and G d_s in G X_s agree in G Y_s, because h_s is a morphism.
3. Let Y² be the full part of Y¹ where F_c is small. It is closed under the entries, by (b). Lemma 1 gives a map Y² → M, from F_c → G F_s ≃ G El_s.
4. A glued morphism over h_s is a map X_c → Y¹ that preserves the entries, with El_c ≡ F_c over the syntactic equivalence. It lands in Y², and the equivalence says that it is a map over M. So glued morphisms over h_s are the morphisms X_c → Y² of structures with base M, and there is exactly one. ∎

This is the ordinary row for a first structure, relative to X_s, with base M. The steps that are new are 3 and the use of Lemma 1 in 4.

**No condition is hidden.** X_c is generated inside M, whose points are *all* triples. So nothing is defined by induction on codes, and no code is looked up. Each instance of (lift) is glued at its own place in the derivation.

**Descent,** (lift) at the test ⋆ itself: *[2026-12-28: this holds with the repaired condition of PR 4263 on the cells of Δ (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* a glued family is given by its parts, as in `canonicity-descent-and-image.md` §1.1. That row treats the two cases of (effective). For any signature that the test ⋆ allows, the semantic data are a structure on Fun(I, V) over the one on V given by G F_s. By the universal property of P_c this is one map P_c → Fun(I, V), so a family with a map to G F_s.

**Conclusion.** With the inputs of S107, a closed term of a free shape or of ℕ has a canonical value, also if it uses first structures over ⋆ through closed instances.

*Example.* f : U → ℕ does not exist by recursion on codes, since U is full. For Ty, let size : Ty → ℕ be 1 at base and the sum at arr. A closed code c of Ty has a glued point of X_c. That X_c is the ordinary first structure on two entries, so c_c is a finite tree over c, and size(c) is a numeral.

## 5. The gluing: open instances

If an instance stands under a binder, the objects over Γ may be carriers of another signature. Then the row is needed for diagrams of glued objects.

*Semantic part.* Diagrams of glued objects are a gluing of Fun(J, C) along G. Put V_J for V in §2. §§3 and 4 apply together.

*Syntactic part.* One needs the first structure of Δ in the J-diagrams of the syntax. For ordinary signatures this is one finite signature Δ^J in the kernel (`reviews/s122-s123-metatheory-check-2026-12-23.md`, M-2), with a carrier X_j for each vertex. For a signature over ⋆ build it vertex by vertex, the end faces first. Over a vertex r with arrows r → u, the carrier X_r consists of points with a family El_r **and maps El_r → El_u over X_r → X_u**. So its base is not ⋆ but the syntactic form of M:
```
(k : B;   W : ⋆;   v : W → D_k)            B := the limit of the X_u,   D the families El_u, already formed
```
Bases of this form are derived from the base ⋆ (`reviews/structures-over-the-sort-canonicity-check-2026-12-27.md` §5; `structures-over-the-sort.md` §1). So the first structure of Δ exists in the J-diagrams of the syntax, and the grammar needs no list.

*Why they are closed.* For a signature whose base is already such a list, the vertex r has W_r → D_r and W_r → W_u, and D_r → D_u is a map of families over Γ. So W_r is again given with maps to families that are formed earlier, and the commuting squares are part of the list. The list stays finite, since J is.

*The base ⋆ used directly gives the wrong object.* Take Δ := Img(F), and let F vary along r → u by a map F_r → F_u that is not invertible. The arrows a → b at r have to be pairs of maps F_r(a) → F_r(b) and F_u(a) → F_u(b) with a square. The plain first structure on F_r has only the first of the two. The derived one first collects the objects F_r(k) in a full part T of ⋆, and then takes the full image over the triples. It has the pairs.

*Families of first structures.* A value w may be a first structure over a core S and over ⋆, as for `next`. That it is computed fibrewise, also in the diagrams of the syntax, is `first-structures-restrict-over-groupoids.md`. It is derived from the rules, so it needs no row.

*Constant data.* The apex over constant parameters is the constant one, by lifts in both directions and (unit). Theorem R's clause for projections needs this on the syntactic side.

*One condition.* The recursion of `naturality-from-bodies.md` translates its own output and counts nested signatures. The derivation of the list adds the structure T, so it raises the depth. So a first structure over a list has to be a *named* derived former there. It is not unfolded, and it has its own clause, which exists since lists are closed under diagrams.

## 6. Inputs and open points

| | Owner |
|---|---|
| K1, the row of ordinary first structures relative to X_s, residuals as sources | S107 |
