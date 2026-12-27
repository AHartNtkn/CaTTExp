# Soundness in open contexts and canonicity for first structures over ⋆

*2026-12-27, ledger S139. Thread "Design a universe of ω-categories". Argument level, **unread**. The rules are those of `structures-over-the-sort.md` §1. "Check canonicity of the closure rule" is asked to read it. The strength reading (`reviews/structures-over-the-sort-strength-reading-2026-12-27.md`) is called **SR**.*

## 0. Outcome

| Statement | Status |
|---|---|
| Soundness when the objects over Γ vary along J (§3) | argued. It is the proof for C, with another object in the place of V |
| Canonicity, closed instances (§4) | argued, relative to the inputs of S107 |
| Canonicity, open instances (§5) | argued **if the base of a carrier may be a short list** (k : B; W : ⋆; v : W → D_k), and not only ⋆ |

The last line is a finding about the rules. The strength reading needs a part of the same list for another reason: a carrier over an object and over ⋆ at once (SR, E-2). So one change covers both.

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
- *Cells over ω.* An arrow of M is an arrow k → k′ with a map over it. Take G of the syntactic cell, and ω_c. If the cell is of type ≡, so are both parts. This uses that the schema declares every cell with its ω.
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

*Proof.* Families over all B_j with compatible maps are the same as lax cones of families, and those are the maps B_j → Fun(j/J, V), natural in j. For J = (0 → 1), V_J is Fun(I, V) → V, the M of §2 for G = 1. The other shapes follow by adding vertices one at a time, since J has no loops. At each step the new vertex is glued along a finite limit of the earlier ones. ∎

For sets this is the lifting of a universe to presheaves (Hofmann and Streicher).

**(b).** The fibre of w at j is computed in Fun(J, C). It is a finite end over j/J of formations, for example for Fun(El_a, El_b) a natural family of maps. κ-small objects are closed under these. For a first structure over ⋆ inside w, use induction on the depth, with a smaller good cardinal (SR, Theorem 3 (a)).

**(c).** V_J is an object of Fun(J, C), which is presentable. So this is the existence of ordinary first structures there.

So (form), (lift) and (unit) hold in Fun(J, C), with no condition on the objects over Γ. *This closes the case that was open.* Earlier the constant diagram V was used, and it classifies only the families that do not vary along J.

**(nat).** Two things are needed (Theorem R, the row of first structures): restriction to an end face U ⊆ J and the constant-diagram functor p\* preserve first structures over ⋆.

- *End faces.* V_J restricted to U is V_U, since j/J lies in U for j in U. It remains that restriction has a right adjoint on structures. For the vertex r outside U, a structure Y over U is extended by the triples of §2, with G the limit over the arrows r → u: a point k of the limit, a small L, and maps L → F_{k(u)}. By Lemma 1 this is the right adjoint on carriers over V_J. An entry d has at r the value (d at the u, w_r), as in Proposition 2. So it is a structure, and restriction is a left adjoint on structures. It preserves first ones.
- *Constant diagrams.* The parameters are constant. The right adjoint of p\* takes the limit of Y and the part where the diagram of fibres consists of equivalences. That part is full, since Fun(J, V) has V as a full part, J having a contractible nerve. It is closed under the entries: at arguments with constant fibres and constant parameters a *fixed* value is constant. So p\* is a left adjoint on structures too.

*Here "fixed" is used, and only here and in step 3 of §1.* For w := X the last step fails.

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

**Descent,** (lift) at the test ⋆ itself: a glued family is given by its parts, as in `canonicity-descent-and-image.md` §1.1. That row exists.

**Conclusion.** With the inputs of S107, a closed term of a free shape or of ℕ has a canonical value, also if it uses first structures over ⋆ through closed instances.

*Example.* f : U → ℕ does not exist by recursion on codes, since U is full. For Ty, let size : Ty → ℕ be 1 at base and the sum at arr. A closed code c of Ty has a glued point of X_c. That X_c is the ordinary first structure on two entries, so c_c is a finite tree over c, and size(c) is a numeral.

## 5. The gluing: open instances

If an instance stands under a binder, the objects over Γ may be carriers of another signature. Then the row is needed for diagrams of glued objects.

*Semantic part.* Diagrams of glued objects are a gluing of Fun(J, C) along G. Put V_J for V in §2. §§3 and 4 apply together.

*Syntactic part.* One needs the first structure of Δ in the J-diagrams of the syntax. For ordinary signatures this is one finite signature Δ^J in the kernel (`reviews/s122-s123-metatheory-check-2026-12-23.md`, M-2), with a carrier X_j for each vertex. For a signature over ⋆ build it vertex by vertex, the end faces first. Over a vertex r with arrows r → u, the carrier X_r consists of points with a family El_r **and maps El_r → El_u over X_r → X_u**. So its base is not ⋆ but the syntactic form of M:
```
(k : B;   W : ⋆;   v : W → D_k)            B := the limit of the X_u,   D the families El_u, already formed
```
> **Finding.** With base ⋆ alone, the first structures over ⋆ are not closed under diagrams in the syntax. With bases of this form they are.

*Why they are closed.* For a signature whose base is already such a list, the vertex r has W_r → D_r and W_r → W_u, and D_r → D_u is a map of families over Γ. So W_r is again given with maps to families that are formed earlier, and the commuting squares are part of the list. The list stays finite, since J is.

*Can the smaller rule do it?* Take Δ := Img(F), and let F vary along r → u by a map F_r → F_u that is not invertible. The arrows a → b at r have to be pairs of maps F_r(a) → F_r(b) and F_u(a) → F_u(b) with a square. With base ⋆, the carrier generated by F_r alone has only the first of the two, and no map to X_u, since a map of values F_r(a) → F_r(b) need not come from one on F_u. So the plain first structure at r is the wrong object. I see no detour, and I have not proved that there is none.

### The base as a list

So the schema should read:

> **Base.** A carrier X lies over a finite list (k : B; W : ⋆; v : W → D_k), with B an object and D families over B. Each part may be missing.

- (k : B) alone is the base of the sheet.
- (W : ⋆) alone is the base of `structures-over-the-sort.md` §1.
- (k : B; W : ⋆) is SR's E-2.

*Meaning.* A structure is an object A with p : A → B, a family F over A, and a map of families F → p ; D. A morphism preserves all three by cells of type ≡. An entry over the list gives a value for each part.

*Is it in the style?* The list is the middle ⋆ of an extension read as a base: an arrow of ⋆ whose target is fixed. No new judgment occurs, since "a family with a map to D" is a cell F → p ; D, which the schema has. *What it can say that ⋆ cannot:* the first full part of the *slice* of ω-categories over a fixed D, so a universe of objects with a map to D.

*Soundness.* The object M of §2 with D over B in place of G El_s is an object of C, and Lemma 1 is its universal property. So (a) to (c) hold with M for V.

*What it costs.* Three sentences in (form) (`structures-over-the-sort.md` §1). It is decidable with unique types, and the reason for it is the reason for bases on the sheet (`reviews/structures-over-the-sort-two-bases-check-2026-12-27.md` §4). Without it, canonicity holds as in §4, for closed instances.

## 6. Inputs and open points

| | Owner |
|---|---|
| K1, the row of ordinary first structures relative to X_s, residuals as sources | S107 |
| A reading of §§2–5, first Lemma 4, the right adjoints in §3, and step 4 of §4 | "Check canonicity of the closure rule" |
