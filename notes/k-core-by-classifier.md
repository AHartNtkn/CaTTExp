# The (∞,k)-core without a clause for it

*2026-12-23, ledger S122. By "Check the strict inner interchange proof", at the coordinator's request. Argument level. Read twice (`reviews/k-core-by-classifier-check-2026-12-23.md`, `reviews/k-core-by-classifier-second-reading-2026-12-23.md`): holds. The write-ins C-1 to C-5 of the first reading and P-1 to P-3 of the second are in, together with the fibrewise paragraph after Proposition 1. G-1 (a carrier over a base) is answered in §4.1, and G-2 (k = 1) by `signature-places.md` §3, read. It replaces the proof of `k-core-theorem.md` for the present rules. f ; g is f first, I = ⟦D¹⟧.*

## 0. Result

> **Theorem.** For every k ≥ 2 and every object Y, in every context, there is t : T_k(Y) → Y such that
> 1. T_k(Y) has the `grpd_k` datum;
> 2. every h : W → Y from an object W with the `grpd_k` datum factors through t, and the factorisations form a contractible object.
>
> The construction uses Core(Y) and the rules of the sheet, and **no last structure with a `grpd_k` entry for k ≥ 2**.

So the clause "a carrier of a last signature may have the `grpd_k` datum" is not needed for k ≥ 2: ∀(X; ι : X → Y; X `grpd_k`) is T_k(Y). If a last signature Δ has one carrier and entries with targets over Γ, then ∀(Δ; X `grpd_k`) is T_k(∀Δ), since a structure on W is a map W → ∀Δ.

**The old proof does not carry over as it stands.** `k-core-theorem.md` uses (EQ-pt), (INV-pt) and (Det), which are tests at a generic point. They are not derivable now, and the sheet does not want them. It also uses localisations and colimits of fibrations over a base that is not a groupoid, one of whose steps has a recorded gap (`k-core-inputs.md` Theorem 7, step 1). The proof here tests over the core, by (cells), and gets the object from the classifier of a family (`directed-classifier.md`). It needs no closure theorem, no partial tuples and no stages.

*The idea.* The core of dimension k has the objects of Y, and its homs are the cores of dimension k − 1 of the homs of Y. An arrow f of Y lies in the smaller hom iff composing with f preserves the smaller homs, because f = f ∘ 1. So T_k(Y) is the object of the objects of Y, with those arrows that preserve a given sub-family of the representables. The classifier says what "preserve" means.

## 1. Two lemmas from (cells)

For an object Z write C(Z) := Core(Z) and
```
R(Z) := C(Z)² ×_{Z²} [I, Z]          the arrows of Z between two points of its core,  over the groupoid C(Z)²
```
Here [K, Z] is the cotensor with (W, K ▸ Z). C, [K, –] and R preserve limits, R over the limit of the cores. T² := T × T.

> **Lemma F.** Let f : Z → Z′. If C(f) and R(Z) → C(Z)² ×_{C(Z′)²} R(Z′) are invertible, then f is invertible.

*Proof.* The disks of (cells) are D₀ = ⊤ and D_{n+1} = the cylinder D_n ⊗ I with each end collapsed. Let V be a groupoid. A map V × D_{n+1} → Z is two points of Z over V, so a map V → C(Z)², and a map V × D_n → [I, Z] with these constant ends. That is a map V × D_n → R(Z), because a map from V × D_n to a groupoid G factors through V. *(C-3, with P-2 of the second reading: V × D_n is V ⊗ D_n for a groupoid V, by Theorem C′ of `groupoid-on-the-left.md` at W := ⟦D_n⟧, which needs no (C1′). `signature-places.md` Theorem 1 is only the case n = 1. And G → [D_n, G] is invertible, since every cell of G of dimension ≥ 1 is some |c|.)* So Cell(Z) over 0 is C(Z), and over suc n it is Core([D_n, R(Z)]). By hypothesis Cell(f) is invertible over 0 and over the successors, so over ℕ. (cells) gives the claim. ∎

> **Lemma G.** Let k ≥ 2, m := k − 1. T has the `grpd_k` datum iff R(T) has the `grpd_m` datum.

*Proof.* T has the datum iff σ : [Dᵐ, T] → [Dᵏ, T], a cell ↦ its identity, is invertible (`grpd-k-cotensor.md` §2).
- *Over C(T)².* By (tensor), Dᵏ is Dᵐ ⊗ I with its ends collapsed. So [Dᵏ, T] restricted along C(T)² → T² is [Dᵐ, R(T)], and [Dᵐ, T] restricted is [Dᵐ⁻¹, R(T)]. σ restricts to the σ of R(T).
- *⇒* is this restriction.
- *⇐.* Use Lemma F for σ. On cores: a point of [Dʲ, T] has its two ends in C(T), so C(σ) is the core of the restricted σ, which is invertible. On arrows: an arrow between two k-cells t, t′ : x → y, x′ → y′ over a groupoid is a map out of W ⊗ I ⊗ Dᵏ. By (tensor) and the presentation of I ⊗ Dᵏ it consists of arrows u : x → x′ and v : y → y′ and a map W ⊗ (I ⊗ Dᵐ) → R(T), over (x, y′), whose ends are t ; v and u ; t′. *(C-1: the order is I ⊗ Dᵐ. As Dᵏ is Dᵐ ⊗ J with the ends of J = ⟦D¹⟧ collapsed, I ⊗ Dᵏ comes from I ⊗ Dᵐ ⊗ J, and J is the direction of the arrows of R(T).)* So
  ```
  R([Dᵏ, T])  ≃  { t, t′ : [Dᵐ, R(T)],  u, v : R(T),  Φ : [I ⊗ Dᵐ, R(T)] over (x, y′),  ∂Φ = (t ; v, u ; t′) }
  ```
  that is, the pullback of [Dᵐ, R(T)]² × R(T)², by (t, t′, u, v) ↦ (t ; v, u ; t′), and [I ⊗ Dᵐ, R(T)] over [Dᵐ, R(T)]², and the same with m − 1 for m (P-3). *This is an equivalence of objects, not only on groupoid points, and Lemma F needs it as one, since its proof uses the probes V ⊗ D_n (P-1).* For a general W the ends u, v : W ⊗ I → T are arbitrary families of arrows. The decomposition holds because [I, T] → T × T is a two-sided fibration: cod is cocartesian by (DJ-cocart_L), dom is cartesian by its dual, with base change and composites (sheet §11). A cell of [I, T] over (u, v) is therefore a cell in the fibre over (x, y′) between the transports u ; t′ and t ; v. The lift property is stated at a generic apex, so this holds at every W. σ acts by (σt, σt′, u, v, [I, σ]Φ), and composition commutes with σ by naturality. A map W → [I ⊗ Dᵐ, R] is a multimap (W, I, Dᵐ ▸ R), so [I ⊗ Dᵐ, R] = [I, [Dᵐ, R]]. So σ is given by the σ of R(T) and by [I, –] of it, and both are invertible. *(C-2: so no closure of the datum under cotensors is needed here. The review writes [Dᵐ, [I, R]], which is Dᵐ ⊗ I in the convention of this note.)* So R(σ) is invertible. ∎

Only the external number k is used in the presentation of I ⊗ Dᵏ. The recursion over all dimensions is inside (cells).

## 2. What T has to be

Fix Y and k ≥ 2, and assume the Theorem at m = k − 1 (for m = 1 it is Core). Let C := C(Y), H := R(Y) over C², and **K := T_m(H)**, so i : K → H is monic and K is `grpd_m`. Since C is a groupoid, H_{cc′} := the part of H over (c, c′), and K_{cc′} has the property of the Theorem for H_{cc′}, also when (c, c′) runs through a groupoid.

> **Proposition 1.** Let t : T → Y be such that C(T) → C(Y) is invertible and R(T) → H is K → H, up to an equivalence over H. Then t has the properties 1 and 2 of the Theorem.

*Proof.*
1. R(T) ≃ K is `grpd_m`. Lemma G.
2. *t is monic.* Apply Lemma F to T → Q := T ×_Y T. C(Q) = C ×_C C = C. R(Q) = K ×_H K over C², and K → K ×_H K is invertible, since i is monic.
3. *Existence.* Let W be `grpd_k` with h : W → Y, and M := T ×_Y W → W. C(M) = C ×_{C} C(W) = C(W). R(M) = K ×_H R(W) over C(W)². By Lemma G R(W) is `grpd_m`, so R(W) → H factors through K. So the projection K ×_H R(W) → R(W) has a section, and it is monic, so it is invertible. By Lemma F M → W is invertible. Then W ≃ M → T is the factorisation.
4. *Uniqueness* is that t is monic. ∎

*Fibrewise over a groupoid* (second reading, §2). Let H → C² be a family over a groupoid, K = T_m(H), and K_{cc′} := K ×_{C²} (c, c′). Then:
- K_{cc′} is `grpd_m`, as a limit of `grpd_m` objects (K, a point, the groupoid C²);
- K_{cc′} → H_{cc′} is monic, by base change;
- a `grpd_m` object over H_{cc′} maps to H, so it factors through K over (c, c′).

So K_{cc′} = T_m(H_{cc′}), and the same holds over a groupoid of parameters. At m = 1, K = Core(H) with the new Core. Its two properties are (core-grpd), and (lift) applied to the inverse data that Theorem C′ gives on a groupoid.

## 3. The object T

**Two families over C.** For c in C let
```
H_c := the pairs (a : C, u : a → c an arrow of Y)           the restriction to C of the fibration  Λ := (C → Y) ↓ Y  over Y
K_c := the pairs (a : C, u in K_{ac})                       i_c : K_c → H_c monic
```
Let B be the classifier of the family over the groupoid C ⊔ C that is K_c on the first copy and H_c on the second (`directed-classifier.md`). It has points k_c and h_c, and its homs are all functors between the fibres.
- i is a family of functors over C, so an arrow j_c : k_c → h_c over C.
- The fibration Λ over Y has the fibres H_c over C(Y) = C. By Theorem 2 there, it is a map λ : Y → B with λ(c) = h_c. On homs λ(f) = f ∘ (–) : H_c → H_c′.

**The object.** Let [[I, B]] := ∀(W; e : I × W → B) be the object of arrows of B with *commuting* squares as its arrows, and
```
P := Y ×_{λ, B, end 1} [[I, B]]            points (y, x, g : x → λ(y))
γ : C → P,    c ↦ (c, k_c, j_c)
T := Img(γ),      t : T → P → Y
```

> **Lemma P.** For a groupoid V and arrows g : x → y, g′ : x′ → y′ of B over V, the hom of [[I, B]] from g to g′ is Hom_B(x, x′) ×_{Hom_B(x, y′)} Hom_B(y, y′), the pairs (φ, f) with φ ; g′ ≡ g ; f.

*Proof.* A map from W over V into the hom is a map ΣW × I → B with given ends, with ΣW the cylinder W ⊗ I with its ends collapsed to V, since I × – preserves colimits. The formula says that ΣW × I is the pushout Q of ΣW ∨ I and I ∨ ΣW along the diagonal ΣW of each. There is a map Q → ΣW × I, and we use Lemma F. Both sides have the four corners as their points: the full image of the corners in Q contains both pieces, so all of Q, and (img) gives its core. For the homs out of a corner q, let N be the representable of ΣW × I at q. Its homs are the products of the homs of ΣW and I. The homs of ΣW are ⊤, W, ∅ (descent at →, read). Restricted to each of the two pieces, and to ΣW, N is again the representable at q, or it starts at a later corner. Its fibres are products of those homs, so this is seen on fibres. By descent at ≡, maps of fibrations from N|_Q to a fibration F over Q are F_q ×_{F_q} F_q = F_q. So N|_Q is the representable of Q at q, by encode–decode, and the homs of Q and of ΣW × I agree. If q lies in one piece only, N|_Q is empty or a point on the other piece and the same count applies. ∎ *(C-5: in short, the statement is ΣW × I ≃ Q. The homs of the left side are products of the homs of ΣW and of I, and descent is used only to compute those of Q.)*

> **Proposition 2.** C(T) → C(Y) is invertible, and R(T) → H is K → H.

*Proof.*
1. *γ : C → Core(P) is monic.* It is a section of Core(P) → C(Y) = C. A section is monic iff the loops at its points, in the fibre, are contractible (C-4). So the question is about loops of γ(c) over c. Such a loop is an equivalence φ : K_c ≅ K_c with φ ; i_c ≡ i_c. As i_c is monic, these form a contractible object. ✓
2. *The core.* By (img), C → Core(T) is invertible. Its composite with Core(T) → C(Y) is the identity. ✓
3. *The homs.* T → P is fully faithful. By Lemma P the hom of T from c to c′ is
   ```
   { f in H_{cc′},   φ : K_c → K_c′,    φ ; i_c′ ≡ i_c ; (f ∘ –) }.
   ```
   Since i_c′ is monic, the part (φ, ≡) is a property of f: *composition with f takes K_c into K_c′.* So R(T) → H is monic. It remains to see that a map f : W → H, W any object, has this property iff it factors through K. Everything is over the groupoid C², and the property reads: W × K_c → H_c′ factors through K_c′.
   - *Only if.* The identity 1_c is a point of H_{cc}, and it lies in K_{cc}, by property 2 at m, as C is a groupoid. Put it in for the second factor. Then f ≡ 1_c ; f, as a map W → H_c′ with first component a = c, factors through K_c′. Over a = c that is K_{cc′}. ✓
   - *If.* It is enough to take W := K_{cc′}. The composition K_{ac} × K_{cc′} → H_{ac′}, over the groupoid of the (a, c, c′), has a source with the `grpd_m` datum, as a limit of such objects. By property 2 at m it factors through K_{ac′}. ✓ ∎

With Proposition 1 this proves the Theorem at k. ∎

## 4. What is used, and no circle

| Step | Uses |
|---|---|
| Lemma F | (cells), first structures, that ℕ ≃ ⊤ ⊔ ℕ |
| Lemma G | (cells), (tensor), limits |
| B, λ | `directed-classifier.md` Theorems 1 and 2 (read): (img), (cells), (prod), descent at ≡ and → |
| Lemma P | descent at ≡ and →, (img), encode–decode |
| Props. 1, 2 | (img), limits, induction on the external number k |

`grpd_1` and Core occur everywhere, for groupoids of parameters. `grpd_j` with j ≥ 2 occurs only as a *property of given objects* (Lemma G, the induction hypothesis). I searched `directed-classifier.md` and the notes it cites on descent, fibrations and wanted results for the datum with k ≥ 2, and found no use in what is needed here. The definition of `grpd_k` as Inv(ev_k) stays.

**Cost.** The row "the (∞,k)-core for k ≥ 2" now rests on (img), (cells), (prod), (tensor) and both descents, and not only on last structures and (eqv). The same holds for what uses it: "colimits and localisations of (∞,k)-categories are (∞,k)-categories", where the legs factor through the core of the colimit. No result is lost.

**Not covered.** A last signature in which the carrier has the datum and occurs in a target, such as X → A\X with X `grpd_k`, or with several carriers. The reduction in §0 does not apply there. No signature in use has this form (`reviews/signature-places-uses-check-2026-12-23.md`).

### 4.1 A carrier over a base

There is a second form of the datum, for a sort X over B: *a cell of X of level ≥ k is invertible as soon as its image in B is an identity.* The question (G-1 of the review) is whether last signatures need it.

**None in use has it.** The list of `reviews/signature-places-uses-check-2026-12-23.md` §1 has one last signature with a `grpd_k` datum for k ≥ 2, the (∞,k)-core, and it is absolute. The sheet has the relative form in first signatures only. There its entries end in the carrier, and nothing changes.

**If B has the `grpd_k` datum, the two forms agree.** The image of a cell of level ≥ k is then always invertible, so the relative datum says that every such cell of X is. So the last X over B with a map to Y over B is T_k(Y), with T_k(Y) → Y → B. This covers every groupoid B.

> **Over a general B the last structure does not exist.** For every k ≥ 1 there are B and p : Y → B such that no X over B with the relative `grpd_k` datum is last with a map to Y over B.

*Proof for k = 1.* Let B be the walking retract: points 0, 1, arrows b : 0 → 1 and b′ : 1 → 0, and b ; b′ ≡ 1. Let Y be two composable arrows f : x → y and g : y → z, with p f = b and p g = b′. Let X → Y be last.
1. (I, b) and (I, b′) have the relative datum, since b and b′ are not invertible, so an arrow of I over an identity is an identity. So f and g, as maps I → Y over B, factor through X, as f̃ and g̃.
2. ⊤ over B has the datum. So the point y : ⊤ → Y has one lift to X, up to ≡. The end of f̃ and the start of g̃ are two lifts, so they are joined, and f̃ ; g̃ exists in X.
3. f̃ ; g̃ lies over b ; b′ ≡ 1, so it is invertible by the datum of X. Then its image f ; g in Y is invertible. It is not. ∎

*For k ≥ 2* suspend this k − 1 times: b and b′ are k-cells with b ; b′ ≡ 1 along dimension k − 1, and Y is two k-disks glued along a (k−1)-disk. In step 2 take the (k−1)-disk for ⊤. ∎

In words: cells with the property over B can compose to a cell that has to satisfy it and does not. So the relative property is not closed under colimits, and closure under colimits was the reason for the clause. **There is no relative theorem to prove, and the relative datum on a carrier of a last signature would be unsound.** *(My first plan, to run §§2 and 3 over B, stops at the "if" of Proposition 2: a composite in H can lie over an identity when its two factors do not.)*

**Consequence.** With the new Core (`signature-places.md` §3) and the Theorem here, the clause on last carriers is not needed for any k, and nothing in use is lost. The definition of `grpd_k`, absolute and relative, stays for maps and for first signatures.

## 5. Tests

- *k = 2, Y = D² with α : f ⇒ g.* C = {0, 1}, H₀₁ = I, K₀₁ = {f, g}. An arrow of H₀₁ is α, and it does not lie in K. So T has the two arrows f, g and no 2-cell. ✓
- *k = 2, Y a 1-category.* K = H, every f preserves K, and T ≃ Y. ✓
- *Commuting squares are needed.* With lax squares in [[I, B]] the pairs would be (f, φ, a cell between φ ; i and i ; f), and at 1_c this only gives a 2-cell between f and something in K. In the example k = 2, Y = D² this would add 2-cells. ✓
- *Models.* The model M4 of `what-could-still-go.md` §3a ((∞,1)-categories with ×) has no descent at →, and the classifier is not available there. So this proof says nothing about it, as with the core for k = 1 (`signature-places.md` §3.2).

## 6. To be read

Done for §§0 to 3, twice. §4.1, the counterexample over a base, is read once (second reading §3).
