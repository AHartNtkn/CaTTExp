# (tensor) is independent, no finite part of it is enough, and the four comparison rules do not merge

*2026-12-23, ledger S109, S113′, S118. By "Find what was smuggled into the kernel", at the coordinator's request: the audit of `what-could-still-go.md` §3a done again for the two rules that are new on the sheet, (tensor) and (nat) by contraction. Argument level. **§§1 to 5 are read and hold** (`reviews/tensor-rule-independence-check-2026-12-23.md` and `reviews/tensor-rule-independence-second-check-2026-12-23.md`, corrections made). **§1a is read and holds** (`reviews/acyclic-families-model-check-2026-12-23.md`). I = ⟦D¹⟧. (k, j) is the case (Dᵏ, Dʲ) of (tensor): Inv(⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧).*

## 0. Outcome

1. **(tensor) does not follow from the other rules** (§1a, read). In the model 𝒦₁ every other rule holds, descent of both kinds, (cells), (img) and (prod) included, and (1, 1) fails. This answers S113′. The older model of §1 (read) shows it for all rules but descent at ≡.
2. **No finite number of cases of (tensor) gives the others** (§1a; §2 for all rules but descent at ≡). For each n the model 𝒦ₙ satisfies (k, j) for k + j ≤ n and refutes (k, j) for k, j ≥ 1 with k + j > n. The cases form a chain: each follows from the next one (§2). So the rule has to stay a family.
3. (tensor) and (nat) by contraction **hold in each earlier counter-model** in which their predecessors held (§3). So every verdict of the audit stands.
4. **(tensor), "inputs beside the carrier" at disks, (prod) and (cells) are three statements, not two** (§4): one about shapes, one about products, one about equivalences. The first two of the list are one sentence.
5. **Every rule has a wanted result** (§5). The weakest case is (prod) at two objects, which one row needs and which no other row is known to need.

## 1a. A model of all the other rules, descent at ≡ included

*Added 2026-12-23, read (`reviews/acyclic-families-model-check-2026-12-23.md`: holds, with write-ins M-1 to M-4). It answers S113′ and S118, and it makes §1 and the models of §2 unnecessary. They are kept because they are read and because §4 cites them.*

**Idea.** Leave objects, maps, ⊗, × and arrows exactly as in Cat_ω. Read a 2-cell as a *family* of 2-cells f → g, indexed by a space K. Interchange acts on each member. The one danger is (eqv): an invertible family has to be one cell of type ≡. A family of invertible cells f → g is a map from K to a space of paths. If K is acyclic, every such map is constant. A family of cells that are not invertible need not be.

**K.** Let K be a connected space that is not contractible and has the homology of a point, for example BH for Higman's group H. Its suspension is simply connected without homology, so ΣK ≃ ⊤.
> **Lemma A.** For a space X with points f, g, the constant families give an equivalence Path_X(f, g) → Map(K, Path_X(f, g)).

*Proof.* If one side is empty, so is the other. Otherwise Path_X(f, g) ≃ Ω_f X, and Map(K, Ω_f X) ≃ Ω_f X × Map_*(K, Ω_f X) ≃ Ω_f X × Map_*(ΣK, X) ≃ Ω_f X. ∎

A general space Y does not have this property: Map(K, K) contains the identity, which is not constant.

**The model 𝒦ₙ, n ≥ 1.** Objects, maps, ⊗ and all structure are those of Cat_ω. A k-cell with k ≤ n is a k-cell. **For k > n, a k-cell of Z is a map from K to the k-cells of Z that is constant on the boundary of dimension ≤ n.** The same for cells between multimaps, with values in the multimaps. Cells of type ≡ are paths, as always, and |c| is the constant family. For a polygraph W let
```
Φₙ(W)  :=  (W × K) ⊔_{skₙW × K} skₙW
```
Then ⟦Θ⟧ = Φₙ(Θ) for directed Θ, and ⟦Dᵏ⟧ = Dᵏ for k ≤ n. In particular ⟦D⁰⟧ = ⊤ and ⟦D¹⟧ = I.

> **Theorem.** 𝒦ₙ satisfies every rule of the sheet except (tensor). For k, j ≥ 1 it satisfies (k, j) iff k + j ≤ n.

**(tensor).** If k + j ≤ n, nothing is changed. Let k + j > n. If k, j ≤ n, the right side of (k, j) is Dᵏ ⊗ Dʲ, and the left side has a K-family of cells in place of its top cell, or of each cell above dimension n. The space of (n + 1)-cells with the boundary of a generator is ⊤ on the right and K on the left. Now let k > n or j > n. The right side Φₙ(Dᵏ) ⊗ Φₙ(Dʲ) contains a generator a ⊗ b with dim a, dim b in 1, …, n and dim a + dim b = n + 1. It occurs once there, and in a K-family on the left. ∎ *(M-4 of the reading: the comparison map makes the family of a ⊗ b constant, and it is not constant on the left, as a map to an ω-category with the free E_{n+1}-monoid on K as (n + 1)-cells shows.)* For n = 1 and k = j = 1: a square I ⊗ I → Z has one 2-cell, and a diagram ⟦D¹ ⊗ D¹⟧ → Z has a family. At Z := ⟦D¹ ⊗ D¹⟧ the generic family is not constant.

**(coh′), (coh-β).** K is a colimit of points and ⊗ preserves colimits, so K ⊗ A ≃ K × A ≃ A ⊗ K. The diagonal of K gives
```
Φₙ(W ⊗ W′) → Φₙ(W) ⊗ Φₙ(W′),      (w ⊗ w′, x) ↦ (w, x) ⊗ (w′, x)
```
It is well defined, since a cell of dimension ≤ n of W ⊗ W′ is a product of cells of dimension ≤ n, on which nothing depends on x. It is coassociative and counital, because the diagonal of a space is. Φₙ is a functor on maps of free shapes, which send skₙ to skₙ, and it preserves the pushouts that build a pasting context. So composition across objects exists, and the argument of §1 applies word for word: a cell of Θ₁ ⊗ … ⊗ Θₘ gives a cell of ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₘ⟧, and two coherences with the same value are joined as in Cat_ω. *Only coherences are claimed to be joined,* and they sit on the diagonal of K. Φₙ(Θ) has other cells too: for α : f → g and β : g → h above dimension n it contains (α, x) · (β, y) with x ≠ y, since g carries no point of K. So the space of all cells f → h is not contractible, and it need not be.

**(eqv).** Let t : f → g be an invertible k-cell.
- k ≤ n: as in Cat_ω.
- k = n + 1: f and g are single cells (or maps), and t is a family of invertible cells t_x : f → g. By completeness in Cat_ω it is a map from K to the space of paths from f to g. By Lemma A it is the constant family of one path c, so t ≡ |c|.
- k > n + 1: f and g are families, and t is a family of paths f_x ~ g_x, constant where it has to be. That is a path from f to g.

So Inv(t) is a property, and it says that each t_x is invertible. In particular, for a constant family Inv(t) is Inv of its one value.

**The remaining rules** mention ⊗, ×, maps, arrows and cells of type ≡, and otherwise only the clause for ⟦Dᵏ⟧. *(M-3 of the reading: the data `grpd_k` and `trunc n` also mention ⟦Dᵏ⟧ for k ≥ 2. By Lemma A they mean the same as in Cat_ω.)*
- *First and last structures, inputs beside the carrier, (nat), (nat-β).* A k-cell between multimaps (L, R ▸ A) is a map L ⊗ Φₙ(Dᵏ) ⊗ R → A relative to the boundary, and ⊗ preserves colimits. So entries are maps out of colimit-preserving constructions as in Cat_ω, and the clause for ⟦Dᵏ⟧ holds by definition.
- *(prod).* The cells to be inverted are Gray cells x ⊗ y of arrows, so constant families, and inverting them means the same as in Cat_ω.
- *(img), (cells).* `grpd_1`, Core, Img and the family D of all disks are written with [I, –], ⊗ and arrows only. They are those of Cat_ω, and so are the two rules. (D on the sheet has only arrow entries, so its fibres are the disks of Cat_ω and not the ⟦Dᵏ⟧ of 𝒦ₙ. If (cells) were stated with the ⟦Dᵏ⟧, it would hold as well: X → Y is a retract of Map(K, X) → Map(K, Y), by the constant maps and evaluation at a point.)
- *(effective) at → and at ≡.* Fib(X), T E, L, Q, P, G_∼(h) and both bases contain maps, arrows and cells of type ≡ between them. So the rule is that of Cat_ω. ∎

*Where the earlier attempts stood.* The datum of `cells-of-structures.md` §3 (an idempotent) vanishes on invertible cells, but does not commute with interchange. The second copy of §1 commutes with interchange, but vanishes on invertible cells only by (D), which descent at ≡ does not respect. A family over a space commutes with everything, and Lemma A makes it vanish on invertible cells for a reason that lies in K and not in the objects.

**Consequences.**
1. **(tensor) is an assumption, and a proof is not to be looked for.** It is on the list of rules for its 21 rows. In words it says that a cell of dimension k is no more than what the arrow and ⊗ make of it: the other rules fix the arrow ⟦D¹⟧ and leave the higher disks free.
2. **No finite part of it is enough,** now without a proviso.
3. **"A 2-cell of Z is an arrow of a hom of Z" fails without it** (Q4 of the second check). In 𝒦₁ an arrow of Hom_Z(x, y) is a map I ⊗ I → Z with two sides collapsed, so one 2-cell, and a 2-cell is a family of them. At Z := ⟦D²⟧ the generic 2-cell comes from no arrow of Hom_Z(0, 1). In 𝒱₁ of §1 it fails in the same way: there an arrow of Hom_Z(x, y) is a 2-cell of Z_V, and a 2-cell is one of Z_X. At Z := ⟦D²⟧ the second copy is not in the image of i. So this row is lost without (tensor), and not only its known proof.

## 1. An earlier model, 𝒱₁, without descent at ≡

**Idea.** `cells-of-structures.md` §3 let a 2-cell carry an extra datum. It had to cut off at dimension 3, because the interchange with a 1-cell respects the datum only up to a directed 4-cell. Here the datum is a second 2-cell, in a second ω-category. Interchange acts on each separately, and nothing has to commute.

**Objects.** An object Z is a retract of ω-categories, i : Z_V → Z_X and r : Z_X → Z_V with r i ≡ 1, such that
> (D) r is 0-truncated: for every T the map of spaces Map(T, Z_X) → Map(T, Z_V) has discrete fibres. In particular an invertible cell of Z_X over an identity is an identity.

Maps are maps of such diagrams. Without (D) this is 𝒯 := Fun(Ret, Cat_ω), where everything is computed at the two places V and X. An ω-category C is the constant diagram (C, C). I, ⊤ and ℕ are constant.

**Closed structure.** ⊗ and × on 𝒯 are taken at each place. If r_Z is 0-truncated, so is that of the residuals A\Z, Z/A and of the function objects, since lifts along a 0-truncated map form a set. So 𝒱₁ ⊂ 𝒯 is reflective, with reflection 𝓛 compatible with ⊗ and ×, and it is presentable and closed. For constant A, A\Z is taken at each place. In particular [I, Z] is.

**Cells.** Objects and arrows are as in 𝒯: maps ⊤ → Z and I → Z, so those of Z_V. **For k ≥ 2 a k-cell of Z is a k-cell of Z_X whose boundary of dimension ≤ 1 is in Z_V.** This is represented. For a polygraph W let Φ(W) be the diagram with V-part W and X-part two copies of W glued along the 1-skeleton. The first copy is i, and r is the fold. Then ⟦Θ⟧ = 𝓛Φ(Θ) if the cells of Θ are directed (cells of type ≡ are contracted first), and ⟦D⁰⟧, ⟦D¹⟧ are ⊤ and I. A 2-cell between maps f, g : A ⊗ I → Z is a pair t = (t°, t_x): a 2-cell t° of 𝒱₁, and a second 2-cell t_x : f_X → g_X with the same image in Z_V.

> **Theorem.** 𝒱₁ satisfies the rules of the sheet except (tensor) and (effective) at ≡. Both fail.

**(tensor) fails.** ⟦D¹⟧ ⊗ ⟦D¹⟧ is the constant I ⊗ I, and ⟦D¹ ⊗ D¹⟧ is Φ of the square, whose X-part has two 2-cells. A map from the second to Z is a square with a pair (t°, t_x), and one that comes from I ⊗ I has t_x = i-part of t°. Take for Z the diagram ⟦D¹ ⊗ D¹⟧ itself. ∎

**(coh′), (coh-β).** The cells of a kernel context are those of Φ. The diagonal gives maps Φ(W ⊗ W′) → Φ(W) ⊗ Φ(W′): the first copy goes to the first ⊗ the first, and the second to the second ⊗ the second. They agree on the 1-skeleton, whose cells are products of cells of dimension ≤ 1. They are coassociative, with Φ(⊤) = ⊤. Φ preserves the pushouts that build a pasting context from its disks. *So the claim is:* 𝒱₁ is enriched in ω-categories over ⊗, with Hom(A, B) given by the maps A ⊗ Φ(Θ) → B. The Segal condition is that Φ preserves these pushouts, completeness is (eqv) below, and composition is given by the diagonal. So a cell of Θ₁ ⊗ … ⊗ Θₙ gives a cell of ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧. That is the total cell in the operation case, and two cells with the same value are joined as in Cat_ω.

**(eqv).** For arrows and maps it holds at each place. Let t = (t°, t_x) be an invertible 2-cell f → g. Then t° gives a path from f to g in the space of maps. Compare t_x with the i-part of t°. They differ by a loop at f_X in a space of maps to Z_X, which is trivial in Z_V. By (D) it is trivial, in exactly one way. So t ≡ |c| for the path c. The same argument works for k ≥ 3. *This is the only place where (D) is used.*

**First and last structures, inputs beside the carrier, (nat), (nat-β).** 𝒱₁ is presentable and closed, and the entries are maps out of A ⊗ ⟦Dᵏ⟧ ⊗ B. For a source N ×_P X: at each place pullback along a fibration preserves colimits. It also respects 𝓛. Let Z be in 𝒱₁, and let R → P represent the maps N ×_P Y → Z. Then R satisfies (D) relative to P, by the argument on lifts, and so R is in 𝒱₁. (The argument is that of Lemma G in `what-could-still-go.md` §3a.) (nat) by contraction is the Yoneda lemma in the category of structures, as in Cat_ω.

**(prod).** At each place it holds. The mixed cells of two arrows are Gray cells, so t_x is the i-part of t°, and to invert one is to invert the other.

**(img).** The core is taken at each place, since `grpd_1` speaks of [I, –]. So is Img(g), as its signature has only [I, –] and maps. It satisfies (D), because G and L do.

**(cells) holds.** The disks of (cells) are built with ⊗ from I, so they are constant. But the parameters are the groupoids of 𝒱₁, and they see Z_X: Core([D, Z]) is Core([D, Z_V]) with Core([D, Z_X]). So if Cell(f) is invertible, f_V and f_X are equivalences in Cat_ω. ∎

**(effective) at → holds.** A fibration of 𝒱₁ is a fibration at each place, with i and r maps of fibrations, since T E, L, Q and Inv(P) use limits and [I, –] only. In 𝒯 the rule holds because it holds in Cat_ω, and because the transitions of G_→(h) are maps of fibrations (`descent-single-rule-soundness.md` §2). It remains to see that the pushouts taken at each place satisfy (D).
- *A map is 0-truncated on cells iff it is on objects and on all homs.*
- *S = A ⊗ I.* Its homs within an end are those of A. Its crossing hom from (x, 0) to (y, 1) is the fibre over y of T(x ↓ A), the free fibration on x ↓ A. Indeed maps of fibrations from (x, 0) ↓ S to a family with ends E₀, E₁ and transport h are the points of E₀ over x. So the end 1 of (x, 0) ↓ S is free on the end 0, which is x ↓ A. This is a finite limit of copies of A and [I, A]. So A_X ⊗ I → A_V ⊗ I is 0-truncated if A_X → A_V is.
- *G_→(h).* Its homs over S are homs in the fibres of E₀ and E₁, after transport. The maps E_{k,X} → E_{k,V} ×_{A_V} A_X are 0-truncated. So G_X → G_V is 0-truncated. ∎

**(effective) at ≡ fails.** Let A := (⊤, {i, x}) and B := C := ⊤. The pushout has the V-part ⊤ and the X-part S¹, so in 𝒱₁ it is ⊤. Let F := ({∗}, {i, u, v}), as a family over B and over C. Glue the two by the map h over A that is the identity at i and the swap of u and v at x. The glued total, reflected, has the X-part {i, w}, and it does not restrict to F. ∎ This is the failure of gaunt ω-categories (model M3) in another place: gluing along ≡ makes loops, and (D) kills them.

*Whether descent at ≡ helps* was open here. It does not (§1a).

## 2. No finite part of (tensor) is enough

Put n for 1 in the definition of the cells: cells of dimension ≤ n are those of Z_V, and for k > n a k-cell is one of Z_X with its boundary of dimension ≤ n in Z_V. So Φₙ(W) is two copies of W glued along the n-skeleton.

> **Corollary.** 𝒱ₙ satisfies the same rules as 𝒱₁, and it satisfies (k, j) iff k + j ≤ n, for k, j ≥ 1.

*Proof.* The diagonal is well defined, since a cell of dimension ≤ n of W ⊗ W′ is a product of cells of dimension ≤ n. (eqv) is checked in the same way for dimension > n, and holds at each place below. The other arguments do not mention ⟦Dᵏ⟧ for k ≥ 2. If k + j ≤ n, both sides of (k, j) are the constant Dᵏ ⊗ Dʲ. If k + j > n, the left side has two top cells in its X-part. If k, j ≤ n, the right side is constant and has one. In general its X-part is Φₙ(Dᵏ)_X ⊗ Φₙ(Dʲ)_X. For k ≤ n < j that has two top cells, but the cells a ⊗ b with a and b of dimension ≥ 1, b of dimension ≤ n and dim a + dim b > n occur once there and twice on the left. If k, j > n, the cell of dimension n + 1 that is a product of cells of dimensions 1 and n occurs once on the right and twice on the left. ∎

This settles the conjecture of `tensor-pairs-from-the-square.md` §3 for all rules but descent at ≡, by another model than ⊠ₙ. (At n = 1 the tensor ⊠₁ makes every square of A ⊗ I commute, and then (effective) at → fails by the example of `descent-comparison-form.md` §4a. In 𝒱ₙ the tensor stays the Gray tensor, and only the reading of the disks changes. That is why descent at → survives.) So the family (1, j), for all j, is what is assumed.

*It is a chain, and not a list of independent cases.* 𝒱ₙ refutes all (1, j) with j ≥ n at once, and it cannot be otherwise:

> **Proposition.** (1, j + 1) gives (1, j).

*Proof.* Let s : ⟦Dʲ⟧ → ⟦Dʲ⁺¹⟧ be the source, and d : ⟦Dʲ⁺¹⟧ → ⟦Dʲ⟧ the map that sends both j-cells to the top cell and the top cell to its identity. So s ; d ≡ 1. This gives I ⊗ s and I ⊗ d with composite 1. There are maps s′ : ⟦Q_{1,j}⟧ → ⟦Q_{1,j+1}⟧ and d′ back in the same way: s′ sends the generator (a, b) to (a, s b). d′ sends (a, b) to (a, d b) for b of dimension ≤ j, and (a, b) for the top cell b to the identity of (a, d b), moved by a coherence to the type that is needed. s′ ; d′ ≡ 1, by uniqueness of maps out of ⟦Q_{1,j}⟧. Both squares with c_{1,j} and c_{1,j+1} commute up to ≡, as one sees on generators by the coherence rule. So c_{1,j} is a retract of c_{1,j+1}, and a retract of an invertible map is invertible: if g inverts c_{1,j+1}, then (I ⊗ s) ; g ; d′ inverts c_{1,j}. ∎

So any infinite set of j is enough, and no finite one is.

## 3. The two rules in the earlier models

| Model | What it refutes | (tensor) | (nat) by contraction |
|---|---|---|---|
| 𝒢, 𝒬 (degrees) | (prod) at n = 0; at n = 2 | holds: shapes sit in degree 0 | holds |
| idempotents split (`img-is-independent.md`) | (img) | holds: 𝓛 is strong monoidal, and ⟦Θ⟧, ⟦D¹ ⊗ Dʲ⟧ are those of Cat_ω (`img-is-independent.md` §2) | holds |
| 𝒩 (`cells-and-ghost-disks.md` §2.7) | (cells) | holds: least marks are closed under ⊗ | holds |
| M3, gaunt | (effective) at ≡ | holds: all shapes are gaunt | holds |
| M4, (∞,1)-categories with × | (effective) at → | holds: the 2-cell of ⟦D¹ ⊗ D¹⟧ is invertible there | holds |
| M5, spaces | the ends clause | holds: all shapes are ⊤ | holds |
| M1 | (nat) | holds: only the first structure of (X, z, s) is changed | **fails**, since the old (nat) is an instance. The present (unit) fails too, so M1 does not separate (nat) any more |

(nat) holds wherever maps out of σ behave as in a category, by the Yoneda lemma. The old and the new form have the same strength (`morphisms-by-contraction.md` §4), so nothing else could change.

**(nat-β) has gained a reason.** In the second audit it gave no equation that a user sees, and its reason was to compute (model M2). In the present form the morphism 1_σ is written with it at every entry that is not a carrier, and (nat) speaks of 1_σ. So (nat) and (nat-β) are one rule in two lines, and M2 is no longer a model of a statement on the sheet. (coh-β) is still as before.

## 4. Do the rules reduce to fewer?

**One sentence covers (tensor) and the shapes in "inputs beside the carrier":**
> *A diagram of shape Θ₁ ⊗ … ⊗ Θₙ in the multimaps (L, –, R ▸ A) is a multimap (L, ⟦Θ₁⟧, …, ⟦Θₙ⟧, R ▸ A).*

At n = 1 it is the clause of §6 for Δ = Dᵏ, "a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧". At n = 0 it says nothing. At n ≥ 2 it is (tensor), given n = 1. The chapter can say it in this form. As rules the two stay apart: 𝒱₁ satisfies n = 1 and refutes n = 2. And (tensor) is better as Inv of a closed map, as it is now.

**(prod) is not about shapes.** 𝒢 and 𝒬 satisfy (tensor), (shape) and (cells), and refute it. It speaks of all objects, and it has content already for two sets, where no shape and no cell occurs.

**(cells) is not about ⊗.** 𝒩 satisfies all the others. 𝒱₁ satisfies (cells) and refutes (tensor). So neither helps the other. They meet in what a user reads: with (tensor), the disks in (cells) are the disks ⟦Dᵏ⟧.

| | shapes, n = 1 | (tensor) | (prod) | (cells) |
|---|---|---|---|---|
| 𝒦₁ (and 𝒱₁) | yes | **no** | yes | yes |
| 𝒢, 𝒬 | yes | yes | **no** | yes |
| 𝒩 | yes | yes | yes | **no** |

So there are three subjects: what a shape is as an input, what a product is, and when a map is an equivalence. No two of them imply each other, so a rule that covers two would have to be stronger than both. None is known.

## 5. The wanted result behind each rule

From `wanted-results.md` §3.2, checked for the two new rules. Each entry is a result that fails, or has no proof, without the rule.

| Rule | Wanted result |
|---|---|
| (coh′) with (coh-β) | all laws of composition; transport along an equivalence, and that it computes at refl |
| (eqv) | a structure moves along an equivalence that a user has proved |
| first structures | ℕ, free objects, colimits |
| last structures | limits, function objects, streams |
| inputs beside the carrier | a natural transformation is a map with one more input; currying |
| (nat) with (nat-β) | two maps out of ℕ that agree on 0 and suc are equal. Without it a first structure is only weakly first |
| **(tensor)** | the Yoneda lemma, and that comma projections and free fibrations are fibrations. 21 rows, 8 of them in part. In 𝒱₁ a square cannot be built from its sides and a 2-cell |
| (prod) at n = 0 | an argument can be discarded: constant functions |
| (prod) at n = 2 | a function of two arguments is a function on pairs |
| (img) | an object of the full subcategory on a property has the property. The property has to be one that is not closed under retracts, such as "has two elements": for commutative monoids the weaker statement of `img-is-independent.md` §3.5 would do |
| (cells) | an equivalence can be tested on cells; a fully faithful and surjective functor is an equivalence |
| (effective) at ≡ | ΩS¹ ≃ ℤ, disjoint coproducts, ℕ is a set |
| (effective) at → | homs of a suspension, paths in a graph, the category of the fibres of a family |
| opaque definitions | **none.** They add no strength, and are there so that a proof can be replaced without checking its uses again |

**No rule is without a result.** Two remarks for whoever wants the list shorter.
- **(prod) at n = 2 has one row of its own,** functions on pairs. Other proofs use it, but they have a longer way round, or need only the case where one factor is a groupoid. If that row were given up, this would be the first rule to go.
- **(tensor) at high dimension.** The rows use (1, j) for the j of the cells that occur in them, and statements about all n-categories use every j. So no j is without a use, although most results for ordinary categories need j = 1 only.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§1, 2 | done, `reviews/tensor-rule-independence-check-2026-12-23.md` |
| A reading of the Proposition of §2 (short) and of §§3 to 5 | done, `reviews/tensor-rule-independence-second-check-2026-12-23.md` |
| Whether "a 2-cell is an arrow of a hom" fails without (tensor) | done: it fails, in 𝒦₁ and in 𝒱₁ (§1a, consequence 3) |
| (tensor) from all rules, descent at ≡ included | answered by §1a: no |
| A reading of §1a | done, `reviews/acyclic-families-model-check-2026-12-23.md` |
