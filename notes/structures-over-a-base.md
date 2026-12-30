# Structures over a base: the rules for ⋆, unified

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** (`reviews/structures-over-a-base-check-2026-12-28.md`): it holds, and the citations that the reading asks for are written in. Anthony accepted the typing rules of `structures-over-the-sort-sheet-text.md` and asked for an effort to unify and simplify them. This is one attempt. "Check kernel derivations and decidability" made another, independently: `reviews/universe-rules-simplification-attempt-2026-12-28.md`. They are compared in §10. It is on the sheet (§§6 to 8). f ; g is f first.*

## 0. Result

> **A base is an object over Γ, or ⋆.** With this one definition, the separate section on ⋆ goes. ⋆ gets no carrier rule, no fullness entries, no form of total and no clause of (nat) of its own. Descent stops being an assumption of its own and becomes (lift) into ⋆.

| Accepted text | Now | Where |
|---|---|---|
| carriers over ⋆, beside carriers over an object | one paragraph, over a base B | §1 |
| full in ⋆: d, d′, two equations, "not declared over a family" | full over B: two ordinary entries d and e, shared with Img | §2 |
| the sources K\X with K := El_t, and N ↓ X, X ↓ N over ⋆ | the clause X.N of the sheet, with a base for P. The first is the case N := ⊤ | §3 |
| three forms of a fixed family | two: a leaf, or a structure over a core. A total is a structure | §4 |
| a core is Core(Z), ⊤ or a fibre product of cores | Core(Z) | §4 |
| (nat) also at a cell ≡ between fixed families | (nat) at a covariant expression or a base | §5 |
| cells into ⋆ after the source or before it | after it | §6 |
| (effective), with the table of glued objects | (lift) for cocones, tested on ⋆ | §7 |

## 1. The text

> **Bases.** A *base* B is an object over Γ, or ⋆. A map S⃗ → ⋆ is a *family*, written F : (S⃗ ▸ ⋆), and is notation for F : Fib(S₁ ⊗ … ⊗ Sₙ) (§7). f ; F is the pullback. A cell F → G stands after the source. It is a map of the total objects over S⃗, which need not preserve lifts, and F ≡ G is an equivalence over S⃗.
>
> **Carriers over a base.** In a first signature a carrier may be declared as X : ⋆ over B. This gives p : X → B, and an entry that ends in X is declared *over* a term of B:
> ```
> d : S⃗ → X  over w        w : (S⃗ ▸ B)           stands for  d  and  o_d : d ; p ≡ w
> r : u → v   over ω        ω : w_u → w_v          stands for  r  and  o_r : r ▹ p ≡ ω, moved along the cells o of u and v
> ```
> and the same with ≡. For B = ⋆ the family p is written El, and El_t is t ; El. Over ⋆ an entry → has to go between multimaps, and an entry ≡ between multimaps, arrows, or cells ≡ (§7a, *Corrected*).
>
> **Terms of ⋆.** Over the entries of a signature these are
> ```
> t ; G                  t a term,  G a family over Γ, or the El of a carrier
> U_Y(Ψ) → Core(Z)       Ψ first or last, in the objects over Core(Z) (§4a). In its places stand objects over Γ, and terms of ⋆
> ```
> *Reason:* a morphism preserves El, and so everything built from it. It does not preserve X, so "constantly X" is not a term of ⋆.
>
> **Full.** X is *full over B* if it has the entries
> ```
> d : a → b  over g            for a, b : X  and  g : a ; p → b ; p
> e : d ≡ r  over κ            for a, b, g as in d,  r : a → b  and  κ : g ≡ r ▹ p
> ```
> In words: every arrow g of B between images has a chosen arrow over it, and every arrow over g is the chosen one.
> ```
> Img(g)  :=  μ( X full over L;   j : G → X over g )                       for g : G → L
> U       :=  μ( X full over ⋆;   nat : ⊤ → X over ℕ;   fun : Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b);
>                                 sum : Core{a : X, c : El_a → X} → X over (a, c) ↦ ⊤ ↓ (c ; El) )
> ```

In X.N the middle object P is a base. In a cone, a cell between terms of a base B is an entry. (lift) for a first signature that is a cocone, that is, with all sources over Γ, may be tested on ⋆ (§7).

## 2. Full

*Changed on 2026-12-28, after the first encoding in Rocq. The first version of e was "d(r ▹ p) ≡ r over 1, for r : a → b in X". It is in §2a, with the reason for the change. The new e is **read and holds** (`reviews/full-over-a-base-entry-e-check-2026-12-28.md`).*

**Sources.** That of d is H := X ↓ X := ∀(W; a, b : W → X; g : a ; p → b ; p). That of e is
```
E  :=  ∀( W;  h : W → H;  r : h ; a → h ; b;  κ : h ◃ g ≡ r ▹ p )
```
Both are covariant expressions, so both entries are entries of the grammar, a cell → and a cell ≡, and both are declared over a cell of B like every other entry. The exception goes.

Two points that the notation hides, both found when E was checked in Rocq (`rocq/Core/FullOver.v` (5), S150):
- *E is a structure over X, B, p only.* H is the former X ↓ X inside E, and a, b, g are its generators. E is not a structure with H, a, b, g as parameters. The arguments of a former are leaves, and a generator term is none. Written with those parameters, E is refused as the source of e (`e_source_params_refused`).
- *κ is up to associativity.* h ◃ g ends at h ; (a ; p), and r ▹ p ends at (h ; a) ; p. So κ is a cell between r ▹ p and h ◃ g moved along the two associativity cells, which is one coherence (`moved_whisker`). With this reading, the signature (d, o_d, e, o_e) is accepted and Img(g) is formed (`e_signature`, `kappa_moved`).

**The cell of e.** Its ends are h ◃ d and r. By the schema h ◃ d lies over h ◃ g, by h ◃ o_d, and r lies over r ▹ p. So e has to be declared over a cell h ◃ g ≡ r ▹ p, and κ is one. o_e is e ▹ p ≡ κ, moved along h ◃ o_d. The one cell that this uses is
```
(h ◃ d) ▹ p  ≡  h ◃ (d ▹ p)
```
- *For an object B* it is a coherence. No lift cell and no (nat) occur.
- *For B = ⋆* it says that transport commutes with base change along h. It is **derived**, and not a rule that comes with ▹. Rocq has a proof in the kernel's table, for any cell and any h (`rocq/Core/TransportBaseChange.v`, [base_change_ok]), also for the cells over X (`rocq/Core/TransportOverBase.v`). With it the signature with d, o_d, e and o_e is well typed there (`rocq/Design/OverSortPair.v`). By (tr) of the sheet, §11, d ▹ El is α after the map (e, w) ↦ (e, the arrow of X at w) into the comma object T E. For h ◃ d the map is the same one after h, up to the uniqueness of lifts into T E, which is (unit) for a last structure. The proof uses no property of d and no descent, so there is no circle. The present kernels check it too (`checker/vignettes/102-transport-base-change.ktt`), and the signature with all four entries over ⋆ with its (lift) (vignette 103). The same cell is used for every entry over ⋆ whose ends contain a whiskered cell: it is part of "what u lies over, computed from u", and has to be written once. *(Found by "Encode the universe rules in Rocq", 2026-12-28. An earlier version of this section said that coherences are enough at every base.)*

> **Claim.** The data (d, o_d, e, o_e) are a property. They exist iff the comparison c : [⟦D¹⟧, X] → H, which sends r to (its ends, r ▹ p), is invertible. So they are equivalent to the data (d, d′, c ∘ d ≡ 1, d′ ∘ c ≡ 1) that the sheet had.

*Proof.* Let π : E → H be the generator h.
1. A pair (d, o_d) is a section s of π: s := [1, d, o_d⁻¹]. A pair (e, o_e) is a cell π ; s ≡ 1 of maps E → E over H: its part at r is e, and its part at κ is o_e. So the data say that E is contractible over H, by a center and a contraction. That is a property, since being contractible is one, and it holds iff π is invertible.
2. The map j : [⟦D¹⟧, X] → E, r ↦ (c r, r, the lift cell of c), has the inverse (h, r, κ) ↦ r. For the composite on E, κ joins g to r ▹ p, so h is joined to c(r), and the pair (h, κ) is contracted. And j ; π ≡ c. So π is invertible iff c is. ∎

*The free loop.* `structures-over-the-sort.md` §2 warns that "d over g" may not be added to the old entries. That is right: it would repeat c ∘ d ≡ 1. Here it is that equation. Without o_e there would be a free loop, and declaring e over κ removes it.

### 2a. Three ways to write the second entry

| | What has to be written before the signature can be formed |
|---|---|
| d(r ▹ p) ≡ r over 1, source [⟦D¹⟧, X] (the first version) | the map c. d(r ▹ p) is c ◃ d, whose ends are c ; a and c ; b and not the ends of r, so r is moved along two lift cells. "1" is then a cell (c ◃ g) ≡ (r moved) ▹ p. Its body is the lift cell of c at g, a (nat) former, and a lemma that compares (nat) with moving along ≡, by contraction and (nat-β). Correct, but the text "over 1" hides a derivation |
| an inverse of c, as two maps and two equations | the map c. The equation d ; c ≡ 1 ends in H, which has a leg into B. So it is no first entry until it is unfolded, and then it needs the same lift cells. Over ⋆ the leg ends in ⋆, which is the exception that §2 removes |
| **d ≡ r over κ, source E** | over an object, nothing. Over ⋆, that transport commutes with base change, which the schema of cells over ⋆ needs anyway. h, r and κ are generators of E. The map c does not occur in the declaration |

The third is taken. The checker has to know what it knows for every other entry, and c with its lift cells moves to the proof that Img(g) → L is fully faithful, where it belongs.

So one map d takes the place of d and d′, and Img and U use the same two lines.

## 3. Sources

For P := ⋆, N := ⊤ and n := ⊤, a point of N ↓ X is a point x of X and a map ⊤ → El_x. So ⊤ ↓ X is the total object of El, and a map "c : El_a → Y for a in W" is an entry with source ⊤ ↓ W, over a ; El. So the place El_t beside a carrier is an instance of X.N.

*Sound.* In a last entry one needs that X ↦ N ↓ X preserves colimits over P. For P := ⋆ and x : X → ⋆ the projection N ↓ X → X is a cocartesian fibration: an arrow x → x′ sends n_z → El_x to its composite with transport. X ↓ N → X is a cartesian one. So the total over a colimit is the colimit of the totals, by (universal) and (universal)⁻, both derived. The variance of n plays no part, since N is fixed. Note that x := a ; El is an earlier entry a followed by El. It is not an entry that ends in ⋆. In a first signature these are covariant sources, as already read.

## 4. Terms of ⋆

**The total is a structure.** For F over S := Core(Z) and G over the total of F,
```
∫_F G  =  U( ∀( W over S;  a : W → F over S;  b : ⊤ → a ; G ) )
```
since a cell from the constant family ⊤ to a ; G is a section of G along a. Hom_⋆(A, B) is ∀(W; r : A → B), with A and B constant on W: this is the Hom of the sheet at C := ⋆. So the value of `fun` is a Hom and the value of `sum` is a comma object, both in ⋆.

**A cell of ⋆ in a cone is no new kind of entry.** For F over A and G over A′, with a : W → A and b : W → A′ earlier, a cell r : a ; F → b ; G is a map out of W ×_A F into the total of G over W → A′. Its source is a pullback of W along a fibration, which is (ext) of sheet §11.

**What it costs.** The old form ∫_F G was allowed over a source with arrows. Now `sum` starts from Core{a, c}.
- *For X full over ⋆ nothing is lost.* Let w be a family over any S whose fibres over Core(S) are in X by a map s : Core(S) → X over w. Let P := {s in S, x in X, El_x ≡ w_s}, made of invertible cells. P → S is fully faithful since X is full, and s gives a section over Core(S). By (E′) it is invertible, so w is classified by a map S → X.
- *For X not full* an entry like `sum` is not functorial in c. Every example of `structures-over-the-sort.md` other than U has core sources already. If a result wants the other form, it is one more line in the list of terms of ⋆.

**One head.** ⊤ → Core(⊤) and Core(X) × Core(Y) ← Core(X × Y) are invertible, and so is the map for a fibre product, since Core is a last structure. For a fibre product over a directed K this uses that ι : Core(K) → K is monic. A family over ⊤ whose value is an object over Γ is a leaf. So the check reads one head, Core.

**One grammar.** The places of Ψ hold objects over Γ and terms of ⋆. This is the condition "fixed" of the sheet, with terms of ⋆ allowed. The check is the check of a signature.

### 4a. What "over Core(Z)" means

*2026-12-28, ledger S157. Found by "Review the Rocq port" in the review of the new Rocq kernel. **Read against the soundness proofs, holds** (`reviews/core-base-fibrewise-soundness-reading-2026-12-28.md`): no step of the proofs changes, and no other entry gets through.*

The sheet asked that Ψ is over Core(Z), and that its sources are fibre products over Core(Z). That is half of the condition of Lemma T-1 (`reviews/structures-over-the-sort-two-bases-check-2026-12-27.md` §3). The other half is that every entry lies over the projection of its source. It was in `fixed-families-by-their-form.md` §1 ("every other entry lies over S") and was lost in the shorter text.

**The example.** Let the outer signature have X and c : ⊤ → Core(X). Take
```
Ψ  :=  ( W;   p : W → Core(X);   r : p ≡ ! ; c )          last
```
Its one source is W, which is a fibre product over Core(X). A map V → ∀Ψ is a map V → Core(X) with a cell to the constant map c. So ∀Ψ ≡ ⊤, with p the point c, and at z the family is the object of cells z ≡ c. Let h : (X, c) → (X′, c′) be a morphism. If the family were a term of ⋆, then by the clause of (nat) for such terms it would be preserved:
```
U(Ψ)  ≡  Core(h)^* U(Ψ′),       at z:    (z ≡ c)  ≡  (h z ≡ c′)
```
For X := ⊤ ⊔ ⊤ and X′ := ⊤ this is ⊤ ≡ Core(⊤ ⊔ ⊤) on total objects. It is false. The first structure (W over Core(X); k : ⊤ → W over c) is refused already by the condition on sources. It gives the same family.

**The reason.** The proof that U(Ψ) is preserved replaces a map V → k^\*U(Ψ′) over Core(Z) by a map V → U(Ψ′) over Core(Z′), for k := Core(Z(h)). So a structure over Core(Z) has to be the same as a structure over Core(Z′) along k. That holds for maps and cells *over* the base. It fails for an entry that ends in the base, since k need not be monic. The points of Core(Z) are points of X, and equality of points of X is not preserved, for the same reason as X itself.

**The condition.** One sentence covers all of it: *Ψ is a signature in the objects over Core(Z).* That is the grammar of §6 in the slice, where Core(Z) is ⊤. Every object there has its map to Core(Z), every product is a fibre product, and every map and cell lies over Core(Z). An equation between maps into the base is then no entry: the base is terminal, and all maps into it are equal. T-1 and the Proposition of `fixed-families-by-their-form.md` are proved for exactly these Ψ.

**The rest of the paragraph,** checked for the same omission:
- *Terms inside Ψ.* The ends of cells may use entries of the outer signature. They are maps over Core(Z) between places. Places are preserved up to ≡, and such a term is natural, by (nat) at a target that is preserved. So a cell between two sections of a place is preserved. For example, u ≡ v for two points u, v of El_z is allowed, while z ≡ c is not. ✓
- *Leaves.* t ; G uses Core(Z) as the source of t. t is a term into N over Γ, or into X with G = El. Both are preserved. ✓
- *X.N inside Ψ.* The middle object P is in the slice too, so n : N → P and x : X → P are maps over Core(Z). An n into Core(Z) itself, such as ! ; c, is then refused. The old text did not refuse it. ✓
- *Full.* It is over the base by the same reading, and needs no clause of its own. ✓
- *The first form.* G has to be a family, G : Fib^v(N). "G over Γ" did not say it by itself. It does now.

**One base.** A carrier has one base. In Ψ the object Core(Z) stands for ⊤, so a first Ψ may have its carrier over ⋆. This is what a family of universes needs, and it is the case that the two-bases reading was made for. X over a general object and over ⋆ is the derived list (`structures-over-the-sort.md` §1).

**E as a source.** The total object of El is ⊤ ↓ X, which the clause X.N allows. A morphism acts on it by the cell El ≡ h ; El′. So writing E for it adds nothing. As a target it would be a leg into X and a cell of ⋆, which is an entry that ends in a base, and so it is refused.

### 4b. Every cell between families lies over the source

*2026-12-28, ledger S158, from `reviews/sheet-hypotheses-audit-2026-12-28.md`.* The same kind of omission as in §4a occurred one step earlier. The text said that a map F → G of families over S⃗ is a map over S⃗. It did not say it for a cell ≡ between two such maps. With the loop at every point of the circle as a value this gives 1 ≡ 0 in ℤ (A-1 there). Both omissions are repaired by one principle:

> *A family over S⃗ is an object over S⃗. Whatever is built from families over S⃗ is built in the objects over S⃗: maps, cells of every dimension, products, and signatures.*

In §4a S⃗ is Core(Z). The proofs read everything in this way.

- *The variance* (A-2). At ⋆⁻ a cell F → G is a map from the total object of G to that of F. So the total object of El is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻. §3 above is written for ⋆⁺.
- *The gaps* (A-3). A cell in another gap than that of the side is written as an operation with the further input ⟦D¹⟧ in that gap, over a family over the larger source.

### 4c. A second Core inside a term over Core(Z)

*2026-12-30, ledger S187. Argument level.*

**Question.** Let Ψ be a signature over Core(Z). May a source of Ψ be a nested structure whose carriers lie over Core(Z′) × Core(Z), for Z′ over Γ? Since Core(Z′ × Z) → Core(Z′) × Core(Z) is invertible (above), this is S := U(Ψ′), the total object of a term of ⋆ over Core(Z₁) for Z₁ := Z′ × Z, with the map to Core(Z) after its projection. At z it is the sum of the fibres U(Ψ′_{z′,z}) over z′ : Core(Z′).

**It is sound.** By T-1 a morphism h : A → B of the outer signature Δ preserves the family U(Ψ′) over Core(Z₁), up to pullback along Core(Z′ × Z(h)). The square of this map and Core(Z(h)) over the two projections is a pullback, since Z′ does not move. So S is pulled back along Core(Z(h)), as a place has to be.

**The sheet and both checkers refuse it as it stands.** The projection of S is not that of a signature over Core(Z). To allow it takes one more form of source.

**For a first Δ it is derived.** Declare, before the entry d that has the value U(Ψ), an auxiliary carrier
```
Y : ⋆ over ⋆          e : Core(Z₁) → Y  over U(Ψ′)
```
Z₁ is covariant, so this is a first entry. In Ψ write, in place of S,
```
S′  :=  ∀( V over Core(Z) by q;  k : V → Core(Z′);  r : ⊤ → t ; El_Y )          t := (k, q) ; ν ; e,   ν : Core(Z′) × Core(Z) → Core(Z₁) the inverse
```
This is a last signature over Core(Z), with a target over Γ and a leaf t ; El of a carrier, so it is allowed. S′ is the total of t ; El_Y over Core(Z′) × Core(Z), and the value of e gives S′ ≡ S over Core(Z).

*The carriers of Δ get the same first structure.* Let Δ⁺ be the new signature. A structure of Δ⁺ gives one of Δ on the other carriers, by S′ ≡ S. Call this R. *R is defined on morphisms too, since S′ ≡ S is natural:* let h be a morphism of Δ⁺. S acts by the map that T-1 gives for the family U(Ψ′). S′ acts by h_Y and El of Y. A morphism preserves the value of e, which is an entry, and that component says that the family part of h along e is the map of T-1. So the two actions agree along S′ ≡ S. For a structure A of Δ let L(A) be A with Y := Core(Z₁(A)), its family U(Ψ′)_A, and e := 1. A morphism L(A) → B over a given h : A → R(B) is a map Core(Z₁(A)) → Y_B with a cell to Core(Z₁(h)) ; e_B, and its lift over ⋆, which the values of e and T-1 give. So it is unique, and L is left adjoint to R, with R L ≡ 1. Hence μΔ⁺ ≡ L(μΔ), and its part without Y is μΔ. ∎

Vignette 180, part 8, has two cases, and both checkers accept them: Z a carrier, without Z′, and with Z′, for Z over Γ and with ν assumed. Not run: both at once. This needs ν as a written term, so the proof that a product of two cores is a groupoid ((core-grpd), from right to left).

**Other bases.** If the nested carriers lie over an object B and over ⋆, with operations over any w, this is the derived list of `structures-over-the-sort.md` §1, read in the slice.

**For a last Δ** an auxiliary carrier over ⋆ is not allowed, and this derivation does not apply. We have neither another derivation nor a proof that there is none. No result on the list needs such a source.

**Verdict.** No change of the sheet. The extra form gives nothing new for a first Δ, and for a last one nobody has a use for it. By `spec/00-principles.md` the burden is on the addition. If a result for a last Δ ever needs it, the soundness argument above is the reason that it can be added.

## 5. (nat)

The sheet asks that the target of C is a covariant expression. Now: *a covariant expression, or a base.* For an object over Γ this is the present text. For ⋆ the ends of C are terms of ⋆, or such terms after a map, and C is a cell between two of them, → or ≡, or a cell ≡ between such cells.

*Corrected 2026-12-28.* This section said that only ≡ is allowed, because w[σ] → w[τ] might carry h into a contravariant place of w. That is unfounded. With the sources over Γ, (nat) at w[σ] ≡ w gives a cell ≡ between the value at σ and the value at τ, and conjugating with it turns every such C into a type of maps between total objects over Γ (`morphisms-by-contraction.md` §8a, Lemma F). So the wider clause adds no strength. It is needed on the sheet to give the type of the component h_r of a morphism at a cell r : u → v of a cone in ⋆, as in N ↓ X with P := ⋆.

## 6. One gap

A cell F → G of families was allowed after the whole source or before it. For families at the side ◁ a map of total objects over A is a cell after A. Over a core the two gaps agree, and all values that are not leaves lie over cores. So one gap is enough, and the other is the mirror, with families at ▷.

## 7. Descent is (lift)

Let Δ be a first signature all of whose sources are over Γ. Then a structure of Δ on ⋆ makes sense: a family for each operation and a cell of families for each cell. The rule is
```
(lift)     Δ first,  σ : Δ[A],  A an object, or ⋆ if all sources of Δ are over Γ       ⟹   [σ] : υ → σ
```
For A := ⋆ it gives a family [σ] over μΔ with cells υ_e ; [σ] ≡ σ_e, and for a cell entry the cell that compares transport along υ_r with σ_r.

> **Proposition.** Over the other rules, this and (effective) are equivalent.

*From (lift) to (effective).* At →: Δ is the cylinder A ⊗ I, and σ is F₀, F₁ and any h : E₀ → E₁ over A. Let E be the total object of [σ], with γ₀, γ₁ the two cells at the ends and t its transport along c.
1. By the cell at c, t ≡ γ₀ ; h ; γ₁⁻¹.
2. By (universal) at →, the canonical map P(t) → E over S is invertible. (universal) is derived from last structures and does not use (effective) (`descent-is-effectivity.md` §2).
3. By 1, γ₀ and γ₁ induce an equivalence P(t) ≡ G_→(h) over S. So G_→(h) → S is a fibration, since Fib moves along an equivalence over S.
4. At the ends, E₀ → ι₀\*G_→(h) is the composite of γ₀⁻¹, the restriction of E → P(t), and that of 3. So it is invertible, and the same at 1.

At ≡ the same, with (universal) at ≡ (`universality-from-last-structures.md`).

*From (effective) to (lift).* The two bases are (DESC), with the cell at c from (glue-tr). A general cocone is a finite colimit, which is glued by (DESC) at most twice for each entry (`descent-finite-colimits.md`). ∎

**Is it better?** Judged by the total.
- *Shorter.* The rule on the sheet is one phrase in (lift). The table of G_∼(h), the maps ⟨m₀, p₀, β₀⟩ and so on become a derived statement in §11: *the total object of [σ] is the glued one.*
- *One idea less.* Assumption 11 becomes a sentence of assumption 4: "it also has a morphism to ⋆, if its entries start from fixed objects". It is still an assumption with two independent cases, and it is as strong as before. Only the number of ideas goes down.
- *What it costs.* The total object of [σ] is a new expression of type ⋆, where (effective) speaks about an object that is already there. For canonicity and soundness nothing is new: read [σ] as G_∼ with the structure of (effective). This is a translation into the present kernel, term by term, since no rule here has a definitional equality.
- An earlier draft kept (effective), because "its text says which object the glued family is, and that has to stand somewhere". It does not have to: (universal) proves it.

### 7a. The clause at ⋆ is derived from carriers over ⋆

*Found by "Encode the universe rules in Rocq", 2026-12-28. **Read, holds** (`reviews/lift-into-the-sort-derived-check-2026-12-28.md`). The clause is off the sheet.*

> **Proposition.** (lift) with ⋆ for A follows from first structures with a carrier over ⋆. So ⋆ is needed in one place only: as a base.

*Proof.* Let Δ be a first signature with all sources over Γ, whose cells are of the kinds allowed over ⋆ (sheet §6), and σ a structure of it on ⋆: families σ_d over S⃗_d, and cells σ_r. Put
```
Δ′  :=  ( X over ⋆;   d : S⃗_d → X  over σ_d;   r  over σ_r )                 the entries of Δ, each over its part of σ
```
1. *Δ′ is legal.* Every value σ_d is a family over Γ, so it is a leaf. Every σ_r is a cell of families in the gap of the side, since that is what a structure on ⋆ is. The value w_u of a term u is computed as for a structure on ⋆.
2. Let (U′, El′, d′, o′, …) be its first structure. Without El′ and the o′ it is a structure of Δ. So (lift) at the object U′ gives u : μΔ → U′ with cells υ_d ; u ≡ d′, and υ_r ▹ u ≡ r′, moved along them.
3. Put [σ] := u ; El′. Then υ_d ; [σ] ≡ d′ ; El′ ≡ σ_d, by o′.
4. Transport of u ; El′ along υ_r is transport of El′ along υ_r ▹ u (base change, §2). That is transport along r′, and so σ_r, by o′. For a cell ≡ between arrows, "moved along" means along the images under ▹ El′ of the cells for the lower entries. ∎

*Corrected on 2026-12-28.* An earlier version allowed entries → of dimension 2 or more in Δ, with any cell between maps of total objects as σ_r. **That is inconsistent**: the transport along a 2-cell is pseudo in the fibre, and such a σ_r need not be (found by "Prove every rule is well typed"). So over ⋆ an entry → goes between multimaps, and an entry ≡ between multimaps, arrows, or cells ≡. A directed k-cell, k ≥ 2, is written as an arrow with the further input ⟦Dᵏ⁻¹⟧. The Proposition holds for such Δ (S155, `directed-cells-over-the-sort.md`). Descent for the pushout and the cylinder, "full", and all universes use only such entries: d is an arrow, and e is a cell ≡ between arrows.

*Uniqueness.* Let F be a family over μΔ with the cells of a morphism to σ. Then (μΔ, F) is a structure of Δ′. So there is v : U′ → μΔ with v ; F ≡ El′, and u ; v ≡ 1 by (unit) at μΔ. So F ≡ u ; El′ = [σ], also at every entry. This is all that (effective) and §11 of the sheet use. (unit) at ⋆ for an arbitrary type C is not claimed: it would need one more lemma, and nothing uses it (U-1 of the reading).

*Is descent used in forming Δ′?* No. Its values are leaves, so no core occurs, and nothing about Core(Z) being a groupoid is needed. (form), the generators, (lift) at objects, pullback and transport do not use descent. In the model, that Δ′ has a first structure is as strong as descent, so the strength has moved and is not gone. The two cases ≡ and → are still independent of each other: they are now two kinds of signatures over ⋆.

*Both sides.* This gives descent for families at ◁, with cells after the source. For ▷ the base ⋆ has to be read with families at ▷ and cells before the source. So the text on bases has to say that ⋆ may be read at either side.

*In Rocq.* `rocq/Design/OverSortDescent.v` has two cases, the cylinder A ⊗ I with any map F₀ → F₁ and its form at ≡ with an equivalence: Δ′ is accepted, and steps 2 and 3 are typed there. Its header lists what is not written out.

*What goes.* The sentence of (lift) on ⋆, and one of the two sentences that assumption 4 has on ⋆.

## 8. What does not go

| | Why |
|---|---|
| (img) | independent (`img-is-independent.md`). For a universe the statement follows from (unit), but Img over an object is needed for the locus of a property |
| (fill), (prod), (arrow) | their separating models have nothing to do with ⋆ |
| Fib as a definition | without it, F : (S ▸ ⋆) would be a judgment with rules for pullback and total. That adds a rule and gives nothing (`structures-over-the-sort-canonicity.md`) |
| ⋆ as a base at all | replaced by objects over Γ, U could not be full: the list-base construction needs a T that is full over ⋆ |
| the condition on terms of ⋆ | "constantly X" is not preserved. Without the condition a first structure need not exist |
| Core in `fun` | El_a stands in a contravariant place |

## 9. Open

| | Owner |
|---|---|
| Rocq: the present form of descent and of "full", and carriers over ⋆ | "Encode the universe rules in Rocq" |

## 10. The two attempts compared

Neither was read before the other was finished. They agree on the main points: one clause for both kinds of base, one definition of full, two forms of a term of ⋆, totals as structures, and descent as (lift) into ⋆, with the same proof through (universal). Both find that (img), the condition on terms of ⋆ and directed leaves have to stay, and that a judgment (B ▸ ⋆) gives nothing.

| | This note | The other attempt | Taken |
|---|---|---|---|
| Full | two entries, d over g and e over 1 | the four of the sheet, not declared over a value | the two. They need no exception. The second was changed later (§2a) |
| Sources | X.N with a base for P. El_t is N := ⊤ | "El, and every fixed family, is fixed" | X.N, since that clause is on the sheet |
| Core | one head, Core(Z) | "a core" | one head |
| Cells into ⋆ | in the gap of the side of the families | in either end gap | the first. The conditions of (lift) at ⋆ are M-1: no carrier in a source, targets are carriers, cells in an end gap |
| (unit) at ⋆ | not discussed | derived, M-2 | derived |
