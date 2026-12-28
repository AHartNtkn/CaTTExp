# First structures over ⋆: the text for the sheet

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Draft, **read** by "Check kernel derivations and decidability" (`reviews/structures-over-the-sort-sheet-text-check-2026-12-28.md`), with its points D-1 to D-4 written in. The text on fixed families is newer (`reviews/fixed-families-by-their-form-check-2026-12-28.md`). Nothing here is on the sheet. It shows what `structures-over-the-sort.md` costs in the sheet (`../spec/kernel-summary.md`), with the repairs of all its readings written in.*

*Replaced by `structures-over-a-base.md` (2026-12-28), which is what the sheet has. Kept for its history.*

## 0. The cost

- **One paragraph,** §1 below, as a new part of sheet §8, after descent and the full image.
- **No new assumption.** Assumption 4, first structures, gets one sentence.
- **One example,** U, and definitions that are not rules.
- (effective) stays as it is written. That descent is the case A := ⋆ of (lift) is a remark. The text of (effective) says which object the glued family is, and that has to stand somewhere.

## 1. The paragraph

> ### First structures over ⋆
>
> *Families as maps to ⋆.* F : (S⃗ ▸ ⋆) is notation for F : Fib(S₁ ⊗ … ⊗ Sₙ) (§7). f ; F is the pullback. A cell F → G is a map of the total objects over the base, which need not preserve lifts, and F ≡ G is an equivalence over the base. For a point s, F_s is the fibre.
>
> *Carriers over ⋆.* In a first signature a carrier may be declared as X : ⋆ over ⋆. This gives a family El : (X ▸ ⋆), and an entry that ends in X is then declared *over* a family:
> ```
> d : S⃗ → X  over w          w : (S⃗ ▸ ⋆) a fixed family                stands for  d  and  o_d : d ; El ≡ w
> r : u → v  over ω          ω : w_u → w_v a cell between families      stands for  r  and  o_r : r ▹ El ≡ ω, moved along the cells o of u and v
> ```
> and the same with ≡. Here r ▹ El is the transport of El along r, and r stands after the whole source or before it. A morphism preserves El by a cell El ≡ h ; El′. (form), (lift), (unit) and (nat) are those of §6.
>
> *Fixed families* over S := S₁ ⊗ … ⊗ Sₙ have one of three forms:
> ```
> t ; G            t a term out of S⃗,  G a family over Γ, or El
> ∫_F G            F fixed over S,  G fixed over ∫F
> U_Y(Ψ) → S       S a core,  Ψ first or last over S,  its places hold totals of fixed families over S
> ```
> X does not occur otherwise, the values of Ψ's own entries are fixed in the same sense, and full in ⋆ is read over S. A core is Core(Z), ⊤, or a fibre product of cores over Γ. *Reason:* a morphism preserves El, so it preserves what is built from it. It does not preserve X, and an entry with value X has no first structure.
>
> *Places.* In a signature over ⋆, the object K beside a carrier in a source K\X may be El_t. For X a carrier over ⋆ and a fixed family n : (N ▸ ⋆), N ↓ X and X ↓ N (§6) may stand in a source, with ⋆ for P and El for x. So a point of N ↓ X is a point z of N, a point x of X, and a map n_z → El_x, or, in X ↓ N, a map El_x → n_z. *No entry of a last signature ends in ⋆.* The target of C in (nat) may be a cell of type ≡ between fixed families.
>
> *Full parts of ⋆.* X is **full in ⋆** if it has the entries d, d′ of Img (§8) with ⋆ for L:
> ```
> Arr(X)  :=  ∀(W;  a, b : W → X;  g : a ; El → b ; El)
> d, d′ : Arr(X) → [⟦D¹⟧, X]  over X × X,     c ∘ d ≡ 1,   d′ ∘ c ≡ 1          c sends an arrow to its transport
> ```
> These two entries are not declared over a family. The cells that relate them to El are derived from c ∘ d ≡ 1 and d′ ∘ c ≡ 1. So the arrows of X are the maps between its objects. A **universe** is a first full part of ⋆ with given entries, for example
> ```
> U  :=  μ( X full in ⋆;   nat : ⊤ → X over ℕ;   fun : Core X × Core X → X over (a, b) ↦ Fun(El_a, El_b);
>                          sum : {a in Core X, c : El_a → X} → X over (a, c) ↦ ∫(c ; El) )
> ```
> There is no last structure over ⋆: it would be an object of all objects.

## 2. The other changes

| Where | Change |
|---|---|
| The assumptions, 4 | add: "The object may lie over another object, or over ⋆. Then each of its points stands for an object. Examples of this are universes." |
| §6, "Carriers over an object" | add: "Over ⋆: §8. There El and its cells o are the only parts that end in ⋆." |
| §11 | derived: a first structure over a list (k : B; W : ⋆; v : W → D_k), as a named former; Img(F) for a family F; ∫F; the uniqueness of the map from one universe to another over ⋆ |

*Is (img) needed for full parts of ⋆ too?* No. Let F be a family over a groupoid K that is monic on cores into ⋆, that is, K → K ×_⋆ K is invertible, where K ×_⋆ K has the points (k, k′, F_k ≡ F_k′). Img(F) is an object, so call it L. The map j : K → L is monic into Core(L), since a cell j k ≡ j k′ is an equivalence F_k ≡ F_k′. (img) for j : K → Core(L) gives K ≡ Core(Img(ι ∘ j)). And Img(ι ∘ j) ≡ L: it is fully faithful over L, so it is full in ⋆, and it contains the fibres of F. So (lift) gives a map L → Img(ι ∘ j), and by (unit) its composite with the inclusion is 1_L. A fully faithful map with a section is invertible. So K ≡ Core(L).

*For a universe* no such rule is needed either. That it has no objects beyond those that its entries make is (unit), as induction for properties.

## 3. What the user sees

A universe is declared by its list. The checker does not need to know that a declaration "is a universe". Sizes do not occur. An error message that a user of other systems would know as a universe inconsistency occurs here in one form: *the object A is not in U.* The repair is to add A, or the family it is in, to the seeds of a new universe.

## 4. Open

| | Owner |
|---|---|
| Whether it goes on the sheet: after Anthony has seen the design (standard 5 is met relative to S107) | "Design a universe of ω-categories" |
| Rocq encoding, on a branch, after carriers over an object are in `Structures.v` in the form of the sheet | "Check the researchers' universe formalization" |
