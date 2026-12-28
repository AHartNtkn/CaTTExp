# First structures over ⋆: the text for the sheet

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Draft, **unread**. Nothing here is on the sheet. It shows what `structures-over-the-sort.md` costs in the sheet (`../spec/kernel-summary.md`), with the repairs of all its readings written in.*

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
> and the same with ≡. Here r ▹ El is the transport of El along r. A morphism preserves El by a cell El ≡ h ; El′. (form), (lift), (unit) and (nat) are those of §6.
>
> *Fixed families* are the least class that contains t ; G, for G a family over Γ or El and t a term, and that is closed under the formers of objects and of families, (effective) and first structures over ⋆ with their El included. The carrier X does not occur in them otherwise. An entry displays such an expression E at a generic point s of S⃗, and e : E ≡ w_s. *Reason:* a morphism preserves El, so it preserves what is built from it. It does not preserve X, and an entry with value X has no first structure.
>
> *Places.* In a signature over ⋆, the object K beside a carrier in a source K\X may be El_t. In an extension X.N the object P may be ⋆: for a fixed family n : (N ▸ ⋆), a point of N ↓ X is a point z of N, a point x of X, and a map n_z → El_x, or a map El_x → n_z. The target of C in (nat) may be a cell of type ≡ between fixed families.
>
> *Full parts of ⋆.* X is **full in ⋆** if it has the entries d, d′ of Img (§8) with ⋆ for L:
> ```
> Arr(X)  :=  ∀(W;  a, b : W → X;  g : a ; El → b ; El)
> d, d′ : Arr(X) → [⟦D¹⟧, X]  over X × X,     c ∘ d ≡ 1,   d′ ∘ c ≡ 1          c sends an arrow to its transport
> ```
> So the arrows of X are the maps between its objects. A **universe** is a first full part of ⋆ with given entries, for example
> ```
> U  :=  μ( X full in ⋆;   nat : ⊤ → X over ℕ;   fun : Core X × Core X → X over (a, b) ↦ Fun(El_a, El_b);
>                          sum : {a in Core X, c : El_a → X} → X over (a, c) ↦ ∫(c ; El) )
> ```
> There is no last structure over ⋆: it would be ⋆.

## 2. The other changes

| Where | Change |
|---|---|
| The assumptions, 4 | add: "The object may lie over another object, or over ⋆. Then each of its points stands for an object. Examples of this are universes." |
| §6, "Carriers over an object" | add: "Over ⋆: §8." |
| §11 | derived: a first structure over a list (k : B; W : ⋆; v : W → D_k), as a named former; Img(F) for a family F; ∫F; the uniqueness of the map from one universe to another over ⋆ |

*Is (img) needed for full parts of ⋆ too?* No. Let F be a family over a groupoid K that is monic on cores into ⋆, that is, K → K ×_⋆ K is invertible, where K ×_⋆ K has the points (k, k′, F_k ≡ F_k′). Img(F) is an object, so call it L. The map j : K → L is monic into Core(L), since a cell j k ≡ j k′ is an equivalence F_k ≡ F_k′. (img) for j : K → Core(L) and the full image of ι ∘ j, which is L again, gives K ≡ Core(L).

## 3. What the user sees

A universe is declared by its list. The checker does not need to know that a declaration "is a universe". Sizes do not occur. An error message that a user of other systems would know as a universe inconsistency occurs here in one form: *the object A is not in U.* The repair is to add A, or the family it is in, to the seeds of a new universe.

## 4. Open

| | Owner |
|---|---|
| A reading of §1 against `structures-over-the-sort.md` and its readings, and of the remark on (img) | "Check kernel derivations and decidability" |
| Whether it goes on the sheet: after Anthony has seen the design (standard 5 is met relative to S107) | "Design a universe of ω-categories" |
| Formalization of the grammar and of (form), (lift), (unit) over ⋆ in Rocq, on the repaired kernel | after the first and last structures of S138 are merged. "Design a universe of ω-categories" asks for it then |
