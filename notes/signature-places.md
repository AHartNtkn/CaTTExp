# Signatures: one condition on places, and the core without an exception

*2026-12-23, ledger S122. By "Make the kernel uniform in CaTT style". Argument level. **§§2 and 3 are read and hold** (`reviews/signature-places-check-2026-12-23.md`; T-1 to T-5 and B-1 are written in). Compared with a researcher's version in `three-researcher-notes-judged.md`. **On the sheet since 2026-12-23** (§6, and (core-grpd), (k-core) in §11), without any exception for cores. The question: sheet §6 has separate conditions on signatures (the covariant grammar, `lim`, "exactly one linear source", N ×_P X, the `grpd_k` datum on a last carrier, the displayed base, the polarity of (nat)), and most recent soundness gaps were in one of them. Can they be said once? f ; g is f first, I = ⟦D¹⟧.*

## 0. Result

1. **One condition covers the grammar, `lim`, "linear" and (nat)** (§1):
   > An entry of a first signature **ends in** a carrier. An entry of a last signature **starts from** a carrier. The other places on the carrier's own side of a last entry are fixed, that is, over Γ. Every other place is open.
2. **The base of a first signature need not be a displayed structure** (§2). A carrier may be declared over an object B, and each entry then says over what it lies. The terminal structure t, "morphisms are over t" and "the entries of ! count as entries" go.
3. **N ×_P X is a carrier extended by a fixed family** (§1.3). It does not go. It is the one form of source that is more than a carrier with fixed objects beside it.
4. **The exception for groupoids goes at k = 1** (§3). The core is a last structure whose entries all start from the carrier. It says "X ⊗ I → X × I is invertible". That such an X is a groupoid becomes a theorem, from descent at →. The clause was an assumption (groupoids are closed under colimits), so this is one assumption fewer.
5. **For k ≥ 2 I found no such form** (§4), and none is needed: the (∞,k)-core is constructed from Core, full images and a classifier (`k-core-by-classifier.md`, read). So the clause is gone for every k.

What this is worth: the known counterexamples are refused by the one condition (§5), with no clause of their own.

## 1. The condition

### 1.1 Text

```
F ::= K | X | μΔ′ | ∀Δ′              K over Γ,  X a carrier,  Δ′ a first or last signature whose open places may hold F's

entry           (F₁, …, Fₙ ▸ F)                every place open, for a signature of any kind
first entry     (F₁, …, Fₙ ▸ Y)                Y a carrier of the signature
last entry      (K⃗, Y, K⃗′ ▸ F)                Y a carrier of the signature, possibly extended (§1.3)
type C in (nat) (K⃗ ▸ F)                        F in the carriers B
```
(form), (lift) and (unit) are for a signature whose entries are all first, or all last. (nat) is for any signature.

A cell entry r : u → v or u ≡ v has the shape of its ends, u and v any terms. K always means "over Γ": no carrier of the signature, and none of a signature around it.

The table that all conditions are read from:

| | the side of the arrow with the carrier | the other side |
|---|---|---|
| first | target: a carrier | sources: open |
| last | sources: one carrier, the rest fixed | target: open |

- *The grammar.* An outer carrier may stand in Δ′ exactly in the open places. That is "in its sources only" for a first Δ′ and "in its targets only" for a last one.
- *(nat).* C is a last entry without its carrier. So the polarity condition is the same table once more: B\A has B in a fixed place, so it is no F.
- *`lim`* is no longer needed, by §1.2.
- *Exactly one* linear source is "starts from a carrier, the rest fixed".

**Why it is sound,** in one sentence: maps into a carrier from an open expression are an action of an accessible functor, so a first structure exists; and maps out of a carrier with fixed objects beside it turn colimits of the carrier into limits, so structures are closed under colimits and a last one exists. This is the argument already read for the sheet (`reviews/first-or-last-structure-check-2026-12-23.md`, `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`), for a smaller class of signatures.

### 1.2 Transposition: a target that is a limit is several entries

The sheet allows a first entry S → T with T `lim`. Then T is a carrier, an object over Γ, or a last structure ∀Δ′. For a cone Δ′ with apex W, a map S → ∀Δ′ is the entries of Δ′ with S in place of W:

| T | entries |
|---|---|
| Y₁ × Y₂, Y₁ ×_Z Y₂ | S → Y₁, S → Y₂, and a cell |
| [K, X], K\X | (S, K ▸ X), (K, S ▸ X) |
| Fun(A, X) | A × S → X |
| C_k X | a k-cell between maps S → X |
| Hom_X(x, y) | a cell ! ; x → ! ; y between maps S → X |
| Core(X) | \|S\| → X |

For a *directed* cell between maps S → [K, X] the disk stands beside S, so it is (S, ⟦D¹⟧, K ▸ X), an operation with two cells of type ≡ for its ends. It is no cell between multimaps (S, K ▸ X).

Each ends in a carrier, after repeating the step. An arrow part that ends in an object over Γ is given by the display of §2, and otherwise it is determined ("an operation into a fixed A adds nothing", `reviews/signatures-by-construction-2026-12-22.md` §3). An entry d : S → T with T `lim` stays as *notation* for these.

*What is lost:* a target ∀Δ′ that is coinductive, such as Stream(X). For Stream(X) itself the transpose is ℕ × S → X, but I have no general statement. I know of no use.

*Examples.* The entry "every arrow of X is a cell of type ≡" is c : src ≡ tgt, |c| ≡ ev, between maps [I, X] → X. It ends in X. "d : S → T invertible" adds s, s′ : T → S, so S has to be a carrier or `lim`, as now. Dually, in a last signature T has to start from the carrier too. The truncation datum is a map P_{n+2}(X) → C_mX with a cell, so entries (P_{n+2}(X), ⟦Dᵐ⟧ ▸ X).

### 1.3 The extension of a carrier

> **Update, 2026-12-23** (S126, `extension-by-comma.md`, read): on the sheet Y.N is now the lax pullback N ↓ Y or Y ↓ N, for any map N → P. The form below, for fibrations, is derived from it (sheet §11, (ext)).

For an earlier entry q : Y → P and a fibration N → P over Γ, a last entry may start from
```
Y.N := N ×_P Y          "a y : Y, and an n in the member N_{q y}"
```
It is a context extension: the carrier, then a variable of a fixed family over it. A × Y is the case P = ⊤. So the side inputs K⃗ are fixed objects put beside Y by the Gray tensor, and N is a fixed family put over Y. Both are "fixed", and the condition that N → P is over Γ is the same condition as for K. The *form* is still one clause more than (K⃗, Y, K⃗′). It is needed for functions between members, the loci, [D, X], and (universal) at ≡, and at least ten constructions use it.

*Why just these two fixed parts.* (K, Y ▸ F) is Y ▸ K\F, and Y.N → F is Y → Π(N, F). They are the two ways to move a fixed thing to the open side: put beside Y, and put over Y. This is the dual of §1.2. *Repeated extension:* (Y.N).N′ is Y.N′ when N′ is a fibration over N. If N′ lies over an object that Y.N reaches only by an entry, curry it: Y.N → Π(N′, F).

## 2. A carrier over an object, without a displayed base

**Now.** Δ first comes with a structure t over Γ, and morphisms are over t. The entries of ! : σ → t count as entries.

**Proposed.** A carrier of a first signature is declared as X : ⋆ or as X : ⋆ over B, with B over Γ. The second gives p : X → B. An entry that ends in such an X is declared *over* a term of B:
```
d : S⃗ → X over w           w : (S⃗ ▸ B) a term over the earlier entries        stands for   d,  o_d : d ; p ≡ w
r : u → v over ω           ω : w_u → w_v                                         stands for   r,  o_r : r ▹ p ≡ ω, moved along the cells o of u and v
```
and the same for ≡. Here w_u, the *over* of a term u, is u ; p moved along the cells o of the operations in u, by recursion on u. The display p and the cells o are the only parts that end in an object over Γ. Morphisms are ordinary morphisms, which preserve p and every o. This is how the sheet writes its instances already: "j : G → X over g", "d over X × X".

*The two forms agree.*
1. *From t to w.* Given t, with B its carrier and d♭ its entry at d, put w := S⃗(!) ; d♭. The entry of ! at d is o_d.
2. *From w to t.* Define t by recursion on the entries: its carrier is B, its p is 1_B, and d♭ := w[t]. Then ! has the components p. Its cell at d has to be d ; p ≡ S⃗(p) ; d♭. By naturality of the term w along ! at the earlier entries, w ≡ S⃗(!) ; w[t], and o_d gives the cell.
3. *At morphisms.* A morphism over t is one that preserves p and the cells of !, so the o's.

So t is computed, and terminal, and the rule does not mention it. The false signature (X, z : ⊤ → X, p : X → A) is refused, because p is not an entry that ends in a carrier, and with X over A the entry z needs a w : ⊤ → A.

*Checked on:* D over ℕ (a over 0; s, t over suc; c over 1), Img (j over g; the arrows over the evaluation (P, I ▸ L), with their ends given by cells in X), fibrewise truncation over B, families by recursion over Θ₀, the grade-ℕ signatures of `k-core-theorem.md`. For a relation R → X × X on another carrier, the two maps R → X end in a carrier and need no display.

## 3. The core at k = 1 without an exception

### 3.1 The definition

Let can : X ⊗ I → X × I be the canonical map.
```
Core(Y) := ∀( X;  ι : X → Y;  k, k′ : X × I → X ⊗ I;  k ; can ≡ 1;  can ; k′ ≡ 1 )
```
- The sources are X, X × I = X.N with N := I over ⊤, and (X, I) for the last cell. Each starts from X with fixed objects.
- The targets Y, X ⊗ I, X × I are open expressions.

So this is a last signature **already by the present sheet, without the exception.** It says: *X is an object whose arrows cannot be told apart from identities by a square.*

### 3.2 It is the core

> **Theorem 1.** X is a groupoid (Inv(ev₁), every arrow is |c|) iff can : X ⊗ I → X × I is invertible.

*⇒* is Theorem C′ of `groupoid-on-the-left.md` at W := I (read; no (C1′) is needed there).

*⇐.* Let k invert can. Let a : x → y be the universal arrow of X. It is a cell between maps out of V := [I, X], and **every step below is a statement about maps out of V.** This matters: arrows that are invertible at points do not make a groupoid, and Inv(ev₁) at V includes the naturality cells. V is left out of the formulas only. Let S := X ⊗ I, with ends ι₀, ι₁ : X → S and generating cell c : ι₀ → ι₁.

1. *The square of a is invertible.* Let □ be the square of c at a, a 2-cell between c_x ; ι₁(a) and ι₀(a) ; c_y. Its image in X × I is a pair: in each component one of the two directions is constant, so the image is invertible. Invertibility of a cell into a product is tested on its components, by arrows into a limit, and the components are read off by (tensor) at the shapes. By can ; k′ ≡ 1, □ is the image of that cell under k′, up to unitors. So □ is invertible.
2. *A family over S.* Use (effective) at → with A := X and
   - E₀ := X, over X by 1;
   - E₁ := X × X, over X by the first projection;
   - h := (1, 1) : X → X × X, the diagonal, over X.

   This gives a fibration G → S with ends E₀ and E₁. The leg (X ⊗ I) ×_X E₀ → G is a map M : S → G, a section. At the end 0 it is the inclusion of E₀, and at the end 1 it is h followed by the inclusion i₁ of E₁.
3. *Some lifts.* M(c_x) and M(c_y) are lifts (`descent-one-rule.md` §2). M(ι₀ a) is a lift, since every arrow of E₀ = X is a lift of itself. The arrow (a, 1) : (x, x) → (y, x) of E₁ is a lift of a, since E₁ → X is a base change of X → ⊤. These are lifts in G, because the ends of G are E₀ and E₁ (the clause of (effective)), an invertible map over the base preserves lifts, and ι₀*G → G and ι₁*G → G preserve lifts by (base-change). Composites of lifts are lifts. So
   ```
   λ₁ := M(ι₀ a) ; M(c_y)     is a lift of   ι₀(a) ; c_y,
   λ₂ := M(c_x) ; i₁(a, 1)    is a lift of   c_x ; ι₁(a).
   ```
4. *Compare.* M is a map, so M(□) is invertible, over □. It joins M(c_x) ; i₁(a, a) and λ₁. And (a, a) ≡ (a, 1) ; (1, a), so λ₂ ; i₁(1, a) ≡ λ₁ over □. By step 1 the arrows under λ₁ and λ₂ are joined by □. Move λ₁ along □⁻¹. It stays a lift, and now both lie over one arrow. So i₁(1, a) is the comparison of two lifts of one arrow, and it is invertible, by (tr-cc).
5. *Read off a.* i₁(1, a) lies over an identity, and E₁ is the restriction of G to the end 1. So (1, a) is invertible in X × X, and its second component a is invertible. By (eqv) a is some |c|. ∎

*In words.* The transport of the family along c sends x to x. If the squares of c are invertible, transport commutes with arrows, so (a, a) has to be a lift. The lifts are the pairs (a, invertible).

*A check against a model.* In (∞,1)-categories with ⊗ := ×, can is always invertible and X need not be a groupoid. There (effective) at → fails, and the rules that do not mention Core hold (model M4 of `what-could-still-go.md` §3a). So step 2 is needed, and no proof without descent at → exists.

> **Corollary.** Core(Y) is a groupoid. A groupoid G with a map to Y has the entries k, k′ by ⇒, so the map factors through ι. ι is monic as before. So the new Core(Y) is the old one.

**No circle.** Step 2 uses the type of (effective), Fib, transport, and `descent-one-rule.md` §2, which rests on Π(E, Z) and (universal) at ≡. These are last structures and (tensor). I searched these notes and found no use of Core, (img), (cells) or the clause. One groupoid enters, by definition: X → ⊤ is a fibration by the `grpd_1` datum of ⊤. The two rules whose types mention Core come after. (Read.)

### 3.3 The comparison

| | the exception | the new definition |
|---|---|---|
| Rule for last structures | one extra clause, with a remark that `trunc n` is excluded | no clause |
| "Core(Y) is a groupoid" | part of (form) | a theorem from (effective) at → and (tensor) |
| "a groupoid over Y factors through Core(Y)" | (lift) | (lift) after Theorem C′ |
| Assumption | groupoids are closed under colimits | none that is not on the sheet |
| Rows of the wanted results | first, last, eqv | the rows that use Core, "ℕ is a groupoid" among them, now also rest on D→ and tensor |
| `trunc n` on a last carrier | needs its own sentence | refused: its entry has the source P_{n+2}(X), not a carrier |

The last-but-one line is a cost for the table of which rule each row needs. It is no loss of a result. By the project's standard the burden is on the clause, and it now gives nothing that the other rules do not.

*What stays as it is:* |W| := μ(X; η; c : src ≡ tgt, |c| ≡ ev) is a first structure whose entries end in X. The *definition* of a groupoid, Inv(ev₁), stays.

*An answer to "why does Core have to be a last structure?"* It is the largest groupoid with a map to Y, so it is given by the maps into it. What was wrong was to write "groupoid" by a condition on the arrows of X, [I, X], which is a statement about maps into X. The right form for a last structure is a condition on X ⊗ I, which is about maps out of X.

## 4. The cores for k ≥ 2

**No form like §3 was found.** The condition "every (k+1)-cell of X is invertible" has to be said by entries that start from X. Tests of the form "S(X) → S′(X) is invertible", with S and S′ made from X by fixed objects, see a cell a of X through a ⊗ (a cell of a shape).
- X ⊗ Dʲ → X × Dʲ sees all cells a of dimension ≥ 1. It cannot leave out the arrows.
- "X ⊗ I with a ⊗ I inverted for dim a ≥ 2" has the source C₂X, which is not a carrier.
- "If the squares at the arrows are inverted, then all squares are" starts from X, but it is too weak: the one-object 2-category of finite-dimensional vector spaces with ⊕ passes and has non-invertible 2-cells (`reviews/signature-places-uses-check-2026-12-23.md` §3).
- "X ⊗ I is an (∞, k+1)-category" is a correct test, but writing it needs the free (∞, k+1)-category as a source, which is the construction W ↦ |W|_k that was removed earlier the same day.

**The other construction.** `k-core-theorem.md` builds T_k(Y) from Core(Y), T_{k−1} of an object of arrows, and first structures, and proves that it is the k-core: only invertible cells at levels ≥ k, monic, and with the factorisation. It was checked for an earlier kernel ((EQ-pt), FULL). Its uses there have counterparts now: (E′) and (FULL-uni) of sheet §8, descent, (INV-pt) over the core. (k is an external numeral in both.) I have not gone through the proof with them.

A shorter description of the same object, not proved to be the k-core: the sub-object of Y generated by its cells of dimension ≤ k,
```
T := μ( X over Y;   d : (Core(C_k Y), ⟦Dᵏ⟧ ▸ X) over ev;   π₁ ≡ π₂ on X ×_Y X )
```
The second entry makes X → Y monic. A map from an (∞,k)-category to Y factors through T, by (cells) at T_W → W and initiality. What is not proved is that the cells of T above dimension k are invertible. That is the same step that `k-core-theorem.md` does by computing homs.

**Update.** The proof does not carry over, since it tests at generic points. `k-core-by-classifier.md` has a new proof for the present rules, read (`reviews/k-core-by-classifier-check-2026-12-23.md`). It does not cover a last signature whose carrier has the datum and also stands in a target, or one with several carriers. I searched the notes and the spec and found no use of either. The datum over a base, for a carrier of a last signature, is not used and would be unsound (§4.1 there).

## 5. Tests

**Known counterexamples.**

| Signature | Why it is refused |
|---|---|
| first, X with t : ⊤ → X ⊔ X | does not end in a carrier |
| first, X with p : X → A, z : ⊤ → X | p ends in a fixed object |
| first, ⊤ → BG for a fixed groupoid BG | the same |
| first, (A → X) invertible | the inverse X → A ends in a fixed object |
| last, m : (X, X ▸ A) | two carriers among the sources |
| last, X with `trunc n` | the source P_{n+2}(X) is not a carrier |
| last, an operation on [K, X] with values in X (reversed arrows, inverted loops) | the source is not a carrier |
| last, a source A ⊔ X | the same |
| (nat) at a target B\A | B in a fixed place |
| [X, X] with both X's the same carrier | X in a fixed place of ∀(e : (X, W ▸ X)) |
| S ≡ T between objects | not an entry |

**Signatures that are used.** On the sheet and in chapter 9, one by one:

| First | ends in a carrier |
|---|---|
| ⊗, ⊔, pushouts, ⟦Θ⟧, ℕ, S¹, \|W\|, P(A₁, …, Aₙ), G_∼(h), L(h), trees, free objects on graphs, ‖A‖_n | yes, unbased |
| D over ℕ, Img over L, fibrewise truncation, families by recursion over Θ₀, homs and path objects of `descent-and-what-it-gives.md` | yes, with a display |
| ℤ, localisations | yes. The inverse of an operation between carriers, or into K\X, ends in a carrier |

| Last | starts from a carrier |
|---|---|
| ×, pullbacks, commas, Hom, L and Q of §7, Cell | yes |
| A\C, C/A, [K, X] | yes, with fixed objects beside it |
| A\ᵐC, [D, X], Π(E, Z), loci, the classifier's Cl | yes, with an extension Y.N |
| streams, trees with branching | yes |
| Core | yes, by §3 |

*The signatures inside the proofs of the 53 wanted results* have been gone through in `reviews/signature-places-uses-check-2026-12-23.md`. All are allowed but the present form of the (∞,k)-core for k ≥ 2, and no first signature has a coinductive target.

## 6. What would change on the sheet

- The grammar line, `lim`, the paragraph on linear expressions and the two bullets become the text of §1.1 and §1.3.
- The paragraph on the base becomes §2. "over t" leaves (unit).
- In (nat): "C is a last entry without its carrier".
- Core(Y) becomes §3.1, with Theorem 1 in §11. The `grpd_k` sentence goes, or stays for k ≥ 2, by §4.

## 7. To be read

Done.
