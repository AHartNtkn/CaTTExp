# The one condition on signatures, against every signature in use

*2026-12-23, ledger S122. By "Find what was smuggled into the kernel", at the coordinator's request. Read: `signature-places.md` §§1, 2, 5, 6, against the signatures in the proofs of the 53 rows of `wanted-results.md` §3 and in sheet §11. Argument level. §3 (the new core), the soundness of the table and §2 are read in `signature-places-check-2026-12-23.md` and are not judged here. f ; g is f first, I = ⟦D¹⟧.*

## 0. Result

1. **Every signature I found in those proofs is allowed, with one exception:** the (∞,k)-core for k ≥ 2, which the note already names (§1 below). `k-core-by-classifier.md` gives that object by another construction, and every signature in it is allowed. So if that proof holds, there is no exception. Many signatures are given there in words, and I read those as signatures myself.
2. **It is one idea, and not a list under a new name.** An entry has the carrier at one fixed end. What is left beside that is one real extra clause, the extension Y.N. It is used by at least ten constructions (§2).
3. **One clause is there for a single use:** the `grpd_k` datum on a last carrier for k ≥ 2. The new construction would remove it. The more obvious way, the form of §3 of the note one level up, is **false** (§3, with a counterexample).
4. **Four corrections to the text** (§4). The first matters: as written, the condition does not say what a signature is when it is neither first nor last, and (nat) is stated for those too.

## 1. The signatures in the proofs

**First.** "Transposed" means that a target is a limit and the entry is read by §1.2 of the note.

| Signature | Where | Allowed |
|---|---|---|
| ℕ, lists, trees, ⊔, pushouts, localisations, ⟦Θ⟧, spheres, L(h), G_∼(h), P(A₁, …, Aₙ) | sheet §§6–8, §11; `lost-results-still-wanted.md` §§1, 3 | yes |
| branching over a groupoid, X with [G, X] → X, sorts over a groupoid B | `lost-results-still-wanted.md` §3 | yes. The source is ∀Δ′ with X in a target |
| \|W\|, ‖A‖ₙ, fibrewise ‖X‖ₙ over Y | sheet §6; `wanted-rows-second-batch.md` §3 | yes, transposed. The bases are fixed objects in every use |
| D over ℕ; the family F over ℕ with z over 0 and s : S(X) → X over the successor | sheet §6; `wanted-rows-derivations.md` §1 | yes, with a base |
| C glued from a graph; its homs H over V, with r : R ×_{a′} X → R ×_{b′} X invertible over R | `descent-and-what-it-gives.md` §3 | yes, transposed. The part of r and its inverse in R is fixed by "over R" |
| Img(g) over L, with d and d′ into [I, X] | sheet §6; `full-by-image.md` §1 | yes, transposed |
| the quotient: X over ℕ, T over A × ℕ, q : T → X, relations | `descent-and-what-it-gives.md` §4.10 | yes. q ends in the carrier X, so it is an ordinary entry |
| BAut(F): X, T, E, evaluation, the cell w : t′(–) ≡ t(h –) | `wanted-rows-derivations.md` §5 | yes. w is a source, a cotensor of E |
| the directed classifier: the same with fibration data for E → X and T → K × X, the arrows g, the law for g | `directed-classifier.md` §1 | yes, transposed. The inverse of P has a target built by limits from E and X |
| the same with E over X × D | `monads-and-fractions.md` §2 | yes. E → D is a base and E → X an entry |
| homs of a localisation, H over C with an inverse of w₀*X → w₁*X | `standard-results-written-out.md` §7 | yes, transposed |

**Last.**

| Signature | Where | Allowed |
|---|---|---|
| limits, commas, homs, cotensors, A\C, C/A, L and Q of the fibration data, Map_Y, Fib(G, G′) | sheet §§6, 7, 11 | yes |
| streams, trees with fixed or label-dependent branching | `ad-hoc-primitives.md` §2.3 | yes |
| functions for ×, also inside the last structure of induction with parameters | sheet §6; `standard-results-written-out.md` §6 | yes, Y.N with P = ⊤ |
| [D, X]; Π(E, Z) | sheet §6; `descent-is-effectivity.md` §1 | yes, Y.N |
| loci: inverse data for m on the fibre | `full-by-image.md` §4, and wherever a locus is used | yes, Y.N on both sides |
| the family of functions Fun(E_t, E′_t) over a groupoid; Π_y | `wanted-rows-second-batch.md` §§3, 5 | yes, Y.N |
| M-sets: M × (W ×_B El) → W ×_B El | `wanted-rows-second-batch.md` §1 | yes, with N := M × El over B |
| Cl for the classifiers; Rep | `directed-classifier.md` §3; `pointwise-kan-extension.md` §2 | yes, Y.N. That the equivalences preserve transport is no entry, and could not be one: its source has the arrows of W. It holds by itself, since they are equivalences over W |
| El⁻, with the comparison along B invertible | `second-variance-from-the-first.md` §3 | yes. The source of the inverse is R over the arrows of B, a fixed family over B⁻ |
| cocones on f ↓ b, plain and marked | `wanted-results-additions.md` §B; `pointwise-kan-extension.md` §1 | yes, Y.N with f ↓ B and Q over B |
| triples (c, d, f) with pseudo squares; algebras of a monad | `wanted-rows-derivations.md` §3; `monads-and-fractions.md` | yes |
| Core(Y) | sheet §6 | yes, in the form of §3 of the note |
| **the (∞,k)-core, k ≥ 2** | `wanted-rows-derivations.md` §7 | **no.** The entry starts from C_kX |
| the same object, built from Core, Img, the classifier and ∀(W; I × W → B) | `k-core-by-classifier.md` §3 (unread) | yes |

**Coinductive targets of first signatures,** which §1.2 loses: none occurs.

## 2. One idea or a list

*The idea.* Maps into X from anything built positively, or maps out of X with everything beside it fixed. "First" and "last" are the two ends of the arrow. The conditions `lim`, "exactly one linear source", and the polarity of (nat) are consequences, and I found no case where the table only renames a clause of the sheet.

| Part | One use only? | Can it go? |
|---|---|---|
| an entry ends in, or starts from, a carrier | no | this is the idea |
| the grammar F, with μΔ′ and ∀Δ′ | no | no. It is "open place" said for nested signatures |
| fixed inputs K⃗ beside a last carrier | no: A\C, C/A, all k-cells | no |
| Y.N, a fixed family over a last carrier | no, see §1 | no, as far as I can see. It is not a case of K⃗, since A × Y is not A ⊗ Y |
| a first carrier over B | no: D, Img, homs, truncation of a family, every signature over ℕ | not where a *source* uses the map to B, as in Img and in the homs. Where no source uses it, X can be formed without a base, and X → B is then given by recursion. D is such a case |
| (nat)'s C | – | it is the last entry without its carrier. This is a use of the same table |
| the `grpd_k` datum, k ≥ 2 | **yes, one row** | yes, if `k-core-by-classifier.md` holds; see §3 |

**Transposition explains the two fixed parts.** A last entry (K, Y ▸ F) is the same as (Y ▸ K\F), and Y.N → F is the same as Y → Π(N, F). So K⃗ and Y.N are not conditions on last signatures in general. They are the two ways in which a fixed thing can be moved to the open side: put beside Y, and put over Y. Each has to be allowed once, to form K\F and Π(N, F), and then everything else follows. This is the dual of §1.2 of the note, and I would say it there, because it answers why there are exactly these.

**What the new form costs.** The core now has a target with a colimit in it, X ⊗ I. Until now no row used such a target (`wanted-results.md` §3.2, finding 4). Canonicity for them is argued and read (`canonicity-new-kernel-assembled.md` §12), but it is now needed for the core, and so for every row that uses it.

## 3. The core for k ≥ 2: the form of §3 does not extend

The note's Core says that X ⊗ I → X × I is invertible: every square of X ⊗ I is. For k = 2 one wants to allow directed arrows and no directed 2-cells. There is a form that starts from the carrier, which §4 of the note does not list:
```
F(X)  :=  μ( Z;  m : (X, I ▸ Z);  an inverse of the square of m at every arrow of X )
X                 with   κ : X × I → F(X),   can ; κ ≡ m
```
X stands in sources of F(X) only, so this is a last signature by the table. It says: *if the squares at the arrows are invertible, then all squares are.* With no inverses in F(X) it is the note's Core, since maps out of X × I are determined on X ⊗ I. It holds for every X without directed 2-cells, by the argument of `groupoid-on-the-left.md` for an invertible cell. **But it does not imply that X has none.**

> **Counterexample.** Let 𝒱 be the category of finite-dimensional vector spaces with ⊕, and let X be the 2-category with one object, with 𝒱 as its arrows and 2-cells. Then F(X) ≃ X × I, and X has 2-cells that are not invertible.

*Proof.* A map F(X) → C is a pair of functors f, g : X → C with a lax transformation σ whose squares σ_V are invertible at the arrows V. It has to be shown that its cell σ_φ is invertible at every linear map φ : V → W.

Let p : f∗ → g∗ be the component of σ at the object. Put L(φ) := f(φ) p, from f(V) p to f(W) p, and let R(φ) be p g(φ), moved to the same ends along σ_V and σ_W. Then σ_φ is a cell L(φ) → R(φ). L and R preserve composition, σ is multiplicative, and σ₁ = 1.

*Step 1: φ is a : 0 → V.* Let ∇ : V ⊕ V → V be the sum, i := 1 ⊕ a and j := a ⊕ 1. So i ; ∇ = 1 = j ; ∇ and a ; i = a ; j. Put u := R(a) and s := σ_a : L(a) → u. By interchange L(a) ; R(i) = u ; L(j). Define
```
ρ : u = L(a) ; R(i) ; L(∇)  →  L(a) ; R(i) ; R(∇) = L(a)          by σ_∇
```
- s followed by ρ is L(a) ; (σ_i then σ_∇) = L(a) ; σ_{i ; ∇} = 1. Here σ_i is s with f(V) beside it, so by interchange L(a) ; σ_i is s ; L(j).
- ρ followed by s is u ; (σ_j then σ_∇) = u ; σ_{j ; ∇} = 1. Here s with R(i) after it is u followed by σ_j, by interchange.

So s is invertible.

*Step 2: φ is V → 0.* The same with the diagonal V → V ⊕ V in place of ∇, and composition reversed.

*Step 3.* At an isomorphism σ_φ is invertible, with inverse from σ at φ⁻¹. Every linear map is a composite of isomorphisms and of maps 1 ⊕ (V → 0) and 1 ⊕ (0 → W). ∎

*Why it happens.* The test sees a 2-cell only after the arrows have been made trivial, and then 2-cells can cancel in more ways than in X. The same happens with ⟦Dʲ⟧ in place of I. At k = 1 there is nothing below the arrows to make trivial, which is why §3 of the note works.

This excludes one form, and does not show that no form exists. It is a reason to go by `k-core-by-classifier.md`, which builds the (∞,k)-core from Core by recursion on k. If its proof holds, the clause has no use left and should go for every k.

## 4. Corrections

1. **Signatures that are neither first nor last.** On the sheet (nat) holds for *any* signature Δ, whose entries have covariant sources and targets. The note gives the shape of a first and of a last entry only. Say it in two lines:
   ```
   entry      (F₁, …, Fₙ ▸ F)             every place open
   first      F is a carrier              last      one Fᵢ is a carrier, possibly extended, and the others are fixed
   ```
   Otherwise the naturality of a term over a mixed structure is lost, such as an object with a point z : ⊤ → X and a map p : X → A.
2. **Directed cells into a cotensor (§1.2).** For a cell r : u → v between maps S → [K, X], the transpose is not a cell between multimaps (S, K ▸ X). A cell has its disk on the right (§6, (shape)), so r is (S, ⟦D¹⟧, K ▸ X), with the disk in the middle. It is an operation with two cells of type ≡ for its ends. For ≡, and for K\X, there is no difference. No proof of the 53 rows has the directed case, but the table should not state it wrongly.
3. **"d invertible" in a last signature.** The note gives the condition for a first one, that S ends in carriers too. The dual is needed: d : S → T invertible in a last signature needs that T also starts from the carrier. It holds in every use (loci, Cl, Rep, Core).
4. **Extensions can be repeated.** Two fibrations N′ → N → P compose, so (Y.N).N′ is Y.N′ when N′ is over N. If N′ lies over an object that Y.N reaches by an entry, as in the second label of a tree, it is not of that form, and has to be curried: Y.N → Π(N′, F). A sentence is enough.

## 5. Open items

| Item | Owner |
|---|---|
| The corrections of §4 | "Make the kernel uniform in CaTT style" |
| An independent reading of `k-core-by-classifier.md`. It decides whether the last single-use clause goes | a reader is to be named by the coordinator (S122) |
