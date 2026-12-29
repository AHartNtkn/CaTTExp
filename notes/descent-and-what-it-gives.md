# Descent, and what it gives

*2026-12-23. One note for the descent rule and its consequences. It merges three overlapping notes, keeping the shortest checked proof of each result: `archive/homs-of-glued-objects.md` ("Check the strict inner interchange proof", checked in `reviews/homs-of-glued-objects-check-2026-12-23.md`, with that check's repairs H1–H7 written in), `archive/descent-universality-and-circle.md` ("Check kernel derivations and research answers", unchecked) and §1 of `universality-new-kernel.md` ("Extend classifiers and fibration colimits", being read). The first two are archived. `universality-new-kernel.md` stays live for its §§2–4, (C2) and the general comparison (U). Fibrations are the finite telescopes of `descent-from-algebras.md` §1, with transport, the free fibration and directed path induction from its §2. Argument level.*

## 0. Outcome

| Result | Where | Status |
|---|---|---|
| The rule: one gluing operation, read at the type of the gluing cell | §1 | the statement handed to the spec |
| Encode–decode: homs out of a family of sources are a fibration with the free property | §2 | checked |
| Homs of an object glued from a graph are an initial model | §3 | checked |
| Lemma S: a stage of an initial model over ℕ is the initial model of its own entries | §3.1 | argument level, **checked** (`reviews/lemma-s-check-2026-12-23.md`; two precisions added) |
| ΩS¹ ≃ ℤ, as groups | §4.1 | checked; in Rocq as an equivalence of objects |
| Free groups, paths, suspensions, pasting diagrams are n-categories, free categories on graphs | §§4.2–4.5, 4.8 | checked |
| Coproducts are disjoint; ℕ, ℤ, Bool are sets; 0 ≠ 1 | §§4.6–4.7 | checked |
| Quotients of sets are effective, for decidable and for all relations | §§4.9–4.10 | checked (4.10 with the check's repairs) |
| Coproducts are stable under pullback | §4.11 | checked |
| Universality for pseudo pushouts (total space of a glued family) | §5 | two independent writings agree; unchecked as a whole |
| (COLL′) from descent, (gen) and (img) | §6 | checked, with H5 and H7 |

No universality is used anywhere in §§2–4. Universality (§5) is needed only for total spaces: (J2) and the cross-check of §4.1.

## 1. The rule

> **On the sheet the rule is two operations:** (DESC), which is level 0 below, and (DESC-maps), one Inv between map objects, which contains all levels k ≥ 1. "Level 1" in this note is (DESC-maps) at the parameter W = ⊤, and "level k + 1" is it at W = ⟦Dᵏ⟧ (`reviews/descent-maps-finite-form-check-2026-12-23.md`). The proofs do not change.

**(DESC) Gluing along a cell of type T**, for T one of → and ≡.

Let j : A → B and k : A → C, and let S be the colimit that glues B and C along one cell c : ι_B ∘ j ⇒ ι_C ∘ k of type T between maps A → S. For T = ≡ this is the pseudo pushout B ⊔_A C. For T = → it is the lax pushout, (A ⊗ ⟦D¹⟧) glued to B at the end 0 and to C at the end 1. The Gray cylinder S₀ ⊗ ⟦D¹⟧ is the case A = B = C = S₀ and j = k = 1. Everything holds with a context of parameters.

- **Level 0.** The arity is
  ```
  F_B : Fib(B),   F_C : Fib(C),   e : j*E_B → k*E_C, a map over A,   and, if T is ≡, Inv(e).
  ```
  At T = → the map e is **arbitrary**: no Inv of its comparison. At T = ≡ it is an equivalence, which is a map of fibrations automatically. The result is glue : Fib(S), with Inv maps of fibrations from its restrictions to F_B and F_C, and a cell of type ≡ identifying its transport along c, so restricted, with e.
- **Levels k ≥ 1, for any two fibrations.** For **any** F, F′ : Fib(S), not only glued ones, a map of fibrations F → F′ is given by maps of fibrations h_B, h_C between the restrictions, together with a cell of type ≡
  ```
  σ :  h_C ∘ tr_c(F)  ≡  tr_c(F′) ∘ h_B     over A,
  ```
  where tr_c is the transport along c (`descent-from-algebras.md` §2.2). At T = → these transports are arbitrary maps. σ is data. Cells of Fib(S) are glued in the same way, as maps into F′^{Dᵏ} (`reviews/descent-from-algebras-second-check-2026-12-23.md` §2). The lift and its comparison are as in (LIFT), and the lift of an invertible datum is invertible.
- **Both variances.** The same rule holds for Fib⁻, the cartesian fibrations, as its image under the duality that reverses cells of every dimension. That duality keeps the order of ⊗, exchanges the ends of ⟦D¹⟧ and turns p ↓ X into X ↓ p, so the cartesian rule is sound whenever this one is (check of the homs note, H6). §6 uses both.

*Why levels for any two fibrations.* Encode–decode maps a glued fibration to s ↓ C, which is not given as a glue (§§2–4). With levels between glued fibrations only, s ↓ C could not be compared with anything (check of the homs note, H1). With them, lifting the identity shows that every F is the glue of its restrictions.

*Why one rule.* An arrow and an invertible cell are the two types a cell of an index can have. The entry the rule asks for is the matching one: a map for an arrow, an equivalence for an invertible cell. This is the marked form of Loubaton's straightening, arXiv:2406.05425 Thm 4.1.4.2: Hom⊖(I, ω) ≃ LCart^c(I), natural in the marked I, where transformations are lax exactly at the unmarked cells and lax transformations A ⊗ [1] → ω are the maps that need not preserve lifts. The orientation, with S on the left of ⊗, is checked in the second reading of `descent-from-algebras.md`, §3.2. The two operations (DESC-po) and (DESC-lax) of `descent-from-algebras.md` §3.2 are the cases T = ≡ and (T = →, A = B = C), and the lax pushout is the cylinder followed by a pseudo pushout. A colimit over a finite labelled index is reached by attaching one cell at a time; a labelled cell is attached as an invertible cell (that reading, §3.4).

*Soundness.* Fib(S) ≃ Fun(S, Cat_ω) by straightening (Loubaton Cor. 4.1.4.3; Gepner–Heine arXiv:2608.02592), and Fun(–, Cat_ω) sends the colimit to the matching limit. At T = → the limit has lax transformations as its entries, which are the arbitrary maps (Loubaton Thm 4.1.4.2). Citation level.

## 2. The encode–decode lemma

> **Lemma 1.** Let s : W → C, for any W. Let E → C be a fibration and e : W → E over s. Suppose that for every fibration F → C, in every context, restriction along e is an equivalence from maps of fibrations E → F to maps W → F over s. Then transport of e gives an equivalence W ↓ C ≃ E over C. So the arrows of C from s to c form E_c, as a family over W × C.

*Proof.* W ↓ C = T(W) is the free fibration on s (`fibrations-from-cells.md` Proposition 1 and §5, at q := s; an older form is `descent-from-algebras.md` §§2.1, 2.5), so it has the same property with the identity arrows. Two fibrations with the same property are equivalent, by the usual two maps and two uniqueness cells. The map W ↓ C → E sends (w, c, u) to α(e w, u). ∎

It uses no descent. Descent is used to find E and to check the property. The family of sources is needed: from a generic point one cannot pass to all points without a test at points (check of the homs note, H2). W = ⊤ is a single point.

## 3. Objects glued from a graph

**Data.** V is a groupoid (the vertices). P is **any** object with a map (a, b) : P → V × V (the edges, with cells between them). R is a groupoid with a map (a′, b′) : R → V × V (the invertible edges). Let

    C := μ( X;  v : V → X;  φ : a ; v → b ; v over P;  ψ : a′ ; v ≡ b′ ; v over R ).

**Descent says** ((DESC) at → for P ⊗ I, then at ≡ for its ends, levels for any two fibrations): a fibration F over C is
- an object F_V over V (any map to a groupoid is a fibration);
- an arbitrary map φ_F : P ×_a F_V → F_V over b, that is, P ×_a F_V → P ×_b F_V over P;
- an equivalence ψ_F : R ×_{a′} F_V ≃ R ×_{b′} F_V over R.

The pullbacks of F_V to P are fibrations over P, because they are pulled back from a groupoid. A map of fibrations F → F′ is a map F_V → F′_V over V that commutes with φ and ψ up to cells of type ≡.

> **Theorem 2.** Let s : W → V, for any W (one point s : ⊤ → V is the case W = ⊤; W := V with e over 1_V gives all homs at once, H ≃ V ×_C [I, C] ×_C V). Let H be the initial model
>
>     H := μ( X over V;   e : W → X over s;   x ↦ p·x : P ×_a X → X over b;   r·x : R ×_{a′} X → X over b′, an equivalence over R ).
>
> Then H ≃ W ↓ C restricted to V: its fibre over (w, c) is Hom_C(v s w, v c).

*Proof.* The operations of H are the data of a fibration E over C, by descent. A map of fibrations E → F is a map H → F_V over V that commutes with the operations. By initiality it is given by the image of e, a map W → F over s. Now use Lemma 1. ∎

*Remarks.*
- The action of P is arbitrary, and in general does not preserve lifts over P. That is why the glue along an arrow has to be an arbitrary map.
- H is an ordinary initial model with a sort over a base, which the kernel has. The entry r must be read as R ×_{a′} X → R ×_{b′} X over R, an equivalence: a label `inv` needs an invertible base part (sheet §6), and b′ is not one (check H1).
- The product P ×_a X appears, and not P ⊗ X, because F_V is constant along the cells of P.


### 3.1 Initial models in stages over ℕ

*2026-12-23, "Review the checker's new features", at the coordinator's request. Argument level, unchecked. It fills the step "from recursion alone" in §4.10 (gap Q-2 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`) and in `wanted-rows-derivations.md` §5. Recursion gives maps out of the whole initial model. It does not by itself give a universal property of one stage, which is what those steps use.*

**Stratified signatures.** Let Δ be a positive context whose sorts all lie over ℕ, either directly or over sorts that do (T over X over ℕ, or over A × ℕ). Each entry has a **stage**, a term n + c in its context n : ℕ, with c a constant ≥ 0. Its target lies at that stage, and every sort occurring in its sources lies at a stage ≤ it. Sources at the entry's own stage are allowed, such as an evaluation T_n × F → E_n. Write μ := μΔ, μ_m for its fibre over m, and μ_{<k} for its restriction to the stages below k.

For k : ℕ, let **Δ_k[μ_{<k}]** be the positive context whose sorts are the stage-k sorts and whose entries are the entries of Δ at stage k. Each occurrence of a sort at a stage below k is replaced by the corresponding fixed object of μ, and each entry below k by μ's.

> **Lemma S.** In every context k : ℕ, the stage μ_k, with μ's entries at stage k, is the initial model of Δ_k[μ_{<k}].

*Proof.*
1. *Splitting.* Order on ℕ is decidable, so ℕ ≃ ℕ_{<k} ⊔ {k} ⊔ ℕ_{>k}.
   - Over a coproduct of bases a sort is the coproduct of its restrictions (§4.11).
   - A source, being a limit of sorts at stages ≤ its entry's, restricts with it.
   - So a model of Δ can be given piece by piece: carriers on each piece, and each entry by its restriction to the piece that contains its stage.
2. *Glued models.* For a model M of Δ_k[μ_{<k}], let μ_{<k} ∪ M ∪ t be the following model.
   - Its carriers are μ below k, M at k, and the base model t_Δ above k. t_Δ is the terminal model (spec §9.3), so it has fibres ⊤ over the bases.
   - Entries at stages above k land in t_Δ, which receives any source.
   - Entries at stage k are M's.
   - Entries at stages below k are μ's, which is possible because their sources lie below k.
   - So this is a model of Δ. The labels hold, because they hold in μ, in M and in t_Δ.
3. *Existence.*
   - Initiality gives h : μ → μ_{<k} ∪ M ∪ t.
   - The projection π : μ → μ_{<k} ∪ t is the identity below k and ! from k on. It is a model map.
   - The composite of h with the map μ_{<k} ∪ M ∪ t → μ_{<k} ∪ t that is the identity below k and ! from k on is also a model map.
   - By uniqueness this composite is π. So h below k is joined to the identity by an invertible cell of model maps.
   - Transporting along that cell, h at k is a model map μ_k → M of Δ_k[μ_{<k}].
4. *Uniqueness.* A model map u : μ_k → M of Δ_k[μ_{<k}] extends to the model map 1 ∪ u ∪ ! of Δ, because its cells at entries above k lie in the terminal model. So u is h at k.
   - *The whole map space.* The model maps of Δ_k[μ_{<k}] into M are the fibre over 1 of the restriction Maps(μ, μ_{<k} ∪ M ∪ t) → Maps(μ_{<k}, μ_{<k}). The total space is contractible, so the fibre is contractible once the component of 1 in the base is. It is: μ_{<k} is the initial model of the stages below k, by the same construction with M := t, since a model N of those stages extends to N ∪ t and maps μ → N ∪ t are maps μ_{<k} → N. So cells between model maps, and all higher ones, are unique too.
   - Every step is stable under substitution, so the statement holds in every context. ∎

*Entries at stage n + c with c > 0.* For a variable k, such an entry has an instance at k only when k ≥ c. So Δ_k[μ_{<k}] is given by a finite case split on k, decidable on ℕ: for the signatures in these notes, at k = 0 and at k = k′ + 1. Every use below is stated in that form. (Both points come from the check, `reviews/lemma-s-check-2026-12-23.md`.)

**How it is used.**
- Δ_k[μ_{<k}] is a finite positive context over fixed objects, with no recursion in k. So the stage is computed by exhibiting a model with the universal property, usually glued by (DESC), and Lemma S identifies it with μ_k. At k = 0 there is nothing below.
- When an entry has a source at its own stage (an evaluation T_k × F → E_k), the stage-k sorts are computed **together**. A candidate for E_k is only a candidate together with its evaluation map, and the universal property to check is the joint one (`reviews/baut-classifier-check-2026-12-23.md`, B-1).
- *Why stratified.* An entry whose target lies below one of its sources (for example from stage n + 1 into stage n) breaks step 2: μ below k would then need data from M.
- *Lambek's lemma* (the structure map of an initial model is invertible), with ℕ ≃ ⊤ ⊔ ℕ, gives the same description for signatures with point entries only, as in `wanted-rows-derivations.md` §1. Lemma S also covers the free families and the cell entries.

## 4. Consequences

### 4.1 ΩS¹ ≃ ℤ

S¹ := μ(X; x : ⊤ → X; ℓ : x ≡ x), which is ⊤ ⊔_{⊤⊔⊤} ⊤, and ℤ := μ(X; z : ⊤ → X; s : X → X, `inv`). This is §3 at V = ⊤, P = ∅, R = ⊤, written out (from the check of the homs note, §2).

1. *Fibrations over S¹.* By (DESC) at ≡ with its levels for any two fibrations, a fibration F is an object F_x with an equivalence ℓ_F : F_x → F_x. A map F → F′ is a map h : F_x → F′_x with a cell h ℓ_F ≡ ℓ_{F′} h.
2. *The codes.* Let E be glued from (ℤ, s). For every F, a map E → F is a map ℤ → F_x with a cell for s. So it is a morphism of models once a point f of F_x is named as the image of z. By initiality it exists for every f and is unique up to ≡. Uniqueness needs level 2 of (DESC).
3. *Encode.* x ↓ S¹ → E, (c, u) ↦ α(z, u). It is the map of fibrations that sends 1_x to z.
4. *Decode.* E → x ↓ S¹ is the map of step 2 for F := x ↓ S¹ and f := 1_x. Here F_x = Hom(x, x), and ℓ_F is u ↦ ℓ ∘ u. So on the fibre it is ℤ → Hom(x, x), n ↦ ℓⁿ. This is where the levels for any two fibrations are needed.
5. *Cancellation.* decode ∘ encode fixes 1_x, so it is 1 by the freeness of x ↓ S¹. encode ∘ decode fixes z, so it is 1 by step 2. At the fibre over x: **Hom(x, x) ≃ ℤ.**
6. *These are loops of type ≡.* S¹ is a groupoid: Core(S¹) is a model, so Core(S¹) → S¹ has a section, and it is monic. Then [I, S¹] ≃ S¹, and Hom(x, x) is the object of cells x ≡ x.
7. *Composition is addition.* For a loop v, let v_* : ℤ → ℤ be transport in E. The cell s s ≡ s s makes s a map of fibrations E → E, and maps of fibrations commute with transport. So v_* s ≡ s v_*. By initiality v_* is n ↦ n + v_*(z), with + defined by recursion. Hence encode(v ∘ u) = encode u + encode v, and the equivalence is one of groups. ∎

*Used:* (DESC) at ≡, levels 0–2; the free fibration and DJ-uni_L; INIT for ℤ. Not used: universality, the case →, any universe, "ℤ is a set" (a corollary). *Cross-check through universality:* by §5 the total space of E is coeq(1, s) on ℤ, the line, which is contractible by induction on ℤ. x ↓ S¹ is contractible by the connection cell, since S¹ is a groupoid. So encode is an equivalence of total spaces, and base change along x gives the same map ℓⁿ ↦ n.

*In Rocq* (`rocq/Core/CircleLoops.v`, `loops_of_the_circle`): a cell ℤ ≡ ⊤ ×_{S¹} ⊤ in the empty context, by the cross-check above and not by steps 1–7. Let g : ℤ → ΩS¹ be its map. Then 0 ; g is the constant loop (`CircleZero.v`, `zero_is_constant`), and suc ; g ≡ g ; Λ for Λ : ΩS¹ → ΩS¹ the composition with the loop L of S¹ (`CircleSuccessor.v`, `successor_goes_round`), both by step 5. That it is an equivalence of groups is not included.
1. By (effective), E is ℤ ⊔_U ℤ with U = ℤ ×_⊤ (⊤ ⊔ ⊤), glued along up, leg : U → ℤ, which are 1, 1 at one point and 1, s at the other. Its fibre over the base point x is ℤ.
2. Let z′ := z ; ι_B : ⊤ → E. The cell of E gives ι_C ≡ ι_B at the first point, and then s ; ι_B ≡ ι_B at the second. The constant map ! ; z′ : ℤ → E also has s ; ! ; z′ ≡ ! ; z′. The two maps agree at 0, so b : ι_B ≡ ! ; z′ by the uniqueness of maps out of ℤ, and b commutes with the two cells for s.
3. So 1 and ! ; z′ : E → E agree on both pieces. They agree over U if two cells between maps out of U are equal. That can be tested at the two points of ⊤ ⊔ ⊤, by the rule for last structures ∀. At the first point it holds by the choice of ι_C ≡ ! ; z′, and at the second it is that b commutes with s. Hence ! ; z′ ≡ 1, and E ≡ ⊤.
4. The base change of E → S¹ along x : ⊤ → S¹ is ℤ by 1, and it is ⊤ ×_{S¹} ⊤ by 3, since z′ followed by E → S¹ is x.
5. *The map.* Write π : E → S¹, t : E → ⊤ for 3, and κ : t ; x ≡ π for the cell with z′ ◃ κ the inverse of k : z′ ; π ≡ x in 4. Then g = [ι_B ; t, !, c] into ⊤ ×_{S¹} ⊤, where c is ι_B ◃ κ and then the cell bt : ι_B ; π ≡ ! ; x of the family. At 0, c is k⁻¹ and then k, so it is trivial. For the successor, let u : s ; ι_B ≡ ι_B be the cell of 2. The cell of E lies over the cell χ of S¹, so at the point i of ⊤ ⊔ ⊤ it lies over the strand X_i : x ≡ x̄ of S¹, for x, x̄ the two maps ⊤ → S¹. So s ◃ bt is u ▹ π, then bt, then L = X₁ · X₀⁻¹ at !. Hence c changes along s by L, which is suc ; g ≡ g ; Λ.

This uses that s has a left and a right inverse twice: for the family, and in 2, where cells s ; a ≡ s ; b are cells a ≡ b. Neither (universal) nor "S¹ is a groupoid" is used.

*The directed circle.* For ⟦(x, l : x → x)⟧ with l unlabelled, glue (ℕ, succ) by (DESC) at → over ⊤ and at ≡ for its ends. The same steps give Hom(x, x) ≃ ℕ.

### 4.2 Free groups

V = ⊤, P = ∅, R = A a set. H is the initial object with a point and an equivalence for each a in A: the words. The loops of the wedge of A circles are H. *Not included:* that H is the set of reduced words, which is a computation with H.

### 4.3 Paths in a graph

R = ∅, P a set of edges. H has the operations "empty path at s" and "append an edge". So homs of the free category on a graph are paths.

### 4.4 Suspension

V = {s, t}, P = Y with a = s, b = t. H_s has e and nothing more, so H_s = ⊤, and H_t = Y × H_s = Y. So Hom_{ΣY}(s, t) ≃ Y, Hom(s, s) ≃ ⊤. The invertible map is the transpose Y → Hom(s, t) of the generating cell φ: decode sends the point of H_s to 1_s, and at t it is the transport of 1_s along φ, p ↦ 1_s ; φ_p ≅ φ_p. With the map named, cells are included, and Hom(Σf) is f naturally in Y (`reviews/lost-results-triage-check-first-half-2026-12-23.md`, P6). From t: H_t = ⊤, H_s = ∅. This is `pushout-homs-operation.md` §6.1.

### 4.5 Pasting diagrams

A pasting diagram of dimension n is a string of suspensions, C = ΣP₁ ∨ … ∨ ΣP_m, with P_i pasting diagrams of dimension at most n − 1. V = {0, …, m} and P = ⊔ P_i, with P_i from i − 1 to i. So Hom_C(i, j) is P_{i+1} × … × P_j for i ≤ j, and ∅ for i > j.

*It is an n-category.* Here `trunc n` is defined by the homs over the core (`core-and-points-operations.md` §2A).
1. By induction each P_i is `trunc (n − 1)`, and so are products of them and ∅. So the homs between vertices are `trunc (n − 1)`.
2. *From vertices to all objects.* Let G be the locus of the objects c of C such that Hom_C(c′, c) and Hom_C(c, c′) are `trunc (n − 1)` for the vertices c′. It is a limit with entries over the groupoid Core(C) (`full-by-image.md` §4), and it contains the vertices. The edges lift to the full image of G, so C maps to it, and by (img) every object of C lies in G. Then do the same once more, with all objects c′ in place of the vertices. ∎ given (img) and the entry shape with a source W ×_K A.

The same argument for a graph with sets V and P gives: **a free category on a graph is a category**, since paths form a set by 4.8.

### 4.6 Coproducts are disjoint

Take C = A ⊔ B with A, B **any** objects. By descent at A = ∅, a fibration over A ⊔ B is a pair of fibrations. Take the family of sources W := A, and E := ([I, A], ∅). Maps E → F are maps [I, A] → F_A over A, so maps A → F over the inclusion, by freeness. By Lemma 1, the arrows of C from A to A are [I, A], and the arrows from A to B form ∅, as an object over A × B. ∎ In particular 0 ≠ 1. (The family form is needed: from a generic point one cannot pass to all points without a test at points, check H2.)

### 4.7 ℕ, ℤ and Bool are sets

Bool: 4.6. For ℕ:
1. ℕ ≃ ⊤ ⊔ ℕ, from recursion alone.
2. Let L := [S¹, ℕ] be the object of loops, over ℕ. A loop in ⊤ ⊔ ℕ lies in one summand, by 4.6. So L over 0 is ⊤, and L over n + 1 is L over n.
3. Let G be the locus of the n such that L_n → ⊤ is an equivalence (an entry with source W ×_ℕ L, as in 4.5). It contains 0 and is closed under successor. By recursion ℕ → G is a section, G is monic over ℕ, so L ≃ ℕ. A groupoid with only trivial loops is a set. ∎ It uses that ℕ is a groupoid.

*ℤ (P7 of `reviews/lost-results-triage-check-first-half-2026-12-23.md`).* Put Z := ℕ ⊔ ⊤ ⊔ ℕ, read as −1−n, 0 and 1+n. Let s be the composite of equivalences ℕ ⊔ (⊤ ⊔ ℕ) ≃ (⊤ ⊔ ℕ) ⊔ (⊤ ⊔ ℕ) ≃ ℕ ⊔ ⊤ ⊔ (⊤ ⊔ ℕ) ≃ ℕ ⊔ ⊤ ⊔ ℕ, which opens the negative copy by ℕ ≃ ⊤ ⊔ ℕ, reads its first point (−1) as the new 0, and closes 0 with the positive copy by ⊤ ⊔ ℕ ≃ ℕ. So s is invertible and (Z, 0, s) is a model. For a model (M, m, t), a map Z → M commuting with 0 and s must be m at 0, 1+n ↦ t^{1+n} m and −1−n ↦ t^{−1−n} m; these exist by recursion on the two copies of ℕ and commute with s on each piece, and uniqueness of recursion on each copy gives uniqueness of the map and its cells. So Z is initial, and ℤ ≃ Z is a set by 4.6 and 4.11.

*The general form (P8 of the same review).* **Proposition.** Let n ≥ 0, and let X be the initial object with finitely many operations S_c(X) → X, S_c(X) = K_c × ∏_j [A_{c,j}, X], with each K_c a `trunc n` groupoid, each A_{c,j} any object and [–, –] the cartesian exponential. Then X is `trunc n`.
1. X is a groupoid. [A, G] is a groupoid when G is, so each S_c(Core(X)) is one, the operations restrict to Core(X), and recursion gives a section of the monic Core(X) → X.
2. X ≃ ⊔_c S_c(X), by recursion alone.
3. Let L := [S^{n+1}, X] over X by evaluation at the base point; a groupoid is `trunc n` iff L → X is an equivalence. S^{n+1} is connected (n + 1 ≥ 1, ‖S^{n+1}‖₀ ≃ ⊤ from its presentation as a suspension), so its map to the set 2 of summands is constant and a sphere in ⊔_c S_c(X) stays in one summand (4.11). There it is a sphere in K_c, which is constant, and a family of spheres in X: L over c(k, (x_j)) is ∏_j of the objects of sections, over a in A_{c,j}, of L at x_j(a).
4. Let G be the locus of the x with L_x ≃ ⊤, an entry with source W ×_X L as in 4.5. Steps 3–4 are read in this family form, over W. If every x_j lands in G, these sections form ⊤, so c(k, (x_j)) is in G. G is a model, and recursion gives a section of the monic G → X. ∎

At n = 0 this gives ℕ, lists and trees with labels in a set; several sorts go the same way. It does not cover an operation labelled `inv` (ℤ is above) or parameters K_c that are not groupoids. *Read 2026-12-23 by "Settle the kernel mark judgment": it holds, with the three precisions now in the text (connectedness of S^{n+1}, the family form of steps 3–4, the cartesian exponential).*

### 4.8 Paths in a graph form a set

Let V and P be sets and R = ∅. This is the proof of 4.7 with H in place of ℕ.
1. H is a groupoid: V and P are, so Core(H) is a model, and recursion gives a section of Core(H) → H, which is monic.
2. H ≃ ⊤ ⊔ (P ×_a H), from recursion alone: a path is empty or ends with an edge.
3. Let L := [S¹, H] over H. A loop lies in one summand by 4.6, and the loops of P and V are constant. So L over the empty path is ⊤, and L over p·x is L over x.
4. The locus of the x in H with L_x → ⊤ an equivalence contains the empty path and is closed under p·–. So it is all of H, and H is a set. ∎

### 4.9 Quotients by a decidable relation are effective, without families over a truncation

Let A be a set and r : A × A → Bool an equivalence relation. Let Q be the 0-truncation of the object glued from A along R := {(x, y) | r(x, y) = true}, with q : A → Q.

> If q x ≡ q y then r(x, y) = true.

*Proof.* Let Bool^A be the object of functions A → Bool (a limit, with entry A × W → Bool). It is a set, because Bool is (4.7). The map x ↦ r(x, –) sends related elements to equal functions, since r is an equivalence relation: split R × A by the value of r(x, z), by stability of coproducts (§4.11), and on each part symmetry and transitivity give the value of r(y, z). So it extends to Q → Bool^A by the universal property of Q. If q x ≡ q y, then r(x, –) ≡ r(y, –), and at y this gives r(x, y) = r(y, y) = true. ∎

It holds with parameters, x and y given as maps from any W. So R → A ×_Q A is an equivalence: both are subobjects of A × A, since A and Q are sets. *Example:* ℚ from ℤ × ℕ, with (a, b) ~ (c, d) iff a(d+1) = c(b+1), which is decidable. So the wanted example does not need descent along a truncation.

### 4.10 Quotients by any equivalence relation are effective

*2026-12-23, argument level, checked. After Rijke's join construction ([arXiv:1701.07538](https://arxiv.org/abs/1701.07538)). There a family of propositions over the quotient comes from a universe. Here the family is built together with the quotient, one stage at a time, so no universe and no object of propositions is used.*

Let A be a set and R → A × A a monic map that is reflexive, symmetric and transitive.

*The idea.* Start with X₀ := A and the family R(a, –) over it. At each stage, add a new copy of A and join a in it to every point q that is already known to be related to a. The family extends over the new stage, since at the new points it is R again. In the limit the points related to a form a contractible object, so Lemma 1 applies.

**The signature.** Sorts X over ℕ and T over A × ℕ, with q : T_n → X_n. Read T_n(a, x) as "x is related to a at stage n". For every n:
- j : A → X_n and i : X_n → X_{n+1};
- ρ : R → T_n over j, so R(a, a′) → T_n(a, j a′), and i_T : T_n → T_{n+1} over i;
- g : for t in T_n(a, x), a cell j a ≡ i x in X_{n+1};
- a relation: for r in R(a, a′), t in T_n(a′, x) and t′ in T_n(a, x), a cell ρ r ≡ i_T t′ in T_{n+1}, over g(t).

All entries have a sort as target and sources that are limits, so this is an ordinary initial model with two sorts. There is no recursion into objects. X and T are groupoids, by recursion into their cores.

> **Claim, for every n.** (The locus is made in two stages: first the n with (a) and (b), then over it the n with (c), which is an Inv only once T_n is known to be monic.) (a) T_n → A × X_n is monic. (b) ρ : R(a, a′) → T_n(a, j a′) is an equivalence. (c) If T_n(a′, x), then R(a, a′) and T_n(a, x) imply each other.

*Proof by induction on n.* The claim says that certain maps are equivalences or exist into a monic family, so it is a locus in ℕ as in 4.7. It is enough that it holds at 0 and passes from n to n + 1.
- *n = 0.* By Lemma S (§3.1), X₀ is A and T₀ is R. (c) is symmetry and transitivity.
- *Why recursion gives the stages.* Put M′₀ := (A, R), and let M′_{n+1} be the pushout with the free family over it, built from the stage M_n. M′ is a model by way of M′ → M. Recursion gives M → M′. The composite on M is the identity by initiality, and the other one because M → M′ is a morphism. So M ≃ M′. (It uses ℕ ≃ ⊤ ⊔ ℕ and §4.11. This answers point Q-2 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`.)
- *n + 1.* By Lemma S (§3.1) at k = n + 1, X_{n+1} is the object glued from X_n and A along T_n, by g. T_{n+1} is the family over A × X_{n+1} freely generated by ρ, i_T and the relation.
  1. Glue a family E over A × X_{n+1} from T_n(a, –) over X_n and R(a, –) over A. The glue over T_n is, at t in T_n(a′, x), the equivalence of propositions R(a, a′) ≃ T_n(a, x) of (c). This is (DESC-po).
  2. A map from E to any family F is a pair of maps out of T_n and R that agree over the glue. By (a) and (c) that is exactly a pair (i_T, ρ) with the relation. So E has the universal property of T_{n+1}, and T_{n+1} ≃ E.
  3. So T_{n+1} restricts to T_n on X_n and to R on A, along equivalences. This gives (b), and (a), since being a proposition holds on both pieces and so on all of X_{n+1}.
  4. (c) holds on both pieces: on X_n by induction, on A by symmetry and transitivity. ∎

**The quotient.** Let Q be the sequential colimit of the X_n, with T_∞(a, –) over it, glued from the T_n(a, –). The restrictions of T_{n+1} along i are equivalences, so this is descent for the graph with vertices ⊔ X_n.
1. *Maps out of T_∞* (check, H4; no universality). Apply Lemma 1 to E := T_∞ over Q, with W := A and e(a) := ρ(refl_a).
   - By descent, a map T_∞ → F over Q is a family of maps f_n : T_n → F over Q with cells f_n ≡ f_{n+1} ∘ i_T. That is a map over Q from the coequaliser of 1 and i_T on ⊔ₙ T_n.
   - For any f : Y → Z and g : Z → Y, coeq(1_Y, g f) ≃ coeq(1_Z, f g), by comparing maps out of them. Take Y := ⊔ₙ T_n, Z := A × ℕ, f(t) := (a, n) and g(a, n) := ρ_{n+1}(refl_a). Then g f ≡ i_T, by the cell g of the signature and (a), and f g is (a, n) ↦ (a, n + 1).
   - coeq(1, succ) on A × ℕ is A: a map out of it is h with h ≡ h ∘ succ, so by recursion on ℕ a map out of A.
   - So maps T_∞ → F over Q are maps A → F over q, by restriction along e.
2. *Homs.* Lemma 1 with W := A gives A ↓ Q ≃ T_∞. Q is a groupoid, by recursion into its core. So (q a ≡ y) ≃ T_∞(a, y) for y in Q. At y = q a′, (b) gives

       (q a ≡ q a′)  ≃  R(a, a′).

3. *Q is a set.* The locus of the y with trivial loops contains the image of A, by 2 and (a). It is monic over Q. By recursion each X_n maps to it, and so does Q.
4. *Q is the quotient.* Let f : A → Z be a map to a set that respects R. Then Z, with the family f a ≡ z, is a model of the signature. So f extends to all X_n and to Q. The extension is unique, since the locus where two extensions agree contains A and is closed under the stages. So Q ≃ ‖A glued along R‖₀. ∎

*Consequences.*
- Effective quotients hold for every equivalence relation, with no condition of decidability. 4.9 is a shorter proof in the decidable case.
- *The homs of a 0-truncation are the (−1)-truncations of the homs:* apply this to a groupoid Y in place of A and R := ‖Hom_Y‖₋₁. The proof uses that A is a groupoid and that R is monic, and not that A is a set. It uses the family of propositions ‖Hom_Y(y, y′)‖₋₁ over Y × Y, an initial model over a base.
- *What it uses:* (DESC) at ≡, recursion, and the shape F for the induction. No universality.

*Why the stages cannot be avoided by a finite gluing.* A finite gluing natural in (A, R) would give, for A a single class with p elements permuted cyclically, a contractible complex of finite dimension whose cells are moved without fixed cells. By Smith theory a cyclic group of prime order p acting on such a complex has a fixed point. So infinitely many dimensions are needed, and ℕ enters.

### 4.11 Coproducts are stable under pullback

Let E → ⊤ ⊔ ⊤ have fibres U₀, U₁. The inclusions give U₀ ⊔ U₁ → E. Level 1 of (DESC) at ≡ with A = ∅ gives E → U₀ ⊔ U₁ over ⊤ ⊔ ⊤ from the maps U_j → (U₀ ⊔ U₁)_j. One composite is 1 by level 2, the other by the universal property of U₀ ⊔ U₁. ∎ (From the check of the homs note, §1.) *For X → A ⊔ B* (P5 of `reviews/lost-results-triage-check-first-half-2026-12-23.md`): compose with A ⊔ B → 2, a fibration with α = 1 since 2 is a groupoid with only identities, to get X ≃ X₀ ⊔ X₁ over the fibres of 2. It remains that (A ⊔ B)₀ ≃ A by the inclusion. Glue E over ⊤ ⊔ ⊤ from A and B by level 0 of (DESC) at ≡ with an empty overlap. By the case above, A ⊔ B ≃ E₀ ⊔ E₁ → E is invertible, over 2, so (A ⊔ B)₀ ≃ E₀ ≃ A, inverting the inclusion. Then X₀ = X ×_{A⊔B} (A ⊔ B)₀ ≃ X ×_{A⊔B} A. ∎ Universality is not used.

## 5. Universality for a pseudo pushout

*Two independent writings: `universality-new-kernel.md` §1 (being read) and the archived `archive/descent-universality-and-circle.md` §1. They give the same argument. This is the longer of the two, step by step.*

Let S := B ⊔_A C be the pseudo pushout of j and k. Let E : Fib(S), with E_B := ι_B*E, E_C := ι_C*E, E_A := j*E_B, and e : E_A → k*E_C the transport along the invertible cell of the pushout.

> **Lemma U.** The comparison c : E_B ⊔_{E_A} E_C → E is invertible.

*Proof.* Fix Z.
1. *Maps out of E are maps over S.* Maps E → Z are maps E → S × Z over S. S × Z → S is a fibration, as a base change of Z → ⊤. A map E → S × Z over S is in general **not** a map of fibrations.
2. *(DESC) at → over S.* Fibrations over S ⊗ ⟦D¹⟧ with ends E and S × Z are the arbitrary maps E → S × Z over S, at level 0 and, with the ends fixed, at level 1.
3. *The cylinder of a pushout is a pushout.* – ⊗ ⟦D¹⟧ has a right adjoint (the closures of `kernel-summary.md` §6), so S ⊗ ⟦D¹⟧ ≅ (B ⊗ ⟦D¹⟧) ⊔_{A ⊗ ⟦D¹⟧} (C ⊗ ⟦D¹⟧).
4. *(DESC) at ≡ on the cylinder,* with the ends fixed, then *(DESC) at → on each piece:* maps g_B : E_B → Z and g_C : E_C → Z, and over A, by level 1 at →, a cell σ : g_B|_{E_A} ≅ g_C ∘ e.
5. So Map(E, Z) ≃ {g_B, g_C, σ} = Map(E_B ⊔_{E_A} E_C, Z), and the equivalence is precomposition with c.
6. *In the kernel's terms.* At Z := E_B ⊔_{E_A} E_C, step 4 read backwards and step 2 give r : E → Z with r c ≅ 1. Then c r and 1_E have the same data in step 4 at Z := E, so c r ≅ 1 by the uniqueness in step 2. ∎

*Where the arbitrary map is used:* steps 1, 2 and 4. If the glue along an arrow had to be a map of fibrations, step 1 would fail for every E with a non-trivial transport.

*What it gives.* The total space of a family glued over a pushout is the pushout of the totals: stability of coproducts again (§4.11), (J2) for joins A ∗ B = A ⊔_{A×B} B, and the cross-check of §4.1. With the attaching induction it gives total spaces over finite indices at full labelling; the general comparison (U) and the relative cylinder (C2) are `universality-new-kernel.md` §§2–3. At an unlabelled cell the same argument only restates the question: the total space there is the cartesian collage (E₀ × ⟦D¹⟧) ⊔_{E₀ × {1}} E₁, not the Gray one (`dj-over-l.md` §11.4), and that is (coll)'s territory.

## 6. The collage equivalence (COLL′)

*Checked at argument level by "Extend classifiers and fibration colimits", which has the same argument independently and redoes part 1 step by step: `collage-equivalence-new-kernel.md`.*

*Asked by the coordinator: derive (COLL′), "K(H_T) → T is an equivalence for every T → I", from descent, without FULL, (G-abs) and tests at a point. It is used in §4 of the derivation of universality. Here L, R are the ends of T, H_T is the object of its crossing arrows, and K(H) is the collage (`collage-rule.md` §4).*

**Answer.** It follows from (DESC-lax), (DESC-po), **(gen)** and **(img)**. It does not follow from descent alone by any argument we know; our proof uses (gen):

> For every T → I, κ : K(H_T) → T is fully faithful, and then (E′) gives (COLL′).

*The proof has three parts.*

1. *κ is fully faithful.* This is the proof of `collage-rule.md` §4.1, Proposition 5, steps 1–7. It compares the arrows out of a whole end, not out of a point. It uses gluing of fibrations and of maps that preserve lifts over the pieces L, R and H ⊗ I, in both variances, and the freeness of commas. With the finite telescopes these are (DESC) at both types with its levels, and `descent-from-algebras.md` §§2.1, 2.5. No FULL, no (G-abs), no point. The cited Lemma L and (L3) were proved with the removed fibration types; the check's H5 proves them from (DESC): over Q ⊗ D², a map between fibrations pulled back from Q ⊗ D²_inv is a pair of maps over the two 1-cells with a cell between them relative to the ends, since the transports along the 2-cell are identities, and the pair (h₁, cell) contracts. One input changes: "nothing of K over 0 is reached from the end 1" was Lemma 4, step 2. It is Hom_I(1, 0) = ∅, which is Theorem 2 for V = {0, 1}, P = ⊤.
2. *The core of T lies in the ends.* This replaces Lemma 4, the only place with FULL and a generic point.
   - Core(I) ≃ ⊤ ⊔ ⊤. The two ends give g : ⊤ ⊔ ⊤ → I. It is monic, which (img) needs as input: Hom_I(0, 0) = Hom_I(1, 1) = ⊤ and Hom_I(0, 1) has only its non-invertible arrow, Hom_I(1, 0) = ∅, by Theorem 2. The arrow of I lifts to Img(g), so I → Img(g) by the universal property of I, and Img(g) ≃ I. By (img), Core(I) ≃ ⊤ ⊔ ⊤.
   - Core(T) → Core(I) is a map to ⊤ ⊔ ⊤. So Core(T) ≃ U₀ ⊔ U₁ with U₀ → L and U₁ → R. This is stability of coproducts, by (DESC-po) at A = ∅.
   - So Core(T) → T lifts to K(H_T), through L and R.
3. *Conclusion.* By (E′), that is (gen), κ is an equivalence. ∎

*Is (gen) avoidable? Open, and nothing needs it* (check, H7). The argument below was offered as a proof that it is not, and it is circular for the present definition of a fibration: in `k-core-by-homs.md` §3 step 2, "α restricts to E" on the part from s to t is the conclusion. It is kept for the record. `collage-rule.md` Proposition 2 derives from (COLL′) that a fully faithful map through which the objects lift is an equivalence. Its steps there use only the pullback M := A ×_W J over I and the statement (SEG), so with "the objects lift" read over the core it gives (E′). So (COLL′) and (gen) have the same content once the homs of the collage are known. Since (gen) is in the kernel for its own wanted result, (COLL′) costs nothing more.

*Is it the same lemma as Theorem 2?* The half H ≃ H_{K(H)} is: it reads the crossings of a collage from a family over it. There L and R are arbitrary objects and not groupoids, so the family is the comma out of a whole end, as in §4.6. The other half, (COLL′), is not. It says that T has nothing besides its ends and crossings, and that is (gen).

*What this gives universality.* Its §4 no longer needs FULL, (G-abs) or a generic point through (COLL′). The other point test there, Lemma N inside Dist, is replaced by `universality-carry-over.md` §1 (N_λ is α applied to a cell). *No circle:* parts 1–3 use the total object of a glued family only over ⊤ ⊔ ⊤, where it is a coproduct, and not universality.

The remaining wanted results (recursion on ℕ, adjoints from universal arrows, n-categories by homs, finite sets and BAut(F), the (∞,k)-core) are in `wanted-rows-derivations.md`.

## 7. Open

| Item | Owner |
|---|---|
| Write §1, the single rule with levels for any two fibrations and both variances, into the spec | "Settle the kernel mark judgment" |
| The attaching induction from (DESC) to a finite labelled index | "Settle the kernel mark judgment" |
| A reading of §5 | "Review the checker's new features" (reading `universality-new-kernel.md` §1, the same argument) |
| H5 and H7 in `collage-equivalence-new-kernel.md` (done); the collage as total space at →: derived through (COLL′) in `universality-new-kernel.md` §5.1, to be checked; (coll) is a lemma of (DESC-lax) (`reviews/coll-vs-desc-cyl-2026-12-23.md`) | "Extend classifiers and fibration colimits" |
| Does (COLL′) give (gen)? Nothing needs it | recorded only |
