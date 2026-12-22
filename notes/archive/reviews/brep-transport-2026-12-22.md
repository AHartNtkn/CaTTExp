# Independent check: BREP naturality for pasting diagrams over the Gray kernel

*Thread "Verify the repaired inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbVC5f8PbiKzyUuRn1XpDF9A`), 2026-12-22, ledger S66(c). Subject: `r222-full-kernel.md` §3.5 (PR 1226, read as of b6fff853), with Proposition 3.5 of §3.4. Cylinders and cones are oriented as in `specified-cones.md` §2: p_f : p_y ⇒ p_x ; f and f̃ : f⁰ ; ỹ ⇒ x̃ ; f¹.*

"Argument level" means re-derived on paper. "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized.

## 1. Verdict

| Claim | Verdict |
|---|---|
| (Nᴸ_inv) for pasting Θ: transport T along an `inv` cylinder is essentially ω-surjective and ω-injective | **holds at sketch level, after repairing the third bullet** (§2) |
| Third bullet: matching the faces is a coherence over the cone context, supplied by its homwise strong Steinerness | **wrong reason** (§2) |
| Restriction to pasting Θ | **not needed**: the repaired argument works for every finite globular Θ (§3) |
| Proposition 3.5 for those Θ | follows at sketch level, by a shorter last step (§4) |
| Does the argument need compatibility of successive body changes? | **no**, for one cylinder at a time (§5) |
| Do the BREP rules supply that compatibility? | for composites of cylinders **yes** [sketch]; for two different routes between the same bodies **only for diagrams of dimension ≤ 1**, open from dimension 2 (§5) |

## 2. The repair

**What is wrong.** The comparisons chosen at the faces of h come from Lemma G. They are built from the given cone, the cylinder and its DES data. They are not terms over the cone context, and nothing says that two composites containing them have equal 𝔉-image. So ELid of Cone(Θ; c) does not match them. The definition of T also needs a coherence theorem on a context that contains the cylinder, which the cone context does not.

**Step 1: T is a term.** Work on one disk at a time. Let J_n(k) be the n-transfor cone shape on D^k glued to the forward cylinder on D^k along the end 0. T at a k-cell h is a term over J_n(k) with prescribed faces, the terms already chosen for the faces of h. It exists by FULL, and two choices agree up to `inv` by ELid, provided J_n(k) is homwise strong Steiner (Theorem HSS).
- *It is.* The only hom not already covered by the cone or the cylinder is the one from c to y¹. Let H be the complex of the hom x → y of D^k, and [0,2] the complex of two consecutive edges. The hom complex is Dⁿ ⊗ K, where K is [0,2] ⊗ H with 0 ⊗ H collapsed to a point.
  - The collapse deletes the positive words over 0 and sends the points over 0 to one point p, which is only ever a source. Every other incidence is one of [0,2] ⊗ H. So K is strongly loop-free.
  - The Steiner tables of K are the images of those of [0,2] ⊗ H, so K is unital. Tensoring with Dⁿ preserves both (Ara–Maltsiniotis).
  - Each declared generator lies in the cone part or the cylinder part, so its faces are the atomic ones already checked there.
- T uses the cylinder cells forward only: T(p)_f = (p_f ◁ ỹ) ; (p_x ▷ f̃), and so on. No DES inverse occurs in it.

**Step 2: T on one component.** Fix the faces. In T(p)_h, every whisker around p_h ◁ ỹ contains a cylinder cell of positive dimension, so it is `inv` by (INV-fac). So, up to `inv` cells, T on the hom of possible p_h is − ◁ ỹ followed by whiskerings by `inv` cells inside one hom. It is essentially bijective by Lemma G and FHM 3.2.7, 3.2.14. The separate (∗)-equivalence of the second bullet is not needed: the Gray cell with h̃ is one more `inv` factor.

**Step 3: changing faces.** This replaces the third bullet. Forgetting the top component is an isofibration on cones: given a cone q′ and an `inv` comparison e from another cone on the faces of h, q′_h can be moved along e. In the (n+1)-transfor cell e_h, the unknown component is whiskered only by components of e, possibly in Gray cells with cells of Θ. All of these are `inv`, so FHM 3.2.14 solves for it.

**Step 4: induction.** Add the cells of Θ in order of dimension. T is a map between two towers of isofibrations. It is an equivalence on the smaller stage by induction and on the fibres by step 2. Given q′ over θ′, choose q on the faces with e : T q ~ q′, move q′_h along e by step 3, and solve in the fibre by step 2. The same argument for n-transfors with fixed boundary gives surjectivity at every level, and injectivity by applying it to `inv` cells.

**Finite test.** `tools/researcher-checks/brep-transport-2026-12-22/transport_hom.py` checks, for disks of dimension k ≤ 6 and transfors of level n ≤ 4: the complexes of step 1 are strong Steiner; T_h has the boundary of a cone cell at the transported faces; the whisker claims of steps 2 and 3. For general k and n, step 1 has the proof above. The whisker claims of steps 2 and 3 were checked in that range only, and the pattern is uniform.

## 3. More diagrams than claimed

Steps 1–4 use coherence only on J_n(k) and on the cone shapes of single disks. They never use ELid on Cone(Θ; c). So Θ can be any finite globular context, loops included, as long as its generators have variable faces. For generators with compound faces, T at h also needs the action of T on composite cones, which is naturality of the operations P(coh) of spec §5. That part stays open with S52(b2′). The remark that homwise strong Steiner Θ would work "unchanged" should be read with this extra step.

## 4. Proposition 3.5

With T an equivalence, put c := Λ(T π_θ). By β, P_{θ′}(c ∘ f) ~ T(P_θ f), using that T commutes with precomposition up to coherences. P_θ, P_{θ′} and T are essentially bijective on every hom, so c ∘ − is too, and c is `inv`. This does not need c′, or T along the inverse cylinder. With a nonempty bound context Δ, apply T in Γ, Δ; Lemma G holds over any context.

(C2′) is a comparison of T along the reflexivity cylinder with the identity. All cells there are coherences over the cone shape of a disk, so ELid on that shape gives it. This is the one place where the reason given in the third bullet is the right one.

This covers changes of the cone target Φ(θ) along a cylinder on θ. Changes of the bound context Δ itself are not treated in the note or here.

## 5. Successive changes of the body

The [square of closed bodies](../../conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md) shows that an action for each single change does not give conservativity (checked in `semistrict-surface-heads-r2-2026-12-22.md`). §3.5 claims only an action for each single change, so it is not contradicted, and its proof uses no compatibility. It also does not remove the obstruction. For that, the two routes U and W around a square of body changes must be joined by an `inv` cell. For BREP this splits in two.

1. **Composites.** Let C : θ ⇒ θ′ and D : θ′ ⇒ θ″, with stacked composite C·D. Then c_D ∘ c_C ~ c_{C·D}, because both are Λ of transported cones, and T_D T_C ~ T_{C·D} by ELid on the cone glued to two stacked cylinders. That context is homwise strong Steiner by the proof of step 1 with [0,3] in place of [0,2]; it is also tested. [sketch]
2. **Two routes.** U and W then are the actions of two parallel cylinders between the same bodies, joined by an `inv` modification M. What is needed is T_C ~ T_{C′} from M.
   - For diagrams of dimension ≤ 1 the context with M is homwise strong Steiner (tested for n ≤ 4), so the comparison exists. It is `inv`, since each of its top factors contains a cell of M.
   - From dimension 2 on **this method does not apply**. The hom x → y¹ of two parallel cylinders on D² with a modification is not strongly loop-free. `modification_hom.py` tries every choice of signs for the cells of M, in both lax directions of the cylinder, and all fail at k = 2. The loop runs through M_f, R_f, the interchangers of M with the 2-cell, and M at the 2-cell.
   - This says only that Theorem HSS cannot be used. It is not a counterexample, and M is `inv`, which the test ignores. The relative cylinders of the Gray relative-coherence line are not affected, since there one end is fixed and the loop needs both.

So the BREP rules supply the missing square for diagrams of dimension ≤ 1, at sketch level. For diagrams of dimension ≥ 2, invariance of T under `inv` modifications is the open statement. The higher forms (comparisons of comparisons) are open in every dimension ≥ 1. For DES, fibre uniqueness (Lemma G) gives the comparison of two routes directly, because both solve the same fibre problem once the boundary cylinders are identified.

## 6. Open items

| Item | Owner |
|---|---|
| Rewrite §3.5 with §2 and §3 above; shorten Proposition 3.5 by §4 | "Settle what the surface may identify" (S66(c)) |
| T_C ~ T_{C′} for an `inv` modification of cylinders on diagrams of dimension ≥ 2, then its higher forms (§5) | same thread, proposed |
| Changes of the bound context Δ | same thread, proposed |
| Generators with compound faces | S52(b2′), as before |
