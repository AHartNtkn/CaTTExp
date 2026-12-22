# Derived action exports: does the checker ever have to unfold? (2026-12-22, design decision §19, ledger S66)

*Checked: the claim of `design-decisions.md` §19 that clients are checked by name only. Tested with kcheck on the `Paths` example. Files: `tools/researcher-checks/action-exports-2026-12-22/` (`gen.py` writes the two bodies; `client-body.ktt` is the client).*

## Verdict

**The claim holds on the example, after one addition to the list of exports.** A client moved points of an opaque `Paths((f;g);k)` to `Paths(f;(g;k))` and reasoned about the result by name only. It checked unchanged over two different bodies. But §19 lists too few exports: it has shapes and their face maps, and it also needs the comparisons at degenerate and composite shapes. Two statements in §19 also need rewording (§3).

## 1. The test

`Paths(f)` is sealed with `src`, `tgt`, `sq`, `mk`, `mk_src`. Body 1 is the lax limit of f. Body 2 is a limit over a cospan with one marked leg, so it has one more object and one more arrow. kcheck has no transform b ⊗ P, so I wrote the export bodies by hand. The exports are:

| Export | What it says |
|---|---|
| `Paths_D1(e)` | an `inv` cell e : f → f₂ gives Paths(f) → Paths(f₂) |
| `src_D1(e)`, `tgt_D1(e)` | the transport keeps the two projections |
| `Paths_D2(h)` | an `inv` cell h : e → e₂ joins the two transports |
| `Paths_unit(f)` | the transport at the identity is the identity |

The client checks: the transport of a point; that its source and target are kept; that a point built by `mk` moves as expected; that two derivations of one conversion give joined transports; and that a conversion which goes round (assoc, then assoc′) is the identity. Negative controls: the point is refused at the other bracketing without the export, and the client cannot see the body. Results: 65 items, 0 failed, over each body. The client file is the same file in both runs. The interfaces of the exports are the same for both bodies, as §19 says.

*Not built:* the functoriality export of §2, and the exports of `sq`, `mk` and `mk_src`, which this client doesn't use.

## 2. Missing from §19: degenerate and composite shapes

§19 compares o ⊗ P with o ⊗ P′ along **face** maps. Two comparisons that clients need lie over maps that are not faces:
- *unit* (D¹ → D⁰): o(id) ≅ id;
- *functoriality* (D¹ → D¹ ∪ D¹, the composite): o(e) ; o(e₂) ≅ o(e ; e₂).

**They do not follow from the listed exports.** A client sees the exports as hypotheses, so it is enough to give one interpretation where the listed exports exist and these two do not. Take o(f) := Paths(f) × (⊤ + ⊤), and let T′(e) be the true transport followed by the swap of ⊤ + ⊤. The swap commutes with every transport and doesn't depend on f. So T′ has exports at every Dᵏ with the right faces, and it keeps `src`, `tgt` and `sq`. (This is for an interface with those names only. An export of `mk` would exclude this T′, but an interface need not have a `mk`.) But T′(id) is the swap, which is not joined to the identity, and T′(e) ; T′(e₂) has no swap while T′(e ; e₂) has one.

**Where clients need them.**
- When elaboration converts twice in a row at one place, and the result must match a single conversion.
- When a conversion goes round, as in the test.
- To reverse a transport. `Paths_D1(e)` does not carry the `inv` mark by itself: kcheck refuses its (DES) inverse. The way back is `Paths_D1(e⁻¹)`, and that it is an inverse follows from functoriality, `Paths_D2` and the unit.

**Repair.** Export a comparison for every map of pasting shapes P → P′ that occurs, not only for face maps: faces, degeneracies and composites. Each has a body, built from b by the action's own functoriality, so no rule is added and nothing is unfolded. For o of type ⋆, the D¹ export should also carry its `inv` evidence, built from these. The unit was built for both bodies here. Functoriality was not, so for it I rely on the general argument.

## 3. Two statements to reword

1. **"A client is accepted for every body."** This is false for a client that converts inside o's arguments, by §19's own exceptions: a body with a gap mark, the bare object atom, or a former without (E-act) has no action. Swapping such a body in makes the export fail, although the interface is unchanged. **Repair:** record in o's interface whether o acts, checked when o is admitted. A client may convert inside o only if the interface says so, and a new body must keep the promise. Then a swap that keeps the interface never breaks a client.
2. **"Computed from o's interface alone"** holds when the names in o's type have exports themselves. `src_D1`'s type mentions `Paths_D1`. So the export of one definition can ask for exports of the opaque names in its type (for the interface) and in its body (for the body).

## 4. How many exports, and does it scale

- *This client:* 5 exports for one opaque type and two projections. 3 of them serve the plain use (move a point and project it). The other 2 are needed only to compare transports with each other.
- *The addition client* (`checker/vignettes/opaque/client.ktt`): 0. It never converts inside an opaque argument. That is the common case for lemmas, where only the type is compared.
- *Growth.* The number is at most (definitions reached) × (shapes used). Shapes are bounded by the dimension in which the client reasons: moving a point needs D¹, comparing two moves needs D² and the unit or composite. It doesn't grow with the number of uses, because the cell e is an argument.
- *Reach.* Definitions reached include the opaque names in bodies of exported definitions, recursively. In a deep library, one conversion at the top may therefore request an export for each layer below it. Each is made once.
- *Cost.* All exports checked in under 1 ms each. Unshared sizes grow quickly with the shape: 10 nodes for body 1, 280 at D¹, 7,743 at D², 18,700 at the unit (body 2: 23, 495, 15,000, 48,900). So export bodies should stay shared, and exports should stay on demand.

**Needed for a library.** Two libraries that both request o ⊗ P must get the same name, or a third that imports both sees two unrelated constants. So the name should be fixed by (o, P up to renaming), and the body by a deterministic transform.

These numbers are from one example with hand-written exports. A measurement on a real library has to wait until the transform is implemented.
