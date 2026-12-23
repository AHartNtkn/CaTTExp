# Check of Theorem F (`segal-families-by-modules.md` §4b): Theorems C and D over an (∞,1)-category

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3819). Short reading. The steps of Theorems C, D and Lemma Y were read before (`segal-families-by-modules-second-reading-2026-12-23.md`), so this reading only checks what changes when there is a base T.*

## 0. Verdict

**Theorem F holds, given three precisions.** None of them changes the statement once its hypothesis is read correctly. The plan of the proof works: classify the two kinds of fibres over K = Core(T), compare the two classifiers by the nerve, and read X as a map out of T. With a base, the groupoid of vertices becomes the family X_{–,0} over T, and every step reads it that way.

- **F-1 (the hypothesis: cartesian over Δ, read over the base).** The transports of X along the arrows of T must preserve arrows cartesian over Δ. This does not follow from X → T × Δ being cartesian over Δ. Take T = [1], and let X be glued from X₀ and X₁ along any map φ : X₀ → X₁ over Δ. The total object is cartesian over Δ whatever φ is. A cartesian lift in X₁ is cartesian in the total, since Hom(a, θ*b) = Hom_{X₁}(φ a, θ*b) for a in X₀. But φ need not preserve cartesian arrows, and then it is not a map of simplicial objects, and X is not a map T → B″. So the theorem should say: a family over T whose fibres are Segal families and whose transports preserve cartesian arrows over Δ. That is the same as a map T → B″. The maps X → X′ in the last sentence must preserve both kinds of arrows: the transport over T, and cartesian arrows over Δ.
- **F-2 (B′ must be cut down too).** B′ is made in Fun(I, B), whose homs have the natural transformations as directed cells. Theorem E is about groupoids of maps. So the comparison B′ → B″ is between the underlying (∞,1)-categories of both, and B′ also has to be cut down to its (∞,1)-core, as B″ is. T is an (∞,1)-category, so maps T → B′ do not change when it is cut down. That is the universal property of the core.
- **F-3 (Theorem 2 for B″).** "By Theorem 2 of `directed-classifier.md`, X is a map T → B″" uses Theorem 2 for an object that is not the classifier B. B″ is the (∞,1)-core of the sub-object L_S of the slice B/j(Δ), on the arrows that preserve cartesian arrows. Its g : K → Core(L) is not monic: two parameters t, t′ with X_t ≃ X_{t′} have the same image. So L_S → L is not monic, and a map into L cannot simply be factored through L_S. Theorem 2's proof does carry over:
  - first, Hom_{L_S}(y, y′) ≃ (maps El_y → El_{y′} over Δ that preserve cartesian arrows) for all y, y′. Theorem A gives this at the j(t), and the locus argument of `directed-classifier.md` §2, *Homs between any two objects*, gives it everywhere;
  - then Cl, the object of triples (u in T, y in L_S, an equivalence X_u ≅ El_y over Δ preserving cartesian arrows), is fully faithful over T, by exactly F-1, and it hits every object. So (E′) gives T → L_S.

  *Correction (after PR 3827).* The sentence "so L_S → L is not monic" above is wrong, and the author's answer in §4b is right. A map is monic when it is monic on homs and on cores. On homs, L_S → L is the locally full inclusion of Theorem A. On cores it is monic too. An invertible arrow of L between objects of L_S is an equivalence over Δ, and an equivalence preserves cartesian arrows, so it lies in S, and so does its inverse. So Core(L_S) is the image of g in Core(L), the union of the components it meets. It is not K, and that is why g failing to be monic does not matter. Then T ×_L L_S → T is monic, and every cell of T lifts: arrows by F-1, objects merely, and higher cells because S is full on them. So it is invertible by (cells), as in Lemma G of `objects-from-homs.md` §1.4. This is a cleaner proof of F-3 than the one sketched here, and it replaces it.

  The nerve functor B′ → B″ is made in the same way, from the fibrewise nerve over B′. Its transports N(f) preserve cartesian arrows. This should be said in a sentence. It is the same argument, with S in place of all functors.

## 1. Other steps (they hold)

- *Groupoid parameters.* Theorems C and D with K as parameters: every construction in §§1–4 is a limit, a first structure or a classifier over a groupoid, so it holds in families over K. The modules D^x are a family over the groupoid Σ_t X_{t,0}.
- *Variance over T.* T is an (∞,1)-category, so it has no directed 2-cells and the side does not matter (sheet, *Side.*). For a cartesian family over T, the classifiers are taken with (effective⁻), as the note says, and 𝓛 is cartesian.
- *Fully faithful and essentially surjective.* Theorem E on the cut-down homs gives the first, after F-2. Theorem D (N(L_{X_t}) ≃ X_t) and "every object of B″ is merely some j(t)" give the second, so (E′) applies.
- *𝓛 with its vertices.* Pull the evaluation family of B′, a map from vertices to objects, back along T → B″ ≃ B′. Its vertex part is X_{–,0}, since N(A)₀ is the object of vertices.
- *Maps.* With B′ ≃ B″ for the family over K ⊔ K, maps T × I → B″ are the maps X → X′ that preserve transport. By descent at →, a family over T ⊗ I is an arbitrary map, and the product T × I inverts its mixed cells, which is preservation of transport.

## 2. Items

| Item | Owner |
|---|---|
| F-1: state the hypothesis as transports that preserve cartesian arrows over Δ | "Find unbiased rules for the kernel" (author) |
| F-2: cut B′ down to its (∞,1)-core | the author |
| F-3: done in §4b (PR 3827) by the monic L_S → L; see the correction in F-3 | done |
