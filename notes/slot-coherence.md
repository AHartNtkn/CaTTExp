# Coherence of planar substitution: the former (SLOT-coh)

*2026-12-22, thread "Settle chapter 8's multimap judgment" (ledger S40(e1)). Asked by the C5⁺ gluing check (`reviews/c5plus-gluing-check-2026-12-22.md` §1.2): can the coherence of `nest`, `unit`, `swap` and ⟪L, α, R⟫ be derived from the current rules? If not, give the most general rule that supplies it in CaTT's style, and say which clauses it makes redundant. Agda: `Binder/BrepMMSlot` (module `SlotCoh`), `Binder/BrepMMSlotCohExamples`.*

## 0. Result

1. **Derivable now: almost nothing beyond the reviewer's partial reductions.** No current rule relates composites of slot laws that differ as composites, such as `nest ; nest⁻¹ ⇒ 1`, at a generic target (§1). CaTT's `coh` only reassociates and whiskers such composites. No derivation is known, and non-derivability is not proved. I have not proved that the coherence is underivable, and the proposal makes that question moot, because it retires the formers whose coherence was in doubt.
2. **The rule: (SLOT-coh), a `coh` former for planar substitution.** Its contexts are planar pasting contexts. Its side condition is chapter 2's coherence clause, decided in the free planar multicategory on the context instead of 𝔉(Γ) (§2). It is the analogue of CaTT's `coh` for the multimap judgment: the slot action stays a primitive term former, as composition of 1-cells is in a computad, and all its laws, at every level, are instances of one rule.
3. **Redundant clauses** (§3):
   - `nest`, `unit` and `swap`, in both directions, are instances, with the same telescope and the same type. This is checked in Agda at every parameter in {0, 1, 2}⁵.
   - Their inverse laws, the pentagon, the agreement of `nest` with `swap`, and every higher coherence between composites of them are also instances.
   - ⟪L, α, R⟫ with R empty is an instance of the cell form (§2.3), which is stated here but not yet in Agda.
   - ⟪L, α, R⟫ with R nonempty and its `inv` tower stays a clause.
4. **What C5⁺ gets, and what it still needs.** (SLOT-coh)'s heads are interpreted like `coh` heads, as fillers in one package (§4). This gives the coherence of the slot laws *on maps*: inverse laws, pentagon, `nest` against `swap`. That the syntax then presents a coherent planar ∞-multicategory is the analogue of "CaTT's syntax is a weak ω-category" (argument level, conjectural in full). **Still open for C5⁺:** naturality of the slot laws in invertible cells in *every* slot, which a monoidal structure on 𝓕₀ needs. The bare form has no cell entries, and §2.3 allows cells only on the right spine (§4).

## 1. What the current rules give

**The cell-producing rules.** A cell whose type mentions the slot action can come from:
- `coh`. Its own context and type are head-free (spec §1.4; `Binder/Typing.cattSide` rejects every binder occurrence), so a `coh` type never mentions ⟪L, –, R⟫. A substituted `coh` can only whisker or compose cells that already exist.
- The universal packages: BREP's β, η and Λ on cells, INIT's and lim's `uni`, and the residual rows. Each gives cells between maps *into or out of a universal object*, relative to its legs.
- (DES), for marked cells.
- The slot formers themselves.

**What follows.**
- *Inverse laws.* If `nest` were marked `inv` (sound, since its interpretation in 𝒱 is an invertible cell), (DES) would give an inverse with its inverse laws. But that inverse is (DES)'s `linv`, not the reverse former `nest⁻¹`, and nothing relates the two. The loop `nest ; nest⁻¹` stays a free 2-cell.
- *Reduction to generic data* (the gluing check §1.2). By β on cells, the loop λ(f, g) at given f and g is the image of the loop at the generic g, and then at the generic f. So λ is determined by automorphisms a_A of identities, natural in A and trivial at A = ⊤. This gives λ ≃ 1 at every point ⊤ → A. For a general object A there is no filler, because the kernel has no density rule. The same holds for the pentagon and for `nest` against `swap`: each reduces to a loop at identities, and none closes.
- *Why it cannot close by packages.* The target Z of a slot-law cell is a generic object with no universal property. The only universal objects involved are the inputs' residuals, and currying a slot law into a residual (Λ on cells) gives a cell that still contains the slot law (`nest` is used to state β itself: β is ⟪A, Λt⟫ ; e^ℓ ⇒ t). So no package removes the slot former.

**Non-derivability itself** would need a model of the kernel in which `nest ; nest⁻¹` is interpreted by a non-trivial loop. It cannot be 𝒱, where every such loop is trivial. I have not built one, and it is not needed: under (SLOT-coh) the old formers are instances, so no kernel is left in which their coherence is in question (§3).

## 2. The rule

### 2.1 Planar pasting contexts

A **bare planar pasting context** Π is a closed context whose entries are
- **objects** x : ⋆, and
- **nodes** f : (x₁, …, xₙ ▸ y), n ≥ 0, where the xᵢ and y are earlier object entries.

There is no shape condition: any multigraph of single-output nodes. Chains of unary nodes are L's one-dimensional pasting contexts, and planar trees are the composable configurations. Contexts that are not trees are harmless, because only full terms are compared (§2.2), and the device stays discrete (§4).

### 2.2 The rule and its side condition

```
(SLOT-coh)    Π ⊢ A    SC_mm(Π, A)    Γ ⊢ σ : Π
             ──────────────────────────────────
                  Γ ⊢ coh^mm_{Π, A}[σ] : A[σ]
```

A = (s →_B u) is a cell type of dimension ≥ 2 over Π. Its terms are built from:
- Π's variables;
- list objects ⟪X₁ … X_k⟫;
- slot actions ⟪L, t, R⟫;
- `coh` (L's coherences);
- (SLOT-coh) itself.

No other head is allowed. That is what keeps the rule clear of the head-free repair of spec §1.4: every head in A is interpreted by the device, and none is opaque.

**The device.** Let F_mm(Π) be the free strict monoidal category on Π's nodes. Each node is a generator x₁ ⊗ … ⊗ xₙ → y. Because every generator has one output, every map of F_mm(Π) is uniquely a tensor of planar trees. So images are planar forests, and equality of images is structural.

Every map term t over Π has an image ⟦t⟧. The cases are:
- A node goes to its generator.
- A list object goes to the concatenation of its flattened entries.
- ⟪L, t, R⟫ goes to 1_L ⊗ ⟦t⟧ ⊗ 1_R.
- A one-dimensional `coh` (necessarily over a chain) goes to the composite of the images of its arguments.

**The side condition.** Let s₀, u₀ : X → Y be the two maps at the lowest level of A. Then

  SC_mm(Π, A) :⟺ ⟦s₀⟧ = ⟦u₀⟧, and s₀ and u₀ each use every variable of Π.

This is chapter 2's coherence clause (§2.2), with 𝔉(Γ) replaced by F_mm(Π). Over a bare Π every cell term is built from invertible coherences, so its image is an identity, and the condition at higher levels reduces to the lowest level. A bare Π has no cells, so there is no operation case.

### 2.3 Cells on the spine (the general form)

To cover ⟪L, α, R⟫ and its compatibility with composition, let a node carry a pasting context of L-cells in its hom, as an L pasting context does. Call a node a **spine node** if it lies on the **right spine**: every slot on its path to the root is the last slot, so R is empty at each step. Only spine nodes may carry cells.

The device is then the free Gray-enriched planar multicategory 𝔉_mm(Π). The hom at the total composite is the Gray tensor of the spine nodes' Steiner complexes, in execution order (leaf first), as L's 𝔉(Γ) is for a chain. Both clauses of spec §2.2 apply, coherence and operation.

The restriction to the spine is necessary. A node in a slot with R nonempty would need – ⊗ R on lax cells, which does not exist (spec §8.4; `BrepMMSlot` header). It is the planar form of L's directed interchange across objects. Its instances include:
- ⟪L, α⟫ (operation case);
- ⟪L, α ; β⟫ ≅ ⟪L, α⟫ ; ⟪L, β⟫ (coherence case);
- the naturality of `nest` and `swap` in spine cells.

Off-spine invertible cells (⟪L, α, R⟫ with R nonempty and α `inv`) stay with the `sc` clause. A form of (SLOT-coh) with `inv`-marked off-spine cells, read in the pseudo tier ν for those factors, is plausible, and I have not stated it.

**Status of §2.3.** It is stated here and argued in §4. It is not in Agda (§5).

## 3. What becomes redundant

| Clause | Under (SLOT-coh) | Check |
|---|---|---|
| `nest`, both directions (`sn`) | an instance: the same telescope (`Nest.arity`) and type (`Nest.resTy`) | Agda, every length of L₁, L₂, Φ, R₂, R₁ in {0,1,2} with L₁ or R₁ nonempty |
| `swap`, both directions (`si`) | an instance | Agda, {0,1,2}⁵ |
| `unit`, both directions (`su`) | an instance (also at L = R = [], where it is the identity coherence) | Agda, {0,1,2}² |
| inverse laws, pentagon, `nest` against `swap`, all higher coherences of bare slot laws | instances | Agda: both inverse laws for `nest`, and a filler `nest ⇛ nest ; nest⁻¹ ; nest` |
| ⟪L, α, []⟫ (`sc`, R empty) and its laws with cell composition | instances of §2.3 | not in Agda |
| ⟪L, α, R⟫ with R nonempty and an `inv` tower | stays a clause | — |
| the "(and back)" pairing of each law | replaced: the reverse of a coherence-case instance is an instance (spec §2.4's argument) | Agda for `nest`, `unit` and `swap` |

So spec §8.1 lists one former in place of the four laws and their reverses. The slot action ⟪L, –, R⟫ stays primitive.

## 4. Soundness and what C5⁺ gets

**Strict models.** In a strict Gray-monoidal model the planar substitution is strictly associative, unital and interchanging. Two terms with equal images in F_mm(Π) are then equal, and a coherence-case head is an identity.

**The reference model 𝒱** (∞Cat with the Gray tensor, the setting of spec §8.1).
- *The device is discrete.* A node assignment Π → 𝒱 extends, uniquely up to contractible choice, to a strong monoidal functor (a map of ∞-operads) φ : F_mm(Π) → 𝒱, because F_mm(Π) is the monoidal envelope of the free planar operad on Π's nodes. The spaces of operations of a free planar ∞-operad on a set of operations are the discrete sets of planar trees, so the envelope is a 1-category with discrete homs.
- *Interpreting terms,* by induction on terms. Each map term t comes with a specified equivalence t ≃ φ(⟦t⟧): for the slot action it is the monoidal structure's own cell, and for a one-dimensional `coh` it is L's interpretation. Each cell term (every one is a CaTT `coh` or a (SLOT-coh) head, both invertible) comes with a homotopy to the canonical composite of those equivalences. This needs CaTT's `coh` and (SLOT-coh) to be interpreted by one coherent choice, which is the open end (S2′) named below.
- *Interpreting the heads.* A (SLOT-coh) head is interpreted by the composite path s₀ ≃ φ(⟦s₀⟧) = φ(⟦u₀⟧) ≃ u₀, and at higher levels by the unique-up-to-contractible-choice filler in that space. So parallel heads agree up to invertible cells at every level.
- *Status.* This is L's argument (spec §2.2, oriented (∞,ω)-categories) with F_mm in place of 𝔉. It shares L's open end, the coherent choice needed for strict substitution ((S2′), `semantics-gaps.md` §2). It is consistent with review A5 (`kernel-soundness.md` §19): the heads are not stand-alone contractible fillers, and they are interpreted by the monoidal structure's coherence as one package. **Argument level.** The cell form §2.3 adds L's directed Gray tensor on the spine, as in L's own soundness proof.

**For C5⁺** (`reviews/c5plus-gluing-check-2026-12-22.md` §1.2, §3):
- In M, a (SLOT-coh) head is interpreted as a `coh` head is: the syntactic head together with the 𝒱-filler over it. The solution space is contractible because the 𝒱 side is. So "the syntactic output is a point of the contractible package" holds for the slot laws.
- With the representing objects ⟪L⟫ and the rows at every slot (spec §8.0, Lemma R), the syntax's underlying ∞-category 𝓕₀ is a representable planar ∞-multicategory, i.e. monoidal. The tensor is ⟪–⟫, and the associator ⟪L, ⟪M⟫, R⟫ ≃ ⟪L, M, R⟫ is the invertible row comparison. Biclosure comes from \ and /.
- **This is not yet enough for that statement.** A monoidal structure on the ∞-category 𝓕₀ needs the structure cells to be natural in the paths of its mapping spaces, i.e. in invertible cells in *every* slot, and compatible with their composition (the check's §1.2 lists this). The bare form has no cell entries, and substitution cannot supply them. §2.3 has cells on the right spine only. **Open (owner this thread):** a form with `inv`-marked cells in every slot (the pseudo tier ν for those factors, §2.3's last paragraph), or a transfer through the probes that recovers naturality from the map-level coherence.
- **What stays with the consumer:** the gluing argument itself (`kernel-soundness.md` §§24–27, "Prove the whole kernel sound").

## 5. Agda

`Binder/BrepMMSlot`, module `SlotCoh` and former `pc`:
- The telescope is Π ▸ A. The side condition checks:
  - Π ▸ A is closed and unmarked;
  - Π is bare;
  - every head in A is allowed;
  - the lowest maps have equal planar-forest images and are full.
- The arguments are Π, and the type is A.

`Binder/BrepMMSlotCohExamples` (all `refl`):
1. `nest`, `swap` and `unit` are accepted by the side condition on the grids of §3. Their telescopes and types are those of the old formers by definition (`Nest.arity`, `Nest.resTy`, and so on).
2. At a context, the instance and the old former have the same type: at two `nest` points, one `unit` point and one `swap` point. The grids check only the side condition.
3. Both inverse laws and a filler between distinct parallel composites are accepted, and they type-check at a context.
4. Associativity across list objects, b ; (⟪a, x⟫ ; f) ≅ (b ; ⟪a, x⟫) ; f, is accepted. So are the two ways of filling both slots.
5. The planar reordering f ∘ (a, b) ⇒ f ∘ (b, a) is refused. It is well typed, so the refusal comes from the side condition. Also refused:
   - a coherence that leaves a node unused;
   - a telescope with a free variable;
   - a marked entry;
   - a head the former does not know. The old `nest` former above the lowest level and a marked last entry are refused by the allowed-heads check and by the marks check alone.

**Not in Agda (open, owner this thread, ledger S40(e1)):**
- cells in every slot (`inv`-marked off-spine cells), needed for C5⁺ (§4);
- the cell form §2.3 and its device 𝔉_mm;
- the stability laws (`BinderLaws`) for `pc`. They are immediate in substance, since the side condition sees only a closed telescope, but they are not proved;
- `pc` in `CaTTExp.Kernel`'s signature, with an `inv` mark clause for its heads (the (COH) analogue);
- removing `sn`, `su` and `si` from the kernel's list. They are kept in `BrepMMSlot` only for the comparison in item 1.
