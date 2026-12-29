# Rocq formalization index

The [completion criteria](../notes/conjectures/outbox/complete-rocq-formalization.md) give the full statements. The reference for §§1–10 is `spec/kernel-summary.md` at `7e881b5ad`, with the clarifications in Part A. The tables give entry points for reviewers. A location alone does not certify that the definition covers every instance. G.2 numbers refer to gaps in the completion criteria. The project records corrections to the circulated list in [S152](../notes/open-issues.md).

## Definitions

Paths are relative to `Kernel/` unless a directory is shown.

| Def | File and declaration | Scope and outstanding work |
| --- | --- | --- |
| 1 | `Syntax.v` · `ty`, `tm`, `sg`, `entry` | Entry shapes determine part counts (G.2.13). See [morphism prefixes](#scope-and-partial-morphism-entries). |
| 2 | `Syntax.v` · `sub`, `sub_ty`, `sub_ctx`, `sub_args`, `ids`, `compose_args` | Finite lists act by `at_`. An ambient suffix remains after a partial substitution. |
| 3 | `Syntax.v` · `maps`, `cell` and `Rules.v` · `directed`, `side_holds` | Multimaps and gaps. |
| 4 | `Rules.v` · `judgment`, `term_row_holds`, `rule`, `derivable`, [term rules](#term-rules-and-their-checks) and [standalone judgments](#standalone-judgments) | `r_term` uses the declarative row. `j_sub` checks a context target and `j_args` handles a telescope. See `Facts/SubstitutionJudgment.v` · `substitution_telescope_iff` for the identity suffix. |
| 5 | `Coherence.v` · `globular`, `planar`, `pasting` with `PastingDeclarations.v` · `tree_declarations` and the auxiliary named rules in `PastingRules.v` · `named_ps` | `FreeStructure/PlanarPieces.v` · `input_word` orders inputs and vertices. Total cell open. |
| 6 | `FreeStructure/DirectedComplex.v` · `directed_complex`, `tensor_complex` and `FreeStructure/Nu.v` · `nu`, `nu_compose` | `FreeStructure/GlobeComplex.v` · `lambda_complex` constructs λΘ from `globular`. `FreeStructure/PlanarPieces.v` · `connected_piece_cells` gives ν cells for a connected subtree. See [orders and atoms](#orders-and-atoms-of-the-free-structure). See [fillers in a connected piece](#fillers-in-a-connected-piece) for the chain comparison. The full interpretation of SC remains open. |
| 7 | `Coherence.v` · `value_of` | `Facts/CoherenceDomain.v` · `values_supported` restricts generators to the surviving domain, including nested coherences. Interpretation in the free structure remains open. |
| 8 | `Coherence.v` · `SC` | See [fillers in a connected piece](#fillers-in-a-connected-piece) for fixed endpoints. Full interpretation and decidability remain open. |
| 9 | `Coherence.v` · `step`, `steps`, `ct` and `CompactContext.v` · `compact_context`, `compact_arguments` | The relation `ct` uses surviving names. The compact target and substitution are constructed separately for a chosen order. |
| 10 | `Coherence.v` · `coherent` and `Rules.v` · `rule_tm` | Coherence uses Def 8. |
| 11 | `Syntax.v` · `contraction_motive`, `Rules.v` · `contracts_to`, `motive_condition` and `Places.v` · `displayed_natural` | Check the linked components of family cells at (mor), G.2.3. |
| 12 | `Rules.v` · `rule_tm` (inv) and `Named.v` · `refl`, `arrow_of` | The (eqv) rule uses the displayed directed input type. |
| 13 | `Syntax.v` · `sg` and `Places.v` · `first_or_last` | Translations of limit targets and tensor sources open. |
| 14 | `Syntax.v` · `value`, `family` and `Rules.v` · `families_ok` | Cones, sources and forms of values need the comparisons in G.2.4–7. See the [slice witness issue](#slice-witnesses-and-placement). |
| 15 | `Morphisms.v` · `source_map`, `comp_at` and `Structures.v` · `sg_ctx`, `mor_ctx`, `one_mor` | Structures and morphisms. |
| 16 | `Rules.v` · `rule_tm`, `arr_part`, `res_part` | Formation and lifting. |
| 17 | `Notions.v` · `grpd`, `trunc`, `pseudo` | Relative forms, signature entries, general mixes, gaps and labels open per G.2.8. |
| 18 | `Limits.v` · `fib_ty` and `Notions.v` · `fib_map` | Fibration data and maps. |
| 19 | `Core.v` · `core`, `Operations.v` · `full_entries`, `Img`, `nat_sg`, `Q_sg`, `cubes_sg`, `Cube`, `S_sg`, `Lifts_sg`, `gap_map`, `Im_sg` and `Notions.v` · `free_groupoid_sg` | Fullness over ⋆ open. |
| 20 | `Operations.v` · `kernel_symbol` and `Rules.v` · `symbol`, `definitions_ok` | Compare the binary product equation with the projections, G.2.10. |
| 21 | `Named.v` · `idt`, `seqc`, `whisk`, `mv` and `Limits.v` · `pull` | Family pullback data, lift comparison and descent map open. |
| 22 | `Notions.v` · `circle_sg`, `streams_sg`, `free_sg` | General shapes, limits, colimits and the full universe open. |
| 23 | Open | Dual. |
| 24 | Open | Mirror. |
| 25 | Open | Free shapes. |

## Theorems

Run `make -j4 audit` from `rocq/`. An audited row gives a proof checked against a definition in `Statements.v` by `Audit.v`. The audit checks the current kernel judgments. The separate comparisons with Part A in the definition table remain necessary for completion.

| Theorem | File and declaration or open obligation |
| --- | --- |
| 1 | Audited · `Facts/CompleteRenaming.v` · `renaming_and_weakening` proves `Statements.Thm1` for [ambient renaming and weakening](#ambient-renaming-and-naturality) and [renaming a whole declaration domain](#renaming-a-whole-pasting-or-contraction). |
| 2 | Audited · `Facts/FiniteSubstitution.v` · `finite_substitution_laws` proves `Statements.Thm2` for well-scoped types, terms and substitutions. See [the typed laws](#from-rule-premises-to-scope) for checked registries. |
| 3 | Audited · `Facts/CompleteSubstitution.v` · `complete_substitution` proves `Statements.Thm3` for all seven judgments over any checked registry · [rules with local premises](#substitution-in-rules-with-local-premises) |
| 4 | Open · `Facts/Presupposition.v` · `term_context`, `type_context`, `arguments_context`, `substitution_contexts` and `context_suffix` prove context formation. See [result types](#formation-of-result-types) for the rules covered so far. Typing of all displayed parts remains open. |
| 5 | Audited · `Facts/UniqueTypes.v` · `unique_types` proves `Statements.Thm5` |
| 6 | Open overall · `Audit.v` checks `Statements.Thm6_arrow` for item 5, the arrow telescope and its contraction β rule. For item 6, `Statements.Thm6_6` covers all eight kernel symbols. The comparison with the sheet in G.2.10 remains open. [Formation of result types](#formation-of-result-types) covers (form) at every entry, (lift) at every carrier, all eight built-in symbols, (eqv), (eqv°), both parts of (res), all four parts of (arrow) in every dimension, and formation, points and (con-β) for the equality, residual and arrow telescopes. |
| 7 | Audited · `Facts/CompleteContraction.v` · `contraction_no_choices` proves `Statements.Thm7` for the current contraction and pasting judgments. `Facts/ContractionChecks.v` · `contract_sound` proves that successful runs follow the current kernel relation. `contracts_rest_nodup` and `contracts_rest_in_range` cover all declarative contractions. The [S152 correction](#theorem-7-and-the-domain-of-contraction) requires a well-formed source context throughout Theorem 7. The equality-free case is proved. `Facts/ContractionTypedAgreement.v` proves agreement of the surviving names, their types and κ on the original domain. `Facts/ContractionGlobularOrder.v` proves agreement of the declaration orders for unary planar trees. `Facts/ContractionCompactTyping.v` proves target formation and typing for variable images. `Facts/ContractionEndpointTyping.v` proves typing of κ for every planar witness of a contraction from a formed context and a checked registry. |
| 8 | Open · freeness |
| 9 | Open · term values |
| 10 | Open · named cases and refusals |
| 11 | Open · decidability of SC. `FreeStructure/Nu.v` · `filler_top_iff` is a boundary criterion. |
| 12 | Open · `Facts/RunSound.v` · `run_sound` proves that every successful run with a derivable cached context gives a derivation. Completeness and total decision procedures remain open. |
| 13 | Audited · `Facts/OpaqueConservativity.v` · `opaque_definitions_add_no_power` proves `Statements.Thm13` for every checked registry and judgment. See [registry expansion](#registry-expansion). |
| 14 | Open · simultaneous coverage of 1–13 |
| 15 | Open · duality |
| 16 | Open · mirror |
| C.1 | `Soundness/Shapes.v` · `Shape`, `ShapeMap`, `shape_maps_generated`, `shape_factorization_unique` give the diagram shapes, generation by elementary maps and the projection–face factorization. |
| C.5, S1 | `Soundness/ShapeReedy.v` · `shape_projection_section` splits projections. `Soundness/ShapeEZ.v` · `nondegenerate_decomposition_unique` proves uniqueness for every presheaf. `choose_degeneracy_root_by_equality` computes a root given decidable equality at each shape. General strict sections remain open. |
| S1–S13 | Open · all intermediate claims at every shape, Part C.5 |
| S, S′, S″ | Open · soundness, consequences and adequacy. The model interface is also open. |
| K, K′ | Open · canonicity and conservativity |
| 17 | Open · calculus of ≡ |
| 18 | Open · invertibility and pseudo cells |
| 19 | Open · data are properties |
| 20 | Open · contraction with later entries |
| 21 | Open · uniqueness of universal structures |
| 22 | Open · naturality and determination |
| 23 | Open · shapes as inputs |
| 24 | Open · cells into limits |
| 25 | Open · `Facts/FibrationCommaTyping.v` forms the lax comma for both variances and sides and types the map representing its universal arrow. |
| 26 | Open · sources over a base |
| 27 | Open · descent |
| 28 | Open · core |
| 29 | Open · full image |
| 30 | Open · equivalences on cubes and cells |
| 31 | Open · products of arbitrary finite arity |

## Standalone judgments

`Kernel/Judgments.v` · `telescope_contracts` relates the annotated telescope to its displayed types and point using exactly the premises returned by `contracts_to`. `Facts/JudgmentPresentations.v` proves uniqueness and the two length equations. The lemmas `con_uses_telescope_contraction` and `conb_uses_telescope_contraction` separate those premises from the motive and term premises. Formation of the displayed context and typing of the point remain obligations of Theorem 6.

`first_signature_over` and `last_signature_over` combine placement with the signature premises over the given context. `signature_over_iff` checks that correspondence against the kernel. `multimap_over` specializes term typing to a map type. `Tests/StandaloneJudgments.v` checks both equality orientations, rejection of a different point, both directions of a carrier lift and the point and telescope of a carrier morphism.

### Signature premises and their checks

`Kernel/Places.v` · `recorded` uses the source record supplied by the signature. With no prefix, the source must be a weakening from the ambient context. With a prefix of m entries, m must be in range and the source must be a weakening from that prefix. The number of variables crossed is the sum of the widths of the discarded entries. `Facts/PlaceChecks.v` · `recorded_b_iff` proves that the checker accepts exactly these records. The elaborator’s choice of a shortest prefix plays no role in the judgment.

`Kernel/Morphisms.v` · `carrier_at` exhibits a carrier between two lists of entries. Its index is the total width of the later entries. `Facts/SourceMap.v` · `is_carrier_iff` relates this decomposition to the checker’s lookup. The total object of El has a component index, but it is not a carrier. The cone rule `ok_star_cell` requires a nonempty boundary list to have even length and the cell to have kind ≡. `Facts/EntryChecks.v` · `star_cell_faces_iff` covers both the empty and nonempty cases.

### Term rules and their checks

`Kernel/Rules.v` gives each term constructor one row in `term_table`. The rule `r_term` uses `term_row_holds`, which requires an inequality for the index of a generator, lift, arrow or residual. The evaluator `rule_tm` tests the bound before computing the premises and result type. The equivalence `rule_tm_iff` covers the full ordered list of premises and the result type. The corresponding statement for derivations is `term_derivation_iff`.

`symbol` looks up an operation in the list of built-in identifiers, then in the registry at the offset following the built-ins. `Facts/RuleResultScope.v` · `symbol_check_equation` proves that this agrees with branching on the number of built-ins for every registry and identifier.

The comparison with Def 4 remains open for decisions inside auxiliary definitions. In particular, the operation row still requires lookup to return an arity and a type. The contraction rows use `contracts_to`, which checks the shape of the argument list for (lift) and (mor). The separate pasting and contraction relations use lists of names. The comparison with the sheet must also account for the canonical globular order and the reindexing of survivors.

## Naturality checks and Theorem 12

`Tests/PlacesAmbientTypedProjection.v` · `ambient_projection_naturality_derivable` proves that the raw kernel admits a Core slice whose operation compares against a bare ambient map. The executable checker requires provenance for that projection and refuses the naturality judgment. The executable suite also checks `canonical_projection_naturality_judgment`, which uses the identity projection of the core.

At `ee50f8cbd`, `run [] 4 [] (j_natural [] P C)` returned `fine` for `P = Sg First []` and `C = cell Eq 0 star (var 0) (var 0)`. The kernel rejects this standalone judgment. A witnessing family would have to supply the unbound variable as its total object. `Tests/Naturality.v` now proves that rejection and checks the corrected verdict.

Both runners now use `Checker/Check.v` · `natural_premises_at`. For a family comparison the term displays both values, their common list of sources and any chosen variance and side. The tensor of that list is the common base. A single source provides its own base and the empty list contributes ⊤. An orientation specified by either value constrains the comparison. Two values over cores permit every orientation. The checker validates the data against the motive and checks each source, both totals and their fibration premises. The ordinary covariant multimap rule has an empty annotation. `Tests/NestedTotalTargets.v` checks that a pullback along an enclosing El projection is covariant and that a signature still rejects an entry targeting its own El total object. The rules for (con) and (con-β) also check the displayed type.

`Facts/NaturalityPremises.v` · `natural_premises_at_sound` relates the premises computed from the annotation to the kernel rule. `Facts/Equality.v` · `syntax_eqb_eq` proves that the kernel equality tests characterize syntactic identity. `Facts/PlacesSound.v` · `checks_at_sound` proves soundness of all ten mutually recursive signature checks at every fuel. In particular, this discharges the term and covariance hypotheses of the naturality lemma.

For [R-6](../notes/reviews/rocq-formalization-review.md), `Facts/NaturalityPremises.v` · `displayed_family_contraction_naturality` proves that (con) and (con-β) at (mor) both generate the naturality judgment for the two displayed values. Its rule fixes the entire list of premises, including the fibration data of each value. The checker never has to recover a lift from a total object. In `Tests/Naturality.v`, `same_total_uses_each_displayed_lift` keeps the source, total object and projection fixed and replaces one lift of the second family by the projection. The checker reports a type error on that projection. The extracted tests reject both terms even though the context still contains the correct lift.

When checking a fixed term, `fixed_step` compares the given term with the total object of the recovered value. The regression `fixed_pull_requires_the_total_of_the_detected_family` in `Tests/Naturality.v` holds the projection fixed and varies the total object.

Theorem 12 remains open. Signature and motive checks use the caller’s fuel. The checker detects exhaustion when there is too little fuel to visit the outer entries of a signature. Nested Boolean tests still return a refusal when they exhaust their budget. For instance, a valid motive in `Tests/NestedTotalTargets.v` reports `side_fails` at fuel one and succeeds at fuel two. A refusal at low fuel cannot establish that the side condition fails. Motive checking uses the displayed values directly. Slice projection search and checker completeness remain open.

## Contraction, pasting and coherence checks

`Facts/PastingChecks.v` · `is_pasting_sound` proves that a successful tree search gives a planar tree whose names are a permutation of the supplied list. The checker now tests the type of each input edge and each globular successor. `Tests/Pasting.v` covers the two previously accepted malformed inputs and corresponding valid diagrams.

`Facts/ContractionChecks.v` · `contract_sound` follows the kernel substitution at each step. The checker no longer tabulates the substitution after each contraction. This keeps the substitution identical to the one in `step_at`, at the cost of repeating substitutions on lookup. `Tests/ContractionDomain.v` includes a three-step contraction in ambient dimensions 3, 2 and 2.

`Facts/CoherenceSound.v` · `free_tm_reflect` and `free_ty_reflect` characterize operation-free syntax. `Tests/CoherenceChecks.v` checks rejection of non-variable map inputs, a nested coherence over a non-pasting context and evaluation of an equality variable.

For pasting contexts with distinct names, `Facts/TreeEnumeration.v` · `gens_of_complete` proves that enumeration reaches every piece. Its recursion bound comes from the order of the declarations in a planar tree. `Facts/TreeChecks.v` · `gens_of_sound` and `find_map_sound` show that the returned generators are pieces and a successful map search gives a unique solution.

`Facts/MapCompleteness.v` · `trees_nodup` shows that a generator appears at most once in prefix enumeration, and `find_map_complete` proves that the checker returns the unique map when one exists.

`Facts/PastingOrder.v` · `pasting_label_order` places a positive-dimensional declaration between its immediate faces. `Facts/BoundaryOrder.v` · `pasting_boundary_order` extends this order to generators, reversing the comparison after prefixes of odd degree. A negative face of a minimal generator in a nonempty positive-dimensional chain cannot be a positive face of another generator in the chain.

The checker orders candidate generators so that each producer comes before any consumer of its output faces. At each step it tries every multiplicity supported by the remaining input faces. `Facts/PacketChecks.v` · `packet_replacement_size` shows that replacing these input faces with the corresponding output faces preserves the length of the residual list. The number of branches can still grow combinatorially. `Facts/CellSolver.v` · `cell_solutions_sound` and `cell_solutions_complete` justify the enumeration. For positive dimensions and pasting contexts with distinct names, `Facts/CellChecks.v` · `find_cell_sound` and `find_cell_complete` characterize successful unique-cell search up to permutation. `Tests/CoherenceChecks.v` · `one_arrow_candidate_requires_three_copies` exercises a case where the old cutoff of twice the candidate count was insufficient.

`Facts/CoherenceSound.v` · `coherent_b_sound` and `Facts/SideChecks.v` · `side_b_at_sound` prove soundness of the coherence and side-condition checks. `Facts/RunSound.v` · `run_sound` applies to every fuel and judgment, provided the cached context has a derivation. The wrappers check the context themselves. `check_sound` shows that a successful type check gives the specified typing judgment, and `check__sound` gives a typing derivation for the inferred type on success.

These theorems concern the Rocq functions and current kernel relations. They do not certify the separate OCaml runner, establish agreement with every clause of the sheet, or show that every derivable input is accepted.

## Formation of result types

`Facts/MorphismPrefixFormation.v` · `typed_signature_prefix` restricts both structures and their morphism to a signature prefix. The number of structure arguments removed and the number of morphism components removed can differ. `morphism_entry_prefix_formation` extends the morphism context and its identity one component at a time, given the typing proofs for the individual components.

`Facts/ElMorphismPrefixFormation.v` · `el_entry_morphism_formation` supplies these proofs at El. For a placed, scoped signature with two typed structures, it extends the formed morphism context and typed identity of the preceding entries by all four components. `el_total_source_map_at_record` types the source map for the total object at its recorded prefix. Formation for the preceding entries remains a hypothesis of the extension theorem.

For every checked registry, the theorems in `Facts/TermFormation.v` start from a term row and derivations of its premises. They prove that its computed result is a type in the same context.

| Rule | Theorem | Argument |
| --- | --- | --- |
| Variable | `variable_rule_formation` | Weaken the declaration from the suffix in which its type was formed. |
| Coherence | `coherence_rule_formation` | Substitute the given diagram into the boundary type. |
| Opaque operation | `opaque_rule_formation` | Extend the type derivation from the registry prefix that checked the declaration, then substitute the arguments. This covers identifiers at or above `symbol_count`. |
| (con) | `contraction_rule_formation` | Extend the relative arguments by the ambient identity and substitute into the displayed motive. This does not establish typing of the point for (con-β). |
| (form) | `generator_rule_formation` | Generate the preceding entries in declaration order and substitute them into the next declaration. The same induction gives `generated_structure_typed` for the entire signature, first or last. |

`Facts/NullaryProductFormation.v` · `nullary_product_symbols_formation` proves that the arities of symbols 0 and 1 are contexts and their result types are formed over those contexts. The theorem has no application hypotheses. The proof for symbol 1 types the occurrence of symbol 0 in its result. `nullary_product_rule_formation` covers applications of both symbols.

`Facts/DoubleWhiskFormation.v` · `double_binary_whisk_typed` plugs two binary maps into another binary map. A reflected check establishes coherence of the fixed generic diagram, and typed substitution handles arbitrary arguments. `Facts/ProductSquareFormation.v` · `product_square_multimap_typed` instantiates this with the two residual evaluation maps. `Facts/ProductSquareTyping.v` · `product_square_formed_and_typed` applies the free arrow twice to form the type of the square used by the binary product and to type the square itself.

`Facts/ProductMixGeometry.v` and `Facts/ProductMixCells.v` identify the faces of the square and type the two fields expressing invertibility. `Facts/ProductMixFormation.v` · `product_mix_signature_formed` forms the signature `mix_sg` for arbitrary typed objects. The same file types its generated object and multimap.

`Facts/CommaObjectFormation.v` · `times_typed` and `pairing_typed` give the product object and pairing. `Facts/TensorFormation.v` types the tensor generators and lift. `Facts/ProductProjectionTyping.v` types the two projections. `Facts/ProductComparisonTyping.v` · `can_typed` combines these to type the canonical comparison. `Facts/BinaryPostcompositionTyping.v` gives the postcomposition used in the second binary product symbol.

`Facts/BinaryProductFormation.v` · `product_symbols_formation` proves that the arities of symbols 0–3 are contexts and the results are types over them. `product_rule_formation` proves result formation for every application from its premises. These results concern the current kernel rules. The universal property of products is a separate theorem.

`Facts/CoreFormation.v` forms the signature of the core and types the object, its inclusion and the induced map. `Facts/PullbackFormation.v` forms an ordinary pullback signature and types its object, maps into it and the diagonal. `Facts/ImageArityFormation.v` · `image_arity_formed` and `image_symbol_arities_agree` prove that the common arity of (img) symbols 4 and 5 is a context. `image_parameters_typed` types the objects and map used in their results.

`Facts/ArrowsOverFormation.v` gives the signature and generators of the arrow object over a map. `Facts/FillersOverFormation.v` forms the corresponding filler signature and types its object. `Facts/FillersOverGeneratorTyping.v` types all four generators.

`Facts/ImageOmegaTemplate.v` checks the comparison between two composites in a context of thirteen variables. `Facts/ImageCellSubstitution.v` and `Facts/ImageOmegaSubstitution.v` transport its cells and comparison under substitution. `Facts/FullOmegaTyping.v` · `full_omega_typed` instantiates the comparison at the arrow and filler generators for any typed map into an object L and typed data d and od. `Facts/ImageSignaturePlacement.v` · `image_signature_placed` proves placement for the full image signature including this comparison. `Facts/ImageOperationSubstitution.v` proves substitution for the image generators and the two result types.

`Facts/ImageSignatureContextShape.v` identifies the eight declarations of the image signature. `Facts/ImageDeclarationTyping.v` types the arrow and comparison entries with their specified boundaries. `Facts/ImageGeneratorFormation.v` · `image_signature_formed`, `image_object_typed` and `image_map_typed` give formation and the types of generators 0 and 6. `Facts/ImageSymbolFormation.v` · `image_symbols_formation` and `image_rule_formation` prove formation of the arity and result for each of symbols 4 and 5 and formation of every application result from the rule premises.

For (fill), `Facts/NaturalNumberFormation.v` types the natural numbers, zero and successor. `Facts/CubeTowerFormation.v` forms the tower of cubes and types its generators. `Facts/CommaGeneratorsTyping.v` gives the object, two projections and cell for the ordinary orientation of the comma signature used in the cube and sphere constructions. `Facts/CubesFormation.v` types the cube object and induced map. `Facts/SphereTowerFormation.v` and `Facts/SphereOverFormation.v` form the sphere tower and its comma over a map to ℕ. The sheet in §8 reads these commas as pullbacks because ℕ is a groupoid. The formation proofs concern the directed commas. The groupoid argument and comparison with pullbacks remain open.

`Facts/LiftsFormation.v` and `Facts/LiftsStructureTyping.v` type the signature of sphere lifts and its carrier lift. `Facts/GapMapTyping.v` · `gap_map_typed` types the constant sphere map. `Facts/MerelyImageFormation.v` forms `Im_sg`, the image used in the premise of (fill), and types its projection. `Facts/FillPremiseFormation.v` · `fill_premise_formed` combines these constructions. `Facts/FillSymbolFormation.v` · `fill_symbols_formation` and `fill_rule_formation` give formation for symbols 6 and 7 and their applications. `Facts/SymbolApplicationFormation.v` supplies the shared application proof. `Facts/KernelSymbolFormation.v` · `kernel_symbols_formation` covers all eight built-in symbols.

`Facts/LiftCarrierFormation.v` · `lift_carrier_rule_formation` proves formation of the result of (lift) at an arbitrary carrier position in a first or last signature. `morphism_carrier_type_formation` types the corresponding map type for any two typed structures.

`Facts/ElMorphismFormation.v` · `el_structure_arguments_typed` recovers the base, total object and projection of El from a typed placed structure. `el_component_type_formed` forms all four component types given the typed base map and earlier components. The result covers both sides and variances of El and the additional ordinary projection in a signature over Core. `el_identity_first_components_typed` types the identity of the total object and its comparison over the base identity.

`Facts/PullbackFormation.v` types the pullback projections, the cell and the two comparisons between the projections of a cone lift and its supplied legs. `Facts/SelfPullFormation.v` types the map into the pullback along the identity and the comparison between the composite with the first projection and the identity on the total object. `self_pull_typed_from_right_unit` and `el_identity_comparisons_from_self_pull_right_unit` reduce the two remaining El identity components to typing `self_pull_right_unit`, the comparison between the reverse composite and the identity on the pullback.

`Facts/PullbackMorphismFormation.v` forms the pullback morphism telescope, gives its identity and relates each argument type to the component of a cone morphism. `Facts/SelfPullUnitFormation.v` types the lift unit at the generated cone and assembles the reverse triangle from a typed morphism. `Facts/ConeProjectionFormation.v` types the terms carried at the first two legs and their comparisons with those legs. `Facts/SelfPullMorphismFormation.v` types both projection comparisons of the reverse composite, using the coherence terms in `Facts/SelfPullProjectionCoherences.v`. `Facts/SelfPullEndomorphismFormation.v` · `self_pull_right_unit_typed_from_cell` reduces the reverse triangle to typing its remaining cell `self_i`. `Facts/SelfPullPasteFormation.v` types `paste` for arbitrary typed positions and compatible first two components of the morphism. `Facts/SelfPullNatPasteTyping.v` · `nat_paste_typed` types the natural pasting comparison for those data. `Facts/GlueTyping.v` · `glue_typed_from_coherent_template` instantiates a coherent equality graph from typed vertices and edges. `Facts/EqualityCongruenceTyping.v` types congruence at an equality between unary maps. `Facts/SelfPullLiftComparisons.v` types the three lift comparisons and `self_a`. `Facts/SelfPullCellComparison.v` assembles the chain of comparisons in `self_i` and proves the reverse triangle. Its theorem `self_pull_typed` types both components of `self_pull` in an arbitrary context with a typed projection. `Facts/ElIdentityTyping.v` · `el_identity_components_typed` types all four identity components at El from the typed structure and the identity already supplied at its base.

`Facts/OrdinaryMorphismFormation.v` · `single_carrier_morphism_contraction_formation` forms the (mor) telescope for one carrier and types its point. In `Facts/AmbientOperationFormation.v`, `ambient_operation_lift_rule_formation` proves formation of the (lift) result for a first signature with one carrier followed by a multimap into it. The operation can have any number of ambient inputs, each with source record `None`. The theorem `ambient_operation_after_carrier` forms the morphism component and types its identity component.

For a longer prefix, `ambient_operation_component_formation` handles such an operation into a carrier at any position. It uses the (mor) contraction for the prefix, formation of its telescope and typing of the structures and morphism arguments. Under the corresponding premises for a recorded prefix, `Facts/RecordedObjectSourceFormation.v` · `ambient_source_at_recorded_prefix` types the action of an ambient object with source record `Some r`.

`Facts/MorphismTelescopeFormation.v` gives the prefix and instantiation equations for the computed morphism telescope. `Facts/AmbientSignatureFormation.v` · `ambient_morphism_context_and_identity` forms the full morphism telescope and types the recursive identity for any list of carriers and operations ending at an earlier carrier, with any number of ambient inputs and all input records `None`. `ambient_mor_rule_formation` derives the context and point of the actual (mor) judgment on that fragment. `Facts/AmbientLiftFormation.v` · `ambient_morphism_component_formation`, `ambient_lift_rule_formation`, and `ambient_lift_contraction_formation` type each indexed component and lift row and give the context and point for (con) at (lift). In this class, signatures with operations qualify for (lift) only in first mode. A last signature requires an input from a carrier. The ambient results now follow from the shared induction for recorded operations.

`Facts/RecordedSignatureSyntax.v` · `operation_entries` allows a mixture of omitted, carrier and compound recorded sources, for multimap fields and their directed or equality cells with a covariant target satisfying the placement rule’s `not_total` condition. Each record `Some r` requires covariance in the current signature and for the motive at its recorded prefix with the morphism variables. `Facts/RecordedSignatureActions.v` cuts the structures and morphism at the record and types the selected carrier map or the naturality term. `Facts/RecordedSignatureFormation.v` · `operation_morphism_context_and_identity` and `operation_mor_rule_formation` give the morphism context, identity and contraction point. `Facts/AmbientLiftFormation.v` · `operation_morphism_component_formation`, `operation_lift_rule_formation` and `operation_lift_contraction_formation` cover individual components, lift rows and the lift context and point. Standalone star-cell entries and entries over a base remain outside this fragment.

`Facts/RecordedMotivePlacement.v` transports covariance from a formed source to its recorded prefix with the morphism variables, using the weakening witness in the record and the absence of companion declarations in the removed entries. `Facts/TypedLastRecordedSources.v` obtains covariance for Last's carrier source from the checked source typing, including ordinary and sort commas on a carrier. `Facts/TypedLastOperationFormation.v` derives `operation_entries` for Last signatures consisting of carriers and multimap fields into carriers. `last_carrier_map_lift_rule_formation` forms the result type and `last_carrier_map_lift_contraction_formation` forms the context and point, each from the actual (lift) premises. The carrier-map (mor) theorem takes `last_signature_over` in addition to the contraction, whose side judgment is `s_any`. The plain-map variants cover carriers and multimap-based entries, including higher fields, in the ordinary Last placement branch with base `None`. They obtain the target’s covariance and `not_total` from the actual Last placement of each field. `Facts/RelativePlacementTransport.v` transports that covariance to the morphism frame by mutual induction on placement and slices. Its insertion lemmas preserve the adjacency of a carrier and its companion declarations as placement enters nested signatures.

`Facts/TypedFirstRecordedSources.v` derives current covariance from First field placement and applies the same recorded cut theorem, including sources with arbitrary nested placement. `Facts/TypedFirstOperationFormation.v` forms ordinary First fields, including directed and equality cells, and derives the type of a lift result and the contexts and points for (mor) and (lift). The actual First (lift) premises exclude a Core slice on this field-only layout.

`Facts/LastCommaCovariance.v` provides the relative Last comma placement lemmas shared by the recorded sources and `Facts/TypedLastStarCovariance.v`. The theorem `formed_last_star_entry_implies_covariant_target` derives the covariance of the total target of a formed Last star-cell entry from its remaining placement and typing premises when the visible and hidden enclosing entry lists are both empty. This includes signatures over Core.

`Facts/SimultaneousWhiskFormation.v` · `simultaneous_whisk_map_formation` types the kernel's simultaneous input whiskering of a multimap with any list of typed plugs, including omitted inputs and nullary maps. The proof forms the generic context, derives the coherence side condition from its planar tree and instantiates it with the given arguments. `ordinary_operation_along_formation` applies this to the computed source actions of an ordinary operation once those actions are typed. The recorded operation induction supplies these source actions for `operation_entries`.

`Facts/SimultaneousWhiskDirectedTyping.v` · `simultaneous_directed_whisk_typed` forms the result type and types the term for simultaneous input whiskering in any dimension and gap over a multimap when all faces are directed. `directed_whisk_disk_coherent` gives the side condition for the generic disk. `ordinary_directed_along_formation` applies the typing theorem to `along` given a formed directed type, a typed cell and typed source actions. `Facts/SimultaneousWhiskEquality.v` · `equality_whisk_disk_coherent` handles the remaining case by contracting the trailing equality faces. `Facts/SimultaneousWhiskTyping.v` · `simultaneous_whisk_typed` and `ordinary_along_formation` cover any formed tower over a multimap with typed input plugs. Deriving the typing of all source actions for arbitrary entries remains open.

`Facts/OrdinaryFieldFormation.v` extends the component and identity proof to fields whose types are built from a multimap by directed or equality cells. The entry theorem uses typed input plugs for the generic morphism frame, the identity, and the actual morphism. `Facts/OperationFramePlugs.v` derives the generic plugs from the arguments and prefix frames. The same recorded signature induction handles ordinary fields with cells and without cells.

`Facts/CarrierSourceFormation.v` · `carrier_object_source_map_typed` types the map of a carrier at any position using the two structures and their morphism arguments. `carrier_source_at_recorded_prefix` obtains the source action for a carrier from the corresponding arguments at its recorded prefix.

`Facts/InverseFormation.v` · `inverse_rule_formation` and `inverse_comparison_formation` prove formation for (eqv) and (eqv°). The comparison uses the arrow induced by an equality. `Facts/ObjectArrowTyping.v` · `object_arrow_typed` types it between objects. `Facts/HigherArrowTyping.v` · `higher_arrow_typed` covers multimaps and higher cells at every permitted gap.

`Facts/ResidualFormation.v` · `residual_rule_formation` covers both parts of (res) in either orientation, for any list of other inputs. The comparison at index 1 uses `Facts/BinaryWhiskFormation.v` · `binary_whisk_typed`, which proves that plugging a multimap into either input of a binary multimap gives a term of the required type.

`Facts/EqualityTelescopeFormation.v` · `equality_telescope_formation` and `Facts/ResidualTelescopeFormation.v` · `residual_telescope_formation` start from the standalone contraction judgments. In either orientation they prove that the telescope extends the context and that its point supplies typed arguments. `equality_contraction_beta_formation` and `residual_contraction_beta_formation` use the respective points to type the contraction on the left of (con-β) and prove formation of the equality type.

`Facts/ArrowIntervalFormation.v` · `free_arrow_typed` gives the types of the free arrow object, its two endpoints and the directed cell between them in every formed context. The proof applies `generated_structure_typed` to the first signature `arrow_sg`.

`Facts/ArrowFuel.v` · `at_arrow_hom` identifies the boundary computed by `at_arrow` with `tens` at its two endpoints. The recursive calls use different step counts. `tensor_fuel_stable` proves that both counts suffice in every dimension. `end_hom_face_term` identifies each endpoint face term, and `end_hom_upto` compares the face prefixes after setting their gaps alike. These are equalities of the computed data. The typing proofs below use these equalities to align the recursive calls.

`Facts/NullaryWhiskCoherence.v` treats the two vertices used to insert a nullary map into a directed globe. For the generic labels, `nullary_whisk_exactly_one_map` and `nullary_whisk_exactly_one_cell` prove uniqueness at dimension zero and in positive dimensions. `nullary_whisk_value_image` computes the image of the composite when the values of both vertices and the remaining inputs are the indicated generators.

`Facts/ArrowEndpointFormation.v` · `nullary_whisk_as_coherence` identifies the exact coherence term used to insert a nullary map at the cell’s gap. `nullary_template_typed_context` forms the generic context. `nullary_template_typed_arguments` types the arguments and recovers the original input type by substitution.

`Facts/ArrowEndpointTyping.v` · `nullary_template_result_instantiated` computes the result type under that substitution. `nullary_symbolic_endpoint_lower` identifies both faces introduced at the next dimension with coherence terms for the shorter template. `nullary_whisk_typing_from_template` reduces typing the endpoint to formation and coherence of the generic result.

`Facts/ArrowEndpointResultFormation.v` · `nullary_template_result_base_formed` forms the result for a map. `nullary_template_result_step_formed` gives the induction step from formation and coherence of the shorter template. `Facts/NullaryWhiskTemplateFree.v` proves that the context and result are operation-free and that the result differs from the object type.

`Facts/ReflexivityDeclarations.v` · `reflexivity_lookup_declarations` identifies bases, dimensions and gaps in a generic directed ladder under any prefix of fresh declarations. Both the nullary insertion and the tensor use this classification.

`Facts/NullaryWhiskTemplate.v` · `nullary_whisk_pasting` and `nullary_whisk_ct` prove that the generic context for insertion at an input of a directed cell is a pasting context and admits the identity contraction. `nullary_whisk_lookup_declarations` identifies the outer cell, the inserted map and the object declarations.

`Facts/NullaryWhiskTemplateSC.v` · `nullary_whisk_template_coherent` proves the coherence condition by induction on the directed faces. `Facts/ArrowEndpointRules.v` · `nullary_whisk_typed` types insertion of a nullary map at the given gap. `arrow_at_end_typed` applies it at either endpoint of the free arrow. `arrow_rule_formation_first_three` proves formation of the result types at indices 0, 1 and 2 of (arrow) in every dimension.

`Facts/ArrowMapShape.v` computes the endpoints and tensor type when the input is a multimap. `Facts/ArrowMoveZero.v` · `arrow_move_zero_typed` proves typing of the move in this case, with any lists of inputs on either side of the free arrow. The directed cell stands in gap `length Xs`, while the two equalities stand in gap `length (Xs ++ Ys)`. The theorem `arrow_part_zero_formed_from_at_arrow` forms the last comparison given the tensor type, the typed `at_arrow` term and the other displayed premises. The higher-dimensional argument uses two equality contractions.

`Facts/ArrowTensorMapShape.v` · `arrow_map_dim0_at_arrow` gives the exact coherence term for `at_arrow` on a multimap with the free arrow in the specified slot. `Facts/ArrowTensorMapCells.v` · `arrow_slot_exactly_one` proves uniqueness of the directed cell between the two endpoint composites under the stated conditions on the generic declarations and their names.

`Facts/ArrowTensorMapCoherence.v` · `arrow_map_tensor_coherent` establishes coherence for the generic tensor of a map. `Facts/ArrowTensorMapTyping.v` · `arrow_map_at_arrow_typed` types `at_arrow` from formation of the map type and typing of the map. `arrow_map_tensor_formation` forms the tensor type for any two typed endpoints. Both theorems allow arbitrary input lists on either side of the free arrow. `arrow_map_at_arrow_slot_typed` also works with any object, two typed nullary maps into it and a typed directed cell between them.

`Facts/ArrowTensorTopCells.v` · `arrow_tensor_top_exactly_one_iff` treats a positive-dimensional outer cell and an inner arrow. Under the stated lookup and degree conditions, it reduces uniqueness for the proposed top generator to a permutation of the two boundary lists with the computed signed faces.

`Facts/ArrowTensorTemplate.v` · `at_arrow_as_template` identifies the coherence term and its arguments at the indicated slot. `arrow_tensor_template_top_exactly_one_iff` proves the signed boundary criterion for the actual generic context in every positive dimension. `Facts/ArrowTensorTemplatePasting.v` · `arrow_tensor_template_pasting` and `arrow_tensor_template_ct` give its pasting diagram and identity contraction. The value calculations below check the two computed composites against the signed boundary criterion.

`Facts/ArrowTensorTemplateTyping.v` · `arrow_tensor_template_context_formed` and `arrow_tensor_template_arguments_typed` give the generic context and typed arguments for an arbitrary typed slot. `arrow_tensor_template_local_inputs` types the generic cell and interval in that context. `arrow_tensor_typing_from_template` reduces typing of `at_arrow` to formation and coherence of the generic result. The substitution calculations for composition and tensors use `Facts/GenericTemplateInstantiation.v`.

`Facts/CompositeTemplate.v` · `composite_template_term` identifies the coherence used by `cmp_`. `composite_template_pasting` and `composite_template_ct` prove pasting and identity contraction for both orders of composition along a face of a directed cell over a multimap.

`Facts/CompositeTyping.v` · `composite_template_context_formed` and `composite_template_arguments_typed` form the generic context and type the arguments for either order of composition at every permitted face. `composite_template_result_instance` recovers the computed result type by substitution. `composite_template_local_inputs` types the generic inputs in that context.

`Facts/CompositeBoundarySyntax.v` · `composite_fuel_stable` proves that sufficient recursion depths give the same composite. `Facts/CompositeBoundaryTyping.v` · `composite_fuel_typed_from_coherence` proves formation and typing for either order of directed composition over a multimap, conditional on `composite_templates_coherent`.

`Facts/CompositeTemplateChains.v` · `composite_template_exactly_one` proves uniqueness for the indicated source and target chains. Composition at the highest face uses the two top generators. Composition at a lower face uses only the higher generator.

`Facts/CompositeTemplateSC.v` · `composite_template_the_cell` evaluates the actual boundary faces. `Facts/CompositeTemplateCoherence.v` · `composite_template_coherent` proves coherence of the generic result. Thus `Facts/CompositeBoundaryTyping.v` · `composite_fuel_typed` forms the result and types the composite for both orders, given matching endpoints and sufficient recursion depth. `Facts/CompositeTemplateValues.v` · `composite_swapped_value` treats precomposition at the first face above the join. The [dimension-two arrow join](../notes/reviews/arrow-dimension-two-join.md) explains why the order of the arguments matters.

`Facts/ArrowRuleZero.v` · `arrow_map_comparison_formation` forms the last comparison from typed terms for the three preceding declarations. `arrow_map_rule_formation` proves formation at all four indices of (arrow) when the input is a map.

`Facts/ArrowTensorBoundarySyntax.v` · `arrow_tensor_tens_step` expresses the computed boundary in terms of alternating whiskerings. `arrow_tensor_pad_face_term` computes their faces, and `arrow_tensor_pad_step_join` proves syntactic agreement of the terms at each successive join.

`Facts/ArrowTensorBoundaryRows.v` · `arrow_tensor_pad_step_prefix` identifies the lower faces at each join. For directed inputs, `arrow_tensor_boundary_spheres` proves that the two final composites have the same hom, and `arrow_tensor_tens_sphere` identifies the entire lower boundary of the tensor. These are equalities of the raw syntax.

`Facts/ArrowMoveHigher.v` · `arrow_move_higher_typed` types the two successive contractions in positive dimensions given `arrow_tensor_types_formed`. This premise requires formation of the tensor type for arbitrary typed endpoints, including in extended contexts. With the additional premise `arrow_at_arrow_types_typed`, the theorems `arrow_rule_formation_from_tensor` and `arrow_telescope_formation_from_tensor` cover every index and dimension.

`Facts/ArrowTensorTemplateFree.v` · `arrow_tensor_template_result_free` proves that the generic result is operation-free. `Facts/ArrowTensorTyping.v` · `arrow_tensor_callbacks_from_coherence` reduces both general tensor premises to `arrow_tensor_templates_coherent`. The proof first forms the tensor type for arbitrary endpoints using lower-dimensional faces. It then applies that result to the generic cell and interval in the same dimension to type `at_arrow`.

`Facts/CompositeEvaluation.v` · `composite_evaluate` constructs a value with the top chain of the main cell when the other cell has lower dimension. For composition at the highest face the proof uses the concatenation of the two chains. The proof checks that every argument of the coherence has a value.

`Facts/ArrowSlotEvaluation.v` · `slot_value_application` computes substitution into the slot generator. `Facts/ArrowTensorLabels.v` gives the values of the generic variables. `Facts/ArrowTensorArgumentsValue.v` · `tensor_at_end_value` and `tensor_at_arrow_value` compute the values of the endpoints and the lower tensors given the indicated generic cells. `Facts/ArrowTensorRecursiveValue.v` · `arrow_tensor_pad_value` proves that the internal whiskerings preserve the top chain.

`Facts/ArrowTensorAmbient.v` · `tensor_ambient_cylinders` evaluates the lower tensors in the generic context. `Facts/ArrowTensorTemplateCell.v` · `arrow_tensor_template_the_cell` checks the two boundary values and identifies the unique top generator. `Facts/ArrowTensorTemplateCoherence.v` · `arrow_tensor_template_coherent` discharges the coherence premise for all directed face lists.

`Facts/ArrowFormation.v` · `arrow_tensor_formation` forms ∂ᵢ for arbitrary typed endpoints. `arrow_at_arrow_typed` types the cell at the free arrow. `arrow_higher_move_typed` types the move in positive dimensions, complementing `arrow_move_zero_typed`. For every checked registry, `arrow_rule_formation` forms the result of every (arrow) row from its premises. `arrow_telescope_formation` proves formation and point typing for the full contraction telescope. These theorems allow arbitrary input lists on either side of the interval.

`Facts/ArrowTelescopeFormation.v` · `arrow_contraction_point_typing` proves that the four terms supplied by (arrow) give typed arguments for its telescope. Substituting the earlier terms into each declaration recovers the type in the corresponding rule. `arrow_contraction_beta_formation` uses the resulting point to prove formation of the (con-β) result.

`Facts/ArrowTelescopeContext.v` · `arrow_telescope_prefix_formation` proves formation of the first three declarations in all dimensions. `arrow_map_telescope_formation` proves formation of the entire telescope and typing of its point for maps. In positive dimensions, `arrow_telescope_formation_from_comparison` reduces the remaining declaration to formation of the comparison for arbitrary typed previous entries. The lift and morphism telescopes still need both formation and point typing.

## Theorem 7 and the domain of contraction

[Theorem 7](../notes/conjectures/outbox/complete-rocq-formalization.md#part-b-metatheory) now begins “Let Θ be a context.” This hypothesis covers choice independence, typing of κ and the characterization of pasting contexts. The circulated version stated the hypothesis only for typing κ. [S152](../notes/open-issues.md) and [review finding R-1](../notes/reviews/rocq-formalization-review.md) record the correction.

`Audit.v` checks `Facts/CompleteContraction.v` · `contraction_no_choices` against `Statements.Thm7`. It compares surviving declarations and κ on the original names, and compares the declaration orders generated by the globular pasting rules. Each contraction has a presentation of its target as a pasting context with typed κ. The proof also covers every ordering in which each declaration uses only its suffix. `contraction_presentation_order_iff` identifies this condition with the dependency check in the compact context construction.

`Facts/ContractionIdentity.v` · `equality_free_contraction` characterizes `ct` for a list with no equality declaration. A contraction exists exactly when the original entries form a pasting context, and its state is the initial state with the identity on names. For a formed context over a checked registry, `equality_free_contraction_typed` derives the identity substitution.

`Facts/ContractionTrace.v` records the equality declarations selected by a particular derivation of `steps` and proves that their dimensions are nonincreasing. The same file shows that a substitution solving those declarations factors through that run. In `Facts/ContractionNames.v`, `contractions_agree_when_traces_are_solved` proves equality of the surviving lists and of κ on the original domain if each run solves the declarations selected by the other. For a formed source, `Facts/ContractionComparison.v` · `completed_contractions_agree` compares the runs by descending ambient dimension. It requires only that every prefix solve its own selected equalities. The support argument below proves this condition. The results below recover the globular declaration order and reindex the target context.

`Facts/ContractionJoining.v` · `contraction_preserves_declaration_types` shows that, from a formed source, a variable mapped to another variable has the same original declaration type as its image. In particular, a selected cell cannot be the variable at one of its ends. `Facts/ContractionTraceSolutions.v` proves that a solution persists through subsequent steps. The proof that a step solves its own equality uses the fact that the replacement fixes the opposite endpoint and the base type.

`Facts/ContractionNameSupport.v` detects occurrences by replacing one name at a time with a closed term. `Facts/ContractionRank.v` · `well_formed_contractions_agree_from_endpoint_closure` compares runs from a formed context over a checked registry, assuming `ranked_endpoint_closure`. At a step removing y and c from c of type u ≡ y or y ≡ u over B, the names in u and B must include the dependencies of each of those names in the current state. Under this hypothesis the proof updates the dependency order and shows that the replacement fixes u and B. The remaining condition can be checked on the original declarations.

`Facts/ContractionEndpointClosure.v` · `well_formed_contractions_agree_from_original_endpoints` uses exact support under substitution to transport closure along each run. For each original equality, the support of each endpoint together with its base type must contain the dependencies of all names in that support. `Facts/ContractionTypedSupport.v` · `original_endpoints_closed_from_typed_support` reduces this condition to dependency closure for a typed term together with its formed type. The argument uses the original declaration suffix, where both endpoints are typed. `Facts/ContractionSupportInduction.v` · `typed_original_endpoint_closure_from_other_rows` handles the structural, variable, coherence and operation cases. The remaining term cases enter through `other_term_support_rows`.

`Facts/ContractionLocalRowSupport.v` proves the inverse, arrow and residual cases. `Facts/ContractionTelescopeSupport.v` treats contraction and its β rule assuming support for the input telescope. This means that its names are closed under dependencies and include every ambient name of the generated types and point. `Facts/ContractionTelescopeLocalSupport.v` establishes these facts for equality, arrow and residual telescopes. `Facts/ContractionMorphismSupport.v` handles substitution under the generated morphism binders. `Facts/ContractionSignatureTelescopeSupport.v` uses it for lift and morphism telescopes.

`Facts/ContractionSignatureRecovery.v` recovers the names of a signature from the displayed types and the additional entry premises. `Facts/ContractionSignatureSupport.v` · `placed_signature_names_closed` proves dependency closure from placement and the induction hypotheses on those premises. `Facts/ContractionSignatureResults.v` shows that the generator and lift result types use only names in the terms.

`Facts/ContractionTypedAgreement.v` · `well_formed_contraction_entries_agree` concludes that two contractions from a formed context over a checked registry have the same surviving names in inherited order, the same current type for every survivor, and the same κ on the original domain. The proof does not assume slice transport.

`Kernel/PastingDeclarations.v` lists the declarations of a planar tree in introduction order. The children come first. Each attachment introduces its target before the cells leading to it. `Facts/PastingDeclarationScope.v` proves that this lists the names of the tree up to permutation and that the names used in each declaration, within the given width, occur earlier.

`Facts/GlobularPastingOrder.v` · `globular_pasting_order_unique` compares two unary planar trees on the same distinct names with the same types at those names. It proves that the traversal from source through cells to target is unique and determines the declaration order. `Facts/ContractionGlobularOrder.v` · `well_formed_globular_contractions_agree` obtains distinctness from contraction and agreement of types from the formed source. The result concerns declaration order. A permutation witnessing `pasting` alone need not list declarations in this order.

`Kernel/PastingRules.v` states the named rules (pss), (pse), (psd) and (ps), keeping the chosen gap until its vertex closes. `Facts/GlobularPastingRules.v` · `globular_pasting_order_iff_named_ps` proves that, on distinct names, a declaration order comes from a unary planar tree exactly when it lists those names and follows the named rules. Both `ct` and `coherent` still use the tree and permutation in `pasting`. The permutation alone does not enforce freshness.

`Kernel/CompactContext.v` indexes the target and the arguments of κ by the surviving names. Contexts store the newest declaration first. A missing name maps to an out-of-scope index. The proofs check that the required names are present. `Facts/ContractionPastingOrder.v` proves that reversing the declaration list puts each dependency in the suffix where its declaration is checked. `Facts/ContractionSurvivorSupport.v` proves that κ uses only surviving names. For a dependency-ordered permutation, `Facts/ContractionCompactContext.v` · `compact_type_lookup` recovers the corresponding reindexed type, and `formed_contraction_compact_scope` proves that restoring the original names recovers each image of κ.

`Facts/ContractionCompactTyping.v` · `contraction_pasting_target_formed` proves formation of the target for any planar witness. `Facts/PastingRenaming.v` transports a pasting witness along a renaming that preserves its declaration types. `Facts/ContractionPastingReindex.v` · `formed_contraction_compact_pasting` proves the kernel’s permutation-based `pasting` predicate on the new indices for every dependency-ordered permutation of the survivors. `variable_compact_image_typed` covers all images of κ that are variables. `compact_substitution_from_nonvariable_images` reduces the remaining substitution judgment to typing the other images in that target.

`Facts/ReflexivityTemplate.v` describes the generic context and result of the reflexivity term that replaces an equality declaration. `Facts/ContractionReflexivityTyping.v` · `refl_at_typed_iff_template` starts from a formed equality type and proves that typing reflexivity at its left endpoint is equivalent to coherence of that template. The object case uses a single edge.

`Facts/ReflexivityDirected.v` · `reflexivity_directed_template` constructs a pasting witness and a value for the top variable over a multimap with any number of directed faces. This construction works at every legal gap, including for a multimap with no higher faces.

`Facts/ReflexivityEquality.v` · `reflexivity_remove_top_eq` removes the top equality first, leaving the shorter template on a suffix of names. `reflexivity_at_template_variables` identifies the inserted reflexivity term with a coherence on the shorter template. `reflexivity_shape_coherent` handles any number of trailing equality faces by induction, using the values of the surviving variables to evaluate the inserted coherence.

`Facts/ContractionReflexivity.v` · `refl_at_typed` proves that if `cell Eq g B u v` is a type in Γ, then `refl_at g B u` has type `cell Eq g B u u` in Γ. Applying this to a contraction step still requires typing the endpoint in the context that remains after the step.

`Facts/ContractionImageTyping.v` · `declaration_endpoint_action` concerns an equality in a particular source context D. It asks that either endpoint, substituted along images typed on the names in that endpoint and its type, form a valid equality with itself. Under this hypothesis the proof types each image of κ by induction on the steps. The assignment at each step need only type the names used by the image and its current type. `Facts/ContractionTypedAgreement.v` · `formed_contraction_image_support_closed` proves that this set contains the dependencies of its members. The induction uses `refl_at_typed` for the removed equality and the endpoint action for the removed variable. `contraction_pasting_substitution_from_endpoint_action` gives the substitution judgment in reverse declaration order for every planar witness.

`Facts/ContractionEndpointTyping.v` · `contraction_pasting_substitution_for_object_variables` proves the substitution judgment without a transport hypothesis when every original equality compares variables of type ⋆. For the general case, `declaration_endpoint_action_from_supported_substitution` works in the suffix where the equality was declared. It reduces the endpoint action to transport of types and terms under substitution on a dependency-closed set of names.

`Facts/SupportedSubstitution.v` records the two formed contexts, the set of source names and the typing of their images. `Facts/SupportedSubstitutionRows.v` handles structural and local rules. Its induction does not assert transport of a standalone naturality judgment. `Facts/SupportedContractionSubstitution.v` handles the motive, point and local contraction rules. `Facts/SupportedSubstitutionSignature.v` transports the displayed signature premises with their bound entries protected. `Facts/SupportedFlatArguments.v` and `Facts/SupportedSignatureContractions.v` treat the arguments and signature premises of (lift) and (mor).

`Facts/ContractionEndpointTyping.v` · `contraction_pasting_substitution_from_ambient_transport` proves typing of κ for any planar witness covering the surviving names of a contraction from a formed context with a checked registry.

A family equality motive at (mor) displays both values and their list of sources. The support of its displayed data contains the ambient names of the resulting typing premises. `Facts/SupportedSignatureContractions.v` uses this inclusion under the contraction telescope to transport the displayed values and their typing premises together.

Def 11 requires both families and their data to be displayed on each component of a family contraction. A separate issue arises when (mor) ends with the first part of a family cell. The [F7 prefix example](../notes/reviews/f7-first-part-contraction.md) shows why the literal pullback of the target map in §4.6 of the paper argument needs a compatibility cell absent from this prefix. The [S165 correction in §4.6](../notes/rules-typed-at-every-signature.md) compares maps of total objects first and expresses compatibility with the base in the second part. The [R-8 rule](../notes/conjectures/outbox/rocq-kernel-change-values-of-entries.md) retains `carried` in `Kernel/Morphisms.v`. Both the full family cell and its first part require the total object at the target selected by `star_ends` to be covariant. This test uses an empty hidden list so that carriers outside a nested signature count as fixed. A noncovariant U(Ψ) can still occur as a value or as the source of the map. `Tests/FamilyCellTargets.v` checks both uses and rejects noncovariant targets for maps and higher cells. The projection case still checks the shape of an equality tower or a bare map from either total object to the common source. It does not check that the cell uses the preceding comparison and its contraction β term as described in Def 11.

Both `step_at` and `try_step` use `contraction_dimension` to select an equality of highest ambient dimension. Objects have dimension zero and multimaps have dimension one. The hom degree `levels` still counts multimaps in degree zero. In `Tests/ContractionDomain.v`, an equality between maps must be removed before an equality between objects, even when the latter occurs first in the search order.

The following example shows why choice independence needs the hypothesis.

Let `u = coh [] star []`. In declaration order take the raw list

```text
Y : ⋆,  X : ⋆,  f : X → Y,  c : f ≡_⋆ u,  d : c ≡_⋆ X
```

The checker uses indices 4, 3, 2, 1, 0 for these declarations, respectively. Both equality entries have dimension one. Both of the following choices obey the highest-dimension and later-variable conditions.

| First choice | Removed in order | Remaining names | Pasting context |
| --- | --- | --- | --- |
| d | d and c | 2, 3, 4 | the arrow f from X to Y |
| c | c and f, then d and X | 4 | the single object Y |

In the first run c is the later of the two variables compared by d. In the second run the first step replaces c by a reflexivity term at u. The comparison in d then allows the removal of X. Even the numbers of surviving entries differ, so reordering cannot reconcile the results.

In `Tests/ContractionChoices.v`, `scoped_raw_contraction_choices` verifies both runs and `raw_contraction_context_ill_typed` proves that the scoped list is ill typed under every opaque registry. In particular f is a map, and the declaration of c uses it as an object. The [paper proof audit](../notes/reviews/contraction-without-display-check-2026-12-23.md) starts from a well-formed context. The example shows why Theorem 7 requires a formed source context.

## Orders and atoms of the free structure

For a globular pasting with distinct declaration names, `FreeStructure/GlobeOrder.v` · `lambda_strongly_loop_free` and `FreeStructure/GlobeAtoms.v` · `lambda_unital_basis` establish strong loop freeness and unitality of the basis of λΘ. `FreeStructure/BasisAtoms.v` · `basis_atom_unique` proves uniqueness of the atom table up to row equality under decidable basis equality.

`FreeStructure/ComplexOrder.v` · `tensor_product_boundary_terms_ordered` and `FreeStructure/TensorAtoms.v` · `tensor_product_unital_basis` extend the constructions to finite ordered tensor products. For any gap of a planar tree with distinct declaration names, `FreeStructure/PlanarComplexOrder.v` · `piece_complex_strongly_loop_free` and `piece_complex_unital_basis` apply them to the tensor of the vertices in that gap.

The comparison with the kernel must track the fixed zero-dimensional labels at the other vertices through the differential. In particular, an empty top chain alone does not determine the lower rows of an identity in ν.

## Tensor composition and the orientation test in Def 6

`FreeStructure/TensorComposition.v` · `nu_tensor_respects`, `nu_tensor_left_unit`, `nu_tensor_right_unit` and `nu_tensor_associative` give the tensor on ν cells, its compatibility with table equality and its unit and associativity laws after transporting the basis coordinates. The face laws `nu_tensor_face_left_zero` and `nu_tensor_face_right_zero` apply when one factor is zero-dimensional.

For two typed single-arrow globes with distinct names in each, `FreeStructure/GlobeInterchanger.v` · `last_gap_globe_interchanger` and `first_gap_globe_interchanger` give a unique ν filler up to table equality in the specified direction and no filler in reverse. The last gap orders the two factors from input to output, so the path using the second arrow first is the source. The first gap reverses the order. `two_arrow_gap_factors` verifies the two orders in the planar input word.
`FreeStructure/TensorInterchanger.v` · `tensor_interchanger_is_tensor` identifies the filler with the tensor of the arrow cells. `FreeStructure/PieceInterchanger.v` transports the result to the actual `piece_cells` of the two-vertex unary tree, including the trailing point factor. `two_arrow_piece_components_are_unit` identifies the component type. `two_arrow_piece_interchanger_source_face` and `two_arrow_piece_interchanger_target_face` give the composite paths. `two_arrow_piece_interchanger_unique` and `two_arrow_piece_interchanger_no_reverse` establish uniqueness and exclude the opposite direction for both gap choices. The comparison with the kernel’s side condition remains open.

## From kernel generators to connected subtrees

`FreeStructure/PlanarPieces.v` · `connected_subtree_nodup` shows that cutting a tree with distinct declaration names preserves distinctness. The results `connected_piece_complex_unital_basis` and `connected_piece_complex_strongly_loop_free` in `FreeStructure/PlanarComplexOrder.v` therefore require distinct names only in the ambient domain.

For a planar tree covering that domain, `Facts/KernelPieces.v` · `kernel_piece_iff_connected_labels` characterizes a kernel generator by a connected subtree with one declaration chosen from each retained vertex’s globe. `connected_subtree_inputs_unique` shows that the output and ordered input list determine the subtree. `piece_on_connected_subtree` gives the resulting equivalence for a specified subtree. This identifies the support of the generator. The gap condition also depends on the input order within the cut.

`Facts/GeneratorWord.v` · `stands_assignment_gap` identifies the kernel gap condition on a labelled planar tree with requiring degree zero away from that gap. For a tree with distinct declaration names, `generator_gap_decomposition` and `generator_gap_reconstruction` pass between the kernel generator and a fixed component together with a basis element of the active tensor, preserving degree. `Facts/PieceGapLabels.v` · `realized_bases_determined` shows that a given vertex assignment determines both tuples uniquely.
`Facts/GeneratorGapUniqueness.v` · `piece_basis_realization` and `generator_basis_realization` prove existence and uniqueness in both directions. `connected_piece_generator_realization` states the correspondence for a connected subtree of a planar ambient context. These are relational statements about coordinates. Forming actual cells also requires a gap within the input arity.

`Facts/BoundaryRelabel.v` · `kernel_boundary_word` expresses the signed boundary of a labelled tree as changes of individual labels in input-word order, up to permutation with multiplicity. `Facts/BoundaryCoordinates.v` · `tensor_boundary_coordinate` computes the tensor differential on lists of basis names. `Facts/PieceBoundary.v` · `piece_boundary_occurrences` matches the two lists after restriction to the chosen gap. Every face keeps the same component, and the correspondence preserves its sign and multiplicity.

## Fillers in a connected piece

Fix a connected subtree of a planar pasting with distinct declaration names and a valid gap on the subtree. Take two ν cells in one component and kernel chains representing their top rows. `Facts/PieceFillers.v` · `connected_piece_filler_iff` shows that a chain represents the top row of a filler exactly when the endpoints agree below their top dimension and the chain satisfies `is_cell`. The theorem `connected_piece_unique_filler_iff` gives the corresponding equivalence for uniqueness, with equality of piece cells on one side and permutation of chains on the other.

The endpoint data matter even when a top chain is empty. For example, the identities on distinct parallel maps have empty top chains but different zero-dimensional rows. This comparison does not yet assign full ν values to operation-free terms or prove from typing that the required component and lower rows agree.

`Facts/OperationFreeTyping.v` · `operation_free_object_variable` proves that a well-typed operation-free term of type ⋆ is a variable. `operation_free_base_variables` identifies the source and target object variables in the underlying multimap of a well-formed operation-free type. `operation_free_typed_term_base_variables` also recovers variable names from a typing derivation when both the term and its displayed type are operation-free. These results are independent of the checker’s extraction of names.

## Scope and partial morphism entries

[Review finding R-3](../notes/reviews/rocq-formalization-review.md) asks whether derivability supplies the scope premises of Theorem 2. With the former syntax the answer for terms was negative. In `Tests/CutScopeProbe.v` at `f1849fa4b`, `derivable_cut_term_unscoped` proves that the kernel derives a type for a term that is out of scope and changes under the finite identity substitution on its ambient context.

The historical example uses a carrier, eight fibration parts, a map f from the total object to itself, and an equality from f to f. This gives 11 ambient declarations. The last entry of a morphism prefix displays only the first part of a higher cell between families. Each boundary stores a pair. The displayed type uses the first projection f of each pair. Substitution also acts on the second projections, which both contain the unbound variable 11. Replacing the unobserved variables by variable 0 gives the well-scoped derivable control `scoped_cut_control`.

The current syntax represents the first part of an entry by `over_value_first`, `over_cell_first` or `star_cell_first`. Only the latest declaration of a morphism prefix may have this form. Full entries retain their inverse checks. The new `Tests/CutScopeProbe.v` proves that the first part discards the unused proof faces, that the resulting example is scoped and unchanged by finite identity, and that the checker refuses the same example with an out-of-scope total-object face.

`Facts/SignaturePrefixes.v` · `first_part_type` and `first_part_sources` preserve the first displayed type and its sources. For entries with at most two morphism components and a valid component index, `cut_context`, `cut_signature` and `cut_signature_premises` describe the context suffix and preserve `any_signature` and derivability of the signature premises. This does not establish `first_or_last` for the cut. `cut_scoped` preserves raw scope. `Facts/ScopeTraversal.v` proves scope laws for renaming, weakening and substitution under binders. See [the scope proof](#from-rule-premises-to-scope) for the five typing judgments over a checked registry.

An independent issue concerns structural side judgments. `Tests/NaturalityScope.v` · `standalone_natural_type_unscoped` shows that the isolated naturality judgment accepts the target variable 0 in the empty context for an ordinary map with no inputs. The enclosing term rule also checks type formation. A scope theorem for typing judgments must distinguish these premises.

## Renaming a whole pasting or contraction

Theorem 1 concerns both judgments over an ambient context and properties of a declaration list itself. For the former, any well-typed renaming acts under the local prefix. For `pasting` and `ct`, the list itself determines the shape. Theorem 1 specifies a type-preserving bijection from its declaration indices to the target indices. Only the indices in the source list matter. No order-preservation condition is imposed.

`Tests/IntrinsicRenaming.v` · `weakening_fails_for_whole_context` explains the distinction. One object forms a pasting context and contracts to itself. Adding a second independent object is a well-typed weakening, but the two objects have no connecting map. The resulting context has neither a pasting witness nor a contraction.

`Facts/ContractionReindex.v` · `contraction_reindex` replays a contraction under a permutation ρ of the full declaration domain. Each step carries a bijection ψ between the surviving declarations. It preserves their current types. For every original index i, renaming the source image κ(i) by ψ gives the target image κ′(ρ(i)). The final bijection carries the pasting witness to the new survivors.

When both endpoints of an equality are variables, the kernel removes the later one. A permutation can reverse their order. `contraction_reindex_step` then pairs the source survivor with the variable retained in the target. The two endpoints have the same current type. The dependency rank excludes both names from that type, so changing the representative preserves the type. `rename_names_without_flip` proves that the new map is still a bijection on the surviving names.

In `Tests/IntrinsicRenaming.v` · `equality_swap_requires_a_new_contraction_witness`, the context in declaration order is X : ⋆, Y : ⋆, c : X ≡ Y. Swapping X and Y sends index 2 to index 1. Both contractions keep index 2, and no target run can keep index 1. The test `equality_swap_reindexes_contraction` applies the general result and proves ψ(2) = 2 and the equation for κ at every original index.

## Ambient renaming and naturality

`Kernel/Renaming.v` · `typed_renaming` requires two formed contexts and preservation of each variable's declared type as viewed in its full context. Over a checked registry, `Facts/RenamingSubstitution.v` · `typed_renaming_iff_substitution` identifies these maps with derivable substitutions whose entries are the renamed identity variables.

`Facts/TypedRenaming.v` proves identity, composition, weakening, lifting under formed extensions and preservation of variable typing. `Facts/LocalTypingActions.v` reconstructs structural, coherence and operation rules given the transported premises. A complete substitution target stays fixed. In a relative argument telescope the renaming acts on ambient variables below the local declarations.

`Tests/NaturalityRenaming.v` swaps two object variables. Both standalone motives are formed, yet renaming the entire motive loses naturality. In the morphism rule the signature and morphism components bind a prefix. Lifting the swap under that prefix preserves the carrier variable and moves the ambient source.

`Facts/PlacesAmbientNaturality.v` transports the covariant map condition and the displayed pair of family values beneath the protected morphism telescope. The proof uses the [placement induction](#slice-witnesses-and-placement), and `Facts/NaturalityPremiseActions.v` transports the corresponding [typing premises](#family-typing-and-renaming).

`Facts/RenamingInduction.v` defines the action under a relative prefix. `Facts/RenamingContractions.v` proves the steps for contraction and its β rule at equality, arrows and residuals. `Facts/RenamingInductionRows.v` · `derivable_renaming_induction` isolates seven induction steps. These are (form), (lift), contraction and its β rule at both lift and morphism telescopes, and the protected naturality rule. The induction leaves standalone `j_side` judgments unchanged. The proofs at the rules that use signature guards reconstruct them for the renamed signatures.

`Facts/RenamingSound.v` · `derivable_renaming_aligned` assembles all seven steps given a checked registry. The [placement induction](#slice-witnesses-and-placement) supplies slice transport. The result covers the current typing rows with relative prefixes and the protected action on naturality. `Facts/RenamingSound.v` · `rename_context_indexed_judgments_aligned` includes the [standalone judgments](#standalone-judgments) under the same registry condition. It derives the scope of the contraction input from the actual premises, without needing a motive. The theorem covers all ten judgment forms in Def 4. Checking each rule against the sheet, including the use of Boolean tests in declarative judgments, remains open.

`Facts/TypedSignaturePremises.v` treats the flattened argument premises. `Facts/MorphismContextSubstitution.v` and `Facts/SignatureContractionSubstitution.v` give substitution through the morphism context and the generated telescopes and points under the placement, scope and width hypotheses. `Facts/SignatureContractionActions.v` uses the naturality induction hypothesis under the computed telescope for (mor).

## Slice witnesses and placement

Two native exports differed at `0eb3abd29`. In [97, line 17](../checker/vignettes/97-over-core.ktt#L17), Rocq missed the target projection in the displayed whiskering of a higher cell. In [99, line 28](../checker/vignettes/99-two-bases.ktt#L28), Rocq took a bare ambient map `c : Core(Z) → Core(Z)` as a projection. The displayed family E supplies the projection from E.E. It supplies no fibration data for c. The extracted repairs accept line 17 and refuse line 28 on their original exports at side fuel 400.

The additional search for a target in line 17 matters during native replay. `Tests/replay.ml` compares coherences up to a permutation of their contexts, but the projection reader sees the original argument order. In pure Rocq, equality is syntactic and `slice_target_candidate_complete` already recovers the target of a matching comparison at its canonical position. The Rocq soundness proof does not verify the replay adapter’s treatment of permutations.

For [S167](../notes/open-issues.md), `Kernel/Places.v` · `first_or_last` also recognizes a signature placed over Core(Z) when the same Z satisfies `over_core` and `sliced` for the entire signature. This permits the carrier of a first signature over Core(Z) to carry El. `Tests/TwoBases.v` checks the carrier and rejects a non-Core base, an inconsistent slice and a last signature with El. The default checker tests include the generated object. For initial parts used at (mor), `any_signature` permits placement over Core(Z) with `over_core`. A prefix can end between a field and its cell over Core(Z), so the judgment checks the initial projection and keeps the full-entry condition on the tail. `Tests/CoreSliceMorphisms.v` exercises both orientations and the refusals for point signatures from [vignette 99](../checker/vignettes/99-two-bases.ktt). The extended suite checks the lift and morphism components at these signatures.

`Kernel/Places.v` · `lies_structure` requires a nested signature to be placed in its own first or last mode over the visible and hidden entries of the slice. A nested source may refer to a surrounding carrier. The rule keeps those carriers visible. The cone rule `sliced_cone` requires the structural placement judgment `star_term` for its source value before using the value’s source projection. Ordinary placement of a cone already supplies this proof. The checker makes both checks, and `Facts/SliceChecks.v` recovers both premises from an accepting result.

At `afc1bb07e`, a raw slice could use a cone whose structure value began with El where a carrier was required. A shift of ambient variables changed the base while leaving the malformed value unchanged. `Tests/PlacesAmbientCounterexample.v` · `malformed_cone_cannot_slice_before_or_after_substitution` proves that the slice relation now rejects both cones. The test also proves that the source projects only over the original base.

`Tests/PlacesAmbientBareStructure.v` · `ambient_bare_structure_is_rejected_before_and_after_substitution` proves the corresponding result for a nested structure whose source is a comma on two protected carriers. The generator is ambient, but the cone in its signature has an invalid source value. The companion proof `bare_structure_generator_has_no_typing` rules out typing this generator in any context.

`Tests/PlacesAmbientCounterexample.v` · `nested_structure_can_use_the_surrounding_carrier` exhibits a nested first signature with an operation from a surrounding carrier to a local one, over the projection of the surrounding carrier. The checker accepts this signature. The same file tests a last signature with a carrier and its projection. Adding El preserves its raw slice but violates last placement, and the checker rejects the nested structure.

The declarative comparison with Def 14 remains open. `Kernel/Places.v` · `lies_value` can still introduce a family witness whose fibration data appear only in the proof of the side condition. `Kernel/Rules.v` · `entry_premises` checks the families displayed in entries. The test `raw_lies_over_allows_an_unbound_projection` gives a raw witness whose projection has no typing derivation in the empty context. `Tests/PlacesAmbientTypedProjection.v` · `source_only_projection_cannot_be_complete` proves that the raw relation can assign distinct projections to one ambient source. The production checker requires recoverable provenance. A complete judgment for other valid ambient families needs a supplied value witness and typing premises for its fibration data.

`Facts/PlacesAmbientSyntax.v` proves substitution laws for protected lookups, recorded sources, core projections and displayed families. `Facts/PlacesAmbientNaturality.v` · `displayed_natural_ambient_substitution` covers multimaps, family equalities, and comparisons over a family’s source given transport of `cov` and `star_term` under the visible entries.

`Facts/PlacesAmbientFamilies.v` preserves lookup of El under the local binders and reduces transport of families, fixed objects and fixed maps to transport of terms of ⋆ in the hidden entries. `Facts/PlacesAmbientTransportInputs.v` · `recorded_cell_transport_inputs_substitution` preserves the source records of a transported cell given its declaration and the corresponding El lookup.

`Facts/PlacesAmbientPlacement.v` · `placement_and_slices_ambient_transport` proves preservation under ambient substitution for thirteen mutually defined relations. The induction handles placement, individual projections, lists of sources and slices together. In the last three cases the substituted visible entries must form a slice. At the outer boundary the visible list is empty, so `aligned_slice_ambient_transport_holds` follows from the empty slice.

`Facts/CarrierProjectionStep.v` · `sliced_append_visible` extends the visible slice by the transported prefix. For a local carrier, `lies_carrier_substitution_step` reads the projection from the companion entry in this extended slice. A nested structure uses the induction hypotheses for both placement and the inner slice. For a cone, placement of the source value gives the equation for substituting its source.

`Facts/PlacesAmbientProjectionLeaves.v` transports projections of the core, El, values and nested structures. `Facts/SliceProjectionSteps.v` handles disks, lists and commas. In a displayed comparison the projection itself must be preserved, since it occurs in the annotation. `Facts/PlacesAmbientSliceSyntax.v` reconstructs the field and its annotation with those exact substituted projections, using `Facts/PostcompositionSubstitution.v` · `right_base_ambient_substitution`. A list of sources with a projection is nonempty, so its field is based on a multimap.

`Facts/SignatureProjectionTyping.v` · `typed_equality_projections` extracts the typing of both weakened projections from a formed comparison field. `typed_over_source_projection` obtains the weakened source projection for an over annotation. `generated_signature_over` recovers the ordinary signature premises from typing a generator.

`Facts/TypedSliceProjectionSources.v` proves that a last field's slice projection comes from the carrier-dependent source, even when a disk supplies the other input. It selects a typed projection for a local carrier, an ordinary comma or a comma over ⋆, then types the projection of the input list. `Facts/TypedSliceConeProjection.v` · `sliced_last_field_projection` and `sliced_last_cone_projection` show that the two last-slice clauses that omit the projection admit a choice with the required map type. They start from a formed context, an already sliced prefix, a valid last entry and a raw projection witness. The typed choice can differ from that witness. They recover the slice base's type from a carrier's companion declaration and recover the cone apex from the displayed over-cell. `Facts/WeakeningReflection.v` removes the entry before the over-cell from the weakened judgment.

`Facts/DisplayedSliceProjectionTyping.v` recovers the exact types of the source and target projections from a typed comparison, in every cell dimension. Its `strengthen_ambient_core_projection` removes the aligned visible and hidden telescopes when the map, source and core base are over the ambient context. The ambient judgment types the same projection with both weakenings removed. `Facts/TypedSliceJudgments.v` · `formed_slice_has_typed_projections` combines the displayed and undisplayed cases for every formed first or last slice. Its witness keeps the projections used in a comparison and chooses typed projections where the rule only asks for existence. `formed_structure_value_has_typed_slice` specializes this to a term U(Ψ) over a core. The theorem concerns the projections used by the slice rules. It does not type every internal witness in the recursive `lies_over` relation. The typing of the family data hidden in a raw `lies_value` witness remains open.

`Checker/SliceWitnesses.v` reads the demanded source from the right boundary of a first or last comparison. It reads the first target from the carrier declaration. In a last comparison, it tries the canonical target position and then the arguments displayed in the outer postcomposition. Every candidate must reconstruct the entire comparison and both projections must pass the provenance check. `Facts/SliceWitnesses.v` proves recovery at every cell dimension and `Facts/RawProjectionChecks.v` proves soundness of the executable comparison. The ordinary comma checks verify the exact projections of both legs. An undisplayed ordinary comma uses its carrier companion directly and may demand the opposite projection in a fibre comma.

`Checker/RecursiveSliceWitnesses.v` follows exact projections through El, ordinary and star commas, and standalone disks. The comma and disk searches check both orientations and compare the rebuilt projection. `Facts/RawProjectionChecks.v` · `recursive_demanded_projection_sound` proves that this search gives raw projections. The sufficiency theorem in `Facts/DemandedProjectionProvenance.v` covers every proof in the displayed provenance relation, including standalone disks. An exact structural projection checks the base, placement and slice in the same visible and hidden contexts as the demand. This also recovers the structural generator of a signature whose first returned projection is a comma composite.

The Core slice tests in `Tests/CoreSliceMorphisms.v` check the canonical core and El projections and refuse a bare map in the signature of vignette 99, line 28. They also refuse the composite of two identities when no family provides it as the projection, an object used as a map, and the companion of a carrier with a different source. `Tests/CoreSliceProjectionPremises.v` retains the proofs that the composite and the object pass the raw side relation.

`Checker/PullbackWitnesses.v` recovers values from the actual El data of an enclosing carrier, nested structures, and displayed pullback chains. `Facts/PullbackOriginComplete.v` · `recover_value_origin_uniform` gives a cutoff from the raw derivation, conditional on successful family lookup and the checks of structure subvalues. For an explicit family the lookup checks the total and projection against a declared El. It does not compare every component of the family. A family in the ambient context whose origin is absent from the syntax can still be missed. `recursive_demanded_projection_recovers_value` connects this to the projection search. The fixed-total check can use the source and map displayed in a nested pullback. It also tries the signature’s structural companion and checks placement and the nested slice. For an ordinary carrier comma, the checker recovers the value from the displayed total, source and map and compares all three after restoring the visible prefix. The eventual acceptance lemmas require the recorded value origins and the two fixed-object checks of the comma rule. The old scope-only argument remains available as the raw diagnostic `recover_raw_ambient_unary_comparison`.

`Facts/UndisplayedSliceRecovery.v` gives executable projections for last fields and cones, with soundness and typing. Its existence proofs ask for checks of opposite legs of ordinary fibre commas among the displayed constituents. The carrier selection cutoff theorem obtains a budget from eventual success on the opposite leg in the actual witness. A carrier companion or a star comma needs no cutoff from the demand callback. The production step uses these selectors when its projection producer has no witness. The recursive structure and placement proofs for full completeness remain open.

`Checker/Check.v` passes the caller’s fuel to the checker’s side conditions and keeps that budget throughout recursive judgment checking. Signature checks scan just enough of the outer list to report exhaustion when the budget cannot cover its entries. `Facts/SignatureCheckDepth.v` proves that every fixed budget refuses a formed ordinary signature of carriers. It also proves that the caller can check an ordinary signature of `n` carriers with fuel `n + 2` or more. Completeness for nested checks and recursive slice projections remains open.

## Family typing and renaming

`Facts/FibrationSubstitution.v` proves substitution for the comma signatures and comparison cells used by Fib. Its `families_ok_substitution` gives the equations for all eight typing premises of each family with the prescribed number of parts.

`Facts/FibrationCommaTyping.v` types the universal unary cell, its two ends and the carrier lift classifying any unary cell. It types the four generators of the lax comma of any map and uses its arrow to give the classifying map into the universal cell object. `unary_groupoid_comparison_formed` forms the equality between the universal arrow’s ends. The comparison of the classifying map with the given arrow and the inverse data for the resulting lift remain to be proved.

`Facts/NaturalityPremiseActions.v` · `displayed_natural_fibration_widths` obtains these lengths from the displayed values. The proof of `rename_natural_aligned` then uses the induction hypotheses on the family premises. This reduces the protected naturality step to `covariant_ambient_transport` and `star_term_ambient_transport`.

## Generator renaming

`Facts/SignatureContextSubstitution.v` assembles a signature context from substitution equations for each part of each entry. It proves the equations for carriers, fields and projections with a preceding declaration. `Facts/SignatureFamilyPremises.v` derives the family widths from entry placement, derives the El base index bound from placement of both the entry and its preceding entries, and reduces transport of an active inverse pair to substitution through `value_map`.

`Facts/SignaturePremiseRenaming.v` · `rename_signature_ok` transports the context and entry premises under their respective prefixes. `Facts/GeneratorRenaming.v` · `generator_result_substitution` computes the action at an in-range generator if substitution commutes with its signature context. The proof of `rename_generator_at` takes context equations for every suffix, transport of the entry premises and preservation of first or last placement as hypotheses.

`Facts/SignatureInversePremises.v` · `value_map_substitution_for_el` transports the value map using the El lookup in the declaration. Together with the family equations, this gives `signature_entry_action_from_checked_entries` for every entry of an `all_entries` derivation. The generator step `rename_generator_from_context_action` uses this result together with context transport and preservation of first or last placement.

`Facts/StructurePairSubstitution.v` gives the substitution laws for the two components of equality over a base. `Facts/SignaturePartsSubstitution.v` proves substitution for every displayed part of a cell between families or a value over ⋆, including their first-part forms, from `entry_ok`.

`Facts/ProjectionSubstitution.v` and `Facts/PostcompositionSubstitution.v` handle the ordinary projection case. `Facts/SignatureOverCellPartsSubstitution.v` covers the comparison pair over El, including the first-part form. Together these give `Facts/SignaturePlacedContextSubstitution.v` · `placed_signature_context_action` for every suffix of a placed list of entries. Its sole premise is `all_entries`.

`Facts/SignatureTermActions.v` · `rename_generator_aligned` and `Facts/NaturalityPremiseActions.v` · `rename_natural_aligned` prove the generator and protected naturality steps of the induction given [transport of slices](#slice-witnesses-and-placement).

## Substitution in rules with local premises

`Facts/SubstitutionInduction.v` · `complete_substitution_action` derives the typing of every variable image from a complete substitution. The variable rule follows by `substitute_variable_row`. Under a prefix, `Facts/RenamingSound.v` · `substitute_variable_under_prefix` also assumes a checked registry and formation of the original and substituted contexts. `Tests/SubstitutionVariables.v` checks both a protected variable and a free variable with a dependent map type.

`Facts/SubstitutionInduction.v` gives the substitution action under a prefix. For a checked registry, `Facts/CompleteSubstitution.v` · `derivable_substitution_induction` reduces the action to five rule cases. These are contraction, its β rule, generators, lifts and protected naturality. The structural and closed term proofs share their substitution equations with renaming. `derivable_substitution_aligned` discharges the five rule cases, leaving only the checked registry as a hypothesis.

The same file adds the standalone contraction, signature and multimap judgments. `Facts/CompleteSubstitution.v` specializes the action to a typed list of arguments for types, terms, substitutions, telescopes with their points, signatures of either polarity and multimaps. `Tests/SubstitutionJudgments.v` substitutes a closed generator into an equality contraction, a last lift and a morphism contraction with its naturality premise. `complete_substitution` combines these results and proves all seven clauses of `Statements.Thm3`. The standalone telescope clause transports the annotation, the displayed telescope and the point. It requires no motive.

`Facts/NamedTermSubstitution.v` · `local_row_substitution` compares successful computations of `rule_tm` before and after an arbitrary raw substitution. It compares the result type and the full ordered list of type, term and gap premises. `local_contraction_substitution` compares the premises, telescope and point returned by `contracts_to`. The condition on the motive is a separate obligation.

`Facts/InverseResidualSubstitution.v` · `inverse_row_substitution` covers both inverse rules at objects, multimaps and higher cells. `residual_row_substitution` and `residual_contraction_substitution` cover both orientations of the residual.

`Facts/CompositionSubstitution.v` proves substitution for composition at a face in range for both operands. `Facts/WhiskSubstitution.v` proves substitution for whiskering without a postcomposition. The proofs cover arbitrary dimensions.

`Facts/ArrowRuleSubstitution.v` proves substitution for the arrow tensor and its endpoint comparisons for homs based on multimaps in arbitrary dimensions. `mv_substitution` covers the move both at a map and at a higher cell. `arr_part_substitution`, `arrow_row_substitution` and `arrow_contraction_substitution` cover the part types, the term rule and the contraction data for (arrow). These are syntactic equalities. Theorem 3 also requires derivations of the transported premises.

## Recorded sources and substitution

At `6d828177d`, `Tests/LiftSubstitution.v` · `lift_substitution_counterexample` derives a lift and a substitution and proves that the substituted term cannot have the substituted type. The source was an ambient variable with record `Some 0`. Its map was omitted. Substitution of the terminal object introduced a naturality term, changing the computed lift type.

For ordinary sources and non-structure family totals, `Kernel/Morphisms.v` · `object_source_map` now uses the component when one exists and naturality over the recorded prefix otherwise. A record of `None` still omits the source map. This follows the [recorded-source convention](../notes/rules-typed-at-every-signature.md).

`Facts/SourceMap.v` · `source_comp_index_substituted_signature` proves stability of component selection under simultaneous substitution in the signature and the source. `Tests/LiftSubstitution.v` · `lift_substitution_regression` derives the expected substituted judgment and proves formation of both the original and substituted result types in the example.
`Facts/SourceSubstitution.v` · `recorded_object_source_map_substitution` proves commutation for an ordinary source recorded over a prefix, given a valid record and structure and morphism argument lists of the required lengths. `recorded_value_source_map_substitution` extends this to family totals for non-structure values with complete fibration data.

`Facts/StructureSourceSubstitution.v` · `structure_source_map_substitution_with_self` treats a structure weakened from its recorded prefix. `Facts/StructureSourceWeakening.v` · `recorded_structure_weakening` recovers such a presentation of the whole structure from the record on its total object and the core condition. The substitution result requires the core condition, the two structure lengths and commutation of the first self-pull component at the instantiated triple. `Tests/LiftSubstitution.v` · `self_pull_first_substitution_at_top` checks one nonidentity substitution. The general preservation of judgments in Theorem 3 remains open.

`Facts/ConeSubstitution.v` · `cone_ones_substitution` proves that substitution preserves the identity components for a cone built on one carrier with a structure argument of the required length. The predicate `carrier_cone` requires each field to have that carrier as its sole source, recorded at the first entry, with at most one face and gap at most one. Both the pullback signature and the prefix obtained by dropping its latest entry satisfy this predicate. `Facts/ConePartsSubstitution.v` · `part_at_selected_substitution` and `cone_beta_selected_substitution` prove substitution for the components and β term at a selected field under the carrier, shape and length conditions.

For a pullback signature, `Facts/PullConeSubstitution.v` proves that substitution commutes with `part_at` and `cone_beta` at indices 1, 2 and 3 for a four-term argument list. `Facts/PasteSubstitution.v` · `paste_substitution` uses these projection laws for a four-term structure and at least six additional arguments. The same file proves `nat_paste_substitution` from the four-term structure.

`Facts/SelfPullSubstitution.v` · `self_pull_pair_substitution` proves that arbitrary raw substitution commutes with both components of `self_pull`. The proof uses the projection and coherence laws in `SelfPullDataSubstitution.v` and `SelfPullCellSubstitution.v`. `Facts/RecordedStructureSubstitution.v` · `recorded_structure_source_map_substitution` applies this law to a recorded structure over a core with both structure argument lists of the required length.

`Facts/LiftAtomSubstitution.v` · `checked_source_map_substitution` combines the three source-map cases for a scoped recorded source. For an atom based on multimaps whose sources satisfy `scoped_recorded_source` (including the `None` case), the file proves substitution through `along`, `gen_C`, `point_of`, `one_at` and `comp_at` with the indicated argument lengths.

`Facts/LiftComponentSubstitution.v` proves substitution through the cut and the component computations at carriers and El. `Facts/LiftSignatureSubstitution.v` · `one_mor_checked_substitution` and `mor_ty_checked_substitution` cover the recursive identity morphism and indexed component types given placement, scope, the indicated lengths and index bounds, and `signature_cut_atoms_substitution`. The latter requires the types and sources of ordinary components recomputed at each cut to commute with substitution.

`Facts/LiftRenaming.v` · `lift_result_substitution` applies these equations in both directions of a signature. `rename_lift_from_checked_signature` derives the scope and length conditions from the rule premises over a checked registry. It takes substitution through displayed parts and cut atoms, and preservation of first or last placement, as hypotheses.

`Facts/SignatureSourceSubstitution.v` · `placed_signature_cut_atoms_substitution` derives the required cut equations from `all_entries`, including the stored sources. With the checked registry and induction premises, `rename_lift_aligned` reduces the (lift) step to the same [slice transport](#slice-witnesses-and-placement) as (form).

## From rule premises to scope

For a registry satisfying `definitions_ok Σ`, `Facts/TypingScope.v` proves scope of every derivable context, type, term, relative argument list and substitution. In particular, `checked_term_scope` gives scope of the source context, the term and its computed type. This resolves [R-3](../notes/reviews/rocq-formalization-review.md) for those five judgments.

`Facts/TypedSubstitutionLaws.v` derives the three identity and three composition equalities of Theorem 2 from typing premises. It also proves `typed_substitution_identity`, which gives a derivation of the identity substitution on any formed context. Theorem 3 concerns preservation of the judgments listed in Part B.

### Induction over derivations

`Facts/ScopePremises.v` · `full_premise_scope` includes the result type of each term premise. This matters for a family whose base appears in the type of its projection. `Facts/SignatureScope.v` · `any_signature_scoped` and `first_or_last_scoped` recover scope of the entire signature from its structural conditions and scope of the `sg_ok` premises.

`Facts/RuleWidths.v` gives telescope and argument lengths. `Facts/NamedScope.v` treats hom types and generated coherences. `Facts/RuleScope.v` · `rule_inputs_scope` uses derivability and full scope of the premises to recover scope of the inputs of a rule. Its derivation induction yields context, type, term, argument and substitution scope **conditional on** `term_result_scope Σ`. This hypothesis requires the computed result type of each term rule to be scoped given the scoped inputs and scoped, derivable premises.

`Facts/RuleResultScope.v` covers variables, coherences, generators, inverses, contractions with explicit arguments and operations. The contraction β case requires scope of the contraction point. `Facts/ContractionPointScope.v` establishes this for equality, lift, arrow and residual telescopes. `Facts/ResidualResultScope.v` proves scope of the residual result. `Facts/WhiskScope.v` proves scope for insertion at one input.

`Facts/ArrowResultScope.v` · `arrow_result_scope` proves scope of the computed result type for all four parts of the arrow rule given scoped inputs and scoped, derivable premises. `Facts/CompositeScope.v` covers composition at valid face indices. `Facts/ArrowTensorScope.v` gives scope and dimension for the tensor constructions at a valid input slot with sufficient fuel. `Facts/ArrowMoveScope.v` uses these results to prove scope of the comparison term. These results make no scope assertion for isolated side or naturality judgments.

`Facts/ScopeReflection.v` proves soundness of the Boolean scope checks used for fixed templates and built-in results. The operation case assumes scoped built-in and registry result types. `Facts/SymbolScope.v` · `kernel_symbols_scoped` proves scope of all eight built-in result types at their respective arity lengths. This does not establish formation of the arities. `definitions_ok_scoped_registry` proves scope of the results in a checked registry by induction, assuming the term-result scope property for registries whose results are scoped. The induction uses that property only for the preceding registry.

`Facts/TypingScope.v` · `checked_registry_term_results` combines the term rules for registries satisfying `definitions_ok`. It discharges `term_result_scope Σ` using the component lemmas below.

### Registry expansion

`Checker/Registry.v` · `check_definitions` checks each declaration against its predecessors. It reports the zero-based index of a variable body or a failed check, including fuel exhaustion. `Facts/RegistrySound.v` · `check_definitions_sound` proves that success implies `definitions_ok`. The converse in `check_definitions_complete` assumes that the judgment checker succeeds on each declaration’s type and body at the supplied fuel. It gives no general fuel bound.

`Tests/OpaqueUnfolding.v` checks the H.6 signature and the lift at its entry `e` before and after expansion. The shortest prefix for the source shrinks from three entries to two. The expanded signature keeps the supplied record of three. The tests also check the registry diagnostics for a variable body, a forward reference and insufficient fuel.

`Kernel/Unfolding.v` · `unfold_registry` expands declarations newest first throughout a judgment. `Facts/UnfoldingTraversal.v` and `Facts/UnfoldingSubstitution.v` prove compatibility with renaming and substitution under binders. `Facts/UnfoldingRules.v` transports structural, variable and coherence rules. For operations it assumes `unfolding_symbol_action`, which requires a preserved symbol interface or a typed replacement body. `Facts/PrimitiveInterfaceHeadBounds.v` · `primitive_interfaces_bounded` bounds the operation indices in the arities and results of all eight built-ins. `Facts/CheckedRegistryHeadBounds.v` · `checked_registry_head_bounds` extends this bound to checked registries. `checked_ordinary_head_bounds` gives the corresponding bounds for ordinary judgments. The result does not bound arbitrary unchecked payloads of auxiliary judgments. `checked_extension_symbol_action` supplies the interface condition for removing the newest declaration from any checked registry.

`Facts/UnfoldingPasting.v` · `unfold_context_contraction` transports a context contraction (`ct`) for a nonvariable replacement body. It preserves the survivor list and relates the two substitutions pointwise.

`Facts/UnfoldingPlacement.v` transports placement and slice judgments, and `Facts/UnfoldingFibration.v` transports the computed fibration types. `Facts/UnfoldingDerivation.v` · `unfold_derivable_from_rows` uses these results and the equations for inverse, residual and arrow terms. `Facts/UnfoldingContractionRows.v` treats (con) and (con-β) given preservation of the contraction data.

`Facts/UnfoldingJudgmentBounds.v` · `unfold_registry_preserves_primitive_judgment` proves that expansion leaves a judgment unchanged when all of its operation heads, including those in auxiliary data, are primitive. `Facts/UnfoldingRegistry.v` · `unfold_checked_registry_from_computations` and `primitive_judgment_conservative_from_computations` prove the registry induction and equivalence conditional on `registry_unfolding_computations`. `Facts/UnfoldingSignature.v` and `Facts/UnfoldingLiftRows.v` discharge these computations for generators, lifts, and the lift and morphism telescopes.

`Facts/OpaqueConservativity.v` · `opaque_definitions_add_no_power` combines these results. Every derivable judgment over a checked registry unfolds to a derivable judgment over the empty registry. For a judgment containing only primitive operation identifiers, derivability is equivalent with and without the registry. The bound on operation identifiers traverses all raw syntax, including side conditions, signatures and the displayed data of contraction motives.

### Morphism components

In `Facts/MorphismScope.v`, the predicate `identity_component_scope` requires the term generated by `one_comp` to be scoped. The predicate `morphism_component_scope` requires the type generated by `comp_ty` to be scoped. Both use the entry conditions, scoped signature and context, and argument lists with the required lengths. The proofs for `one_mor` and `mor_ty` reduce the morphism point and lift result to these obligations.

`Facts/MorphismSourceScope.v` · `recorded_object_source_scope` establishes scope of the returned arguments and term for an ordinary recorded source under the signature, scope and length premises in its statement.

`recorded_nonstructure_source_scope` handles family totals for non-structure values with complete fibration data. `Facts/MorphismWhiskScope.v` · `whisk_no_post_scope` covers a list of scoped input insertions whose length does not exceed the number of inputs, with no subsequent output composition.

`Facts/SelfPullScope.v` · `self_pull_template_scope` proves scope of the first self-pull component on three variables. The two components have equivalent scope. The substitution law supplies the template instantiation equality. `Facts/SelfPullSubstitution.v` · `self_pull_scope` thus establishes scope of both components for arbitrary scoped arguments.

`Facts/StructureSourceScope.v` · `recorded_structure_source_scope` proves scope of a structure’s source map from the record, core, scope and length conditions, assuming the first component of the self-pull operation preserves scope.

`Facts/MorphismComponentTypesScope.v` proves scope of the morphism component types for a carrier and an El entry. `Facts/IdentityComponentScope.v` proves the carrier identity case and reduces the El identity case to scope of both self-pull components.

`Facts/MorphismComponentScope.v` reduces both component obligations to self-pull scope and `ordinary_component_sources_scope`. `Facts/PartSourceScope.v` · `ordinary_component_sources_scoped` proves the latter condition. For a non-carrier entry with at most two morphism components, it requires each selected part to have an underlying multimap, enough inputs for its source list, and scoped source records at the cut. `Facts/PartSourceArity.v` supplies the multimap and source count bound. `over_cell_records_scope` and `over_cell_first_records_scope` establish that source records remain valid at the cut for both forms of an over-cell entry.

`Facts/MorphismAtomScope.v` gives scope rules for `along`, `gen_C`, `point_of`, `one_at` and `comp_at`. `Facts/MorphismSourceWeakening.v` proves that inserting ambient variables preserves scoped source records. `Facts/MorphismCheckedAtomScope.v` uses this to establish scope of the generic sources from the original records, assuming scope preservation for the first self-pull component.
