(* The axiom audit: what the main theorems of the library rest on. Each line has to print
   "Closed under the global context". It walks every proof that a theorem uses, which took about
   200 s of the default build, so it is built with the examples (_RocqExamples). *)
Require CaTTExp.Design.InvertibleCells.
Require CaTTExp.Design.FibrationTests.
Require CaTTExp.Design.SplitFirstSets.
Require CaTTExp.Design.OverSortGenerators.
Require CaTTExp.Design.OverSortRowsTyped.
Require CaTTExp.Design.OverSortComponents.
Require CaTTExp.Design.OverSortPair.
Require CaTTExp.Design.OverSortDescent.
Require CaTTExp.Design.OverSortEveryType.
Require CaTTExp.Core.ArrowInverse.
Require CaTTExp.Core.PropertyEvery.
Require CaTTExp.Core.ContractEvery.
Require CaTTExp.Core.PremiseTypes.
Require CaTTExp.Core.FibDataExamples.
Require CaTTExp.Core.InvertibleLift.
Require CaTTExp.Core.CocartesianForm.
Require CaTTExp.Core.CocartesianEquiv.
Require CaTTExp.Core.FactorisationForm.
Require CaTTExp.Core.InvertibleLiftEquiv.
Require CaTTExp.Core.GroupoidFibrations.
Require CaTTExp.Core.TopGroupoid.
Require CaTTExp.Core.FramesNat.
Require CaTTExp.Core.FramesUnit.
Require CaTTExp.Core.DescExamples.
Require CaTTExp.Core.CircleExamples.
Require CaTTExp.Core.FamilyOver.
Require CaTTExp.Core.CircleFamilies.
Require CaTTExp.Core.CircleZ.
Require CaTTExp.Core.OverIdentity.
Require CaTTExp.Core.Retraction.
Require CaTTExp.Core.PullLifts.
Require CaTTExp.Core.CommaMaps.
Require CaTTExp.Core.TransportBaseChange.
Require CaTTExp.Core.TransportOverBase.
Require CaTTExp.Core.TransportCells.
Require CaTTExp.Core.PointTransport.
Require CaTTExp.Core.PointLifts.
Require CaTTExp.Core.PushMaps.
Require CaTTExp.Core.FamilySections.
Require CaTTExp.Core.GluedPoints.
Require CaTTExp.Core.GluedSections.
Require CaTTExp.Core.FullyFaithful.
Require CaTTExp.Core.IntegerMorphisms.
Require CaTTExp.Core.IntegerMaps.
Require CaTTExp.Core.CellsByPoints.
Require CaTTExp.Core.CoverPoints.
Require CaTTExp.Core.CoverTotal.
Require CaTTExp.Core.CircleLoops.
Require CaTTExp.Core.BaseChangeArrow.
Require CaTTExp.Core.CircleMap.
Require CaTTExp.Core.PullLiftLoops.
Require CaTTExp.Core.PointValues.
Require CaTTExp.Core.LoopOverCover.
Require CaTTExp.Core.GluedCellOver.
Require CaTTExp.Core.CoverOverLoop.
Require CaTTExp.Core.CircleSuccessor.
Require CaTTExp.Core.CircleZero.
Require CaTTExp.Core.PullUnit.
Require CaTTExp.Core.PieceEquations.
Require CaTTExp.Core.PieceMaps.
Require CaTTExp.Core.PieceUnique.
Require CaTTExp.Core.PieceFaithful.
Require CaTTExp.Core.PieceInclusion.
Require CaTTExp.Core.PieceEndo.
Require CaTTExp.Core.PieceCells.
Require CaTTExp.Core.PieceEntries.
Require CaTTExp.Core.GluedEndo.
Require CaTTExp.Core.PushFuseAt.
Require CaTTExp.Core.CanOverBase.
Require CaTTExp.Core.UsualForms.
Require CaTTExp.Core.RestrictedCan.
Require CaTTExp.Core.GluedFamily.
Require CaTTExp.Core.PointIsLift.
Require CaTTExp.Core.DoublePull.
Require CaTTExp.Core.ComparisonInverse.
Require CaTTExp.Core.LegsAgree.
Require CaTTExp.Core.LegsOfFamily.
Require CaTTExp.Core.SectionOfCan1.
Require CaTTExp.Core.SectionOfCan2.
Require CaTTExp.Core.Universal.
Require CaTTExp.Core.MiddleGapsWords.
Require CaTTExp.Core.KernelCells.
Require CaTTExp.Core.KernelContraction.
Require CaTTExp.Core.KernelComposites.
Require CaTTExp.Core.SurfaceLinear.
Require CaTTExp.Core.FreeValue.
Require CaTTExp.Core.KernelFaithful.
Require CaTTExp.Core.Relabel.
Require CaTTExp.Core.RelabelTyping.
Require CaTTExp.Core.RenameContraction.
Require CaTTExp.Core.RenameGlobular.
Require CaTTExp.Core.RenamePlanar.
Require CaTTExp.Core.RenameRows.
Require CaTTExp.Core.RenameCoherenceRows.
Require CaTTExp.Core.RenameShapes.
Require CaTTExp.Core.RenameConeLists.
Require CaTTExp.Core.RenameSignatures.
Require CaTTExp.Core.RenameActions.
Require CaTTExp.Core.RenameStructureRows.
Require CaTTExp.Core.RenameGrades.
Require CaTTExp.Core.RenameGradedRows.
Require CaTTExp.Core.RenameKernel.
Require CaTTExp.Density.CounitUnique.
Require CaTTExp.WhiskerGray.
Require CaTTExp.Core.StructuresSubst.
Require CaTTExp.Core.StructuresPrefix.
Require CaTTExp.Core.WhiskerTyped.
Require CaTTExp.Core.MorphismTyped.
Require CaTTExp.Core.RowsTyped.
Require CaTTExp.Core.RowsTypedData.
Print Assumptions CaTTExp.Design.InvertibleCells.data_prop.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_prop.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_of_data.
Print Assumptions CaTTExp.Design.InvertibleCells.data_of_Inv.
Print Assumptions CaTTExp.Design.InvertibleCells.co_lift_full.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_comp.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_conj.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_inverse.
Print Assumptions CaTTExp.Design.InvertibleCells.supplied_inverse.
Print Assumptions CaTTExp.Design.InvertibleCells.Inv_factor.
Print Assumptions CaTTExp.Design.InvertibleCells.const_motive.
Print Assumptions CaTTExp.Design.InvertibleCells.co'_path.
Print Assumptions CaTTExp.Design.InvertibleCells.Instance.embedding.
Print Assumptions CaTTExp.Design.InvertibleCells.Instance.supplied.
Print Assumptions CaTTExp.Design.InvertibleCells.Instance.one_not_invertible.
Print Assumptions CaTTExp.Design.FibrationTests.old_form_not_a_property.
Print Assumptions CaTTExp.Design.FibrationTests.comma_component_refuses.
Print Assumptions CaTTExp.Design.FibrationTests.P_onto_arrows.
Print Assumptions CaTTExp.Design.FibrationTests.P_onto_cells.
Print Assumptions CaTTExp.Design.FibrationTests.endo_lift_refused.
Print Assumptions CaTTExp.Design.SplitFirstSets.comparison_unique.
Print Assumptions CaTTExp.Design.SplitFirstSets.comparison.
Print Assumptions CaTTExp.Design.SplitFirstSets.M_least.
Print Assumptions CaTTExp.Design.OverSortGenerators.generators_ok.
Print Assumptions CaTTExp.Design.OverSortRowsTyped.star_form_typed.
Print Assumptions CaTTExp.Design.OverSortComponents.second_component.
Print Assumptions CaTTExp.Design.OverSortPair.full_pair_context.
Print Assumptions CaTTExp.Design.OverSortDescent.restrict_ok.
Print Assumptions CaTTExp.Design.OverSortEveryType.unit_beta_typed.
Print Assumptions CaTTExp.Design.OverSortEveryType.nat_beta_typed.
Print Assumptions CaTTExp.Core.ArrowInverse.arrow_cell_inverse.
Print Assumptions CaTTExp.Core.PropertyEvery.arrow_property.
Print Assumptions CaTTExp.Core.ContractEvery.defined_same_arrow.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_induction.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_induction_at_refl.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_eqv_arrow.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_same_arrow.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_arrow_onto.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_inverse_property_every.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_arrow_cell_inverse.
Print Assumptions CaTTExp.Core.ContractEvery.kernel_inverse_property.
Print Assumptions CaTTExp.Core.PremiseTypes.kernel_premises_low.
Print Assumptions CaTTExp.Core.FibDataExamples.fib_over.
Print Assumptions CaTTExp.Core.FibDataExamples.fib_map_over.
Print Assumptions CaTTExp.Core.FibDataExamples.fib_map_ctx_unfold.
Print Assumptions CaTTExp.Core.FibDataExamples.chi_ok.
Print Assumptions CaTTExp.Core.InvertibleLift.lift_data.
Print Assumptions CaTTExp.Core.InvertibleLift.lift_maps.
Print Assumptions CaTTExp.Core.CocartesianForm.move_ok.
Print Assumptions CaTTExp.Core.CocartesianForm.move_back_ok.
Print Assumptions CaTTExp.Core.CocartesianForm.P_ok.
Print Assumptions CaTTExp.Core.CocartesianEquiv.move_invertible.
Print Assumptions CaTTExp.Core.CocartesianEquiv.chi_then_move.
Print Assumptions CaTTExp.Core.FactorisationForm.chi_gives_P.
Print Assumptions CaTTExp.Core.FactorisationForm.P_gives_chi.
Print Assumptions CaTTExp.Core.InvertibleLiftEquiv.invertible_lift.
Print Assumptions CaTTExp.Core.GroupoidFibrations.every_cell_invertible.
Print Assumptions CaTTExp.Core.GroupoidFibrations.groupoid_fibration.
Print Assumptions CaTTExp.Core.TopGroupoid.top_groupoid.
Print Assumptions CaTTExp.Core.TopGroupoid.every_object.
Print Assumptions CaTTExp.Core.FramesNat.nat_frame_typed.
Print Assumptions CaTTExp.Core.FramesNat.natb_row.
Print Assumptions CaTTExp.Core.FramesUnit.unit_frame_derived.
Print Assumptions CaTTExp.Core.FramesUnit.unframed_beta.
Print Assumptions CaTTExp.Core.DescExamples.desc_rows_ok.
Print Assumptions CaTTExp.Core.DescExamples.part_at.
Print Assumptions CaTTExp.Core.DescExamples.desc_unfold.
Print Assumptions CaTTExp.Core.CircleExamples.circle_part.
Print Assumptions CaTTExp.Core.FamilyOver.h_inverse_ok.
Print Assumptions CaTTExp.Core.CircleFamilies.hA_inverse.
Print Assumptions CaTTExp.Core.CircleZ.family.
Print Assumptions CaTTExp.Core.CircleZ.universal_cover.
Print Assumptions CaTTExp.Core.OverIdentity.over_identity.
Print Assumptions CaTTExp.Core.Retraction.transport_id.
Print Assumptions CaTTExp.Core.Retraction.retraction.
Print Assumptions CaTTExp.Core.PullLifts.pull_fuse.
Print Assumptions CaTTExp.Core.PullLifts.pull_fuse_at.
Print Assumptions CaTTExp.Core.PullLifts.pull_agree.
Print Assumptions CaTTExp.Core.CommaMaps.comma_fuse_ok.
Print Assumptions CaTTExp.Core.TransportBaseChange.base_change_ok.
Print Assumptions CaTTExp.Core.TransportOverBase.over_base_change_ok.
Print Assumptions CaTTExp.Core.TransportCells.over_cell_ok.
Print Assumptions CaTTExp.Core.TransportCells.over_kappa_ok.
Print Assumptions CaTTExp.Core.PointTransport.transport_natural.
Print Assumptions CaTTExp.Core.PointTransport.square.
Print Assumptions CaTTExp.Core.PointLifts.point_agree.
Print Assumptions CaTTExp.Core.PointLifts.point_fuse.
Print Assumptions CaTTExp.Core.PointLifts.point_fuse_at.
Print Assumptions CaTTExp.Core.PushMaps.push_fuse.
Print Assumptions CaTTExp.Core.PushMaps.push_section.
Print Assumptions CaTTExp.Core.FamilySections.section_return.
Print Assumptions CaTTExp.Core.FamilySections.section_of.
Print Assumptions CaTTExp.Core.GluedPoints.lifts_ok.
Print Assumptions CaTTExp.Core.GluedPoints.rKK_ok.
Print Assumptions CaTTExp.Core.GluedSections.glued_section.
Print Assumptions CaTTExp.Core.FullyFaithful.nb_ok.
Print Assumptions CaTTExp.Core.FullyFaithful.full_one.
Print Assumptions CaTTExp.Core.FullyFaithful.full.
Print Assumptions CaTTExp.Core.FullyFaithful.full_at.
Print Assumptions CaTTExp.Core.IntegerMorphisms.cells_usual.
Print Assumptions CaTTExp.Core.IntegerMorphisms.fused.
Print Assumptions CaTTExp.Core.IntegerMorphisms.fused_suc.
Print Assumptions CaTTExp.Core.IntegerMorphisms.mor_fused.
Print Assumptions CaTTExp.Core.IntegerMorphisms.mor_suc.
Print Assumptions CaTTExp.Core.IntegerMaps.integers_same.
Print Assumptions CaTTExp.Core.IntegerMaps.integers_same_suc.
Print Assumptions CaTTExp.Core.CellsByPoints.two_ok.
Print Assumptions CaTTExp.Core.CellsByPoints.cells_by_points.
Print Assumptions CaTTExp.Core.CoverPoints.at_points.
Print Assumptions CaTTExp.Core.CoverPoints.usQ_ok.
Print Assumptions CaTTExp.Core.CoverPoints.KKq_ok.
Print Assumptions CaTTExp.Core.CoverTotal.total_is_point.
Print Assumptions CaTTExp.Core.CircleLoops.loops_of_the_circle.
Print Assumptions CaTTExp.Core.BaseChangeArrow.base_change_arrow.
Print Assumptions CaTTExp.Core.BaseChangeArrow.lift_then_map.
Print Assumptions CaTTExp.Core.CircleMap.gmap_is.
Print Assumptions CaTTExp.Core.PullLiftLoops.suc_then_lift.
Print Assumptions CaTTExp.Core.PointValues.value_at_point.
Print Assumptions CaTTExp.Core.LoopOverCover.cover_over_loop.
Print Assumptions CaTTExp.Core.GluedCellOver.glued_cell_over.
Print Assumptions CaTTExp.Core.CoverOverLoop.cover_args.
Print Assumptions CaTTExp.Core.CircleSuccessor.successor_goes_round.
Print Assumptions CaTTExp.Core.CircleZero.zero_is_constant.
Print Assumptions CaTTExp.Core.PullUnit.unit_args.
Print Assumptions CaTTExp.Core.PullUnit.unit_value.
Print Assumptions CaTTExp.Core.PieceEquations.same_in_piece_at.
Print Assumptions CaTTExp.Core.PieceMaps.WA_ok.
Print Assumptions CaTTExp.Core.PieceMaps.WB_ok.
Print Assumptions CaTTExp.Core.PieceMaps.WD_ok.
Print Assumptions CaTTExp.Core.PieceMaps.Dcn_ok.
Print Assumptions CaTTExp.Core.PieceUnique.unique_eta.
Print Assumptions CaTTExp.Core.PieceFaithful.unique_in_piece.
Print Assumptions CaTTExp.Core.PieceInclusion.inclusion_value.
Print Assumptions CaTTExp.Core.PieceEndo.endo_cell_at.
Print Assumptions CaTTExp.Core.PieceCells.cells_over_E.
Print Assumptions CaTTExp.Core.PieceEntries.o18.
Print Assumptions CaTTExp.Core.GluedEndo.endo_is_one.
Print Assumptions CaTTExp.Core.PushFuseAt.push_fuse_at.
Print Assumptions CaTTExp.Core.CanOverBase.can_over_base.
Print Assumptions CaTTExp.Core.CanOverBase.can_over_base_at.
Print Assumptions CaTTExp.Core.UsualForms.lift_condition.
Print Assumptions CaTTExp.Core.UsualForms.same_cell_l.
Print Assumptions CaTTExp.Core.UsualForms.same_cell_r.
Print Assumptions CaTTExp.Core.RestrictedCan.ika_ok.
Print Assumptions CaTTExp.Core.GluedFamily.over_E_is_one.
Print Assumptions CaTTExp.Core.GluedFamily.section_is_inverse.
Print Assumptions CaTTExp.Core.PointIsLift.same_components.
Print Assumptions CaTTExp.Core.DoublePull.same_over_base.
Print Assumptions CaTTExp.Core.DoublePull.round_trip.
Print Assumptions CaTTExp.Core.ComparisonInverse.comparison_round.
Print Assumptions CaTTExp.Core.ComparisonInverse.comparison_back.
Print Assumptions CaTTExp.Core.LegsAgree.zpf_ok.
Print Assumptions CaTTExp.Core.LegsAgree.ypB_ok.
Print Assumptions CaTTExp.Core.LegsAgree.ypC_ok.
Print Assumptions CaTTExp.Core.LegsAgree.gvt_ok.
Print Assumptions CaTTExp.Core.LegsOfFamily.vkf_ok.
Print Assumptions CaTTExp.Core.SectionOfCan1.section_G.
Print Assumptions CaTTExp.Core.SectionOfCan2.section_of_can.
Print Assumptions CaTTExp.Core.Universal.universal.
Print Assumptions CaTTExp.Core.MiddleGapsWords.yes.
Print Assumptions CaTTExp.Core.MiddleGapsWords.no_free.
Print Assumptions CaTTExp.Core.KernelCells.cell_refl.
Print Assumptions CaTTExp.Core.KernelCells.cell_induction.
Print Assumptions CaTTExp.Core.KernelCells.cell_induction_at_refl.
Print Assumptions CaTTExp.Core.KernelCells.cell_arrow.
Print Assumptions CaTTExp.Core.KernelCells.cell_eqv.
Print Assumptions CaTTExp.Core.KernelCells.cell_eqv_arrow.
Print Assumptions CaTTExp.Core.KernelCells.cell_same_arrow.
Print Assumptions CaTTExp.Core.KernelCells.cell_inverse_property_every.
Print Assumptions CaTTExp.Core.KernelCells.cell_inverse_property.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_accepts_only.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_accepts_iff.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_accepts_in_order.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_one_index.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_premise_iff.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_kappa_typed.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_chosen_iff.
Print Assumptions CaTTExp.Core.KernelContraction.kernel_runs_agree.
Print Assumptions CaTTExp.Core.KernelComposites.kernel_composite.
Print Assumptions CaTTExp.Core.KernelComposites.kernel_join.
Print Assumptions CaTTExp.Core.KernelComposites.kernel_equal_words.
Print Assumptions CaTTExp.Core.KernelComposites.kernel_read_typed.
Print Assumptions CaTTExp.Core.KernelComposites.kernel_read_equal.
Print Assumptions CaTTExp.Core.SurfaceLinear.linear_value.
Print Assumptions CaTTExp.Core.FreeValue.free_related.
Print Assumptions CaTTExp.Core.FreeValue.free_sound.
Print Assumptions CaTTExp.Core.KernelFaithful.exchange_fails.
Print Assumptions CaTTExp.Core.KernelFaithful.kernel_surface_sound.
Print Assumptions CaTTExp.Core.KernelFaithful.kernel_surface_words.
Print Assumptions CaTTExp.Core.KernelFaithful.kernel_words_iff.
Print Assumptions CaTTExp.Core.KernelFaithful.kernel_words_free.
Print Assumptions CaTTExp.Core.Relabel.relabel_substitution.
Print Assumptions CaTTExp.Core.Relabel.relabel_eqb.
Print Assumptions CaTTExp.Core.Relabel.plain_relabel.
Print Assumptions CaTTExp.Core.Relabel.relabel_comp.
Print Assumptions CaTTExp.Core.Relabel.relabel_id.
Print Assumptions CaTTExp.Core.RelabelTyping.relabel_tm_ok.
Print Assumptions CaTTExp.Core.RenameContraction.full_contraction_relabel.
Print Assumptions CaTTExp.Core.RenameContraction.arrow_of_relabel.
Print Assumptions CaTTExp.Core.RenameGlobular.globular_accept_relabel.
Print Assumptions CaTTExp.Core.RenameGlobular.classic_relabel.
Print Assumptions CaTTExp.Core.RenamePlanar.kernel_accept_relabel.
Print Assumptions CaTTExp.Core.RenameRows.multimap_row_relabel.
Print Assumptions CaTTExp.Core.RenameRows.product_row_relabel.
Print Assumptions CaTTExp.Core.RenameRows.descent_row_relabel.
Print Assumptions CaTTExp.Core.RenameRows.fill_row_relabel.
Print Assumptions CaTTExp.Core.RenameRows.image_row_relabel.
Print Assumptions CaTTExp.Core.RenameCoherenceRows.coherence_row_relabel.
Print Assumptions CaTTExp.Core.RenameShapes.shape_row_relabel.
Print Assumptions CaTTExp.Core.RenameConeLists.cone_list_row_relabel.
Print Assumptions CaTTExp.Core.RenameSignatures.nested_sig_relabel.
Print Assumptions CaTTExp.Core.RenameSignatures.param_open_relabel.
Print Assumptions CaTTExp.Core.RenameSignatures.signature_relabel_from.
Print Assumptions CaTTExp.Core.RenameSignatures.any_signature_relabel.
Print Assumptions CaTTExp.Core.RenameActions.whisk_relabel.
Print Assumptions CaTTExp.Core.RenameActions.ctype_relabel.
Print Assumptions CaTTExp.Core.RenameActions.comp_ty_relabel.
Print Assumptions CaTTExp.Core.RenameStructureRows.st_rows_relabel.
Print Assumptions CaTTExp.Core.RenameGrades.datum_relabel.
Print Assumptions CaTTExp.Core.RenameGrades.data_ok_relabel.
Print Assumptions CaTTExp.Core.RenameGradedRows.grpd_rows_relabel.
Print Assumptions CaTTExp.Core.RenameKernel.rows_rename.
Print Assumptions CaTTExp.Core.RenameKernel.ctx_renames.
Print Assumptions CaTTExp.Core.RenameKernel.ty_renames.
Print Assumptions CaTTExp.Core.RenameKernel.tm_renames.
Print Assumptions CaTTExp.Core.RenameKernel.sub_renames.
Print Assumptions CaTTExp.Density.CounitUnique.counit_unique.
Print Assumptions CaTTExp.WhiskerGray.whisker_side.
Print Assumptions CaTTExp.WhiskerGray.whisker_top.
Print Assumptions CaTTExp.WhiskerGray.wd_pasting.
Print Assumptions CaTTExp.Core.StructuresSubst.comp_ty_subst.
Print Assumptions CaTTExp.Core.StructuresSubst.comp_ty_scope.
Print Assumptions CaTTExp.Core.StructuresPrefix.comp_ty_prefix.
Print Assumptions CaTTExp.Core.WhiskerTyped.whiskN_typed.
Print Assumptions CaTTExp.Core.MorphismTyped.nat_facts.
Print Assumptions CaTTExp.Core.MorphismTyped.direct_all.
Print Assumptions CaTTExp.Core.RowsTyped.kernel_nat_typed.
Print Assumptions CaTTExp.Core.RowsTyped.kernel_form_typed.
Print Assumptions CaTTExp.Core.RowsTyped.kernel_unit_typed.
Print Assumptions CaTTExp.Core.RowsTypedData.kernel_data_typed.
Print Assumptions CaTTExp.Core.RowsTypedData.all_rows.
