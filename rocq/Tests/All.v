(* The groups of tests, as an OCaml program. main.ml has the names of the groups *)
From CaTTExp.Tests Require Import Terms Structures OverStar NotionCases Refused.
From CaTTExp.Tests Require Import ContractionDomain Naturality Pasting CoherenceChecks.
From CaTTExp.Tests Require Import CutScopeProbe TwoBases CoreSliceMorphisms FamilyCellTargets.
From CaTTExp.Tests Require Import PlacesAmbientTypedProjection NestedCoreChecks.
From CaTTExp.Tests Require Import RawCoherenceChoices.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Local Definition substitution_context := [maps [v 0] (v 0); star].
Local Definition open_argument_type := maps [v 1] (v 1).
Local Definition accepted_substitutions (_ : unit) :=
  [J (j_sub substitution_context [v 0; v 1] substitution_context);
   J (j_args substitution_context [v 0] [open_argument_type])].
Local Definition refused_substitutions (_ : unit) :=
  [J (j_sub substitution_context [v 0] [open_argument_type]);
   J (j_sub substitution_context [v 0] substitution_context)].
Definition groups (_ : unit) : list (bool * (unit -> list test)) := [(true, fun _ => named tt); (true, fun _ => arrows tt ++ arrows_by_dimension tt); (true, fun _ => residuals tt); (true, fun _ => inverses tt); (true, fun _ => objects tt); (true, fun _ => structures tt);
  (true, fun _ => entries_over_star tt ++ value_maps tt ++ [J sliced_carrier_over_star_judgment] ++ core_slice_signature_tests tt ++ core_slice_projection_tests tt); (true, fun _ => cones tt); (true, fun _ => universes tt); (true, fun _ => morphisms_over_star tt); (true, fun _ => notions tt);
  (true, fun _ => map (fun s => J (j_side s)) (accepted ++ equal_points ++ earlier_values) ++ map (fun C => J (j_natural [] nat_sg C no_families)) natural_types ++ flat_map (wrap Cocart After) lies ++ theta_over ++ right_way ++ J (j_side (s_any (Sg First from_outside_ok))) :: complete_family_naturality :: cell_pulls_form_a_type :: cell_types_that true ++ identity_family_naturality tt ++ paired_motive_terms tt ++ ordinary_pullback_targets ++ displayed_source_list_tests ++ accepted_coherences tt ++ core_slice_prefix_tests tt ++
    [J canonical_projection_naturality_judgment; J ambient_projection_naturality_judgment; J live_raw_coherence_judgment]);
  (false, fun _ => map (fun s => J (j_side s)) refused ++ map (fun C => J (j_natural [] nat_sg C no_families)) unnatural_types ++ map (fun es => signature_ok (Sg First es)) does_not_lie ++ theta_not_over ++ wrong_way ++ not_fibration ++ map (fun s => J (j_side s)) (other_gap ++ uses_itself ++ outside_refused ++ no_inverse) ++ wrong_inverse ++ not_moved ++ cell_types_that false ++ missing_family_naturality ++ refused_coherences tt ++ core_slice_refusals tt);
  (true, accepted_substitutions); (false, refused_substitutions); (true, contraction_domain_tests);
  (false, wrong_inverse_gaps); (true, accepted_prefixes); (false, refused_prefixes); (true, image_and_fill_symbols);
  (true, symbol_applications); (true, accepted_family_cell_targets); (false, refused_family_cell_targets);
  (true, nested_core_acceptances); (false, nested_core_refusals)].
Definition slow_groups (_ : unit) : list (bool * (unit -> list test)) := [(true, image_and_fill_symbols); (true, fun _ => larger tt); (true, fun _ => arrow_morphisms tt);
  (true, fun _ => universe_morphisms tt);
  (true, core_slice_contractions Cocart After false); (true, core_slice_contractions Cart Before false);
  (true, core_slice_contractions Cocart After true); (true, core_slice_contractions Cart Before true)].
Set Warnings "-extraction".
Extraction "kernel.ml" groups slow_groups rule_tm default_fuel side_budget_short side_b_at natural_premises_at eqty eqtm.
