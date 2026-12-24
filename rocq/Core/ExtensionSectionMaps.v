(* A map to the section object pulls its universal evaluation back along a
   comma map, retaining the comparison over the tested family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Subst Core.Cells Core.Equations Core.Structures Core.StructureNames
  Core.ExtensionSections Core.CommaMaps Core.Desc Core.MonicCancellation.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation B := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation u := (v 2).
Local Abbreviation M := (v 3).
Local Abbreviation m := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation w := (v 6).
Local Abbreviation h := (v 7).
Local Definition J := extension_sections_object.
Local Definition j := mp J B extension_sections_projection.
Local Definition test_map := mp W B w.
Local Definition chosen := mp W J h.
Local Definition test_comparison := eqn W B w (tm (cmp chosen j)) (v 8).
Definition section_map_context :=
  extend (extend (extend (extend extension_sections_parameters star) (ob 5 0))
    (hom W J)) (eq_ty test_comparison).
Local Definition same_B := id_ B.
Local Definition same_R := id_ R.
Local Definition fixed := pf (thn cell (one_r cell (mp R B u)) (turn cell (one_l cell (mp R B u)))).
Local Definition comparison := pf (thn cell (one_r cell test_map) test_comparison).
Local Definition span_arguments :=
  subs [R; B; u; J; tm j; B; tm same_B; R; u; W; w; tm same_R; h; fixed; comparison].
Local Definition comma_to_evaluation :=
  subst_tm (comma_span_map (N := Empty_set)) span_arguments.
Local Definition comma_left_triangle :=
  subst_tm (comma_span_map_left (fun k : Empty_set => match k with end)) span_arguments.
Local Definition source := ext_head st true R B u W w.
Local Definition target := section_evaluation_domain.
Local Definition source_left :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [R; B; u; W; w]).
Local Definition source_leg := mp source R source_left.
Local Definition target_leg := mp target R section_evaluation_domain_projection.
Local Definition to_evaluation := mp source target comma_to_evaluation.
Local Definition shifted_left :=
  eqn source R (tm (cmp source_leg same_R)) (tm (cmp to_evaluation target_leg)) comma_left_triangle.
Local Definition evaluated := mp target M section_evaluation.
Local Definition over_R := mp M R m.
Local Definition evaluation_law := eqn target R (tm (cmp evaluated over_R)) (tm target_leg)
  section_evaluation_over_domain.

Definition section_test_evaluation := tm (cmp to_evaluation evaluated).
Definition section_test_triangle :=
  pf (path cell (assoc cell to_evaluation evaluated over_R)
    [pre_ cell to_evaluation evaluation_law; turn cell shifted_left; one_r cell source_leg]).

Theorem section_test_evaluation_ok :
  ok_tm K bare_kernel section_map_context section_test_evaluation (hom source M).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem section_test_triangle_ok :
  ok_tm K bare_kernel section_map_context section_test_triangle
    (eqv (hom source R) (comp source M section_test_evaluation R m) source_left).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions section_test_evaluation_ok.
Print Assumptions section_test_triangle_ok.

(* Compare two evaluations over the same domain through its monic leg. *)
Local Definition second_triangle := eqn W B w (tm (cmp (mp W J (v 9)) j)) (v 10).
Local Definition out := mp M R m.
Local Definition diagonal_object := pull st M R m M m.
Local Definition diagonal_left := mp diagonal_object M (p_up st M R m M m).
Local Definition diagonal_right := mp diagonal_object M (p_down st M R m M m).
Local Definition diagonal_path :=
  eqn diagonal_object M (tm diagonal_left) (tm diagonal_right) (v 11).
Local Definition diagonal_after := post_ cell diagonal_path out.

Definition section_evaluation_pair_context :=
  fold_left (@extend K) [hom W J; eq_ty second_triangle; eq_ty diagonal_path;
    eqv (eq_ty diagonal_after) (pf diagonal_after) (p_cell st M R m M m)]
    section_map_context.
Local Definition left_args : Sub K := ids 9.
Local Definition right_args := sub_extend (sub_extend (ids 7) (v 9)) (v 10).
Local Definition left_map := mp source M (subst_tm section_test_evaluation left_args).
Local Definition right_map := mp source M (subst_tm section_test_evaluation right_args).
Local Definition source_triangle e s :=
  eqn source R (tm (cmp e out)) source_left (subst_tm section_test_triangle s).
Local Definition projection_comparison :=
  thn cell (source_triangle left_map left_args) (turn cell (source_triangle right_map right_args)).
Local Definition cancel_arguments :=
  subs [M; R; m; source; tm left_map; tm right_map; pf projection_comparison; v 11; v 12].

Local Lemma cancel_arguments_ok :
  ok_sub K bare_kernel section_evaluation_pair_context cancel_arguments monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition section_evaluation_pair_path :=
  subst_tm monic_cancellation_path cancel_arguments.
Definition section_evaluation_pair_over_domain :=
  subst_tm monic_cancellation_over_base cancel_arguments.
Local Definition paired :=
  eqn source M (tm left_map) (tm right_map) section_evaluation_pair_path.
Local Definition paired_projection := post_ cell paired out.

Theorem section_evaluation_pair_ok :
  (ok_tm K bare_kernel section_evaluation_pair_context section_evaluation_pair_path (eq_ty paired) *
   ok_tm K bare_kernel section_evaluation_pair_context section_evaluation_pair_over_domain
     (eqv (eq_ty paired_projection) (pf paired_projection) (pf projection_comparison)))%type.
Proof. exact (monic_cancellation_at _ _ cancel_arguments_ok). Qed.

Print Assumptions section_evaluation_pair_ok.

(* Recover the map once its comparisons form a full cone. *)
Local Abbreviation E := extension_sections_signature.
Local Abbreviation ix := (sig_ix E).
Local Abbreviation lift := extension_sections_lift.
Local Definition motive :=
  eqv (hom W J) (v 9) lift.
Local Definition section_unit_index := d_ctx E [] (d_ty motive d_nil).
Definition section_cone_context := ucx st cell bare_same (@multimap Empty_set) false 5 ix E.
Definition section_reconstruction :=
  former (st (mk_st s_unit false 5 0)) section_unit_index
    (sub_extend (ids 13) (refl_ cell (hom W J) lift)).

Theorem section_reconstruction_ok :
  ok_tm K bare_kernel section_cone_context section_reconstruction motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions section_reconstruction_ok.
