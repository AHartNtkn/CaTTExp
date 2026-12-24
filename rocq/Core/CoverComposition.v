(* Compose covers by testing the relative image of the composite. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells
  Core.RelativeImage Core.UniverseCoverFactor Core.Structures.
From CaTTExp Require Import Core.UniverseImageSignature.
From CaTTExp Require Import Core.PullbackMonicMaps.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation x := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (x 0).
Local Abbreviation B := (x 1).
Local Abbreviation C := (x 2).
Local Definition u := mp A B (x 3).
Local Definition v := mp B C (x 4).
Local Definition f := cmp u v.
Local Definition carrier (k : map_ (K := K)) :=
  relative_image st cell (dom k) (cod_ k) (tm k).
Local Definition inclusion (k : map_ (K := K)) :=
  relative_image_projection st cell (dom k) (cod_ k) (tm k).
Local Definition comparison (k : map_ (K := K)) := eqv star (carrier k) (cod_ k).
Local Definition comparison_law (k : map_ (K := K)) t :=
  eqv (hom (carrier k) (cod_ k))
    (arrow_of cell star (carrier k) (cod_ k) t) (inclusion k).
Definition cover_composition_context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2;
    comparison u; comparison_law u (x 5);
    comparison v; comparison_law v (x 7)].

Local Abbreviation I := (carrier f).
Local Abbreviation i := (inclusion f).
Local Definition pfactor := relative_image_factor st cell A C (tm f).
Local Definition factor :=
  eqn A C (comp A I pfactor C i) (tm f)
    (relative_image_factor_comparison st cell A C (tm f)).
Local Definition diagonal := relative_image_diagonal st cell A C (tm f).
Local Definition diagonal_law := relative_image_diagonal_comparison st cell A C (tm f).

Local Definition P := pull st I C i B (tm v).
Local Definition pi := mp P I (p_up st I C i B (tm v)).
Local Definition pb := mp P B (p_down st I C i B (tm v)).
Local Definition square_P := eqn P C (comp P I (tm pi) C i) (tm (cmp pb v))
  (p_cell st I C i B (tm v)).

Local Definition restriction_args := subs [I; C; i; B; tm v; diagonal; diagonal_law].
Local Definition map_into_P := pair_ st I C i B (tm v) A pfactor (tm u) (pf factor).
Local Definition map_into_P_triangle :=
  pf (turn cell (eqn A B (tm u) (comp A P map_into_P B (tm pb))
    (pair_down st cell I C i B (tm v) A pfactor (tm u) (pf factor)))).

Local Definition first_cover_prefix :=
  subs [A; B; tm u; P; tm pb; map_into_P; map_into_P_triangle].

Local Lemma first_cover_prefix_ok :
  ok_sub K bare_kernel cover_composition_context first_cover_prefix (Brep.take 7 image_signature).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma restriction_args_ok :
  ok_sub K bare_kernel cover_composition_context restriction_args monic_base_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition first_cover_test : Sub K :=
  sub_extend (sub_extend
    (sub_extend (sub_extend first_cover_prefix
      (subst_tm monic_base_change_diagonal restriction_args))
      (subst_tm monic_base_change_comparison restriction_args)) (x 5)) (x 6).

Lemma first_cover_test_ok :
  ok_sub K bare_kernel cover_composition_context first_cover_test cover_test_context.
Proof.
  assert (scope : ctx_in monic_base_change_context = true) by (vm_compute; reflexivity).
  destruct monic_base_change_ok as [diag compares].
  pose proof (tm_subst K bare_kernel _ _ _ restriction_args_ok scope _ _ diag) as diagonal_typed.
  pose proof (tm_subst K bare_kernel _ _ _ restriction_args_ok scope _ _ compares) as compare_typed.
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact compare_typed].
  apply ok_snoc; [exact first_cover_prefix_ok|exact diagonal_typed].
Qed.

Local Definition section_of_pb := mp B P (subst_tm cover_factor_section first_cover_test).
Local Definition section_law :=
  eqn B B (tm (cmp section_of_pb pb)) (tm (id_ B))
    (subst_tm cover_factor_section_law first_cover_test).

Local Definition s0 := mp (x 0) (x 1) (x 4).
Local Definition left0 := mp (x 1) (x 2) (x 5).
Local Definition right0 := mp (x 1) (x 0) (x 6).
Local Definition i0 := mp (x 2) (x 3) (x 7).
Local Definition v0 := mp (x 0) (x 3) (x 8).
Local Definition square0 :=
  eqn (x 1) (x 3) (tm (cmp left0 i0)) (tm (cmp right0 v0)) (x 9).
Local Definition law0 :=
  eqn (x 0) (x 0) (tm (cmp s0 right0)) (tm (id_ (x 0))) (x 10).
Local Definition factor_triangle_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 1 0; ob 2 3; ob 0 3;
    eq_ty square0; eq_ty law0].
Local Definition factor_triangle :=
  path cell (assoc cell s0 left0 i0)
    [pre_ cell s0 square0; turn cell (assoc cell s0 right0 v0);
      post_ cell law0 v0; one_l cell v0].
Local Lemma factor_triangle_ok :
  ok_tm K bare_kernel factor_triangle_context (pf factor_triangle) (eq_ty factor_triangle).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition triangle_args :=
  subs [B; P; I; C; tm section_of_pb; tm pi; tm pb; i; tm v; pf square_P; pf section_law].
Local Lemma cover_factor_section_ok :
  ok_tm K bare_kernel cover_test_context cover_factor_section (ob 1 3).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition generic_pullback_context : Ctx K := ctx_of [star; star; ob 0 1; star; ob 3 1].
Local Definition generic_pullback := pull st (x 0) (x 1) (x 2) (x 3) (x 4).
Local Definition generic_left := p_up st (x 0) (x 1) (x 2) (x 3) (x 4).
Local Definition generic_right := p_down st (x 0) (x 1) (x 2) (x 3) (x 4).
Local Definition generic_cell := p_cell st (x 0) (x 1) (x 2) (x 3) (x 4).
Local Definition generic_cell_type :=
  eqv (hom generic_pullback (x 1))
    (comp generic_pullback (x 0) generic_left (x 1) (x 2))
    (comp generic_pullback (x 3) generic_right (x 1) (x 4)).
Local Lemma generic_pullback_data :
  (ok_tm K bare_kernel generic_pullback_context generic_pullback star *
   ok_tm K bare_kernel generic_pullback_context generic_left (hom generic_pullback (x 0)) *
   ok_tm K bare_kernel generic_pullback_context generic_right (hom generic_pullback (x 3)) *
   ok_tm K bare_kernel generic_pullback_context generic_cell generic_cell_type)%type.
Proof.
  repeat split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity.
Qed.

Local Definition compose_span := subs [I; C; i; B; tm v].
Local Lemma compose_span_ok :
  ok_sub K bare_kernel cover_composition_context compose_span generic_pullback_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma composite_image_data :
  ok_sub K bare_kernel cover_composition_context
    (compose (gen_sub st true 3 (relative_image_index st cell) image_signature) (subs [A; C; tm f]))
    image_signature.
Proof.
  apply image_generators_at.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma triangle_args_ok :
  ok_sub K bare_kernel cover_composition_context triangle_args factor_triangle_context.
Proof.
  pose proof (fst (checks_sound K bare_kernel 60 _ _ _ cover_factor_checked)) as formed.
  pose proof (tm_subst K bare_kernel _ _ _ first_cover_test_ok (ctx_scope K bare_kernel _ formed)
    _ _ cover_factor_section_ok) as section_typed.
  assert (scope : ctx_in generic_pullback_context = true) by (vm_compute; reflexivity).
  destruct generic_pullback_data as [[[carrier_typed left_typed] right_typed] cell_typed].
  pose proof (tm_subst K bare_kernel _ _ _ compose_span_ok scope _ _ carrier_typed) as dP.
  pose proof (tm_subst K bare_kernel _ _ _ compose_span_ok scope _ _ left_typed) as dleft.
  pose proof (tm_subst K bare_kernel _ _ _ compose_span_ok scope _ _ right_typed) as dright.
  pose proof (tm_subst K bare_kernel _ _ _ compose_span_ok scope _ _ cell_typed) as dsquare.
  apply ok_snoc; [|exact (cover_factor_section_law_at _ _ first_cover_test_ok)].
  apply ok_snoc; [|exact dsquare].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ composite_image_data
    (ctx_scope K bare_kernel _ image_signature_ok) 4 _ eq_refl)].
  apply ok_snoc; [|exact dright].
  apply ok_snoc; [|exact dleft].
  apply ok_snoc; [|exact section_typed].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ composite_image_data
    (ctx_scope K bare_kernel _ image_signature_ok) 3 _ eq_refl)].
  apply ok_snoc; [|exact dP].
  apply ok_snoc; [constructor|now apply ok_var].
Qed.

Local Definition second_cover_prefix :=
  subs [B; C; tm v; I; i; tm (cmp section_of_pb pi)].

Definition second_cover_test : Sub K :=
  sub_extend (sub_extend (sub_extend (sub_extend
    (sub_extend second_cover_prefix (subst_tm (pf factor_triangle) triangle_args))
    diagonal) diagonal_law) (x 7)) (x 8).

Definition cover_composition := subst_tm cover_factor_inverse second_cover_test.
Definition cover_composition_arrow := subst_tm cover_factor_inverse_arrow second_cover_test.

Lemma second_cover_test_ok :
  ok_sub K bare_kernel cover_composition_context second_cover_test cover_test_context.
Proof.
  assert (triangle_scope : ctx_in factor_triangle_context = true) by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ triangle_args_ok triangle_scope _ _ factor_triangle_ok)
    as triangle_typed.
  assert (factor_typed : ok_tm K bare_kernel cover_composition_context
    (tm (cmp section_of_pb pi)) (hom B I)).
  { assert (scope : ctx_in factor_triangle_context = true) by (vm_compute; reflexivity).
    assert (typed : ok_tm K bare_kernel factor_triangle_context
      (tm (cmp s0 left0)) (ob 0 2)).
    { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute; reflexivity. }
    exact (tm_subst K bare_kernel _ _ _ triangle_args_ok scope _ _ typed). }
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|now apply ok_var].
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as image_scope.
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ composite_image_data image_scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ composite_image_data image_scope 7 _ eq_refl)].
  apply ok_snoc; [|exact triangle_typed].
  apply ok_snoc; [|exact factor_typed].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute; reflexivity.
Qed.

Theorem cover_composition_ok :
  (ok_tm K bare_kernel cover_composition_context cover_composition (comparison f) *
   ok_tm K bare_kernel cover_composition_context cover_composition_arrow
    (comparison_law f cover_composition))%type.
Proof. exact (cover_factor_inverse_at _ _ second_cover_test_ok). Qed.

Print Assumptions cover_composition_ok.
