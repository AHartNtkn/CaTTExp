(* Recovering the cone of an arbitrary map to the section object.
   The comparisons are written in the raw last-signature context. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.StructureNames Core.ConstantTargets Core.ExtensionSections Core.ExtensionSectionMaps Core.PointMorphisms.
From CaTTExp Require Import Core.SectionExtensionAction Core.SectionTriangleReading Core.SectionTriangleTransportCancellation.
Import ListNotations.
Module Action := SectionExtensionAction.
Module Tests := ExtensionSectionMaps.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_map_context.
Local Abbreviation E := extension_sections_signature.
Local Abbreviation J := extension_sections_object.
Local Abbreviation W := (v 5).
Local Abbreviation B := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation j := extension_sections_projection.
Local Abbreviation w := (v 6).
Local Abbreviation h := (v 7).

Local Definition src := map v (seq 0 7).
Local Definition tst := [J; j].
Local Definition first := pf (thn cell (one_l cell (mp W B w)) Tests.test_comparison).
Local Definition raw_w_identity_type := hom W B.
Local Definition raw_w_identity := tm (cmp (id_ W) (mp W B w)).
Local Definition raw_w_nat :=
  along st 5 (Brep.take 6 E) raw_w_identity_type (firstn 6 src) [J] [h] raw_w_identity.
Local Definition raw_w_unchanged :=
  constant st 5 (Brep.take 6 E) raw_w_identity_type (firstn 6 src) [J] [h] raw_w_identity.
Local Definition raw_w := pf (thn cell (eqn W B raw_w_nat raw_w_identity raw_w_unchanged)
  (eqn W B raw_w_identity (comp W J h B j) first)).
Local Definition prefix_args := subs (src ++ tst ++ [h; raw_w]).
Local Lemma prefix_args_ok : ok_sub K bare_kernel G prefix_args section_extension_action_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition section_action_map := subst_tm section_extension_action prefix_args.
Local Definition action := mp Action.source section_evaluation_domain section_action_map.
Local Definition evaluated := mp section_evaluation_domain M section_evaluation.
Definition section_action_evaluation := tm (cmp action evaluated).
Local Definition over_R := mp M R (v 4).
Local Definition domain_projection :=
  eqn section_evaluation_domain R (tm (cmp evaluated over_R))
    section_evaluation_domain_projection section_evaluation_over_domain.
Local Definition beta := eqn Action.source R Action.first
  (comp Action.source section_evaluation_domain section_action_map R section_evaluation_domain_projection)
  (subst_tm section_extension_action_projection prefix_args).
Definition section_action_triangle := pf (path cell (assoc cell action evaluated over_R)
  [pre_ cell action domain_projection; turn cell beta]).

Local Definition source_e := src ++ [section_action_evaluation].
Local Definition raw_e_identity := subst_tm Action.at_identity (ids 7).
Local Definition identity := mp Action.source Action.source raw_e_identity.
Local Definition ev := mp Action.source M section_action_evaluation.
Local Definition raw_e_center := tm (cmp identity ev).
Local Definition raw_e_unit := pf (path cell
  (post_ cell (eqn Action.source Action.source raw_e_identity
    (unit_ star Action.source) Action.beta) ev) [one_l cell ev]).
Local Definition raw_e_nat :=
  along st 5 section_extension_prefix (hom Action.source M) src tst [h; raw_w] raw_e_center.
Local Definition raw_e_unchanged :=
  constant st 5 section_extension_prefix (hom Action.source M) src tst [h; raw_w] raw_e_center.
Local Definition raw_e := pf (thn cell (eqn Action.source M raw_e_nat raw_e_center raw_e_unchanged)
  (eqn Action.source M raw_e_center section_action_evaluation raw_e_unit)).
Definition section_cone_partial :=
  subs (source_e ++ [section_action_triangle; h; raw_w; raw_e]).
Theorem section_cone_partial_ok :
  ok_sub K bare_kernel G section_cone_partial (Brep.take 12 section_cone_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Print Assumptions section_cone_partial_ok.

Module Reading := SectionTriangleReading.
Local Definition reading_args :=
  subs (source_e ++ [section_action_triangle; J; j; section_evaluation; h; raw_w; raw_e]).
Local Definition read := subst_tm section_triangle_reading reading_args.
Local Definition from_evaluation := subst_tm (pf Reading.eval_comparison) reading_args.
Local Definition assoc_leg := assoc cell action evaluated over_R.
Local Definition triangle_type :=
  let a := eqn (dom action) R (lhs assoc_leg) Action.first section_action_triangle in
  let x := eqn (dom action) R (lhs assoc_leg) (rhs assoc_leg)
    (subst_tm (pf Reading.section_raw_left) reading_args) in
  cv (dom action) R (lhs a) (rhs a) (pf a) (rhs x) (pf x) (rhs beta) (pf beta).
Local Definition whisked_triangle :=
  BU (dom action) (cod_ action) (tm action) R (lhs domain_projection)
    (rhs domain_projection) (pf domain_projection).
Local Definition raw_whisked_triangle :=
  whiskN cell [false] (dom action) (cod_ action) (tm action) R
    [(lhs domain_projection, rhs domain_projection)] (pf domain_projection).

Module Normalize.
Local Definition H : Ty K := ob 0 1.
Local Definition a := eqn (v 0) (v 1) (v 2) (v 3) (v 5).
Local Definition b := eqn (v 0) (v 1) (v 4) (v 2) (v 6).
Local Definition loop := path cell (turn cell a) [turn cell b; thn cell b a].
Local Definition unit := same cell (mp (v 0) (v 1) (v 3)).
Definition eval_cmp x y f g h s t :=
  FibData.under cell [star; star; H; H; H; eq_ty a; eq_ty b]
    (eq_ty loop) (pf loop) (pf unit) [x; y; f; g; h; s; t].
End Normalize.
Local Definition eval_cmp := Normalize.eval_cmp (dom action) M raw_e_center
  section_action_evaluation raw_e_nat raw_e_unit raw_e_unchanged.
Local Definition left_leg := eqn (dom action) R (lhs assoc_leg) (rhs assoc_leg)
  (subst_tm (pf Reading.section_raw_left) reading_args).
Local Definition normalized_leg :=
  let f := mp (v 0) (v 1) (v 3) in let k := mp (v 1) (v 2) (v 4) in
  let a := eqn (v 0) (v 1) (tm f) (tm f) (v 5) in
  let b := eqn (v 0) (v 2) (tm (cmp f k)) (v 7) (v 8) in
  let first := thn cell (post_ cell a k) b in
  FibData.under cell
    [star; star; star; ob 0 1; ob 1 2; eq_ty a; eqv (eq_ty a) (pf a) (pf (same cell f)); ob 0 2; eq_ty b]
    (eq_ty first) (pf first) (pf b)
    [dom action; M; R; section_action_evaluation; tm over_R; from_evaluation; eval_cmp;
      rhs assoc_leg; pf assoc_leg].
Local Definition triangle_normal :=
  subst_tm section_triangle_cancel (subs [dom action; R; lhs assoc_leg; rhs assoc_leg;
    rhs beta; lhs beta; pf assoc_leg; pf (pre_ cell action domain_projection); pf beta;
    pf left_leg; normalized_leg]).
Local Definition whisk_compare := WB (dom action) (cod_ action) (tm action) R
  (lhs domain_projection) (rhs domain_projection) (pf domain_projection).
Local Definition inverse_whisk_compare :=
  let H := ob 0 1 in let T := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; T; T; eqv T (v 4) (v 5)] T (v 5) (v 4)
    [dom action; R; rhs assoc_leg; rhs beta; raw_whisked_triangle; whisked_triangle; whisk_compare].
Local Definition raw_origin := subst_tm (raw_c 5 E 8) reading_args.
Local Definition joined := tr2 (dom action) R (rhs assoc_leg) (rhs beta)
  triangle_type whisked_triangle raw_whisked_triangle triangle_normal inverse_whisk_compare.
Local Definition raw_triangle := tr2 (dom action) R (rhs assoc_leg) (rhs beta)
  raw_origin triangle_type raw_whisked_triangle read joined.
Local Definition triangle_boundary := eqv (hom (dom action) R) (rhs assoc_leg) (rhs beta).
Local Lemma normal_ok : ok_tm K bare_kernel G joined
  (eqv triangle_boundary triangle_type raw_whisked_triangle).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma reading_args_ok : ok_sub K bare_kernel G reading_args section_triangle_reading_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition join_type : Ty K := eqv (ob 0 1) (v 2) (v 3).
Local Definition join_rule := ctx_of [star; star; ob 0 1; ob 0 1; join_type; join_type;
  eqv join_type (v 4) (v 5); join_type; eqv join_type (v 5) (v 7)].
Local Definition join_proof := tr2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 6) (v 8).
Local Lemma join_proof_ok : ok_tm K bare_kernel join_rule join_proof (eqv join_type (v 4) (v 7)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_args := subs [dom action; R; rhs assoc_leg; rhs beta; raw_origin;
  triangle_type; read; raw_whisked_triangle; joined].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G
  (subs [dom action; R; rhs assoc_leg; rhs beta; raw_origin; triangle_type]) (Brep.take 6 join_rule).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma join_args_ok : ok_sub K bare_kernel G join_args join_rule.
Proof.
  apply ok_snoc; [|exact normal_ok].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G raw_whisked_triangle triangle_boundary).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [exact join_prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ reading_args_ok eq_refl _ _ section_triangle_reading_ok).
Qed.
Definition section_reconstructed_cone := sub_extend section_cone_partial raw_triangle.
Local Lemma reconstructed_cone_ok : ok_sub K bare_kernel G section_reconstructed_cone section_cone_context.
Proof.
  apply ok_snoc; [exact section_cone_partial_ok|].
  exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ join_proof_ok).
Qed.
Definition section_reconstruction_path := subst_tm section_reconstruction section_reconstructed_cone.
Theorem section_reconstruction_path_ok :
  ok_tm K bare_kernel G section_reconstruction_path
    (eqv (hom W J) h (subst_tm extension_sections_lift
      (subs (src ++ [section_action_evaluation; section_action_triangle])))).
Proof. exact (tm_subst K bare_kernel _ _ _ reconstructed_cone_ok eq_refl _ _ section_reconstruction_ok). Qed.
Print Assumptions section_reconstruction_path_ok.
