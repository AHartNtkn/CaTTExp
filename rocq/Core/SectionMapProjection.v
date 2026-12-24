(* Specialize section reconstruction and its projection to an arbitrary
   map with a given triangle over the test map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.ExtensionSections Core.ExtensionSectionMaps Core.PointMorphisms.
From CaTTExp Require Import Core.SectionConeReconstruction Core.SectionReconstructionProjection Core.SectionLegReadings.
Import ListNotations.
Module Rec := SectionConeReconstruction.
Module Proj := SectionReconstructionProjection.
Module Tests := ExtensionSectionMaps.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_map_context.
Local Abbreviation W := (v 5).
Local Abbreviation B := (v 0).
Local Abbreviation J := extension_sections_object.
Local Definition h := v 7.
Local Definition p := mp J B extension_sections_projection.
Local Definition l := subst_tm extension_sections_lift (subs (Rec.src ++ [section_action_evaluation; section_action_triangle])).
Local Definition raw_path := eqn W J h l section_reconstruction_path.
Local Definition raw_triangle := eqn W B (v 6) (comp W J h B (tm p))
  (subst_tm (pf Proj.usual) section_cone_partial).
Local Definition test_triangle := Tests.test_comparison.
Local Definition lift_triangle := eqn W B (v 6) (comp W J l B (tm p))
  (subst_tm extension_sections_lift_over_base (subs (Rec.src ++ [section_action_evaluation; section_action_triangle]))).

Module Normalize.
Local Definition H : Ty K := ob 0 1.
Local Definition e := mp (v 0) (v 1) (v 2).
Local Definition id_e := tm (cmp (id_ (v 0)) e).
Local Definition hold := eqn (v 0) (v 1) (v 4) id_e (v 5).
Local Definition triangle := eqn (v 0) (v 1) (tm e) (v 3) (v 6).
Local Definition con := thn cell hold (thn cell (one_l cell e) triangle).
Local Definition expected := path cell (turn cell (one_l cell e)) [turn cell hold; con].
Definition context := ctx_of [star; star; H; H; H; eq_ty hold; eq_ty triangle].
Definition motive := eqv (eq_ty triangle) (pf expected) (pf triangle).
Definition comparison := coh_ cell context motive (ids 7).
Lemma comparison_ok : ok_tm K bare_kernel context comparison motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Normalize.
Local Definition normalize_args :=
  subs [W; B; v 6; rhs test_triangle; Rec.raw_w_nat; Rec.raw_w_unchanged; pf test_triangle].
Local Lemma normalize_args_ok : ok_sub K bare_kernel G normalize_args Normalize.context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition test_comparison := subst_tm Normalize.comparison normalize_args.
Local Lemma test_comparison_ok :
  ok_tm K bare_kernel G test_comparison (eqv (eq_ty test_triangle) (pf raw_triangle) (pf test_triangle)).
Proof. exact (tm_subst K bare_kernel _ _ _ normalize_args_ok eq_refl _ _ Normalize.comparison_ok). Qed.

Local Definition read_lift_triangle := eqn W B (v 6) (comp W J l B (tm p))
  (subst_tm (pf Proj.canonical) section_cone_partial).
Local Definition lift_agreement :=
  subst_tm section_lift_leg_agreement (subs (Rec.src ++ [section_action_evaluation; section_action_triangle])).
Local Definition lift_agreement_inverse :=
  let H := ob 0 1 in let T := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; T; T; eqv T (v 4) (v 5)] T (v 5) (v 4)
    [W; B; lhs lift_triangle; rhs lift_triangle; pf lift_triangle; pf read_lift_triangle; lift_agreement].

Section Direction.
Variable reverse : bool.
Local Definition oriented x := if reverse then turn cell x else x.
Local Definition join x y := if reverse then thn cell (turn cell y) x else thn cell (turn cell x) y.
Local Definition projected := post_ cell (oriented raw_path) p.
Local Definition intermediate := join raw_triangle read_lift_triangle.
Local Definition halfway := join test_triangle read_lift_triangle.
Local Definition actual := join test_triangle lift_triangle.
Local Definition projection := subst_tm (section_reconstruction_projection reverse) section_reconstructed_cone.
Local Definition use_test (order : bool) x y f g w t t' b c :=
  let H := ob 0 1 in
  let a := eqn (v 0) (v 1) (v 4) (v 2) (v 5) in
  let a' := eqn (v 0) (v 1) (v 4) (v 2) (v 6) in
  let q := eqn (v 0) (v 1) (v 4) (v 3) (v 7) in
  let combine x y := if order then thn cell (turn cell y) x else thn cell (turn cell x) y in
  let l := combine a q in
  FibData.under cell
    [star; star; H; H; H; eq_ty a; eq_ty a'; eq_ty q; eqv (eq_ty a) (pf a) (pf a')]
    (eq_ty l) (pf l) (pf (combine a' q)) [x; y; f; g; w; t; t'; b; c].
Local Definition first_reading := use_test reverse W B (rhs test_triangle) (rhs lift_triangle) (v 6)
  (pf raw_triangle) (pf test_triangle) (pf read_lift_triangle) test_comparison.
Local Definition second_reading := use_test (negb reverse) W B (rhs lift_triangle) (rhs test_triangle) (v 6)
  (pf read_lift_triangle) (pf lift_triangle) (pf test_triangle) lift_agreement_inverse.
Local Definition over_test := tr2 W B (lhs actual) (rhs actual)
  (pf intermediate) (pf halfway) (pf actual) first_reading second_reading.
Definition section_map_projection :=
  tr2 W B (lhs projected) (rhs projected) (pf projected) (pf intermediate) (pf actual)
    projection over_test.
Definition section_map_projection_type := eqv (eq_ty projected) (pf projected) (pf actual).
Local Definition projection_args := subs [W; B; lhs projected; rhs projected;
  pf projected; pf intermediate; projection; pf actual; over_test].
End Direction.

Local Lemma prefix_ok reverse :
  ok_sub K bare_kernel G (subs [W; B; lhs (projected reverse); rhs (projected reverse)]) (Brep.take 4 Rec.join_rule).
Proof.
  destruct reverse.
  - change (ok_sub K bare_kernel G (subs [W; B; rhs lift_triangle; rhs test_triangle]) (Brep.take 4 Rec.join_rule)).
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - change (ok_sub K bare_kernel G (subs [W; B; rhs test_triangle; rhs lift_triangle]) (Brep.take 4 Rec.join_rule)).
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Module Congruence.
Local Definition H : Ty K := ob 0 1.
Local Definition T1 := eqv H (v 4) (v 2).
Local Definition T2 := eqv H (v 4) (v 3).
Local Definition a := eqn (v 0) (v 1) (v 4) (v 2) (v 5).
Local Definition a' := eqn (v 0) (v 1) (v 4) (v 2) (v 6).
Local Definition b := eqn (v 0) (v 1) (v 4) (v 3) (v 7).
Local Definition b' := eqn (v 0) (v 1) (v 4) (v 3) (v 8).
Definition context := ctx_of [star; star; H; H; H; T1; T1; T2; T2;
  eqv T1 (v 5) (v 6); eqv T2 (v 7) (v 8)].
Local Definition first reverse := use_test reverse (v 0) (v 1) (v 2) (v 3) (v 4)
  (v 5) (v 6) (v 7) (v 9).
Local Definition second reverse := use_test (negb reverse) (v 0) (v 1) (v 3) (v 2) (v 4)
  (v 7) (v 8) (v 6) (v 10).
Local Definition combine (reverse : bool) x y := if reverse then thn cell (turn cell y) x
  else thn cell (turn cell x) y.
Local Definition start reverse := combine reverse a b.
Local Definition middle reverse := combine reverse a' b.
Local Definition finish reverse := combine reverse a' b'.
Definition proof reverse := tr2 (v 0) (v 1) (lhs (finish reverse)) (rhs (finish reverse))
  (pf (start reverse)) (pf (middle reverse)) (pf (finish reverse)) (first reverse) (second reverse).
Definition goal reverse := eqv (eq_ty (finish reverse)) (pf (start reverse)) (pf (finish reverse)).
Lemma proof_ok reverse : ok_tm K bare_kernel context (proof reverse) (goal reverse).
Proof. destruct reverse; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
End Congruence.
Local Definition congruence_args :=
  subs [W; B; rhs test_triangle; rhs lift_triangle; v 6;
    pf raw_triangle; pf test_triangle; pf read_lift_triangle; pf lift_triangle;
    test_comparison; lift_agreement_inverse].
Local Definition inverse_context : Ctx K :=
  let H := ob 0 1 in let T := eqv H (v 2) (v 3) in
  ctx_of [star; star; H; H; T; T; eqv T (v 4) (v 5)].
Local Definition inverse_comparison :=
  let H := ob 0 1 in let T := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; T; T; eqv T (v 4) (v 5)] T (v 5) (v 4) (map v (seq 0 7)).
Local Lemma inverse_comparison_ok : ok_tm K bare_kernel inverse_context inverse_comparison
  (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma source_ok : ok_sub K bare_kernel G
  (subs (Rec.src ++ [section_action_evaluation; section_action_triangle])) extension_sections_signature.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma read_lift_ok : ok_tm K bare_kernel G (pf read_lift_triangle) (eq_ty read_lift_triangle).
Proof.
  pose proof (typed_type K bare_kernel _ _ _ extension_sections_signature_ok
    section_lift_leg_agreement_ok) as d.
  assert (typed : ok_tm K bare_kernel extension_sections_signature (pf Proj.canonical) (eq_ty Proj.canonical)).
  { inversion d; subst; assumption. }
  exact (tm_subst K bare_kernel _ _ _ source_ok eq_refl _ _ typed).
Qed.
Local Lemma lift_agreement_inverse_ok : ok_tm K bare_kernel G lift_agreement_inverse
  (eqv (eq_ty lift_triangle) (pf read_lift_triangle) (pf lift_triangle)).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [W; B; lhs lift_triangle; rhs lift_triangle; pf lift_triangle; pf read_lift_triangle; lift_agreement]) inverse_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ source_ok eq_refl _ _ section_lift_leg_agreement_ok)].
    apply ok_snoc; [|exact read_lift_ok].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ source_ok eq_refl _ _ extension_sections_lift_over_base_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ inverse_comparison_ok).
Qed.
Local Lemma congruence_args_ok : ok_sub K bare_kernel G congruence_args Congruence.context.
Proof.
  apply ok_snoc; [|exact lift_agreement_inverse_ok].
  apply ok_snoc; [|exact test_comparison_ok].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ source_ok eq_refl _ _ extension_sections_lift_over_base_ok)].
  apply ok_snoc; [|exact read_lift_ok].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma over_test_ok reverse :
  ok_tm K bare_kernel G (over_test reverse)
    (eqv (eq_ty (projected reverse)) (pf (intermediate reverse)) (pf (actual reverse))).
Proof.
  destruct reverse.
  - exact (tm_subst K bare_kernel _ _ _ congruence_args_ok eq_refl _ _ (Congruence.proof_ok true)).
  - exact (tm_subst K bare_kernel _ _ _ congruence_args_ok eq_refl _ _ (Congruence.proof_ok false)).
Qed.
Local Lemma projected_ok reverse : ok_tm K bare_kernel G (pf (projected reverse)) (eq_ty (projected reverse)).
Proof.
  let f := constr:(mp (v 1) (v 2) (v 5)) in
  let r := constr:(eqn (v 0) (v 1) (v 3) (v 4) (v 6)) in
  let q := constr:(post_ cell (oriented reverse r) f) in
  let Q := constr:(ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; eq_ty r]) in
  assert (gen : ok_tm K bare_kernel Q (pf q) (eq_ty q))
    by (destruct reverse; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
  assert (args : ok_sub K bare_kernel G (subs [W; J; B; h; l; tm p; pf raw_path]) Q).
  - apply ok_snoc; [|exact section_reconstruction_path_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - destruct reverse; exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ gen).
Qed.
Local Lemma projection_args_ok reverse : ok_sub K bare_kernel G (projection_args reverse) Rec.join_rule.
Proof.
  apply ok_snoc; [|destruct reverse; exact (over_test_ok _)].
  apply ok_snoc.
  2: { destruct reverse; [change (ok_tm K bare_kernel G (pf (actual true)) (eq_ty (actual true)))|
             change (ok_tm K bare_kernel G (pf (actual false)) (eq_ty (actual false)))];
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. }
  apply ok_snoc.
  2: { destruct reverse.
       - exact (tm_subst K bare_kernel _ _ _ Rec.reconstructed_cone_ok eq_refl _ _
           (section_reconstruction_projection_ok true)).
       - exact (tm_subst K bare_kernel _ _ _ Rec.reconstructed_cone_ok eq_refl _ _
           (section_reconstruction_projection_ok false)). }
  apply ok_snoc.
  2: { destruct reverse;
       [change (ok_tm K bare_kernel G (pf (intermediate true)) (eq_ty (intermediate true)))|
        change (ok_tm K bare_kernel G (pf (intermediate false)) (eq_ty (intermediate false)))];
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. }
  apply ok_snoc; [exact (prefix_ok reverse)|destruct reverse; exact (projected_ok _)].
Qed.
Theorem section_map_projection_ok reverse :
  ok_tm K bare_kernel G (section_map_projection reverse) (section_map_projection_type reverse).
Proof.
  destruct reverse.
  - exact (tm_subst K bare_kernel _ _ _ (projection_args_ok true) eq_refl _ _ Rec.join_proof_ok).
  - exact (tm_subst K bare_kernel _ _ _ (projection_args_ok false) eq_refl _ _ Rec.join_proof_ok).
Qed.
Print Assumptions section_map_projection_ok.
