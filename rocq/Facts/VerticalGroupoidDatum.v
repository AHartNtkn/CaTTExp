(* The two Inv fields on the universal cell restricted to the vertical pullback. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta DirectedCellModel DirectedLevelPost
  GroupoidEvaluation ConeSubstitution ContractionReflexivityTyping ReflexivityEquality ReflexivityTemplate
  ResultTypeFormation SimultaneousWhiskTyping SimultaneousWhiskArguments
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax VerticalCellPullback WhiskSubstitution.
Import ListNotations.

Definition vertical_pullback_cell g k X B p :=
  pre (vertical_cell_pullback g k X B p) (vertical_cell_projection g k X B p)
    (ev g (S k) X).

Definition vertical_groupoid_datum g k X B p :=
  let c := vertical_pullback_cell g k X B p in (inverse1 g c,inverse2 g c).

Local Lemma vertical_ev_shape g k X :
  hom_of (ev g (S k) X) =
  directed_level_hom g (S k) (cell_object g (S k) X) X (ends g (S k) X).
Proof.
  change (hom_of (ev g (S k) X)) with
    (view (level_ty g (S k) (cell_object g (S k) X) X (ends g (S k) X))).
  rewrite AbsolutePositiveDelta.directed_level_hom.
  apply positive_view_ty_of. unfold directed_level_hom,dim. cbn [faces].
  rewrite length_map,length_seq. lia.
Qed.

Lemma vertical_pullback_cell_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let c := vertical_pullback_cell g k X B p in
  derivable Sigma (j_ty Gamma (ty_of (hom_of c))) /\
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked gap Xt Bt pt c.
  set (W := vertical_cell_pullback g k X B p).
  set (q := vertical_cell_projection g k X B p).
  set (U := cell_object g (S k) X).
  set (H := directed_level_hom g (S k) U X (ends g (S k) X)).
  set (ps := [Some ([W],q)]).
  assert (c_shape : c = whisk ps None (Cel H (term (ev g (S k) X)))).
  { unfold c,vertical_pullback_cell,pre. fold W q ps.
    destruct (ev g (S k) X) as [h ev'] eqn:readout.
    pose proof (vertical_ev_shape g k X) as shape. rewrite readout in shape.
    change (h = H) in shape. now rewrite shape. }
  pose proof (groupoid_evaluation_typed Sigma Gamma g k X checked gap Xt) as typed.
  rewrite AbsolutePositiveDelta.directed_level_hom in typed. fold U H in typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  assert (typed_plugs : typed_input_plugs Sigma Gamma [U] ps).
  { pose proof (vertical_cell_pullback_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as Wt.
    pose proof (vertical_cell_projection_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as qt.
    exact (typed_plugs_insert Sigma Gamma U [] [W] q []
      (Forall_cons W Wt (Forall_nil _)) qt (typed_plugs_done Sigma Gamma [])). }
  rewrite c_shape.
  apply simultaneous_directed_whisk_typed; try assumption.
  now apply Forall_map, Forall_forall.
Qed.

Local Lemma vertical_pullback_cell_shape g k X B p :
  g <= 1 ->
  let c := vertical_pullback_cell g k X B p in
  exists A l r, A <> star /\
    hom_of c = view (cell To g A l r) /\ ty_of (hom_of c) = cell To g A l r.
Proof.
  intros gap c.
  set (W := vertical_cell_pullback g k X B p).
  set (ps := [Some ([W],vertical_cell_projection g k X B p)]).
  set (U := cell_object g (S k) X).
  set (pair := ends g (S k) X).
  set (H := directed_level_hom g k U X pair).
  assert (eval_hom : hom_of (ev g (S k) X) = with_face H To (fst (pair k)) (snd (pair k))).
  { rewrite vertical_ev_shape,DirectedLevelPost.directed_level_hom_snoc. reflexivity. }
  assert (post_hom : hom_of c = whisk_result_hom ps (with_face H To (fst (pair k)) (snd (pair k)))).
  { unfold c,vertical_pullback_cell,pre. fold W ps.
    destruct (ev g (S k) X) as [h ev'] eqn:readout.
    cbn [hom_of] in eval_hom. rewrite eval_hom.
    unfold H,directed_level_hom,with_face. cbn [base_of gap_of faces].
    now rewrite whisk_disk_exact. }
  set (lower := whisk_result_hom ps H).
  set (left := term (whisk ps None (Cel H (fst (pair k))))).
  set (right := term (whisk ps None (Cel H (snd (pair k))))).
  assert (gap_eq : whisk_result_gap ps H = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (positive : 0 < dim (hom_of c)).
  { rewrite post_hom,SimultaneousWhiskDiskResultShape.whisk_result_hom_dimension.
    unfold dim,with_face. cbn [faces]. rewrite length_app. cbn [length]. lia. }
  assert (ty : ty_of (hom_of c) = cell To g (ty_of lower) left right).
  { now rewrite post_hom,whisk_result_type_snoc,gap_eq. }
  assert (lower_base : base_of lower = Some ([W],X)).
  { unfold lower,whisk_result_hom,whisk_hom,H,directed_level_hom,ps.
    reflexivity. }
  exists (ty_of lower),left,right. split.
  - intro impossible. pose proof (f_equal (fun A => base_of (view A)) impossible) as empty.
    change (base_of (view (ty_of lower)) = None) in empty.
    pose proof (f_equal base_of (ReflexivityEquality.reflexivity_view_of lower)) as same.
    destruct (faces (view (ty_of lower))); cbn [set_gap base_of] in same;
      rewrite empty,lower_base in same; discriminate.
  - split; [|exact ty]. rewrite <- ty. symmetry. now apply positive_view_ty_of.
Qed.

Theorem vertical_groupoid_inverse_formed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_ty Gamma (fst (vertical_groupoid_datum g k X B p))).
Proof.
  intros checked gap Xt Bt pt.
  destruct (vertical_pullback_cell_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as [formed _].
  destruct (vertical_pullback_cell_shape g k X B p gap) as (A & l & r & nonstar & shape & ty).
  cbv zeta in formed,shape,ty. rewrite ty in formed.
  unfold vertical_groupoid_datum. cbn [fst].
  destruct (vertical_pullback_cell g k X B p) as [H z]; cbn [hom_of term] in *.
  rewrite shape. now apply directed_cell_inverse_formed.
Qed.

Theorem vertical_groupoid_comparison_formed Sigma Gamma g k X B p e :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma e (fst (vertical_groupoid_datum g k X B p))) ->
  derivable Sigma (j_ty Gamma (snd (vertical_groupoid_datum g k X B p) e)).
Proof.
  intros checked gap Xt Bt pt inverse.
  destruct (vertical_pullback_cell_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as [formed typed].
  destruct (vertical_pullback_cell_shape g k X B p gap) as (A & l & r & nonstar & shape & ty).
  cbv zeta in formed,typed,shape,ty. rewrite ty in formed,typed.
  unfold vertical_groupoid_datum in inverse |- *. cbn [fst snd] in *.
  destruct (vertical_pullback_cell g k X B p) as [H z]; cbn [hom_of term] in *.
  rewrite shape in inverse |- *. now apply directed_cell_inverse_comparison_formed.
Qed.

Lemma vertical_pullback_cell_substitution rho g k X B p :
  sub_cel rho (vertical_pullback_cell g k X B p) =
  vertical_pullback_cell g k (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold vertical_pullback_cell,pre.
  pose proof (AbsolutePositiveDelta.absolute_ev_substitution rho g (S k) X) as shifted.
  pose proof (vertical_ev_shape g k X) as shape.
  destruct (ev g (S k) X) as [H t].
  cbn [hom_of] in shape.
  rewrite whisk_no_post_substitution by now rewrite shape.
  change (sub_plugs rho [Some ([vertical_cell_pullback g k X B p],vertical_cell_projection g k X B p)]) with
    [Some ([sub rho (vertical_cell_pullback g k X B p)],sub rho (vertical_cell_projection g k X B p))].
  change (Cel (sub_hom rho H) (sub rho t)) with (sub_cel rho (Cel H t)).
  now rewrite vertical_cell_pullback_substitution,vertical_cell_projection_substitution, shifted.
Qed.

Theorem vertical_groupoid_datum_substitution rho g k X B p e :
  g <= 1 ->
  sub_ty rho (fst (vertical_groupoid_datum g k X B p)) =
    fst (vertical_groupoid_datum g k (sub rho X) (sub rho B) (sub rho p)) /\
  sub_ty rho (snd (vertical_groupoid_datum g k X B p) e) =
    snd (vertical_groupoid_datum g k (sub rho X) (sub rho B) (sub rho p)) (sub rho e).
Proof.
  intro gap.
  unfold vertical_groupoid_datum. cbn [fst snd].
  rewrite <- vertical_pullback_cell_substitution.
  destruct (vertical_pullback_cell_shape g k X B p gap) as (A & l & r & _ & shape & _).
  destruct (vertical_pullback_cell g k X B p) as [H z]; cbn [hom_of] in shape. subst H.
  apply directed_inverse_pair_substitution.
Qed.
