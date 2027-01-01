(* Models of the original-base level-zero signature with fixed carrier and projection. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution PostUnaryEqComparison
  Presupposition PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverSubstitution RelativeZeroOverTransport RelativeZeroSignature
  SourceSubstitution Substitution SubstitutionJudgment.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.
Local Opaque relative_zero_first_path relative_zero_second_path relative_zero_base_comparison.

Local Lemma over_type_shape W X B p a b z :
  let E := relative_zero_field_type W X B p a b z in
  let c := postc (Cel (view (wk_ty 1 E)) (var 0)) (wk 1 B) (wk 1 p) in
  eqT (ty_of (hom_of c)) (term c) (wk 1 (relative_zero_base_comparison W X B p a b z)) =
    relative_zero_over_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z) (var 0).
Proof.
  cbv zeta. unfold relative_zero_field_type. rewrite RelativeZeroSignature.wk_eqq.
  unfold relative_zero_over_type, post_unary_eq_comparison.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (fun i => var (1 + i))
    W X B p a b z true) as first.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (fun i => var (1 + i))
    W X B p a b z false) as second.
  cbv iota in first, second. rewrite <- !wk_as_sub in first, second.
  pose proof (relative_zero_base_comparison_substitution (fun i => var (1 + i))
    W X B p a b z) as comparison.
  rewrite <- !wk_as_sub in comparison.
  now rewrite first, second, comparison.
Qed.

Local Definition frame X B p :=
  let D := pull X X B p p in let d := diagonal X B p in pull_sg X X D d d.

Local Definition zero_context B :=
  let X := var 1 in let C := wk 2 B in let p := var 0 in
  let P := frame X C p in
  [relative_zero_over_type (wk 1 (gen P 0)) (var 2) (wk 1 C) (var 1) (wk 1 (gen P 1))
      (wk 1 (gen P 2)) (wk 1 (gen P 3)) (var 0);
   relative_zero_field_type (gen P 0) X C p (gen P 1) (gen P 2) (gen P 3);
   mapT (var 0) (wk 1 B); star].

Lemma relative_zero_signature_context_shape B :
  sg_ctx (entries (relative_zero_signature B)) = zero_context B.
Proof.
  unfold relative_zero_signature, RelativeZeroSignature.relative_zero_prefix, zero_context.
  cbn [entries sg_ctx part_ty declared target_of proj_of locate locate_ entry_size Nat.ltb Nat.sub fst snd map rev seq app].
  set (X := var 1). set (C := wk 2 B). set (p := var 0).
  set (P := frame X C p).
  assert (projection :
    proj_of [field (relative_zero_path_type X C p) [Some 2];proj (wk 1 B);carrier]
      (target_of (wk_ty 1 (relative_zero_path_type X C p))) = Some (var 1, wk 2 (wk 1 B))).
  { reflexivity. }
  rewrite projection.
  replace (wk 2 (wk 1 B)) with (wk 1 C) by (unfold C; rewrite !wk_add; reflexivity).
  change ([let c := postc (Cel (view (wk_ty 1
      (relative_zero_field_type (gen P 0) X C p (gen P 1) (gen P 2) (gen P 3)))) (var 0))
        (wk 1 C) (wk 1 p) in
          eqT (ty_of (hom_of c)) (term c)
            (wk 1 (relative_zero_base_comparison (gen P 0) X C p (gen P 1) (gen P 2) (gen P 3)));
     relative_zero_field_type (gen P 0) X C p (gen P 1) (gen P 2) (gen P 3);
     mapT (var 0) (wk 1 B); star] =
    [relative_zero_over_type (wk 1 (gen P 0)) (var 2) (wk 1 C) (var 1) (wk 1 (gen P 1))
        (wk 1 (gen P 2)) (wk 1 (gen P 3)) (var 0);
     relative_zero_field_type (gen P 0) X C p (gen P 1) (gen P 2) (gen P 3);
     mapT (var 0) (wk 1 B); star]).
  now rewrite over_type_shape.
Qed.

Local Lemma sub_tail_weakening (args : list tm) e t :
  sub (at_ (e :: args)) (wk 1 t) = sub (at_ args) t.
Proof.
  rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
Qed.

Local Lemma frame_substitution rho X B p i :
  sub rho (gen (frame X B p) i) =
  gen (frame (sub rho X) (sub rho B) (sub rho p)) i.
Proof. unfold frame. now rewrite subst_pull_part, pull_substitution, diagonal_substitution. Qed.

Local Lemma instantiated_first_field X B p :
  sub_ty (at_ [p;X])
    (relative_zero_field_type (gen (frame (var 1) (wk 2 B) (var 0)) 0) (var 1) (wk 2 B) (var 0)
      (gen (frame (var 1) (wk 2 B) (var 0)) 1) (gen (frame (var 1) (wk 2 B) (var 0)) 2)
      (gen (frame (var 1) (wk 2 B) (var 0)) 3)) =
  relative_zero_field_type (gen (frame X B p) 0) X B p
    (gen (frame X B p) 1) (gen (frame X B p) 2) (gen (frame X B p) 3).
Proof.
  rewrite relative_zero_field_type_substitution, !frame_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;X]).
Qed.

Local Lemma instantiated_over_field X B p h :
  let P := frame (var 1) (wk 2 B) (var 0) in
  sub_ty (at_ [h;p;X])
    (relative_zero_over_type (wk 1 (gen P 0)) (var 2) (wk 1 (wk 2 B)) (var 1) (wk 1 (gen P 1))
      (wk 1 (gen P 2)) (wk 1 (gen P 3)) (var 0)) =
  relative_zero_over_type (gen (frame X B p) 0) X B p
    (gen (frame X B p) 1) (gen (frame X B p) 2) (gen (frame X B p) 3) h.
Proof.
  cbv zeta. rewrite relative_zero_over_type_substitution, !sub_tail_weakening, !frame_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;X]).
Qed.

Theorem relative_zero_signature_arguments Sigma Gamma X B p h o :
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let P := frame X B p in let W := gen P 0 in
  let a := gen P 1 in let b := gen P 2 in let z := gen P 3 in
  derivable Sigma (j_tm Gamma h (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma o (relative_zero_over_type W X B p a b z h)) ->
  derivable Sigma (j_args Gamma [o;h;p;X] (sg_ctx (entries (relative_zero_signature B)))).
Proof.
  intros X_type p_type P W a b z field over.
  rewrite relative_zero_signature_context_shape. unfold zero_context. cbv zeta.
  repeat (apply arguments_ext_iff; split).
  - apply arguments_empty_iff. exact (term_context _ _ _ _ X_type).
  - exact X_type.
  - change (derivable Sigma (j_tm Gamma p (mapT X (sub (at_ [X]) (wk 1 B))))).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - now rewrite instantiated_first_field.
  - now rewrite instantiated_over_field.
Qed.

Theorem relative_zero_raw_to_signature Sigma Gamma X B p s equations :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X B p))) ->
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X B p) s) ->
  exists e r, derivable Sigma (j_args Gamma [r;e;p;X] (sg_ctx (entries (relative_zero_signature B)))).
Proof.
  intros checked X_type B_type p_type s_type equations_type.
  destruct (relative_zero_raw_to_fields Sigma Gamma X B p s equations checked
    X_type B_type p_type s_type equations_type) as (e & r & e_type & r_type).
  exists e, r. now apply relative_zero_signature_arguments.
Qed.

Theorem relative_zero_signature_fields Sigma Gamma X B p h o :
  derivable Sigma (j_args Gamma [o;h;p;X] (sg_ctx (entries (relative_zero_signature B)))) ->
  let P := frame X B p in let W := gen P 0 in
  let a := gen P 1 in let b := gen P 2 in let z := gen P 3 in
  derivable Sigma (j_tm Gamma h (relative_zero_field_type W X B p a b z)) /\
  derivable Sigma (j_tm Gamma o (relative_zero_over_type W X B p a b z h)).
Proof.
  cbv zeta. intro model.
  rewrite relative_zero_signature_context_shape in model.
  unfold zero_context in model. cbv zeta in model.
  apply arguments_ext_iff in model as [model over].
  apply arguments_ext_iff in model as [_ field].
  rewrite instantiated_first_field in field.
  rewrite instantiated_over_field in over.
  exact (conj field over).
Qed.

Theorem relative_zero_signature_substitution rho B :
  sub_sg rho (relative_zero_signature B) = relative_zero_signature (sub rho B).
Proof.
  unfold relative_zero_signature, RelativeZeroSignature.relative_zero_prefix.
  change
    (Sg First
      [over (sub (up_sub 3 rho) (wk 1 (relative_zero_path_base (var 1) (wk 2 B) (var 0))));
       field (sub_ty (up_sub 2 rho) (relative_zero_path_type (var 1) (wk 2 B) (var 0))) [Some 2];
       proj (sub (up_sub 1 rho) (wk 1 B)); carrier] =
     Sg First
      [over (wk 1 (relative_zero_path_base (var 1) (wk 2 (sub rho B)) (var 0)));
       field (relative_zero_path_type (var 1) (wk 2 (sub rho B)) (var 0)) [Some 2];
       proj (wk 1 (sub rho B)); carrier]).
  rewrite sub_wk_ambient.
  change (sub (up_sub 3 rho) (wk 1 (relative_zero_path_base (var 1) (wk 2 B) (var 0)))) with
    (sub (up_sub (1 + 2) rho) (wk 1 (relative_zero_path_base (var 1) (wk 2 B) (var 0)))).
  rewrite sub_wk_across.
  change (relative_zero_path_base (var 1) (wk 2 B) (var 0)) with
    (relative_zero_base_comparison (gen (frame (var 1) (wk 2 B) (var 0)) 0)
      (var 1) (wk 2 B) (var 0)
      (gen (frame (var 1) (wk 2 B) (var 0)) 1) (gen (frame (var 1) (wk 2 B) (var 0)) 2)
      (gen (frame (var 1) (wk 2 B) (var 0)) 3)).
  change (relative_zero_path_type (var 1) (wk 2 B) (var 0)) with
    (relative_zero_field_type (gen (frame (var 1) (wk 2 B) (var 0)) 0)
      (var 1) (wk 2 B) (var 0)
      (gen (frame (var 1) (wk 2 B) (var 0)) 1) (gen (frame (var 1) (wk 2 B) (var 0)) 2)
      (gen (frame (var 1) (wk 2 B) (var 0)) 3)).
  rewrite relative_zero_base_comparison_substitution, relative_zero_field_type_substitution.
  now rewrite !frame_substitution, !sub_wk_ambient.
Qed.
