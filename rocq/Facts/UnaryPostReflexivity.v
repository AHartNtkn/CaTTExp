(* Native unary postcomposition preserves reflexivity in every positive
   equality tower at the unary gap. *)
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping ContractionValueExistence EqualityPathTransport EqualityTelescopeFormation
  ConeSubstitution GenericTemplateInstantiation NamedScope NamedTermSubstitution
  PostcompositionSubstitution Presupposition ReflexivityEquality ReflexivityTemplate
  RenamingSyntax ResultTypeFormation SimultaneousWhiskDiskResultShape SourceSubstitution SubstitutionJudgment
  RelativeOnePairSubstitution.
From CaTTExp.Facts Require Import TypedIteratedEqualityCoherence TypedRenaming UnaryPostWhiskCoherence UnaryPostWhiskSyntax UnaryPostWhiskResult
  UnaryPostWhiskTemplate UnaryPostWhiskTyping WhiskScope.
Import ListNotations.
Local Opaque postc.

Local Lemma named_variable Sigma levels i A :
  levels_scope 0 levels ->
  derivable Sigma (j_ctx (tel_ctx levels)) ->
  nth_error levels i = Some A ->
  derivable Sigma (j_tm (tel_ctx levels) (lower (length levels) (var i)) (lower_ty (length levels) A)).
Proof.
  intros scope frame found.
  pose proof (scope i A found) as A_scope. cbn [Nat.add] in A_scope.
  apply nth_error_split in found as (P & Q & -> & <-).
  unfold lower. rewrite length_app. cbn [length ren tr_tm].
  replace (length P + S (length Q) - 1 - length P) with (length Q) by lia.
  rewrite reflexivity_lower_ambient by exact A_scope.
  rewrite tel_ctx_app in frame |- *. cbn [tel_ctx_from] in frame |- *.
  assert (lookup : forall n suffix acc j,
    nth_error (tel_ctx_from n suffix acc) (length suffix + j) = nth_error acc j).
  { intros n suffix. revert n. induction suffix as [|B suffix IH]; intros n acc j;
      cbn [length tel_ctx_from]; [reflexivity|].
    replace (S (length suffix) + j) with (length suffix + S j) by lia.
    now rewrite IH. }
  assert (found : nth_error (tel_ctx_from (S (length P)) Q
    (lower_ty (length P) A :: tel_ctx P)) (length Q) = Some (lower_ty (length P) A)).
  { pose proof (lookup (S (length P)) Q (lower_ty (length P) A :: tel_ctx P) 0) as at_head.
    now rewrite Nat.add_0_r in at_head. }
  exact (variable_derivable _ _ _ _ frame found).
Qed.

Local Lemma unary_post_levels_scope W X fs :
  levels_scope 0 (unary_post_generic_levels (Hom (Some ([W],X)) 1 fs)).
Proof.
  unfold unary_post_generic_levels.
  apply levels_scope_app.
  - intros [|[|[|[|i]]]] A found; cbn in found; try discriminate.
    all: inversion found; subst; cbn; repeat split; try lia. destruct i; discriminate.
  - change (levels_scope 4 (numbered_types (Hom (Some ([W],X)) 1 fs)
      (numbered_hom (Hom (Some ([W],X)) 1 fs) 4))).
    apply numbered_types_scope.
    change (scoped_ty 4 (mapT (var 0) (var 1))). cbn. repeat split; lia.
Qed.

Section Template.
Context (W X : tm) (fs : list (kind * tm * tm)).
Local Definition H := Hom (Some ([W],X)) 1 fs.
Local Definition G := unary_post_generic_hom H.
Local Definition L := unary_post_generic_levels H.
Local Definition full := L ++ [ty_of G].
Local Definition D := unary_post_generic_context H.
Local Definition width := length full.
Local Definition lower_sub i := var (width - 1 - i).
Local Definition open_hom := sub_hom lower_sub G.
Local Definition open_W := lower width (var 0).
Local Definition open_X := lower width (var 1).
Local Definition open_B := lower width (var 2).
Local Definition open_p := lower width (var 3).
Local Definition source := ty_of open_hom.
Local Definition image := term (postc (Cel open_hom (var 0)) open_B open_p).
Local Definition output := ty_of (unary_post_result_hom open_B open_p open_hom).
Local Definition first :=
  term (postc (Cel (with_face open_hom Eq (var 0) (var 0)) (reflT source (var 0))) open_B open_p).
Local Definition second := reflT output image.
Local Definition R := cell Eq 1 (cell Eq 1 output image image) first second.

Local Lemma full_scope : levels_scope 0 full.
Proof.
  unfold full. apply levels_scope_app.
  - exact (unary_post_levels_scope W X fs).
  - intros [|i] A found; [|destruct i; discriminate].
    change (Some (ty_of G) = Some A) in found. injection found as <-.
    replace (0 + length L + 0) with (length L) by lia.
    unfold L, G, H. apply unary_post_generic_type_scope.
Qed.

Local Lemma open_hom_shape :
  exists faces, open_hom = Hom (Some ([open_W],open_X)) 1 faces /\
  length faces = length fs /\
  (Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
    Forall (fun face : kind * tm * tm => fst (fst face) = Eq) faces) /\
  Forall operation_free (face_args open_hom).
Proof.
  unfold open_hom, sub_hom. cbn [base_of gap_of option_map sub_args map].
  eexists. split; [reflexivity|].
  split.
  - rewrite length_map. exact (numbered_dimension H 4).
  - split.
    + intros equalities. unfold G, unary_post_generic_hom, numbered_hom. cbn [faces].
      rewrite Forall_forall in equalities.
      apply Forall_forall. intros face member.
      apply in_map_iff in member as (q & <- & occurs).
      apply in_map_iff in occurs as ([j [[k t] u]] & <- & occurs).
      apply in_combine_r in occurs. exact (equalities (k,t,u) occurs).
    + unfold face_args. cbn [faces].
      apply Forall_forall. intros t member. apply in_flat_map in member as (q & face_member & endpoint).
      apply in_map_iff in face_member as (f & <- & occurs).
      unfold G, unary_post_generic_hom, numbered_hom in occurs.
      cbn [faces] in occurs.
      apply in_map_iff in occurs as ([j [[k x] y]] & <- & occurs).
      cbn in endpoint. destruct endpoint as [<-|[<-|[]]]; constructor.
Qed.

Local Lemma result_typed Sigma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_ty D R).
Proof.
  intros checked equalities positive.
  assert (frame : derivable Sigma (j_ctx D)).
  { unfold D,H. exact (unary_post_generic_context_typed Sigma W X 1 fs checked ltac:(lia) equalities). }
  pose proof (named_variable Sigma full) as open_var.
  assert (W_type : derivable Sigma (j_tm D open_W star))
    by exact (open_var 0 star full_scope frame eq_refl).
  assert (X_type : derivable Sigma (j_tm D open_X star))
    by exact (open_var 1 star full_scope frame eq_refl).
  assert (B_type : derivable Sigma (j_tm D open_B star))
    by exact (open_var 2 star full_scope frame eq_refl).
  assert (p_type : derivable Sigma (j_tm D open_p (mapT open_X open_B)))
    by exact (open_var 3 (mapT (var 1) (var 2)) full_scope frame eq_refl).
  assert (last : nth_error full (length L) = Some (ty_of G)).
  { unfold full. now rewrite nth_error_app2, Nat.sub_diag by lia. }
  pose proof (open_var (length L) (ty_of G) full_scope frame last) as input_type.
  change (derivable Sigma (j_tm D (lower width (var (length L))) (lower_ty width (ty_of G)))) in input_type.
  replace (lower width (var (length L))) with (var 0) in input_type.
  2: { unfold lower,width,full. rewrite length_app. cbn [length ren tr_tm]. f_equal. lia. }
  unfold lower_ty in input_type. rewrite ren_ty_as_sub, <- ty_of_substitution in input_type.
  fold lower_sub open_hom source in input_type.
  destruct open_hom_shape as (faces & shape & degree & kinds & _).
  specialize (kinds equalities).
  assert (nonempty : faces <> []) by (destruct fs, faces; try contradiction; try discriminate; cbn in degree; lia).
  assert (At : derivable Sigma (j_ty D source))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked input_type)).
  assert (refl_input : derivable Sigma (j_tm D (reflT source (var 0)) (eqT source (var 0) (var 0)))).
  { unfold source in *. rewrite shape in *.
    destruct faces as [|[[k x] y] front] using rev_ind; [contradiction|].
    change (Hom (Some ([open_W],open_X)) 1 (front ++ [(k,x,y)])) with
      (with_face (Hom (Some ([open_W],open_X)) 1 front) k x y) in *.
    apply Forall_app in kinds as [_ last_kind].
    pose proof (Forall_inv last_kind) as tag. cbn in tag. subst k.
    rewrite reflexivity_type_add_face in *.
    apply formed_higher_reflexivity_typed; assumption. }
  pose proof (unary_equality_postcomposition_typed Sigma D open_W open_X open_B 1 faces open_p
    (var 0) checked kinds nonempty W_type X_type B_type p_type) as image_t.
  assert (typed_image : derivable Sigma (j_tm D image output)).
  { unfold image,output. rewrite shape. rewrite <- (unary_post_whisk_hom (Hom (Some ([open_W],open_X)) 1 faces) (var 0) open_B open_p nonempty).
    apply image_t. now unfold source in input_type; rewrite shape in input_type. }
  assert (typed_first : derivable Sigma (j_tm D first (cell Eq 1 output image image))).
  { unfold first,image,output. rewrite shape.
    pose proof (unary_equality_postcomposition_typed Sigma D open_W open_X open_B 1
      (faces ++ [(Eq,var 0,var 0)]) open_p (reflT source (var 0)) checked) as first_t.
    assert (all_faces : Forall (fun face : kind * tm * tm => fst (fst face) = Eq)
      (faces ++ [(Eq,var 0,var 0)])) by (apply Forall_app; split; [exact kinds|repeat constructor]).
    assert (some_faces : faces ++ [(Eq,var 0,var 0)] <> []) by (destruct faces; discriminate).
    specialize (first_t all_faces some_faces W_type X_type B_type p_type).
    assert (shape_refl : eqT source (var 0) (var 0) =
      ty_of (Hom (Some ([open_W],open_X)) 1 (faces ++ [(Eq,var 0,var 0)]))).
    { unfold source. rewrite shape. change (Hom (Some ([open_W],open_X)) 1
        (faces ++ [(Eq,var 0,var 0)])) with
        (with_face (Hom (Some ([open_W],open_X)) 1 faces) Eq (var 0) (var 0)).
      rewrite reflexivity_type_add_face.
      destruct faces as [|[[k x] y] pre] using rev_ind; [contradiction|].
      change (Hom (Some ([open_W],open_X)) 1 (pre ++ [(k,x,y)])) with
        (with_face (Hom (Some ([open_W],open_X)) 1 pre) k x y).
      apply Forall_app in kinds as [_ last_kind].
      pose proof (Forall_inv last_kind) as tag. cbn in tag. subst k.
      rewrite reflexivity_type_add_face. apply (formed_higher_equality_type Sigma D).
      unfold source in At. rewrite shape in At.
      change (derivable Sigma (j_ty D (ty_of (with_face (Hom (Some ([open_W],open_X)) 1 pre) Eq x y)))) in At.
      now rewrite reflexivity_type_add_face in At. }
    specialize (first_t ltac:(now rewrite <- shape_refl)).
    cbv zeta in first_t.
    change (derivable Sigma (j_tm D
      (term (postc (Cel (with_face (Hom (Some ([open_W],open_X)) 1 faces) Eq (var 0) (var 0))
        (reflT source (var 0))) open_B open_p))
      (ty_of (hom_of (postc (Cel (with_face (Hom (Some ([open_W],open_X)) 1 faces) Eq (var 0) (var 0))
        (reflT source (var 0))) open_B open_p))))) in first_t.
    rewrite unary_post_whisk_hom, unary_post_result_type_snoc in first_t by exact some_faces.
    exact first_t. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed_first)) as comparison_type.
  assert (output_shape : exists k T u v, output = cell k 1 T u v).
  { unfold output. rewrite shape.
    destruct faces as [|[[k l] r] pre] using rev_ind; [contradiction|].
    change (Hom (Some ([open_W],open_X)) 1 (pre ++ [(k,l,r)])) with
      (with_face (Hom (Some ([open_W],open_X)) 1 pre) k l r).
    rewrite unary_post_result_type_snoc. repeat eexists. }
  assert (typed_second : derivable Sigma (j_tm D second (cell Eq 1 output image image))).
  { unfold second.
    assert (same : reflT output image = refl_at 1 output image).
    { destruct output_shape as (k & T & u & v & ->).
      unfold reflT, refl_at, last_gap.
      destruct (Named.faces (view (cell k 1 T u v))) eqn:positive_output; [|reflexivity].
      cbn [view Named.faces] in positive_output. destruct (Named.faces (view T)); discriminate. }
    rewrite same. exact (refl_at_typed Sigma D 1 output image image comparison_type). }
  unfold R. apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity].
Qed.
End Template.

Section Instance.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (t : tm).
Local Definition input := Hom (Some ([W],X)) 1 fs.
Local Definition levels := unary_post_generic_levels input ++ [ty_of (unary_post_generic_hom input)].
Local Definition args := [W;X;B;p] ++ face_args input ++ [t].
Local Definition instance := template_level_instance args.

Local Lemma face_args_width : length (face_args input) = 2 * length fs.
Proof.
  unfold input, face_args. cbn [faces].
  induction fs as [|[[k l] r] tail IH]; cbn [flat_map app length] in *; lia.
Qed.

Local Lemma template_width : length args = length levels.
Proof.
  unfold args, levels. rewrite !length_app, face_args_width. unfold input. rewrite unary_post_generic_levels_length.
  now cbn [input dim faces length].
Qed.

Local Lemma generic_substitution Sigma Gamma :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma t (ty_of input)) ->
  definitions_ok Sigma ->
  derivable Sigma (j_args Gamma (rev args) (tel_ctx levels)) /\
  sub_hom instance (unary_post_generic_hom input) = input.
Proof.
  intros Wt Xt Bt pt tt checked.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) as formed.
  destruct (unary_post_generic_arguments_typed Sigma Gamma W X B 1 fs p Wt Xt Bt pt formed)
    as [arguments instance_type].
  fold input in arguments, instance_type.
  assert (argument_order : rev args = t :: unary_post_generic_arguments W X B p input).
  { unfold args, unary_post_generic_arguments. rewrite app_assoc, rev_app_distr. reflexivity. }
  split.
  - rewrite argument_order. unfold levels. rewrite tel_ctx_app.
    apply arguments_ext_iff. split; [exact arguments|].
    change (derivable Sigma (j_tm Gamma t ((unary_post_generic_type input)[^ unary_post_generic_arguments W X B p input]))).
    now rewrite instance_type.
  - assert (same : ty_of (sub_hom instance (unary_post_generic_hom input)) = ty_of input).
    { unfold instance. rewrite ty_of_substitution, <- template_lower_instance, template_width.
      unfold levels. rewrite length_app. cbn [length]. rewrite reflexivity_lower_ambient
        by (unfold input; apply unary_post_generic_type_scope).
      rewrite argument_order.
      change ((wk_ty (length [t]) (unary_post_generic_type input))
        [^ [t] ++ unary_post_generic_arguments W X B p input] = ty_of input).
      now rewrite reflexivity_substitute_outer. }
    pose proof (template_view_hom (sub_hom instance (unary_post_generic_hom input))) as shape.
    change (gap_of (sub_hom instance (unary_post_generic_hom input))) with (gap_of input) in shape.
    now rewrite same, template_view_hom in shape.
Qed.

Local Lemma generic_atom_action i u :
  nth_error args i = Some u ->
  sub (at_ (rev args)) (lower (length levels) (var i)) = u.
Proof.
  intro found. unfold lower.
  change (at_ (rev args) (length levels - 1 - i) = u).
  rewrite <- template_width. now apply template_level_argument.
Qed.

Local Lemma generic_hom_at Sigma Gamma :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma t (ty_of input)) ->
  definitions_ok Sigma ->
  sub_hom (at_ (rev args)) (open_hom W X fs) = input.
Proof.
  intros Wt Xt Bt pt tt checked.
  pose proof (Logic.proj2 (generic_substitution Sigma Gamma Wt Xt Bt pt tt checked)) as recovered.
  unfold open_hom, lower_sub, width, full, L, G, H.
  rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ instance).
  - exact recovered.
  - intro i. unfold instance, template_level_instance. rewrite template_width. reflexivity.
Qed.

Local Lemma generic_result_instance Sigma Gamma :
  definitions_ok Sigma ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma t (ty_of input)) ->
  let image := term (postc (Cel input t) B p) in
  let output := ty_of (unary_post_result_hom B p input) in
  (R W X fs)[^ rev args] =
  cell Eq 1 (cell Eq 1 output image image)
    (term (postc (Cel (with_face input Eq t t) (reflT (ty_of input) t)) B p))
    (reflT output image).
Proof.
  intros checked positive Wt Xt Bt pt tt target target_type.
  assert (Bt0 : sub (at_ (rev args)) (open_B W X fs) = B) by now apply (generic_atom_action 2).
  assert (pt0 : sub (at_ (rev args)) (open_p W X fs) = p) by now apply (generic_atom_action 3).
  assert (t0 : sub (at_ (rev args)) (var 0) = t).
  { unfold args. rewrite app_assoc, rev_app_distr. reflexivity. }
  assert (input0 := generic_hom_at Sigma Gamma Wt Xt Bt pt tt checked).
  unfold R.
  change (sub_ty (at_ (rev args)) (cell Eq 1 (cell Eq 1 (output W X fs) (image W X fs) (image W X fs)) (first W X fs) (second W X fs))) with
    (cell Eq 1 (sub_ty (at_ (rev args)) (cell Eq 1 (output W X fs) (image W X fs) (image W X fs)))
      (sub (at_ (rev args)) (first W X fs)) (sub (at_ (rev args)) (second W X fs))).
  unfold second, first, output, image, source, target, target_type in *.
  rewrite !subst_reflT.
  change (sub_ty (at_ (rev args)) (cell Eq 1
    (ty_of (unary_post_result_hom (open_B W X fs) (open_p W X fs) (open_hom W X fs))) ?u ?v))
    with (cell Eq 1 (sub_ty (at_ (rev args))
      (ty_of (unary_post_result_hom (open_B W X fs) (open_p W X fs) (open_hom W X fs))))
      (sub (at_ (rev args)) u) (sub (at_ (rev args)) v)).
  rewrite <- !ty_of_substitution.
  assert (positive_open : faces (open_hom W X fs) <> []).
  { destruct (open_hom_shape W X fs) as (faces & -> & same & _ & _).
    destruct fs, faces; try contradiction; discriminate. }
  rewrite !unary_post_result_hom_substitution by (exact positive_open || discriminate).
  repeat change (sub (at_ (rev args)) (term ?c)) with (term (sub_cel (at_ (rev args)) c)).
  rewrite !postc_substitution by discriminate.
  now rewrite subst_hom_with_face, subst_reflT, <- ty_of_substitution, !Bt0, !pt0, !input0, !t0.
Qed.
End Instance.

Local Lemma unary_post_term_free W X B p g fs t :
  operation_free W -> operation_free X -> operation_free B -> operation_free p ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) ->
  operation_free t ->
  operation_free (term (postc (Cel (Hom (Some ([W],X)) g fs) t) B p)).
Proof.
  intros free_W free_X free_B free_p free_faces free_t.
  destruct fs as [|first more].
  - Local Transparent postc. cbv [postc whisk whisk_ trivial dim hom_of term faces length Nat.add
      left_ins right_ins base_of output inputs repeat app flat_ins plug_obs plug_maps
      plug_ob_args plug_map_args gencoh]. apply free_coh.
    + repeat constructor.
    + repeat constructor.
    + repeat constructor; assumption.
  - assert (positive : faces (Hom (Some ([W],X)) g (first :: more)) <> []) by discriminate.
    rewrite unary_post_whisk_term by exact positive.
    unfold gencoh. apply free_coh.
    + exact (UnaryPostWhiskCoherence.unary_post_context_free W X g (first :: more)).
    + unfold lower_ty. apply operation_free_type_renaming.
      exact (UnaryPostWhiskCoherence.unary_post_domain_free W X g (first :: more)).
    + apply Forall_rev. rewrite !Forall_app.
      repeat split; try exact free_faces; repeat constructor; assumption.
Qed.
Local Opaque postc.

Local Lemma unary_input_type_free W X g fs :
  operation_free W -> operation_free X ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) ->
  operation_free_ty (ty_of (Hom (Some ([W],X)) g fs)).
Proof.
  intros free_W free_X. induction fs as [|[[k x] y] fs IH] using rev_ind; intro free_faces.
  - repeat constructor; assumption.
  - unfold face_args in free_faces. cbn [faces] in free_faces.
    rewrite flat_map_app, Forall_app in free_faces.
    destruct free_faces as [prefix pair].
    change (Hom (Some ([W],X)) g (fs ++ [(k,x,y)])) with
      (with_face (Hom (Some ([W],X)) g fs) k x y).
    rewrite reflexivity_type_add_face.
    apply free_cell; [exact (IH prefix)|exact (Forall_inv pair)|exact (Forall_inv (Forall_inv_tail pair))].
Qed.

Local Lemma unary_post_type_free W X B p g fs :
  operation_free W -> operation_free X -> operation_free B -> operation_free p ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) ->
  operation_free_ty (ty_of (unary_post_result_hom B p (Hom (Some ([W],X)) g fs))).
Proof.
  intros free_W free_X free_B free_p.
  induction fs as [|[[k x] y] fs IH] using rev_ind; intro free_faces.
  - repeat constructor; assumption.
  - unfold face_args in free_faces. cbn [faces] in free_faces.
    rewrite flat_map_app, Forall_app in free_faces.
    destruct free_faces as [prefix pair].
    change (Hom (Some ([W],X)) g (fs ++ [(k,x,y)])) with
      (with_face (Hom (Some ([W],X)) g fs) k x y).
    rewrite unary_post_result_type_snoc.
    apply free_cell; [exact (IH prefix)| |].
    + exact (unary_post_term_free W X B p g fs x free_W free_X free_B free_p prefix (Forall_inv pair)).
    + exact (unary_post_term_free W X B p g fs y free_W free_X free_B free_p prefix (Forall_inv (Forall_inv_tail pair))).
Qed.

Local Lemma generic_result_free W X fs :
  operation_free_ty (R W X fs).
Proof.
  destruct (open_hom_shape W X fs) as (faces & form & _ & _ & free_faces).
  assert (Wt : operation_free (open_W W X fs)) by constructor.
  assert (Xt : operation_free (open_X W X fs)) by constructor.
  assert (Bt : operation_free (open_B W X fs)) by constructor.
  assert (pt : operation_free (open_p W X fs)) by constructor.
  rewrite form in free_faces.
  assert (source_free : operation_free_ty (source W X fs)).
  { unfold source. rewrite form. exact (unary_input_type_free _ _ _ _ Wt Xt free_faces). }
  assert (image_free : operation_free (image W X fs)).
  { unfold image. rewrite form.
    exact (unary_post_term_free _ _ _ _ _ _ _ Wt Xt Bt pt free_faces (free_var 0)). }
  assert (output_free : operation_free_ty (output W X fs)).
  { unfold output. rewrite form. exact (unary_post_type_free _ _ _ _ _ _ Wt Xt Bt pt free_faces). }
  assert (first_free : operation_free (first W X fs)).
  { unfold first. rewrite form.
    change (with_face (Hom (Some ([open_W W X fs],open_X W X fs)) 1 faces) Eq (var 0) (var 0)) with
      (Hom (Some ([open_W W X fs],open_X W X fs)) 1 (faces ++ [(Eq,var 0,var 0)])).
    apply unary_post_term_free; try assumption.
    - unfold face_args in *. cbn [Named.faces] in *. rewrite flat_map_app, Forall_app.
      split; [exact free_faces|repeat constructor].
    - exact (ContractionValueExistence.operation_free_reflexivity _ _ _ source_free (free_var 0)). }
  assert (second_free : operation_free (second W X fs)).
  { exact (ContractionValueExistence.operation_free_reflexivity _ _ _ output_free image_free). }
  unfold R. change (operation_free_ty (cell Eq 1
    (cell Eq 1 (output W X fs) (image W X fs) (image W X fs)) (first W X fs) (second W X fs))).
  apply free_cell; [|exact first_free|exact second_free].
  exact (free_cell _ _ _ _ _ output_free image_free image_free).
Qed.

Definition unary_post_reflexivity W X B p fs t :=
  coh (D W X fs) (R W X fs) (rev (args W X B p fs t)).

Theorem unary_post_reflexivity_typed Sigma Gamma W X B p fs t :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) 1 fs in
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let image := term (postc (Cel H t) B p) in
  let output := ty_of (unary_post_result_hom B p H) in
  derivable Sigma (j_tm Gamma (unary_post_reflexivity W X B p fs t)
    (cell Eq 1 (cell Eq 1 output image image)
      (term (postc (Cel (with_face H Eq t t) (reflT (ty_of H) t)) B p))
      (reflT output image))).
Proof.
  intros checked kinds nonempty Wt Xt Bt pt H tt target target_type.
  pose proof (result_typed W X fs Sigma checked kinds nonempty) as formed.
  destruct (unary_post_generic_contraction W X 1 fs kinds) as (st & contracted & _).
  assert (coherence : coherent (D W X fs) (R W X fs)).
  { unfold R.
    apply (typed_iterated_equality_coherent Sigma _ _ _ _ _ _ _ _ st checked contracted
      (UnaryPostWhiskCoherence.unary_post_context_free W X 1 fs) formed (generic_result_free W X fs)). }
  destruct (generic_substitution W X B p fs t Sigma Gamma Wt Xt Bt pt tt checked) as [arguments _].
  unfold target, target_type, H. fold (input W X fs).
  rewrite <- (generic_result_instance W X B p fs t Sigma Gamma checked nonempty Wt Xt Bt pt tt).
  unfold unary_post_reflexivity.
  apply reflexivity_apply_coherence; [exact formed|exact coherence|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|exact arguments].
Qed.
