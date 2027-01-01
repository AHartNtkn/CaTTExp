(* Unary postcomposition is independent of excess recursion fuel. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel CompositeScope EqualityLadderContraction EqualityLadderFormation PastingRenaming
  NamedScope ReflexivityEquality ReflexivityTemplate ContractionReflexivityTyping Presupposition CoherenceSound RunSound SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SubstitutionJudgment TermFormation WhiskScope.
Import ListNotations.

Local Definition unary_output B p := Some (Post [] [] B p).

Lemma unary_post_whisk_fuel_stable fuel more H t B p :
  S (dim H) < fuel -> S (dim H) < more ->
  whisk_ fuel [] (unary_output B p) (Cel H t) =
  whisk_ more [] (unary_output B p) (Cel H t).
Proof.
  revert more H t B p.
  induction fuel as [|fuel IH]; [intros; lia|].
  intros [|more] H t B p enough enough_more; [lia|].
  unfold unary_output.
  cbn [whisk_ trivial hom_of term].
  destruct (faces H) as [|[[k x] y] fs] eqn:faces_H.
  - apply whisk_no_post_fuel_stable; cbn [map_cel dim hom_of faces length]; lia.
  - cbn [plug_obs plug_maps left_ins right_ins new_out post_map length app].
    assert (prefix : forall K i s C q, dim K = dim H -> i < dim K ->
      term (whisk_ fuel [] (unary_output C q) (Cel (upto i K) s)) =
      term (whisk_ more [] (unary_output C q) (Cel (upto i K) s))).
    { intros K i s C q same inside.
      apply (f_equal term), IH; rewrite upto_dimension; lia. }
    apply (f_equal2 Cel).
    + apply ArrowFuel.whisk_hom_ext. intros i s inside. exact (prefix H i s B p eq_refl inside).
    + f_equal. f_equal.
      apply ArrowFuel.whisk_hom_ext. intros i s inside.
      apply prefix; [|exact inside].
      unfold dim, generic; cbn [faces].
      rewrite length_map, length_combine, length_seq. rewrite <- faces_H. apply Nat.min_id.
Qed.

Definition unary_post_result_hom B p H :=
  whisk_hom (fun i s => term (postc (Cel (upto i H) s) B p)) [] (Some (Post [] [] B p)) H.

Theorem unary_post_whisk_hom H t B p :
  faces H <> [] ->
  hom_of (postc (Cel H t) B p) = unary_post_result_hom B p H.
Proof.
  intros nonempty.
  unfold unary_post_result_hom, postc, whisk. cbn [hom_of].
  change (hom_of (whisk_ (S (S (dim H))) [] (unary_output B p) (Cel H t)) =
    whisk_hom (fun i s => term (postc (Cel (upto i H) s) B p)) [] (unary_output B p) H).
  unfold unary_output at 1. cbn [whisk_ trivial hom_of term].
  destruct (faces H); [contradiction|].
  cbn [plug_obs plug_maps left_ins right_ins new_out post_map length app hom_of].
  apply ArrowFuel.whisk_hom_ext. intros i s inside.
  change (term (whisk_ (S (dim H)) [] (unary_output B p) (Cel (upto i H) s)) =
    term (whisk_ (S (S (dim (upto i H)))) [] (unary_output B p) (Cel (upto i H) s))).
  apply (f_equal term), unary_post_whisk_fuel_stable; rewrite upto_dimension; lia.
Qed.

Local Definition unary_post_map_declarations k :=
  repeat star (S (S k)) ++ [maps [var k] (var (S k))].
Definition unary_post_generic_hom H := numbered_hom H (S (S (S (length (inputs H))))).
Definition unary_post_generic_levels H :=
  unary_post_map_declarations (length (inputs H)) ++
  numbered_types H (unary_post_generic_hom H).
Definition unary_post_generic_domain H :=
  let G := unary_post_generic_hom H in let k := length (inputs H) in
  let C := var (S k) in let p := var (S (S k)) in
  ty_of (unary_post_result_hom C p G).

Theorem unary_post_whisk_term H t B p :
  faces H <> [] ->
  term (postc (Cel H t) B p) =
  gencoh (unary_post_generic_levels H ++ [ty_of (unary_post_generic_hom H)])
    (unary_post_generic_domain H) (inputs H ++ [output H;B;p] ++ face_args H ++ [t]).
Proof.
  intros nonempty.
  change (postc (Cel H t) B p) with (whisk_ (S (S (dim H))) [] (Some (Post [] [] B p)) (Cel H t)). cbn [hom_of whisk_ trivial forallb].
  destruct (faces H) as [|[[k x] y] fs] eqn:faces_H; [contradiction|].
  cbn [trivial forallb andb plug_obs plug_maps left_ins right_ins post_map new_out length app term hom_of plug_ob_args plug_map_args flat_map].
  unfold unary_post_generic_levels, unary_post_map_declarations, unary_post_generic_domain,
    unary_post_result_hom, unary_post_generic_hom, unary_output.
  set (n := length (inputs H)) in *.
  replace (n + 0 + 0 + 1) with (S n) by lia.
  rewrite <- faces_H.
  rewrite !Nat.add_0_r, !Nat.add_1_r.
  cbn [Nat.add vs seq map app].
  replace (n + 1) with (S n) by lia.
  fold (numbered_hom H (S (S (S n)))).
  fold (numbered_types H (numbered_hom H (S (S (S n))))).
  rewrite <- !app_assoc. cbn [app].
  f_equal.
  - rewrite app_assoc, <- repeat_app. replace (S n + 1) with (S (S n)) by lia. reflexivity.
  -
  apply (f_equal ty_of).
  apply ArrowFuel.whisk_hom_ext. intros i s inside.
  set (G := numbered_hom H (S (S (S n)))) in *.
  change (term (whisk_ (S (dim H)) [] (unary_output (var (S n)) (var (S (S n)))) (Cel (upto i G) s)) =
    term (whisk_ (S (S (dim (upto i G)))) [] (unary_output (var (S n)) (var (S (S n)))) (Cel (upto i G) s))).
  apply (f_equal term), unary_post_whisk_fuel_stable;
    unfold G in *; rewrite upto_dimension, numbered_dimension in *; lia.
Qed.

Definition unary_post_generic_context H :=
  tel_ctx (unary_post_generic_levels H ++ [ty_of (unary_post_generic_hom H)]).

Local Lemma unary_post_generic_levels_snoc H k t u :
  unary_post_generic_levels (with_face H k t u) =
  unary_post_generic_levels H ++ [ty_of (unary_post_generic_hom H);ty_of (unary_post_generic_hom H)].
Proof.
  unfold unary_post_generic_levels, unary_post_generic_hom.
  change (length (inputs (with_face H k t u))) with (length (inputs H)).
  now rewrite endpoint_numbered_types_snoc, app_assoc.
Qed.

Lemma unary_post_generic_type_scope W X g fs :
  let H := Hom (Some ([W],X)) g fs in
  scoped_ty (length (unary_post_generic_levels H)) (ty_of (unary_post_generic_hom H)).
Proof.
  cbv zeta. unfold unary_post_generic_levels.
  rewrite length_app, numbered_types_length.
  apply ty_of_scope, numbered_scope.
  change (scoped_ty (length (unary_post_map_declarations 1)) (maps [var 0] (var 1))).
  repeat split; cbn; lia.
Qed.

Definition unary_post_generic_type H :=
  lower_ty (length (unary_post_generic_levels H)) (ty_of (unary_post_generic_hom H)).
Lemma unary_post_generic_type_snoc W X g fs k t u :
  let H := Hom (Some ([W],X)) g fs in
  unary_post_generic_type (with_face H k t u) =
  cell k g (wk_ty 2 (unary_post_generic_type H)) (var 1) (var 0).
Proof.
  cbv zeta.
  set (H := Hom (Some ([W], X)) g fs).
  unfold unary_post_generic_type.
  rewrite unary_post_generic_levels_snoc, length_app.
  change (length [ty_of (unary_post_generic_hom H);ty_of (unary_post_generic_hom H)]) with 2.
  unfold unary_post_generic_hom at 1.
  change (length (inputs (with_face H k t u))) with (length (inputs H)).
  rewrite endpoint_numbered_snoc, reflexivity_type_add_face.
  fold (unary_post_generic_hom H).
  assert (n : length (unary_post_generic_levels H) = 4 + 2 * dim H).
  { unfold unary_post_generic_levels. now rewrite length_app, numbered_types_length. }
  rewrite n. set (d := 4 + 2 * dim H).
  change (cell k g (lower_ty (d+2) (ty_of (unary_post_generic_hom H)))
    (var (d+2-1-d)) (var (d+2-1-(d+1))) =
    cell k g (wk_ty 2 (lower_ty d (ty_of (unary_post_generic_hom H)))) (var 1) (var 0)).
  rewrite reflexivity_lower_ambient.
  - replace (d+2-1-d) with 1 by lia. now replace (d+2-1-(d+1)) with 0 by lia.
  - unfold d. rewrite <- n. apply unary_post_generic_type_scope.
Qed.

Lemma unary_post_generic_context_snoc W X g fs k t u :
  let H := Hom (Some ([W],X)) g fs in
  unary_post_generic_context (with_face H k t u) =
  cell k g (wk_ty 2 (unary_post_generic_type H)) (var 1) (var 0) ::
  wk_ty 1 (unary_post_generic_type H) :: unary_post_generic_context H.
Proof.
  cbv zeta. set (H := Hom (Some ([W], X)) g fs).
  unfold unary_post_generic_context at 1.
  rewrite tel_ctx_app. cbn [tel_ctx_from].
  change (unary_post_generic_type (with_face H k t u) ::
    tel_ctx (unary_post_generic_levels (with_face H k t u)) =
    cell k g (wk_ty 2 (unary_post_generic_type H)) (var 1) (var 0) ::
      wk_ty 1 (unary_post_generic_type H) :: unary_post_generic_context H).
  unfold H. rewrite (unary_post_generic_type_snoc W X g fs k t u), unary_post_generic_levels_snoc, tel_ctx_app.
  cbn [tel_ctx_from]. unfold unary_post_generic_type, unary_post_generic_context.
  rewrite tel_ctx_app. cbn [tel_ctx_from].
  rewrite <- (Nat.add_1_r (length (unary_post_generic_levels (Hom (Some ([W],X)) g fs)))).
  rewrite reflexivity_lower_ambient by apply unary_post_generic_type_scope.
  reflexivity.
Qed.

Definition unary_post_base_context := [mapT (var 1) (var 0); star; star; star].
Definition unary_post_base_map_type := mapT (var 3) (var 2).

Theorem unary_post_equalities_ladder W X g fs :
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  unary_post_generic_context (Hom (Some ([W],X)) g fs) =
    equality_ladder_context (length fs) g unary_post_base_map_type unary_post_base_context.
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind; intro equalities.
  - reflexivity.
  - apply Forall_app in equalities as [prefix singleton].
    pose proof (Forall_inv singleton) as eq_kind. cbn in eq_kind. subst k.
    specialize (IH prefix).
    change (Hom (Some ([W],X)) g (fs ++ [(Eq,t,u)])) with
      (with_face (Hom (Some ([W],X)) g fs) Eq t u).
    rewrite unary_post_generic_context_snoc, length_app.
    change (length [(Eq,t,u)]) with 1. rewrite Nat.add_1_r.
    simpl equality_ladder_context.
    assert (A_shape : unary_post_generic_type (Hom (Some ([W],X)) g fs) =
      equality_ladder_type (length fs) g unary_post_base_map_type).
    { destruct (equality_ladder_context_head (length fs) g unary_post_base_map_type unary_post_base_context)
        as [tail shape].
      unfold unary_post_generic_context in IH. rewrite tel_ctx_app in IH. cbn [tel_ctx_from] in IH.
      change (unary_post_generic_type (Hom (Some ([W],X)) g fs) ::
        tel_ctx (unary_post_generic_levels (Hom (Some ([W],X)) g fs)) =
        equality_ladder_context (length fs) g unary_post_base_map_type unary_post_base_context) in IH.
      rewrite shape in IH. now inversion IH. }
    now rewrite IH, A_shape.
Qed.

Definition unary_post_generic_arguments W X B p H := rev ([W;X;B;p] ++ face_args H).
Lemma unary_post_generic_arguments_snoc W X B p H k l r :
  unary_post_generic_arguments W X B p (with_face H k l r) =
  r :: l :: unary_post_generic_arguments W X B p H.
Proof.
  unfold unary_post_generic_arguments, face_args, with_face.
  cbn [faces]. now rewrite flat_map_app, app_assoc, rev_app_distr.
Qed.
Local Lemma unary_post_generic_argument_context_snoc W X g fs k l r :
  let H := Hom (Some ([W],X)) g fs in
  tel_ctx (unary_post_generic_levels (with_face H k l r)) =
    wk_ty 1 (unary_post_generic_type H) :: unary_post_generic_context H.
Proof.
  cbv zeta.
  set (H := Hom (Some ([W],X)) g fs).
  rewrite unary_post_generic_levels_snoc, tel_ctx_app.
  unfold unary_post_generic_context. rewrite tel_ctx_app.
  cbn [tel_ctx_from].
  rewrite <- Nat.add_1_r, reflexivity_lower_ambient by apply unary_post_generic_type_scope.
  reflexivity.
Qed.
Theorem unary_post_generic_arguments_typed Sigma Gamma W X B g fs p :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_args Gamma (unary_post_generic_arguments W X B p H)
    (tel_ctx (unary_post_generic_levels H))) /\
  (unary_post_generic_type H)[^ unary_post_generic_arguments W X B p H] = ty_of H.
Proof.
  intros W_type X_type B_type p_type.
  induction fs as [|[[k l] r] fs IH] using rev_ind.
  - intros actual. split.
    + change (derivable Sigma (j_args Gamma [p;B;X;W] unary_post_base_context)).
      repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
    + reflexivity.
  - cbv zeta. change (Hom (Some ([W],X)) g (fs ++ [(k,l,r)])) with
      (with_face (Hom (Some ([W],X)) g fs) k l r).
    rewrite unary_post_generic_arguments_snoc, unary_post_generic_argument_context_snoc,
      unary_post_generic_type_snoc, reflexivity_type_add_face.
    intros actual.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ actual) as (base & left & right & _).
    destruct (IH base) as [args instance].
    set (H := Hom (Some ([W],X)) g fs) in *.
    set (s := unary_post_generic_arguments W X B p H) in *.
    set (A := unary_post_generic_type H) in *.
    split.
    + unfold unary_post_generic_context. rewrite tel_ctx_app. cbn [tel_ctx_from].
      change (derivable Sigma (j_args Gamma (r :: l :: s)
        (wk_ty 1 A :: A :: tel_ctx (unary_post_generic_levels H)))).
      apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split; [exact args|].
        change (derivable Sigma (j_tm Gamma l (A[^s]))). now rewrite instance.
      * change (derivable Sigma (j_tm Gamma r ((wk_ty (length [l]) A)[^ [l] ++ s]))).
        now rewrite reflexivity_substitute_outer, instance.
    + change (cell k g ((wk_ty (length [r;l]) A)[^ [r;l] ++ s]) l r = cell k g (ty_of H) l r).
      now rewrite reflexivity_substitute_outer, instance.
Qed.
