(* The exact coherence and boundaries of the kernel's simultaneous whisk term. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel CompositionSubstitution CompositeScope ConeSubstitution MorphismWhiskScope NamedScope NamedTermSubstitution ReflexivityTemplate
  SimultaneousWhiskDisk SimultaneousWhiskDiskTyping SimultaneousWhiskTemplate WhiskScope WhiskSubstitution.
Import ListNotations.

Definition whisk_disk_generic_plugs ps H :=
  numbered_plugs (S (length (inputs H))) (S (length (inputs H)) + plug_object_count ps) ps.

Definition whisk_result_hom ps H :=
  whisk_hom (fun i x => term (whisk ps None (Cel (upto i H) x))) ps None H.

Definition whisk_disk_result ps H :=
  lower_ty (length (whisk_disk_context ps H))
    (ty_of (whisk_result_hom (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H))).

Local Lemma whisk_result_hom_fuel fuel ps H : dim H <= fuel ->
  whisk_hom (fun i x => term (whisk_ fuel ps None (Cel (upto i H) x))) ps None H =
  whisk_result_hom ps H.
Proof.
  intro enough. unfold whisk_result_hom. apply ArrowFuel.whisk_hom_ext.
  intros i t inside. unfold whisk. cbn [hom_of]. f_equal.
  apply whisk_no_post_fuel_stable; rewrite upto_dimension; lia.
Qed.

Lemma whisk_disk_exact Xs Z g fs ps t :
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  whisk ps None (Cel H t) =
  Cel (whisk_result_hom ps H)
    (coh (whisk_disk_context ps H) (whisk_disk_result ps H) (t :: whisk_disk_arguments ps H)).
Proof.
  intros active H.
  change (whisk ps None (Cel H t)) with (whisk_ (S (S (dim H))) ps None (Cel H t)).
  set (k := length Xs).
  set (o := S k + plug_object_count ps).
  rewrite (MorphismWhiskScope.no_post_whisk_step (S (dim H)) H t ps _ _ o _ _ _ active
    (plug_obs_numbered (S k) ps) (plug_maps_numbered (S k) o 0 ps)).
  cbn zeta.
  assert (generic : numbered_hom H (o + plug_vertex_count ps) = whisk_disk_hom ps H).
  { unfold whisk_disk_hom. change (length (inputs H)) with k. now rewrite whisk_map_prefix_length. }
  rewrite generic.
  rewrite !whisk_result_hom_fuel by (unfold whisk_disk_hom; rewrite ?numbered_dimension; lia).
  change (numbered_plugs (S k) o ps) with (whisk_disk_generic_plugs ps H).
  unfold gencoh. cbn [inputs output base_of].
  assert (levels : repeat star (S k) ++ repeat star (plug_object_count ps) ++
      plug_declarations (S k) 0 ps ++ numbered_types H (whisk_disk_hom ps H) ++ [ty_of (whisk_disk_hom ps H)] =
    whisk_disk_levels ps H ++ [ty_of (whisk_disk_hom ps H)]).
  { unfold whisk_disk_levels, whisk_map_prefix. change (length (inputs H)) with k.
    rewrite repeat_app. now rewrite <- !app_assoc. }
  cbn [inputs output base_of].
  change (length (inputs H)) with k.
  rewrite levels.
  assert (context_eq : tel_ctx (whisk_disk_levels ps H ++ [ty_of (whisk_disk_hom ps H)]) =
      whisk_disk_context ps H).
  { rewrite tel_ctx_app. reflexivity. }
  rewrite context_eq. unfold whisk_disk_result. rewrite <- context_eq, tel_ctx_length.
  unfold whisk_disk_arguments. change (inputs H) with Xs. change (output H) with Z.
  now rewrite !app_assoc, rev_app_distr.
Qed.

Definition whisk_result_gap ps H :=
  length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps)).

Local Lemma whisk_result_set_gap ps H :
  ty_of (set_gap (whisk_result_gap ps H) (whisk_result_hom ps H)) =
  ty_of (whisk_result_hom ps H).
Proof.
  destruct H as [b g [|f fs]]; reflexivity.
Qed.

Lemma whisk_result_hom_snoc ps H k t u :
  whisk_result_hom ps (with_face H k t u) =
  with_face (set_gap (whisk_result_gap ps H) (whisk_result_hom ps H)) k
    (term (whisk ps None (Cel H t))) (term (whisk ps None (Cel H u))).
Proof.
  destruct H as [base g fs].
  set (H := Hom base g fs).
  set (K := with_face H k t u).
  assert (dimension : dim K = S (dim H)) by apply with_face_dimension.
  assert (prefix : forall i, i <= dim H -> upto i K = upto i H)
    by (intros; now apply ArrowEndpointFormation.endpoint_upto_snoc).
  assert (whole : upto (dim H) K = H).
  { rewrite prefix by lia. apply ArrowEndpointFormation.endpoint_upto_all. }
  unfold whisk_result_hom, whisk_hom, whisk_result_gap.
  change (gap_of K) with (gap_of H). change (inputs K) with (inputs H).
  change (output K) with (output H).
  change (faces K) with (fs ++ [(k,t,u)]).
  rewrite dimension, seq_S, Nat.add_0_l.
  rewrite ReflexivityTemplate.combine_add_last by now rewrite length_seq.
  rewrite map_app. cbn [map fst snd set_gap with_face base_of gap_of faces].
  assert (nonempty : fs ++ [(k,t,u)] <> []) by (destruct fs; discriminate).
  destruct (fs ++ [(k,t,u)]) as [|head tail] eqn:raw; [contradiction|].
  unfold with_face, set_gap. cbn [base_of gap_of faces].
  f_equal.
  apply f_equal2 with (f := @app (kind * tm * tm)).
  - apply map_ext_in. intros [i [[r a] b]] occurs. cbn beta iota zeta.
    apply in_combine_l in occurs. apply in_seq in occurs.
    now rewrite prefix by lia.
  - now rewrite whole.

Qed.

Lemma whisk_result_type_snoc ps H k t u :
  ty_of (whisk_result_hom ps (with_face H k t u)) =
  cell k (whisk_result_gap ps H) (ty_of (whisk_result_hom ps H))
    (term (whisk ps None (Cel H t))) (term (whisk ps None (Cel H u))).
Proof.
  now rewrite whisk_result_hom_snoc, reflexivity_type_add_face, whisk_result_set_gap.
Qed.

Lemma whisk_result_hom_substitution f ps H :
  base_of H <> None ->
  sub_hom f (whisk_result_hom ps H) = whisk_result_hom (sub_plugs f ps) (sub_hom f H).
Proof.
  intro base. unfold whisk_result_hom.
  apply WhiskSubstitution.whisk_hom_substitution; [exact base|].
  intros i x.
  pose proof (whisk_no_post_substitution f ps (upto i H) x base) as computed.
  apply (f_equal term) in computed. cbn [sub_cel term] in computed.
  now rewrite subst_hom_upto in computed.
Qed.

Lemma flat_inputs_prefix_length Xs ps g :
  length (flat_ins (firstn g Xs) (firstn g ps)) <= length (flat_ins Xs ps).
Proof.
  revert Xs ps. induction g as [|g IH]; intros [|X Xs] [|[[Ws f]|] ps];
    cbn [firstn flat_ins length]; try lia.
  - rewrite length_firstn. lia.
  - rewrite !length_app. pose proof (IH Xs ps). lia.
  - pose proof (IH Xs ps). lia.
Qed.

Lemma whisk_disk_result_base Xs Z g ps :
  whisk_disk_result ps (Hom (Some (Xs,Z)) g []) = whisk_map_result (length Xs) ps.
Proof.
  unfold whisk_disk_result, whisk_map_result. rewrite whisk_disk_context_base.
  unfold whisk_map_context. rewrite tel_ctx_length. reflexivity.
Qed.
