(* The generic whisk coherence, its boundaries, and their arguments. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel CompositeScope CompositionSubstitution
  ConeSubstitution MorphismWhiskScope NamedScope NamedTermSubstitution ReflexivityTemplate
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

(* The generic variables supplied to the endpoint coherences of a whisk. *)
Local Lemma concatenate_vs o a b : vs o a ++ vs (o+a) b = vs o (a+b).
Proof. unfold vs. now rewrite seq_app, map_app. Qed.

Local Lemma concatenate_vs_zero a b : vs 0 a ++ vs a b = vs 0 (a+b).
Proof. exact (concatenate_vs 0 a b). Qed.

Local Lemma numbered_face_arguments H o :
  face_args (numbered_hom H o) = vs o (2 * dim H).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - reflexivity.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite endpoint_numbered_snoc, with_face_dimension.
    unfold face_args at 1. cbn [with_face faces].
    rewrite flat_map_app. cbn [flat_map app].
    fold (face_args (numbered_hom (Hom base g fs) o)). rewrite IH.
    set (d := dim (Hom base g fs)).
    rewrite Nat.add_1_r.
    change (vs o (2*d) ++ vs (o+2*d) 2 = vs o (2*S d)).
    rewrite concatenate_vs. f_equal. lia.
Qed.

Lemma whisk_disk_generic_arguments Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  let G := whisk_disk_hom ps H in
  let qs := whisk_disk_generic_plugs ps H in
  whisk_disk_arguments qs G = rev (vs 0 (length (whisk_disk_levels ps H))).
Proof.
  intros H G qs. unfold whisk_disk_arguments.
  assert (base : base_of G = Some (vs 0 (length Xs), var (length Xs))) by apply whisk_disk_numbered_base.
  unfold inputs, output. rewrite base.
  unfold qs, whisk_disk_generic_plugs.
  change (length (inputs H)) with (length Xs).
  rewrite numbered_object_arguments, numbered_map_arguments.
  unfold G, whisk_disk_hom. rewrite numbered_face_arguments.
  unfold whisk_disk_levels. rewrite length_app, numbered_types_length.
  change (length (inputs H)) with (length Xs).
  rewrite whisk_map_prefix_length.
  f_equal. repeat rewrite app_assoc.
  replace (vs 0 (length Xs) ++ [var (length Xs)]) with (vs 0 (S (length Xs))).
  2: { unfold vs. rewrite seq_S, map_app. reflexivity. }
  now rewrite !concatenate_vs_zero.
Qed.

Local Lemma numbered_plugs_idempotent o m p q ps :
  numbered_plugs o m (numbered_plugs p q ps) = numbered_plugs o m ps.
Proof.
  revert o m p q. induction ps as [|[[Ws f]|] ps IH]; intros o m p q;
    cbn [numbered_plugs]; [reflexivity|now rewrite vs_length, IH|now rewrite IH].
Qed.

Local Lemma numbered_plug_object_count o m ps :
  plug_object_count (numbered_plugs o m ps) = plug_object_count ps.
Proof.
  revert o m. induction ps as [|[[Ws f]|] ps IH]; intros o m;
    cbn [numbered_plugs plug_object_count]; [reflexivity|now rewrite vs_length, IH|apply IH].
Qed.

Local Lemma numbered_plug_declarations o i p q ps :
  plug_declarations o i (numbered_plugs p q ps) = plug_declarations o i ps.
Proof.
  revert o i p q. induction ps as [|[[Ws f]|] ps IH]; intros o i p q;
    cbn [numbered_plugs plug_declarations]; [reflexivity|now rewrite vs_length, IH|apply IH].
Qed.

Local Lemma numbered_hom_idempotent Xs Z g fs o p :
  let H := Hom (Some (Xs,Z)) g fs in
  numbered_hom (numbered_hom H o) p = numbered_hom H p.
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. unfold numbered_hom, generic.
    cbn [base_of inputs faces dim gap_of length seq map combine].
    now rewrite vs_length.
  - cbn zeta in *. change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite !endpoint_numbered_snoc, numbered_dimension. now rewrite IH.
Qed.

Lemma whisk_disk_generic_template Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  let G := whisk_disk_hom ps H in
  let qs := whisk_disk_generic_plugs ps H in
  whisk_disk_context qs G = whisk_disk_context ps H /\
  whisk_disk_result qs G = whisk_disk_result ps H.
Proof.
  intros H G qs.
  assert (arity : length (inputs G) = length (inputs H)).
  { unfold G, whisk_disk_hom, numbered_hom, generic.
    change (length (vs 0 (length Xs)) = length Xs). apply vs_length. }
  assert (prefix : whisk_map_prefix (length (inputs G)) qs = whisk_map_prefix (length (inputs H)) ps).
  { unfold whisk_map_prefix, qs, whisk_disk_generic_plugs.
    now rewrite arity, numbered_plug_object_count, numbered_plug_declarations. }
  assert (generic_disk : whisk_disk_hom qs G = G).
  { unfold whisk_disk_hom at 1. rewrite prefix. unfold G, whisk_disk_hom.
    apply numbered_hom_idempotent. }
  assert (dimension : dim G = dim H) by apply numbered_dimension.
  assert (levels : whisk_disk_levels qs G = whisk_disk_levels ps H).
  { unfold whisk_disk_levels. rewrite generic_disk, prefix.
    unfold numbered_types. now rewrite dimension. }
  assert (context : whisk_disk_context qs G = whisk_disk_context ps H).
  { unfold whisk_disk_context, whisk_disk_argument_context, whisk_disk_type.
    now rewrite levels, generic_disk. }
  split; [exact context|].
  unfold whisk_disk_result. rewrite context, generic_disk. unfold whisk_disk_generic_plugs at 1.
  unfold qs, whisk_disk_generic_plugs.
  now rewrite arity, numbered_plug_object_count, numbered_plugs_idempotent.
Qed.

Local Lemma numbered_plugs_trivial o m ps :
  trivial (numbered_plugs o m ps) None = trivial ps None.
Proof.
  revert o m. induction ps as [|[[Ws f]|] ps IH]; intros o m;
    [reflexivity|reflexivity|apply IH].
Qed.

Local Lemma lower_reversed_levels extra n :
  map (lower (extra+n)) (rev (vs 0 n)) = vs extra n.
Proof.
  rewrite map_rev, lower_variable_list, SimultaneousWhiskDisk.reverse_level_range by lia.
  rewrite <- map_rev, rev_involutive. unfold vs.
  now replace (extra+n-n) with extra by lia.
Qed.

Lemma whisk_disk_lower_endpoint Xs Z g fs ps (last : bool) :
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  let G := whisk_disk_hom ps H in
  let qs := whisk_disk_generic_plugs ps H in
  let n := length (whisk_disk_levels ps H) in
  lower (3+n) (term (whisk qs None (Cel G (var (if last then S n else n))))) =
  coh (whisk_disk_context ps H) (whisk_disk_result ps H)
    (var (if last then 1 else 2) :: vs 3 n).
Proof.
  intros active H G qs n.
  assert (base : base_of G = Some (vs 0 (length Xs), var (length Xs))) by apply whisk_disk_numbered_base.
  assert (shape : G = Hom (Some (vs 0 (length Xs), var (length Xs))) (gap_of G) (faces G)).
  { destruct G as [base' g' fs'] in *. cbn [base_of gap_of faces] in *. now rewrite base. }
  assert (active_qs : trivial qs None = false).
  { unfold qs, whisk_disk_generic_plugs. now rewrite numbered_plugs_trivial. }
  pose proof (whisk_disk_exact (vs 0 (length Xs)) (var (length Xs)) (gap_of G) (faces G) qs (var (if last then S n else n)) active_qs) as exact_term.
  cbn zeta in exact_term. rewrite <- shape in exact_term.
  apply (f_equal term) in exact_term. cbn [term] in exact_term.
  rewrite exact_term.
  destruct (whisk_disk_generic_template Xs Z g fs ps) as [context result].
  pose proof (whisk_disk_generic_arguments Xs Z g fs ps) as args.
  cbn zeta in context, result, args. fold H G qs n in context, result, args.
  rewrite context, result, args.
  change (coh (whisk_disk_context ps H) (whisk_disk_result ps H)
    (var (3+n-1-(if last then S n else n)) :: map (lower (3+n)) (rev (vs 0 n))) =
    coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var (if last then 1 else 2) :: vs 3 n)).
  rewrite lower_reversed_levels. destruct last; repeat f_equal; lia.
Qed.
