(* Unary postcomposition is independent of excess recursion fuel. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel CompositeScope ConeSubstitution EqualityLadderContraction EqualityLadderFormation PastingRenaming PostcompositionSubstitution
  NamedScope ReflexivityEquality ReflexivityTemplate ContractionReflexivityTyping Presupposition CoherenceSound RunSound SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SubstitutionJudgment TermFormation WhiskScope.
From CaTTExp.Facts Require Import UnaryPostWhiskSyntax.
Import ListNotations.

Definition unary_post_gap H := length (firstn (gap_of H) (inputs H)).

Lemma unary_post_result_hom_substitution rho H B p :
  base_of H <> None -> faces H <> [] ->
  sub_hom rho (unary_post_result_hom B p H) =
  unary_post_result_hom (sub rho B) (sub rho p) (sub_hom rho H).
Proof.
  intros based positive.
  assert (remaining : faces (sub_hom rho H) <> []).
  { destruct H as [base gap [|first tail]]; [contradiction|].
    destruct first as [[k x] y]. discriminate. }
  pose proof (f_equal hom_of (postc_substitution rho H (var 0) B p based)) as posted.
  change (sub_hom rho (hom_of (postc (Cel H (var 0)) B p)) =
    hom_of (postc (Cel (sub_hom rho H) (sub rho (var 0))) (sub rho B) (sub rho p))) in posted.
  rewrite !unary_post_whisk_hom in posted by assumption.
  exact posted.
Qed.

Lemma unary_post_result_hom_snoc B p H k t u :
  unary_post_result_hom B p (with_face H k t u) =
  with_face (set_gap (unary_post_gap H) (unary_post_result_hom B p H)) k
    (term (postc (Cel H t) B p)) (term (postc (Cel H u) B p)).
Proof.
  destruct H as [base g fs].
  set (H := Hom base g fs).
  set (K := with_face H k t u).
  assert (dimension : dim K = S (dim H)) by apply with_face_dimension.
  assert (prefix : forall i, i <= dim H -> upto i K = upto i H)
    by (intros; now apply ArrowEndpointFormation.endpoint_upto_snoc).
  assert (whole : upto (dim H) K = H).
  { rewrite prefix by lia. apply ArrowEndpointFormation.endpoint_upto_all. }
  unfold unary_post_result_hom, whisk_hom, unary_post_gap.
  change (gap_of K) with (gap_of H). change (inputs K) with (inputs H).
  change (faces K) with (fs ++ [(k,t,u)]).
  cbn [left_ins right_ins new_out length app].
  rewrite !firstn_nil, !app_nil_r.
  assert (unplugged : forall xs, flat_ins xs [] = xs) by (now destruct xs).
  rewrite !unplugged.
  rewrite dimension, seq_S, Nat.add_0_l.
  rewrite ReflexivityTemplate.combine_add_last by now rewrite length_seq.
  rewrite map_app. cbn [map fst snd set_gap with_face base_of gap_of faces].
  assert (nonempty : fs ++ [(k,t,u)] <> []) by (destruct fs; discriminate).
  destruct (fs ++ [(k,t,u)]) as [|head tail] eqn:raw; [contradiction|].
  unfold with_face, set_gap. cbn [base_of gap_of faces].
  f_equal. apply f_equal2 with (f := @app (kind * tm * tm)).
  - apply map_ext_in. intros [i [[r a] b]] occurs. cbn beta iota zeta.
    apply in_combine_l in occurs. apply in_seq in occurs.
    now rewrite prefix by lia.
  - cbn [map fst snd Nat.add]. now rewrite whole.
Qed.

Lemma unary_post_result_type_snoc B p H k t u :
  ty_of (unary_post_result_hom B p (with_face H k t u)) =
  cell k (unary_post_gap H) (ty_of (unary_post_result_hom B p H))
    (term (postc (Cel H t) B p)) (term (postc (Cel H u) B p)).
Proof.
  rewrite unary_post_result_hom_snoc, reflexivity_type_add_face.
  assert (same : ty_of (set_gap (unary_post_gap H) (unary_post_result_hom B p H)) =
    ty_of (unary_post_result_hom B p H)).
  { destruct H as [base g [|first rest]]; [reflexivity|].
    unfold unary_post_result_hom, unary_post_gap, whisk_hom.
    cbn [base_of gap_of faces left_ins right_ins length Nat.add].
    rewrite firstn_nil. destruct (firstn g (inputs (Hom base g (first :: rest)))); reflexivity. }
  now rewrite same.
Qed.

Local Lemma unary_post_base_maximal i :
  contraction_dimension (tyat (unary_post_base_map_type :: unary_post_base_context) i) <=
  contraction_dimension (tyat (unary_post_base_map_type :: unary_post_base_context) 0).
Proof. destruct i as [|[|[|[|[|i]]]]]; try destruct i; simpl; lia. Qed.

Theorem unary_post_generic_contraction W X g fs :
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  let H := Hom (Some ([W],X)) g fs in
  let C := unary_post_generic_context H in
  exists finish, ct C finish /\ rest finish = seq (2 * length fs) 5 /\
    (forall i, 2 * length fs <= i -> kappa finish i = var i) /\
    (fs <> [] -> kappa finish 1 = kappa finish 2).
Proof.
  intros all H C.
  pose proof (unary_post_equalities_ladder W X g fs all) as shape.
  fold H C in shape.
  destruct (equality_ladder_contract (length fs) g unary_post_base_map_type unary_post_base_context
    [] var unary_post_base_maximal (fun _ _ => eq_refl)) as (finish & run & names & fixed & identifies).
  cbv zeta in run, names, fixed, identifies.
  cbn [app length Nat.add] in run, names, fixed, identifies.
  rewrite <- shape in run.
  exists finish. split.
  - assert (lookup : forall j, now C finish (2 * length fs + j) =
        wk_ty (2 * length fs) (tyat (unary_post_base_map_type :: unary_post_base_context) j)).
    { intro j. rewrite shape.
      assert (ladder_prefix : forall n,
        exists discarded, length discarded = 2*n /\
          equality_ladder_context n g unary_post_base_map_type unary_post_base_context =
          discarded ++ unary_post_base_map_type :: unary_post_base_context).
      { induction n as [|n [discarded [width layout]]].
        - exists []. now split.
        - exists (equality_ladder_type (S n) g unary_post_base_map_type ::
            wk_ty 1 (equality_ladder_type n g unary_post_base_map_type) :: discarded).
          split; [cbn [length]; lia|].
          cbn [equality_ladder_context]. now rewrite layout. }
      destruct (ladder_prefix (length fs)) as [discarded [width layout]].
      rewrite layout, <- width.
      replace finish with (State (kappa finish) (rest finish)) at 1 by now destruct finish.
      rewrite reflexivity_now_fixed by (rewrite width; exact fixed).
      apply ReflexivityTemplate.reflexivity_prefix_lookup. }
    assert (no_eq : forall i, In i (rest finish) -> ~ is_eq (now C finish i)).
    { intros i present. rewrite names in present. apply in_seq in present.
      replace i with (2 * length fs + (i - 2 * length fs)) by lia. rewrite lookup.
      set (j := i - 2 * length fs).
      destruct j as [|[|[|[|[|j]]]]]; try destruct j; simpl; tauto. }
    split; [exact (conj run no_eq)|].
    assert (base_pasted : pasting (tyat (unary_post_base_map_type :: unary_post_base_context)) (seq 0 5)).
    { apply pasting_b_sound. vm_compute. reflexivity. }
    assert (shifted : map (Nat.add (2 * length fs)) (seq 0 5) = rest finish).
    { rewrite names. change (map (Nat.add (2 * length fs)) (seq 0 5) = seq (2 * length fs) 5).
      generalize (2 * length fs). intro offset. cbn [seq map]. repeat f_equal; lia. }
    rewrite <- shifted.
    apply (pasting_rename_on _ _ _ _ base_pasted).
    intros j _. apply lookup.
  - split; [exact names|]. split; [exact fixed|].
    intro nonempty. apply identifies. destruct fs; [contradiction|discriminate].
Qed.

Theorem unary_post_generic_context_typed Sigma W X g fs :
  definitions_ok Sigma ->
  g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_ctx (unary_post_generic_context (Hom (Some ([W],X)) g fs))).
Proof.
  intros checked gap all.
  rewrite unary_post_equalities_ladder by exact all.
  replace (equality_ladder_context (length fs) g unary_post_base_map_type unary_post_base_context) with
    (equality_ladder_context (length fs) g unary_post_base_map_type unary_post_base_context ++ [])
    by now rewrite app_nil_r.
  apply equality_ladder_formed; [exact checked| |].
  - change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 12 [] _ empty). vm_compute. reflexivity.
  - eapply derive; [apply r_side|constructor]. split; [discriminate|exact gap].
Qed.
