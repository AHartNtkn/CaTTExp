(* Recorded input objects of a comparison over El. Only the base inputs of
   [pT (transport ...)] are needed by the placement grammar. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution PartSourceArity PlacesAmbientFamilies
  PlacesAmbientSyntax SourceSubstitution CompositionSubstitution NamedTermSubstitution WhiskSubstitution.

Local Lemma sub_hom_output f H :
  f 0 = var 0 -> output (sub_hom f H) = sub f (output H).
Proof.
  destruct H as [[[Xs Z]|] g fs]; [reflexivity|].
  exact (fun keeps_zero => eq_sym keeps_zero).
Qed.

Local Lemma sub_hom_initial_inputs f H :
  f 0 = var 0 ->
  nth 0 (inputs (sub_hom f H)) (var 0) = sub f (nth 0 (inputs H) (var 0)).
Proof.
  intros keeps_zero. rewrite subst_hom_inputs.
  destruct (inputs H); [exact (eq_sym keeps_zero)|reflexivity].
Qed.

Local Lemma transport_input_eq_fst T U :
  inputs (view (eq_fst T U)) = inputs (view (pT T)).
Proof. unfold inputs, eq_fst. now rewrite eqT_base. Qed.

Lemma transport_inputs_substitution f F :
  f 0 = var 0 ->
  fam_total (sub_fam f F) = sub f (fam_total F) ->
  fam_map (sub_fam f F) = sub f (fam_map F) ->
  forall n H t,
    inputs (view (pT (transport n (sub_fam f F) (sub_hom f H) (sub f t)))) =
    sub_args f (inputs (view (pT (transport n F H t)))).
Proof.
  intros keeps_zero total map. induction n as [|n IH]; intros H t; [reflexivity|].
  assert (faces_substituted : rev (faces (sub_hom f H)) =
    List.map (fun '(k, x, y) => (k, sub f x, sub f y)) (rev (faces H))).
  { unfold sub_hom. cbn [faces]. symmetry. apply map_rev. }
  cbn [transport]. rewrite faces_substituted.
  destruct (rev (faces H)) as [|[[k a] b] [|head tail]]; [reflexivity| |].
  - assert (input := sub_hom_initial_inputs f H keeps_zero).
    assert (output := sub_hom_output f H keeps_zero).
    destruct F as [[|] s G|w]; cbn [sub_fam tr_fam] in total, map |- *;
      cbn [List.map comma_pair pT] in *.
    all: rewrite total, map, input, output.
    all: cbn [view inputs base_of sub_args List.map]; unfold pull; now rewrite subst_pull_part.
  - cbn [List.map pT]. rewrite !transport_input_eq_fst, <- subst_hom_upto.
    apply IH.
Qed.

Lemma cell_transport_inputs_substitution f es A r o k g B t u v s G :
  declared es = (A, r, o) ->
  A = cell k g B t u ->
  el_of es (target_of B) = Some (Fam v s G) ->
  inputs (view (pT (cell_transport (substitute_entries f es)))) =
  sub_args (up_sub (total entry_size es) f) (inputs (view (pT (cell_transport es)))).
Proof.
  intros declaration -> family.
  set (local := up_sub (total entry_size es) f).
  assert (target : el_of es (target_of (cell k g B t u)) = Some (Fam v s G)) by exact family.
  destruct (protected_el_substitution f _ _ _ target) as [_ unchanged].
  fold local in unchanged.
  unfold cell_transport. rewrite declared_substituted_entries, declaration. cbn [fst snd].
  unfold target_fam. rewrite target_el_of_substituted_entries. fold local.
  rewrite target, view_substitution, subst_hom_dim.
  assert (inside : o < total entry_size es).
  {
    destruct es as [|d es]; [discriminate|].
    destruct d; try discriminate.
    - inversion declaration; subst; cbn [total entry_size]; lia.
    - destruct es as [|d es]; [discriminate|]. destruct d; try discriminate.
      inversion declaration; subst; cbn [total entry_size]; lia.
  }
  replace (var o) with (sub local (var o)) at 1 by now apply up_sub_keeps.
  pose proof (el_of_fibration_width _ _ _ target (var 0)) as width.
  change (Forall (fun D => length (data D) = fib_size) (value_families (itself (var 0) (Fam v s G)))) in width.
  destruct (value_projections_substitution local _ width) as [total_eq map_eq].
  rewrite <- unchanged at 1.
  apply transport_inputs_substitution; [|exact total_eq|exact map_eq].
  apply up_sub_keeps. lia.
Qed.

Corollary recorded_cell_transport_inputs_substitution f es A rs o k g B t u v s G r :
  declared es = (A, rs, o) -> A = cell k g B t u ->
  el_of es (target_of B) = Some (Fam v s G) ->
  Forall (fun S => recorded es S r) (inputs (view (pT (cell_transport es)))) ->
  Forall (fun S => recorded (substitute_entries f es) S r)
    (inputs (view (pT (cell_transport (substitute_entries f es))))).
Proof.
  intros declaration shape family records.
  rewrite (cell_transport_inputs_substitution f es A rs o k g B t u v s G declaration shape family).
  unfold sub_args. rewrite Forall_map.
  eapply Forall_impl; [|exact records].
  intros S. apply recorded_substituted_entries.
Qed.
