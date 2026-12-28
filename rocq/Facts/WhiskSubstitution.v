(* Ambient substitution in whiskering without postcomposition. *)
From CaTTExp.Facts Require Import CompositionSubstitution ConeSubstitution NamedTermSubstitution.
From CaTTExp.Kernel Require Import Named.
Import ListNotations.

Definition sub_plugs f (ps : plugs) : plugs :=
  map (option_map (fun '(Xs,t) => (sub_args f Xs, sub f t))) ps.

Lemma subst_hom_inputs f H : inputs (sub_hom f H) = sub_args f (inputs H).
Proof. destruct H as [[[Xs Z]|] gap fs]; reflexivity. Qed.

Local Lemma subst_hom_output f H :
  base_of H <> None -> output (sub_hom f H) = sub f (output H).
Proof. destruct H as [[[Xs Z]|] gap fs]; [reflexivity|now intros]. Qed.

Lemma input_length_substitution f H :
  length (inputs (sub_hom f H)) = length (inputs H).
Proof. rewrite subst_hom_inputs. apply length_map. Qed.

Lemma sub_plugs_app f ps qs : sub_plugs f (ps ++ qs) = sub_plugs f ps ++ sub_plugs f qs.
Proof. apply map_app. Qed.

Lemma sub_plugs_repeat_none f n : sub_plugs f (repeat None n) = repeat None n.
Proof. unfold sub_plugs. induction n; [reflexivity|]. cbn [repeat map option_map]. now rewrite IHn. Qed.

Local Lemma plug_trivial_substitution f ps : trivial (sub_plugs f ps) None = trivial ps None.
Proof. induction ps as [|[[xs t]|] ps IH]; [reflexivity|reflexivity|exact IH]. Qed.

Local Lemma plug_obs_substitution f ps o : plug_obs o (sub_plugs f ps) = plug_obs o ps.
Proof.
  revert o. induction ps as [|[[xs t]|] ps IH]; intro o.
  - reflexivity.
  - cbn [sub_plugs map option_map plug_obs]. fold sub_plugs. unfold sub_args. rewrite !length_map. now rewrite IH.
  - cbn [sub_plugs map option_map plug_obs]. fold sub_plugs. now rewrite IH.
Qed.

Local Lemma plug_ob_args_substitution f ps :
  plug_ob_args (sub_plugs f ps) = sub_args f (plug_ob_args ps).
Proof.
  induction ps as [|[[xs t]|] ps IH]; [reflexivity| |].
  - change (sub_args f xs ++ plug_ob_args (sub_plugs f ps) = sub_args f (xs ++ plug_ob_args ps)).
    now rewrite IH, subst_args_app.
  - exact IH.
Qed.

Local Lemma plug_map_args_substitution f ps :
  plug_map_args (sub_plugs f ps) = sub_args f (plug_map_args ps).
Proof.
  induction ps as [|[[xs t]|] ps IH]; [reflexivity| |].
  - change (sub f t :: plug_map_args (sub_plugs f ps) = sub_args f (t :: plug_map_args ps)).
    now rewrite IH.
  - exact IH.
Qed.

Local Lemma sub_face_args f H : face_args (sub_hom f H) = sub_args f (face_args H).
Proof.
  destruct H as [domain gap fs]. unfold face_args, sub_hom.
  cbn [faces]. induction fs as [|[[k t] u] fs IH]; [reflexivity|].
  cbn [map flat_map sub_args app]. now rewrite IH.
Qed.

Local Lemma flat_ins_substitution f Xs ps :
  flat_ins (sub_args f Xs) (sub_plugs f ps) = sub_args f (flat_ins Xs ps).
Proof.
  revert ps. induction Xs as [|X Xs IH]; intros [|[[Ws p]|] ps]; try reflexivity.
  - change (sub_args f Ws ++ flat_ins (sub_args f Xs) (sub_plugs f ps) =
      sub_args f (Ws ++ flat_ins Xs ps)). now rewrite IH, subst_args_app.
  - change (sub f X :: flat_ins (sub_args f Xs) (sub_plugs f ps) =
      sub_args f (X :: flat_ins Xs ps)). now rewrite IH.
Qed.

Local Lemma whisk_hom_substitution f H ps up up' :
  base_of H <> None ->
  (forall i t, sub f (up i t) = up' i (sub f t)) ->
  sub_hom f (whisk_hom up ps None H) =
    whisk_hom up' (sub_plugs f ps) None (sub_hom f H).
Proof.
  intros base rec.
  unfold whisk_hom. rewrite subst_hom_dim, subst_hom_inputs, subst_hom_output by exact base.
  unfold sub_hom. cbn [base_of gap_of faces option_map].
  rewrite flat_ins_substitution.
  assert (gap : length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps)) =
    length (flat_ins (firstn (gap_of H) (sub_args f (inputs H))) (firstn (gap_of H) (sub_plugs f ps)))).
  {
    unfold sub_args, sub_plugs. rewrite !firstn_map.
    change (length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps)) =
      length (flat_ins (sub_args f (firstn (gap_of H) (inputs H))) (sub_plugs f (firstn (gap_of H) ps)))).
    rewrite flat_ins_substitution.
    symmetry. apply length_map.
  }
  rewrite <- gap. f_equal.
  - destruct (faces H) as [|[[k s] t] fs]; reflexivity.
  - rewrite combine_map_right, !map_map. apply map_ext.
    intros [i [[k t] u]]. cbn. now rewrite !rec.
Qed.

Local Lemma indexed_face_kinds_substitution f H {A} (F : nat -> kind -> A) :
  map (fun p => F (fst p) (fst (fst (snd p))))
    (combine (seq 0 (dim (sub_hom f H))) (faces (sub_hom f H))) =
  map (fun p => F (fst p) (fst (fst (snd p))))
    (combine (seq 0 (dim H)) (faces H)).
Proof.
  rewrite subst_hom_dim. cbn [sub_hom faces].
  rewrite combine_map_right, map_map. apply map_ext.
  intros [i [[k t] u]]. reflexivity.
Qed.

Theorem whisk_no_post_fuel_substitution f fuel ps H t :
  base_of H <> None ->
  sub_cel f (whisk_ fuel ps None (Cel H t)) =
    whisk_ fuel (sub_plugs f ps) None (Cel (sub_hom f H) (sub f t)).
Proof.
  revert H t. induction fuel as [|fuel IH].
  { intros H t base. cbn [whisk_]. rewrite plug_trivial_substitution.
    now destruct (trivial ps None). }
  intros H t base.
  set (whole := fun qs H => whisk_hom
    (fun i u => term (whisk_ fuel qs None (Cel (upto i H) u))) qs None H).
  cbn [whisk_]. rewrite plug_trivial_substitution.
  destruct (trivial ps None) eqn:trivial_case; [reflexivity|].
  cbn [hom_of term].
  rewrite input_length_substitution, plug_obs_substitution.
  fold whole.
  destruct (plug_obs (S (length (inputs H))) ps) as [[D1 qs] o1].
  destruct (plug_maps o1 0 qs) as [[D3 generic_plugs] o3].
  cbn [sub_cel hom_of term].
  apply (f_equal2 Cel).
  - unfold whole. apply whisk_hom_substitution; [exact base|].
    intros i u.
    pose proof (f_equal term (IH (upto i H) u base)) as equation.
    change (sub f (term (whisk_ fuel ps None (Cel (upto i H) u))) =
      term (whisk_ fuel (sub_plugs f ps) None (Cel (sub_hom f (upto i H)) (sub f u)))) in equation.
    now rewrite subst_hom_upto in equation.
  - cbn [term]. rewrite subst_gencoh. rewrite subst_hom_inputs, subst_hom_output by exact base.
    rewrite !generic_substitution.
    rewrite (indexed_face_kinds_substitution f H (fun i k => (k,var (o3+2*i),var (o3+2*i+1)))).
    rewrite subst_hom_dim.
    rewrite plug_ob_args_substitution, plug_map_args_substitution, sub_face_args.
    rewrite !subst_args_app. reflexivity.
Qed.

Lemma whisk_no_post_substitution f ps H t :
  base_of H <> None ->
  sub_cel f (whisk ps None (Cel H t)) =
    whisk (sub_plugs f ps) None (Cel (sub_hom f H) (sub f t)).
Proof.
  intros base. unfold whisk. cbn [hom_of]. rewrite subst_hom_dim.
  now apply whisk_no_post_fuel_substitution.
Qed.
