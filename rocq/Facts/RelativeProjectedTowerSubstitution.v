(* Ambient substitution of the recursively carried relative comparison syntax. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair DiagonalComparedFields
  NamedTermSubstitution PostcompositionSubstitution ProjectedSuccessorFields RelativeOnePairSubstitution
  RelativeProjectedTowerSyntax RelativeTruncationComparisonStep RenamingSubstitution RenamingSyntax SignatureContextSubstitution
  SourceSubstitution StructureSourceSubstitution Substitution UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Action.
Context (rho : nat -> tm) (W X B p D d : tm) (level : relative_projected_level).
Local Definition changed := relative_projected_level_substitution level rho.
Local Definition H := relative_raw_hom level.
Local Definition faces0 := relative_open_faces level.
Local Definition source := relative_open_source level.
Local Definition target := relative_open_target level.
Local Definition Hopen := relative_open_hom W X level.
Local Definition Hchanged := relative_open_hom (sub rho W) (sub rho X) changed.
Local Definition shift i := var (1+i).

Lemma relative_open_hom_substitution :
  sub_hom (up_sub 1 rho) Hopen = Hchanged.
Proof.
  unfold Hopen,Hchanged,relative_open_hom,changed. rewrite subst_hom_with_face.
  cbn [relative_projected_level_substitution relative_open_source relative_open_target relative_open_faces].
  unfold sub_hom. cbn [base_of gap_of faces option_map sub_args map].
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma native_substitution t :
  base_of H <> None ->
  sub rho (RelativeProjectedTowerSyntax.native D d level t) =
  RelativeProjectedTowerSyntax.native (sub rho D) (sub rho d) changed (sub rho t).
Proof.
  intros based. unfold RelativeProjectedTowerSyntax.native,changed.
  change (sub rho (term ?post)) with (term (sub_cel rho post)).
  now rewrite postc_substitution by exact based.
Qed.

Local Lemma lower_hom_substitution t :
  base_of H <> None ->
  sub_hom rho (RelativeProjectedTowerSyntax.lower_hom W X D d level t) =
  RelativeProjectedTowerSyntax.lower_hom (sub rho W) (sub rho X) (sub rho D) (sub rho d) changed (sub rho t).
Proof.
  intro based. unfold RelativeProjectedTowerSyntax.lower_hom.
  fold Hchanged.
  rewrite <- (native_substitution t based), <- relative_open_hom_substitution.
  unfold Hopen.
  transitivity (sub_hom (fun i => sub rho (at_ [RelativeProjectedTowerSyntax.native D d level t] i))
    (relative_open_hom W X level)).
  - apply RelativeOnePairSubstitution.sub_hom_comp. reflexivity.
  - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp. intros [|i]; [reflexivity|].
    change (sub (at_ [sub rho (RelativeProjectedTowerSyntax.native D d level t)]) (up_sub 1 rho (1+i)) =
      sub rho (at_ [RelativeProjectedTowerSyntax.native D d level t] (1+i))).
    rewrite up_sub_shift, (SourceSubstitution.subst_args_cancel_wk [sub rho (RelativeProjectedTowerSyntax.native D d level t)]).
    destruct i; reflexivity.
Qed.

Local Lemma lower_base_substitution t :
  base_of H <> None ->
  sub rho (RelativeProjectedTowerSyntax.lower_base D d level t) = RelativeProjectedTowerSyntax.lower_base (sub rho D) (sub rho d) changed (sub rho t).
Proof.
  intro based. unfold RelativeProjectedTowerSyntax.lower_base,changed. rewrite subst_instantiated_source. cbn [sub_args map length].
  now rewrite native_substitution by exact based.
Qed.

Local Lemma first_substitution t :
  sub rho (RelativeProjectedTowerSyntax.first level t) =
  RelativeProjectedTowerSyntax.first changed (sub rho t).
Proof.
  unfold RelativeProjectedTowerSyntax.first,changed. now rewrite subst_instantiated_source.
Qed.

Local Lemma over_substitution t :
  sub rho (RelativeProjectedTowerSyntax.over level t) = RelativeProjectedTowerSyntax.over changed (sub rho t).
Proof.
  unfold RelativeProjectedTowerSyntax.over,changed. now rewrite subst_instantiated_source.
Qed.

Local Lemma A_substitution :
  base_of H <> None ->
  faces H <> [] ->
  sub_ty rho (RelativeProjectedTowerSyntax.A D d level) = RelativeProjectedTowerSyntax.A (sub rho D) (sub rho d) changed.
Proof.
  intros based positive. unfold RelativeProjectedTowerSyntax.A,changed. rewrite <- ty_of_substitution.
  now rewrite unary_post_result_hom_substitution.
Qed.

Local Lemma C_substitution :
  sub_ty (up_sub 1 rho) (RelativeProjectedTowerSyntax.C W X level) = RelativeProjectedTowerSyntax.C (sub rho W) (sub rho X) changed.
Proof.
  unfold RelativeProjectedTowerSyntax.C. rewrite <- ty_of_substitution. exact (f_equal ty_of relative_open_hom_substitution).
Qed.

Local Lemma R_substitution :
  sub_ty (up_sub 2 rho) (RelativeProjectedTowerSyntax.R W X B p level) =
  RelativeProjectedTowerSyntax.R (sub rho W) (sub rho X) (sub rho B) (sub rho p) changed.
Proof.
  unfold RelativeProjectedTowerSyntax.R. rewrite diagonal_compared_over_substitution.
  - rewrite !sub_wk_ambient.
    assert (commute : sub_hom (up_sub 2 rho) (sub_hom shift Hopen) =
      sub_hom shift (sub_hom (up_sub 1 rho) Hopen)).
    { transitivity (sub_hom (fun i => wk 1 (sub (up_sub 1 rho) (var i))) Hopen).
      - apply RelativeOnePairSubstitution.sub_hom_comp. intros [|i]; [reflexivity|].
        unfold shift. change (up_sub 2 rho (2+i) = wk 1 (up_sub 1 rho (1+i))).
        rewrite !up_sub_shift, wk_add. reflexivity.
      - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp. intro i. unfold shift. now rewrite <- wk_as_sub. }
    fold shift Hopen. rewrite commute,relative_open_hom_substitution.
    change (diagonal_compared_over (wk 2 (sub rho B)) (wk 2 (sub rho p)) (sub_hom shift Hchanged)
      (sub (up_sub 2 rho) (wk 1 (relative_open_base level))) (var 0) =
      diagonal_compared_over (wk 2 (sub rho B)) (wk 2 (sub rho p)) (sub_hom shift Hchanged)
        (wk 1 (relative_open_base changed)) (var 0)).
    rewrite (SourceSubstitution.sub_agree (wk 1 (relative_open_base level))
      (up_sub 2 rho) (up_sub 1 (up_sub 1 rho))) by (intro i; symmetry; apply up_sub_nested).
    rewrite sub_wk_ambient. reflexivity.
  - unfold relative_open_hom. discriminate.
  - unfold relative_open_hom. cbn. intro empty. apply map_eq_nil in empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.

Theorem relative_projected_successor_fields_substitution x y q :
  base_of H <> None ->
  faces H <> [] ->
  sub_hom rho (relative_projected_successor_hom W X B p D d level x y q) =
    relative_projected_successor_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
      changed (sub rho x) (sub rho y) (sub rho q) /\
  sub rho (relative_projected_successor_base W X B p D d level x y q) =
    relative_projected_successor_base (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
      changed (sub rho x) (sub rho y) (sub rho q).
Proof.
  intros based positive.
  assert (raw_shape : base_of (RelativeProjectedTowerSyntax.lower_hom W X D d level y) = Some ([W],X)).
  { unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom,with_face.
    cbn [base_of gap_of faces option_map sub_args map].
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [RelativeProjectedTowerSyntax.native D d level y]). }
  assert (gap_shape : gap_of (RelativeProjectedTowerSyntax.lower_hom W X D d level y) = 1) by reflexivity.
  assert (positive_shape : faces (RelativeProjectedTowerSyntax.lower_hom W X D d level y) <> []).
  { unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom,with_face. cbn [faces].
    intro empty. apply map_eq_nil in empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate. }
  split.
  - change (sub_hom rho (projected_successor_hom (RelativeProjectedTowerSyntax.A D d level) (RelativeProjectedTowerSyntax.C W X level) (RelativeProjectedTowerSyntax.R W X B p level)
      (RelativeProjectedTowerSyntax.native D d level x) (RelativeProjectedTowerSyntax.native D d level y)
      (RelativeProjectedTowerSyntax.first level x) (RelativeProjectedTowerSyntax.over level x) (RelativeProjectedTowerSyntax.first level y) q
      (RelativeProjectedTowerSyntax.lower_hom W X D d level y)) =
      relative_projected_successor_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
        changed (sub rho x) (sub rho y) (sub rho q)).
    rewrite projected_successor_hom_substitution.
    now rewrite A_substitution, C_substitution, R_substitution, !native_substitution, !first_substitution,
      over_substitution, lower_hom_substitution by assumption.
  - unfold relative_projected_successor_base at 1.
    assert (same : Hom (Some ([W],X)) 1 (faces (RelativeProjectedTowerSyntax.lower_hom W X D d level y)) = RelativeProjectedTowerSyntax.lower_hom W X D d level y).
    { destruct (RelativeProjectedTowerSyntax.lower_hom W X D d level y); cbn in *. subst. reflexivity. }
    rewrite <- same at 1.
    rewrite projected_successor_base_substitution by exact positive_shape.
    rewrite same.
    now rewrite A_substitution, C_substitution, R_substitution, !native_substitution, !first_substitution,
      !over_substitution, lower_hom_substitution, lower_base_substitution by assumption.
Qed.
End Action.

Lemma relative_projected_level_substitution_comp level rho sigma tau :
  (forall i, sub sigma (rho i) = tau i) ->
  relative_projected_level_substitution (relative_projected_level_substitution level rho) sigma =
  relative_projected_level_substitution level tau.
Proof.
  intro action. destruct level as [raw open_faces left right base first last].
  unfold relative_projected_level_substitution.
  cbn [relative_raw_hom relative_open_faces relative_open_source relative_open_target
    relative_open_base relative_posted_first relative_posted_over].
  unfold RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom].
  rewrite (RelativeOnePairSubstitution.sub_hom_comp raw rho sigma tau action).
  assert (lift : forall t, sub (up_sub 1 sigma) (sub (up_sub 1 rho) t) = sub (up_sub 1 tau) t).
  { intro t. apply sub_tm_comp,up_sub_comp. exact action. }
  rewrite !lift, map_map.
  f_equal. apply map_ext. intros [[k u] v]. cbn beta iota. now rewrite !lift.
Qed.

Lemma relative_projected_level_lift_commute rho level n :
  relative_projected_level_substitution
    (relative_projected_level_substitution level (fun i => var (n+i))) (up_sub n rho) =
  relative_projected_level_substitution
    (relative_projected_level_substitution level rho) (fun i => var (n+i)).
Proof.
  transitivity (relative_projected_level_substitution level (fun i => wk n (rho i))).
  - apply relative_projected_level_substitution_comp. intro i.
    change (up_sub n rho (n+i) = wk n (rho i)). now rewrite up_sub_shift.
  - symmetry. apply relative_projected_level_substitution_comp. intro i. now rewrite <- wk_as_sub.
Qed.

Lemma relative_projected_level_substitution_identity level :
  relative_projected_level_substitution level var = level.
Proof.
  destruct level as [raw faces0 left right base first last].
  destruct raw as [[[inputs output]|] gap chain].
  all: assert (raw_same : forall fs : list (kind * tm * tm), map (fun '(k,u,v) => (k,sub var u,sub var v)) fs = fs).
  all: try (intro fs; induction fs as [|[[k u] v] tail IH]; [reflexivity|];
    cbn [map]; rewrite IH, !sub_tm_identity by (intro i; reflexivity); reflexivity).
  all: assert (open_same : forall t, sub (up_sub 1 var) t = t).
  all: try (intro t; apply sub_tm_identity, up_sub_identity; intro i; reflexivity).
  all: assert (open_faces_same : map (fun '(k,u,v) => (k,sub (up_sub 1 var) u,sub (up_sub 1 var) v)) faces0 = faces0).
  all: try (induction faces0 as [|[[k u] v] tail IH]; [reflexivity|]; cbn [map];
    now rewrite IH,!open_same).
  all: unfold relative_projected_level_substitution, RelativeProjectedTowerSyntax.H, sub_hom.
  all: cbn [relative_raw_hom relative_open_faces relative_open_base relative_open_source
    relative_open_target relative_posted_first relative_posted_over base_of gap_of faces option_map].
  all: rewrite raw_same,open_faces_same,!open_same.
  - rewrite sub_args_identity,sub_tm_identity by (intro i; reflexivity). reflexivity.
  - reflexivity.
Qed.

Lemma relative_projected_level_substitution_cancel level args :
  relative_projected_level_substitution
    (relative_projected_level_substitution level (fun i => var (length args+i))) (at_ args) = level.
Proof.
  rewrite (relative_projected_level_substitution_comp _ _ _ var)
    by (intro i; exact (SourceSubstitution.subst_args_cancel_wk args (var i))).
  apply relative_projected_level_substitution_identity.
Qed.

Lemma relative_projected_successor_open_at W X B p D d x y level q :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  sub_hom (at_ [q]) (relative_projected_successor_open_hom W X B p D d x y level) =
    relative_projected_successor_hom W X B p D d level x y q /\
  sub (at_ [q]) (relative_projected_successor_open_base W X B p D d x y level) =
    relative_projected_successor_base W X B p D d level x y q.
Proof.
  intros based positive.
  assert (based' : base_of (relative_raw_hom (RelativeProjectedTowerSyntax.open_level level)) <> None).
  { unfold RelativeProjectedTowerSyntax.open_level,relative_projected_level_substitution.
    cbn [relative_raw_hom]. unfold RelativeProjectedTowerSyntax.H.
    destruct (relative_raw_hom level) as [[domain|] gap chain]; [discriminate|contradiction]. }
  assert (positive' : faces (relative_raw_hom (RelativeProjectedTowerSyntax.open_level level)) <> []).
  { unfold RelativeProjectedTowerSyntax.open_level,relative_projected_level_substitution.
    cbn [relative_raw_hom]. unfold RelativeProjectedTowerSyntax.H,sub_hom. cbn [faces].
    intro empty. apply positive. now apply map_eq_nil in empty. }
  pose proof (relative_projected_successor_fields_substitution (at_ [q]) (wk 1 W) (wk 1 X)
     (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) (RelativeProjectedTowerSyntax.open_level level)
     (wk 1 x) (wk 1 y) (var 0) based' positive') as [first over].
  assert (cancel : relative_projected_level_substitution (RelativeProjectedTowerSyntax.open_level level) (at_ [q]) = level).
  { unfold RelativeProjectedTowerSyntax.open_level,RelativeProjectedTowerSyntax.shift.
    exact (relative_projected_level_substitution_cancel level [q]). }
  unfold changed in first,over.
  rewrite cancel, !(SourceSubstitution.subst_args_cancel_wk [q]) in first,over.
  exact (conj first over).
Qed.
