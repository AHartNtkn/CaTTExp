(* Reindex the exact native pair of the recursively carried successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields NamedTermSubstitution
  PostcompositionSubstitution ProjectedCenterSubstitution ProjectedComparisonPairSubstitution ProjectedSuccessorFields
  RelativeOnePairSubstitution RelativeProjectedTowerOpen RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax RenamingSyntax
  SourceSubstitution StructureSourceSubstitution Substitution UnaryNativeReflexivitySubstitution.
Import ListNotations.
Local Opaque postc.

Section Substitute.
Context (rho : nat -> tm) (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition changed := relative_projected_level_substitution level rho.

Local Lemma lifted_raw_side n :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let lifted := relative_projected_level_substitution level (fun i => var (n+i)) in
  base_of (relative_raw_hom lifted) <> None /\ faces (relative_raw_hom lifted) <> [].
Proof.
  intros based positive lifted.
  unfold lifted,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
  unfold sub_hom. cbn [relative_raw_hom base_of faces].
  split.
  - destruct (relative_raw_hom level) as [[domain|] gap fs]; [discriminate|contradiction].
  - intro empty. apply positive. now apply map_eq_nil in empty.
Qed.

Lemma relative_projected_open_substitution_at a b :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  sub_hom (up_sub 1 rho) (relative_projected_successor_open_hom W X B p D d a b level) =
    relative_projected_successor_open_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
      (sub rho a) (sub rho b) changed /\
  sub (up_sub 1 rho) (relative_projected_successor_open_base W X B p D d a b level) =
    relative_projected_successor_open_base (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
      (sub rho a) (sub rho b) changed.
Proof.
  intros based positive.
  destruct (lifted_raw_side 1 based positive) as [based' positive'].
  unfold relative_projected_successor_open_hom,relative_projected_successor_open_base,RelativeProjectedTowerSyntax.open_level.
  unfold RelativeProjectedTowerSyntax.shift.
  destruct (relative_projected_successor_fields_substitution (up_sub 1 rho) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 D) (wk 1 d) (relative_projected_level_substitution level (fun i => var (1+i)))
    (wk 1 a) (wk 1 b) (var 0) based' positive') as [first over].
  unfold RelativeProjectedTowerSubstitution.changed in first,over.
  rewrite relative_projected_level_lift_commute in first,over.
  rewrite !sub_wk_ambient in first,over.
  exact (conj first over).
Qed.

Lemma relative_projected_posted_center_substitution :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let pair := RelativeProjectedTowerSyntax.center W X B p D d x level in
  (sub rho (fst pair), sub rho (snd pair)) =
  RelativeProjectedTowerSyntax.center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) changed.
Proof.
  intros based positive pair.
  unfold pair,RelativeProjectedTowerSyntax.center.
  rewrite projected_pair_reflexive_center_substitution.
  unfold RelativeProjectedTowerSyntax.center_base,RelativeProjectedTowerSyntax.center_faces.
  rewrite RelativeProjectedTowerSubstitution.lower_base_substitution by exact based.
  rewrite RelativeProjectedTowerSubstitution.A_substitution by assumption.
  rewrite RelativeProjectedTowerSubstitution.C_substitution,RelativeProjectedTowerSubstitution.R_substitution.
  rewrite RelativeProjectedTowerSubstitution.native_substitution by exact based.
  rewrite RelativeProjectedTowerSubstitution.first_substitution,RelativeProjectedTowerSubstitution.over_substitution.
  rewrite !subst_instantiated_source. cbn [sub_args map length].
  rewrite RelativeProjectedTowerSubstitution.native_substitution by exact based.
  unfold changed,relative_projected_level_substitution. cbn [relative_open_source relative_open_target relative_open_faces].
  rewrite !map_map.
  (* Both sides reindex the original open faces by the native image of x. *)
  f_equal. apply map_ext. intros [[k u] v]. cbn beta iota.
  rewrite !subst_instantiated_source. cbn [sub_args length map].
  rewrite RelativeProjectedTowerSubstitution.native_substitution by exact based.
  reflexivity.
Qed.
Local Lemma frame_native_substitution :
  base_of (relative_raw_hom level) <> None ->
  sub (up_sub 2 rho) (RelativeProjectedTowerSyntax.frame_native D d x level) =
  RelativeProjectedTowerSyntax.frame_native (sub rho D) (sub rho d) (sub rho x) changed.
Proof.
  intro based.
  unfold RelativeProjectedTowerSyntax.frame_native,relative_projected_successor_native.
  change (sub (up_sub 2 rho) (term ?c)) with (term (sub_cel (up_sub 2 rho) c)).
  rewrite postc_substitution.
  2: { change (base_of (sub_hom (fun i => var (2+i)) (relative_raw_hom level)) <> None).
       destruct (relative_raw_hom level) as [[base|] gap fs]; [discriminate|contradiction]. }
  rewrite subst_hom_with_face,!sub_wk_ambient.
  unfold RelativeProjectedTowerSyntax.native_frame,RelativeProjectedTowerSyntax.shift2.
  change (term (postc (Cel (with_face (relative_raw_hom (relative_projected_level_substitution
    (relative_projected_level_substitution level (fun i => var (2+i))) (up_sub 2 rho)))
    Eq (wk 2 (sub rho x)) (var 1)) (var 0)) (wk 2 (sub rho D)) (wk 2 (sub rho d))) =
    term (postc (Cel (with_face (relative_raw_hom (relative_projected_level_substitution changed (fun i => var (2+i))))
    Eq (wk 2 (sub rho x)) (var 1)) (var 0)) (wk 2 (sub rho D)) (wk 2 (sub rho d)))).
  now rewrite relative_projected_level_lift_commute.
Qed.

Local Lemma frame_fields_substitution :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  sub_hom (up_sub 2 rho) (RelativeProjectedTowerSyntax.frame_hom W X B p D d x level) =
  RelativeProjectedTowerSyntax.frame_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) changed /\
  sub (up_sub 2 rho) (RelativeProjectedTowerSyntax.frame_base W X B p D d x level) =
  RelativeProjectedTowerSyntax.frame_base (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) changed.
Proof.
  intros based positive.
  unfold RelativeProjectedTowerSyntax.frame_hom,RelativeProjectedTowerSyntax.frame_base.
  destruct (lifted_raw_side 2 based positive) as [based' positive'].
  destruct (relative_projected_successor_fields_substitution (up_sub 2 rho) (wk 2 W) (wk 2 X)
    (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) (RelativeProjectedTowerSyntax.native_frame level)
    (wk 2 x) (var 1) (RelativeProjectedTowerSyntax.frame_native D d x level) based' positive') as [first_at over_at].
  unfold RelativeProjectedTowerSubstitution.changed in first_at,over_at.
  rewrite frame_native_substitution,!sub_wk_ambient in first_at,over_at by exact based.
  unfold RelativeProjectedTowerSyntax.native_frame,RelativeProjectedTowerSyntax.shift2 in first_at,over_at.
  rewrite relative_projected_level_lift_commute in first_at,over_at.
  exact (conj first_at over_at).
Qed.

Local Lemma native_center_substitution :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let pair := RelativeProjectedTowerSyntax.native_center W X B p D d x level in
  (sub rho (fst pair), sub rho (snd pair)) =
  RelativeProjectedTowerSyntax.native_center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) changed.
Proof.
  intros based positive pair.
  unfold pair,RelativeProjectedTowerSyntax.native_center.
  rewrite projected_native_pair_center_substitution by exact positive.
  (* Only the internal source and terminal point are both specialized to x. *)
  pose proof (relative_projected_open_substitution_at x x based positive) as [H_at B_at].
  unfold RelativeProjectedTowerSyntax.C2,RelativeProjectedTowerSyntax.R2,RelativeProjectedTowerSyntax.shift1.
  rewrite <- ty_of_substitution,H_at.
  rewrite diagonal_compared_over_substitution.
  - rewrite !sub_wk_ambient.
    assert (commute : forall i, up_sub 2 rho (1+i) = wk 1 (up_sub 1 rho i)).
    { intro i. rewrite <- up_sub_shift. symmetry. apply up_sub_nested. }
    assert (hom_wk : forall H, sub_hom (up_sub 2 rho) (sub_hom (fun i => var (1+i)) H) =
      sub_hom (fun i => var (1+i)) (sub_hom (up_sub 1 rho) H)).
    { intro H. transitivity (sub_hom (fun i => up_sub 2 rho (1+i)) H).
      - apply RelativeOnePairSubstitution.sub_hom_comp. reflexivity.
      - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp.
        intro i. rewrite <- wk_as_sub. symmetry. apply commute. }
    assert (term_wk : forall t, sub (up_sub 2 rho) (wk 1 t) = wk 1 (sub (up_sub 1 rho) t)).
    { intro t. rewrite !wk_as_sub.
      transitivity (sub (fun i => up_sub 2 rho (1+i)) t).
      - apply sub_tm_comp. reflexivity.
      - symmetry. apply sub_tm_comp. intro i. rewrite <- wk_as_sub. symmetry. apply commute. }
    rewrite hom_wk,H_at,term_wk,B_at.
    pose proof (relative_projected_posted_center_substitution based positive) as c.
    pose proof (f_equal fst c) as c_first. pose proof (f_equal snd c) as c_over.
    cbn [fst snd] in c_first,c_over.
    rewrite c_first,c_over. reflexivity.
  - unfold relative_projected_successor_open_hom,relative_projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom,RelativeProjectedTowerSyntax.lower_hom,relative_open_hom.
    discriminate.
  - unfold relative_projected_successor_open_hom,relative_projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    cbn [sub_hom with_face faces]. intro empty. apply map_eq_nil in empty. apply app_eq_nil in empty.
    destruct empty as [_ impossible]. discriminate.
Qed.

Theorem relative_projected_posted_pair_substitution q :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let pair := relative_projected_posted_pair W X B p D d x y level q in
  (sub rho (fst pair), sub rho (snd pair)) =
  relative_projected_posted_pair (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) (sub rho y) changed (sub rho q).
Proof.
  intros based positive pair.
  unfold pair,relative_projected_posted_pair,RelativeProjectedTowerSyntax.pair_at_native.
  rewrite projected_comparison_pair_action_substitution.
  - destruct (frame_fields_substitution based positive) as [H_at B_at].
    pose proof (native_center_substitution based positive) as center.
    pose proof (f_equal fst center) as first. pose proof (f_equal snd center) as over.
    cbn [fst snd] in first,over.
    rewrite !sub_wk_ambient,B_at,first,over.
    assert (faces_same : map (fun '(k,l,r) => (k,sub (up_sub 2 rho) l,sub (up_sub 2 rho) r))
      (faces (RelativeProjectedTowerSyntax.frame_hom W X B p D d x level)) =
      faces (RelativeProjectedTowerSyntax.frame_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p)
        (sub rho D) (sub rho d) (sub rho x) changed)).
    { exact (f_equal faces H_at). }
    rewrite faces_same.
    unfold RelativeProjectedTowerSyntax.S. now rewrite <- ty_of_substitution.
  - unfold RelativeProjectedTowerSyntax.frame_hom,relative_projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    cbn [with_face faces]. intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.
End Substitute.

Lemma relative_projected_level_ext W X a b :
  relative_raw_hom a = relative_raw_hom b ->
  relative_open_hom W X a = relative_open_hom W X b ->
  relative_open_base a = relative_open_base b ->
  relative_posted_first a = relative_posted_first b ->
  relative_posted_over a = relative_posted_over b ->
  a = b.
Proof.
  destruct a as [Ha fa la ra Pa pa qa], b as [Hb fb lb rb Pb pb qb].
  unfold relative_open_hom. cbn [relative_raw_hom relative_open_faces relative_open_source relative_open_target
    relative_open_base relative_posted_first relative_posted_over with_face base_of gap_of faces].
  intros -> same -> -> ->.
  injection same as fields.
  apply app_inj_tail in fields as [-> endpoints].
  injection endpoints as -> ->. reflexivity.
Qed.

Theorem relative_projected_successor_level_substitution rho W X B p D d x y level :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let changed := relative_projected_level_substitution level rho in
  relative_projected_level_substitution (relative_projected_successor_level W X B p D d x y level) rho =
  relative_projected_successor_level (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho D) (sub rho d)
    (sub rho x) (sub rho y) changed.
Proof.
  intros based positive changed.
  destruct (relative_projected_open_substitution_at rho W X B p D d level x y based positive) as [H_action base_action].
  destruct (RelativeProjectedPostedSubstitution.lifted_raw_side level 1 based positive)
    as [based' positive'].
  pose proof (relative_projected_posted_pair_substitution (up_sub 1 rho) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 D) (wk 1 d) (wk 1 x) (wk 1 y) (relative_projected_level_substitution level (fun i => var (1+i)))
    (var 0) based' positive') as pair_action.
  unfold RelativeProjectedPostedSubstitution.changed in pair_action.
  rewrite relative_projected_level_lift_commute,!sub_wk_ambient in pair_action.
  apply (relative_projected_level_ext (sub rho W) (sub rho X)).
  - unfold relative_projected_level_substitution,relative_projected_successor_level,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. now rewrite subst_hom_with_face.
  - pose proof (relative_open_hom_substitution rho W X
      (relative_projected_successor_level W X B p D d x y level)) as same.
    unfold RelativeProjectedTowerSubstitution.Hchanged, RelativeProjectedTowerSubstitution.changed,
      RelativeProjectedTowerSubstitution.Hopen in same.
    rewrite <- same, <- !relative_projected_successor_open_shape. exact H_action.
  - exact base_action.
  - exact (f_equal fst pair_action).
  - exact (f_equal snd pair_action).
Qed.
