(* Literal substitution of the higher original-projection fields. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PullbackFormation RelativeProjectedHigherSyntax
  RelativeProjectedOpenSpine RelativeProjectedTowerInduction RelativeProjectedTowerLiteral RelativeProjectedTowerSubstitution
  RelativeProjectedTowerSyntax RelativeTwoSignatureArguments RelativeTwoProjectedType SourceSubstitution.
Import ListNotations.

Local Lemma relative_spine_length spine : 2 <= length (relative_spine_faces spine).
Proof. induction spine; cbn [relative_spine_faces]; [now cbn|rewrite app_length; cbn; lia]. Qed.

Local Lemma relative_spine_faces_injective a b :
  relative_spine_faces a = relative_spine_faces b -> a = b.
Proof.
  revert b. induction a as [a b h k|prefix IH x y]; intros [a' b' h' k'|tail u v] equal.
  - cbn [relative_spine_faces] in equal. now injection equal as -> -> -> ->.
  - pose proof (f_equal (@length _) equal) as width. cbn [relative_spine_faces] in width.
    rewrite app_length in width. cbn in width. pose proof (relative_spine_length tail). lia.
  - pose proof (f_equal (@length _) equal) as width. cbn [relative_spine_faces] in width.
    rewrite app_length in width. cbn in width. pose proof (relative_spine_length prefix). lia.
  - cbn [relative_spine_faces] in equal. apply app_inj_tail in equal as [prefixes endpoints].
    rewrite (IH _ prefixes). now injection endpoints as -> ->.
Qed.

Local Definition boundary_substitution rho data :=
  {| relative_higher_apex := sub rho (relative_higher_apex data);
     relative_higher_spine := relative_spine_substitution rho (relative_higher_spine data);
     relative_higher_base := sub rho (relative_higher_base data) |}.

Local Lemma boundary_ext a b :
  relative_higher_apex a = relative_higher_apex b ->
  relative_spine_faces (relative_higher_spine a) = relative_spine_faces (relative_higher_spine b) ->
  relative_higher_base a = relative_higher_base b ->
  a = b.
Proof.
  destruct a, b. cbn. intros -> same ->.
  now rewrite (relative_spine_faces_injective _ _ same).
Qed.

Local Lemma higher_successor_substitution rho X B p old :
  boundary_substitution rho (relative_higher_successor X B p old) =
  relative_higher_successor (sub rho X) (sub rho B) (sub rho p) (boundary_substitution rho old).
Proof.
  set (W := relative_higher_apex old).
  set (spine := relative_higher_spine old).
  set (q := relative_higher_base old).
  set (old_level := relative_projected_diagonal_tower W X B p spine).
  set (new_level := relative_projected_diagonal_tower (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (relative_spine_substitution rho spine)).
  assert (level_same : relative_projected_level_substitution old_level rho = new_level)
    by apply relative_projected_diagonal_tower_substitution.
  assert (closed_same :
    sub_hom rho (sub_hom (at_ [q]) (relative_open_hom W X old_level)) =
    sub_hom (at_ [sub rho q]) (relative_open_hom (sub rho W) (sub rho X) new_level)).
  { pose proof (relative_open_hom_substitution rho W X old_level) as same.
    unfold RelativeProjectedTowerSubstitution.Hchanged, RelativeProjectedTowerSubstitution.changed,
      RelativeProjectedTowerSubstitution.Hopen in same.
    rewrite <- level_same, <- same.
    transitivity (sub_hom (fun i => sub rho (at_ [q] i)) (relative_open_hom W X old_level)).
    - apply RelativeOnePairSubstitution.sub_hom_comp. reflexivity.
    - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp.
      intros [|i]; [reflexivity|]. rewrite up_sub_shift.
      change (sub (at_ [sub rho q]) (wk 1 (rho i)) = sub rho (nth i [] (var (i-0)))).
      rewrite Nat.sub_0_r. destruct i; cbn [nth].
      all: exact (SourceSubstitution.subst_args_cancel_wk [sub rho q] (rho _)). }
  apply boundary_ext; [reflexivity| |].
  - change (relative_spine_faces (relative_spine_substitution rho
      (relative_projected_closed_spine W X B p spine q)) =
      relative_spine_faces (relative_projected_closed_spine (sub rho W) (sub rho X) (sub rho B) (sub rho p)
        (relative_spine_substitution rho spine) (sub rho q))).
    rewrite relative_spine_faces_substitution.
    unfold old_level,new_level in closed_same. rewrite !relative_projected_closed_spine_hom in closed_same.
    exact (f_equal faces closed_same).
  - change (sub rho ((relative_open_base old_level)[! [q]]) =
      (relative_open_base new_level)[! [sub rho q]]).
    rewrite <- level_same. change (sub rho ((relative_open_base old_level)[! [q]]) =
      (sub (up_sub 1 rho) (relative_open_base old_level))[! [sub rho q]]).
    now rewrite subst_instantiated_source.
Qed.

Local Lemma higher_data_substitution depth rho X B p :
  boundary_substitution rho (relative_higher_projected_data depth X B p) =
  relative_higher_projected_data depth (sub rho X) (sub rho B) (sub rho p).
Proof.
  revert B p. induction depth as [|depth IH]; intros B p.
  - cbn [relative_higher_projected_data].
    assert (hom_same : sub_hom rho
      (Hom (Some ([relative_higher_apex (relative_two_boundary X B p)],X)) 1
        (relative_spine_faces (relative_higher_spine (relative_two_boundary X B p)))) =
      Hom (Some ([relative_higher_apex (relative_two_boundary (sub rho X) (sub rho B) (sub rho p))],sub rho X)) 1
        (relative_spine_faces (relative_higher_spine (relative_two_boundary (sub rho X) (sub rho B) (sub rho p))))).
    { rewrite !relative_two_boundary_hom. apply relative_two_projected_hom_substitution. }
    apply boundary_ext; cbn [boundary_substitution relative_higher_apex relative_higher_spine relative_higher_base].
    + exact (f_equal (fun H => hd (var 0) (inputs H)) hom_same).
    + rewrite relative_spine_faces_substitution. exact (f_equal faces hom_same).
    + apply relative_two_projected_base_substitution.
  - cbn [relative_higher_projected_data].
    now rewrite higher_successor_substitution,IH,pull_substitution,diagonal_substitution.
Qed.

Theorem relative_higher_projected_hom_substitution depth rho X B p :
  sub_hom rho (relative_higher_projected_hom depth X B p) =
  relative_higher_projected_hom depth (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold relative_higher_projected_hom.
  rewrite <- higher_data_substitution.
  cbn [boundary_substitution relative_higher_apex relative_higher_spine].
  rewrite relative_spine_faces_substitution. reflexivity.
Qed.

Theorem relative_higher_projected_base_substitution depth rho X B p :
  sub rho (relative_higher_projected_base depth X B p) =
  relative_higher_projected_base depth (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold relative_higher_projected_base. rewrite <- higher_data_substitution. reflexivity.
Qed.
