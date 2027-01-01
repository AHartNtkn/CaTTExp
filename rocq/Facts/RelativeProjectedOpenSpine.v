(* Retain the equality-spine shape of the field boundary as syntax. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution RelativeOnePairSubstitution RelativeProjectedSquareLevel RelativeProjectedTowerInduction
  RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax RelativeZeroInnerTransport SourceSubstitution.
Import ListNotations.

Fixpoint relative_spine_substitution rho spine :=
  match spine with
  | relative_square_spine a b h k => relative_square_spine (sub rho a) (sub rho b) (sub rho h) (sub rho k)
  | relative_spine_snoc prefix x y => relative_spine_snoc (relative_spine_substitution rho prefix) (sub rho x) (sub rho y)
  end.

Lemma relative_spine_faces_substitution rho spine :
  relative_spine_faces (relative_spine_substitution rho spine) =
    map (fun '(k,x,y) => (k,sub rho x,sub rho y)) (relative_spine_faces spine).
Proof.
  induction spine as [a b h k|prefix IH x y]; cbn [relative_spine_faces relative_spine_substitution].
  - reflexivity.
  - now rewrite map_app, IH.
Qed.

Section Open.
Context (W X B p : tm).
Local Definition shift i := var (1+i).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition level := relative_projected_diagonal_tower W X B p.
Local Definition open_at prefix y :=
  let shifted := relative_projected_level_substitution (level prefix) shift in
  let posted := RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d) shifted (wk 1 y) in
  fun i => match i with 0 => posted | S j => var (1+j) end.

Fixpoint relative_projected_open_spine spine :=
  match spine with
  | relative_square_spine a b h k =>
    relative_square_spine (wk 1 a) (wk 1 b)
      (DiagonalComparedFields.l (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 k))
      (DiagonalComparedFields.r (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 k))
  | relative_spine_snoc prefix _ y =>
    let rho := open_at prefix y in
    relative_spine_snoc (relative_spine_substitution rho (relative_projected_open_spine prefix))
      (sub rho (relative_open_source (level prefix))) (sub rho (relative_open_target (level prefix)))
  end.

Lemma relative_projected_open_spine_faces spine :
  relative_spine_faces (relative_projected_open_spine spine) = relative_open_faces (level spine).
Proof.
  induction spine as [a b h k|prefix IH x y].
  - reflexivity.
  - cbn [relative_projected_open_spine relative_spine_faces]. rewrite relative_spine_faces_substitution,IH.
    set (current := level prefix).
    set (shifted := relative_projected_level_substitution current shift).
    set (posted := RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d) shifted (wk 1 y)).
    assert (pullback : RelativeProjectedTowerSyntax.lower_hom (wk 1 W) (wk 1 X) (wk 1 D) (wk 1 d)
      shifted (wk 1 y) = sub_hom (open_at prefix y) (relative_open_hom W X current)).
    { unfold RelativeProjectedTowerSyntax.lower_hom. fold posted.
      assert (H_shift : sub_hom (up_sub 1 shift) (relative_open_hom W X current) =
        relative_open_hom (wk 1 W) (wk 1 X) shifted).
      { rewrite relative_open_hom_substitution. unfold RelativeProjectedTowerSubstitution.Hchanged,
          RelativeProjectedTowerSubstitution.changed,shift,shifted. now rewrite <- !wk_as_sub. }
      rewrite <- H_shift. apply RelativeOnePairSubstitution.sub_hom_comp.
      unfold open_at. fold current shifted posted.
      intros [|i]; [reflexivity|].
      change (sub (at_ [posted]) (up_sub 1 shift (1+i)) = var (1+i)).
      rewrite up_sub_shift. exact (SourceSubstitution.subst_args_cancel_wk [posted] (shift i)). }
    change (map (fun '(k,u,v) => (k,sub (open_at prefix y) u,sub (open_at prefix y) v)) (relative_open_faces current)
      ++ [(Eq,sub (open_at prefix y) (relative_open_source current),sub (open_at prefix y) (relative_open_target current))] =
      faces (RelativeProjectedTowerSyntax.lower_hom (wk 1 W) (wk 1 X) (wk 1 D) (wk 1 d) shifted (wk 1 y))).
    rewrite pullback. unfold relative_open_hom,sub_hom. cbn [with_face faces].
    rewrite map_app. reflexivity.
Qed.

Definition relative_projected_closed_spine spine q :=
  let current := level spine in
  relative_spine_snoc (relative_spine_substitution (at_ [q]) (relative_projected_open_spine spine))
    ((relative_open_source current)[! [q]]) ((relative_open_target current)[! [q]]).

Lemma relative_projected_closed_spine_hom spine q :
  sub_hom (at_ [q]) (relative_open_hom W X (level spine)) =
  Hom (Some ([W],X)) 1 (relative_spine_faces (relative_projected_closed_spine spine q)).
Proof.
  unfold relative_projected_closed_spine. cbn [relative_spine_faces].
  rewrite relative_spine_faces_substitution,relative_projected_open_spine_faces.
  unfold relative_open_hom,sub_hom. cbn [with_face faces base_of gap_of option_map sub_args map].
  rewrite map_app. cbn [map].
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
Qed.
End Open.
