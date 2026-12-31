From Stdlib Require Import Streams.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import SharedArgumentSubstitution.
From CaTTExp.Facts Require Import SharedPullbackSignature.
Import ListNotations.

Local Definition read_weakening depth (arg : prepared_argument) :=
  force_term (Str_nth depth (weakened_argument arg)).

Local Definition prepared_star_types F G bs :=
  let '(F, G) := star_ends F G in
  let F' := wkv 1 F in let G' := wkv 1 G in
  let '(E, p) := read_prepared_pair (prepared_value_projections F') in
  let '(N, q) := read_prepared_pair (prepared_value_projections G') in
  let X := val_source F' in
  star_boundary_types (maps [val_total F] (val_total G))
    (eqT (maps [E] X) (thenm E N X (var 0) q) p) bs.

Local Lemma prepared_star_types_exact F G bs :
  prepared_star_types F G bs = star_types F G bs.
Proof.
  unfold prepared_star_types, star_types.
  destruct (star_ends F G). now rewrite !prepared_value_projections_exact.
Qed.

Local Definition prepared_star_parts k F G bs :=
  let '(T, B) := prepared_star_types F G bs in
  match k, bs with
  | Eq, [] =>
      let '(F, G) := star_ends F G in
      let F := fst (prepared_value_projections F) in
      let G := fst (prepared_value_projections G) in
      [Inv2 (read_weakening 2 F) (read_weakening 2 G) (var 2) (var 0);
       Inv1 (read_weakening 1 F) (read_weakening 1 G); B; T]
  | _, _ => [B; T]
  end.

Definition prepared_declaration_parts es e :=
  match e with
  | star_cell k F G _ bs => prepared_star_parts k F G bs
  | _ => map (part_ty es e) (rev (seq 0 (entry_size e)))
  end.

Theorem prepared_declaration_parts_exact es e :
  prepared_declaration_parts es e = map (part_ty es e) (rev (seq 0 (entry_size e))).
Proof.
  destruct e; try reflexivity. destruct k, bs;
    cbn [prepared_declaration_parts entry_size seq rev app map part_ty];
    unfold prepared_star_parts; rewrite prepared_star_types_exact;
    repeat match goal with |- context [star_types ?F ?G ?bs] =>
      destruct (star_types F G bs) end;
    repeat match goal with |- context [star_ends ?F ?G] => destruct (star_ends F G) end;
    try reflexivity.
  unfold read_weakening. rewrite !weakened_argument_exact.
  repeat match goal with
  | |- context [original_argument (fst (prepared_value_projections ?w))] =>
      let exact := fresh in
      pose proof (prepared_value_projections_exact w) as exact;
      unfold read_prepared_pair in exact;
      let source := fresh in
      let projection := fresh in
      injection exact as source projection; rewrite source
  end. reflexivity.
Qed.
