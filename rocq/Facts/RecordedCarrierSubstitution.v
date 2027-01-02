(* Substitution of carrier-field actions at arbitrary directed face depth. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import WhiskSubstitution ConeSubstitution SourceSubstitution
  StructureSourceSubstitution Substitution.
Import ListNotations.

Local Lemma directed_carrier_pre_substitution :
  carrier_pre_substitution (fun _ _ => True).
Proof.
  intros f W u E Z g fs t _. unfold pre.
  apply WhiskSubstitution.whisk_no_post_substitution. discriminate.
Qed.

Theorem recorded_carried_substitution f d later A Z source target h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length source = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (carried self_pull d es (atom_of A [Some 1]) source target h ones x) =
  carried self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f source) (sub_args f target) (sub_args f h) (sub_args f ones) (sub f x).
Proof.
  intros base swidth iwidth es n. unfold carried.
  change (con (ordinary_motive (eMor (sub_sg f (Sg d es)) (sub_args f source)))
    (sub_ty (up_sub (sg_size (Sg d es) + sg_mor (Sg d es)) f)
      (gen_C self_pull d es (atom_of A [Some 1]) source ones))
    (sub f (point_of self_pull d es (atom_of A [Some 1]) source ones x))
    (sub_args f (h++target)) =
    con (ordinary_motive (eMor (Sg d (entries (sub_sg f (Sg d es)))) (sub_args f source)))
      (gen_C self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
        (sub_args f source) (sub_args f ones))
      (point_of self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
        (sub_args f source) (sub_args f ones) (sub f x))
      (sub_args f h ++ sub_args f target)).
  fold es. change (sg_size (Sg d es)) with n.
  change (sg_mor (Sg d es)) with (total mor_size es).
  pose proof (gen_C_from_carrier_substitution_with (fun _ _ => True) self_pull f d later A Z source ones base directed_carrier_pre_substitution I swidth) as gen_sub.
  cbv zeta in gen_sub. fold es n in gen_sub. rewrite gen_sub.
  pose proof (point_of_from_carrier_substitution_with (fun _ _ => True) self_pull f d later A Z source ones x base directed_carrier_pre_substitution I swidth iwidth) as point_sub.
  cbv zeta in point_sub. fold es n in point_sub. rewrite point_sub.
  rewrite StructureSourceSubstitution.subst_args_app.
  reflexivity.
Qed.

Theorem recorded_one_at_substitution f d later A Z source ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length source = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (one_at self_pull d es (atom_of A [Some 1]) source ones x) =
  one_at self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f source) (sub_args f ones) (sub f x).
Proof.
  intro base.
  exact (one_at_from_carrier_substitution_with (fun _ _ => True) self_pull f d later A Z source ones x
    base directed_carrier_pre_substitution I).
Qed.
