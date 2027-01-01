(* Judgments preserved by an equality-spine successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition DiagonalComparedFields RelativeProjectedTowerSyntax UnaryPostCongruence UnaryPostWhiskSyntax.
Import ListNotations.

Section Level.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Local Definition Raw := ty_of (relative_raw_hom level).
Local Definition A := ty_of (unary_post_result_hom D d (relative_raw_hom level)).
Local Definition O := relative_open_hom W X level.
Local Definition C := ty_of O.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition raw_shift (i : nat) := var (1+i).
Local Definition open_native :=
  RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d)
    (relative_projected_level_substitution level raw_shift) (var 0).
Local Definition first := relative_posted_first level.
Local Definition over := relative_posted_over level.
Local Definition reindexed_first := sub_ty (fun i => match i with 0 => open_native | S n => var (1+n) end) C.
Local Definition reindexed_over := sub_ty (fun i =>
  match i with 0 => first | 1 => open_native | S (S n) => var (1+n) end) R.

Record relative_projected_level_typed : Prop := {
  relative_level_raw_shape : relative_raw_hom level = Hom (Some ([W],X)) 1 (faces (relative_raw_hom level));
  relative_level_raw_faces : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces (relative_raw_hom level));
  relative_level_raw_nonempty : faces (relative_raw_hom level) <> [];
  relative_level_raw_formed : derivable Sigma (j_ty Gamma Raw);
  relative_level_posted_formed : derivable Sigma (j_ty Gamma A);
  relative_level_open_faces : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (relative_open_faces level);
  relative_level_open_formed : derivable Sigma (j_ty (A :: Gamma) C);
  relative_level_open_base_typed :
    derivable Sigma (j_tm (A :: Gamma) (relative_open_base level)
      (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) O)));
  relative_level_open_over_formed : derivable Sigma (j_ty (C :: A :: Gamma) R);
  relative_level_canonical_first_typed : derivable Sigma (j_tm (Raw :: Gamma) first reindexed_first);
  relative_level_canonical_over_typed : derivable Sigma (j_tm (Raw :: Gamma) over reindexed_over)
}.

Local Definition returns t := eqT (wk_ty 1 Raw) (compose_open_terms t
  (UnaryPostCongruence.F W X D d (faces (relative_raw_hom level)))) (var 0).
Local Definition covers t :=
  eqT (wk_ty 1 A) (var 0)
    (compose_open_terms (UnaryPostCongruence.F W X D d (faces (relative_raw_hom level))) t).
Definition relative_projected_level_reflection : Prop :=
  exists recover unit eta,
    derivable Sigma (j_tm (A :: Gamma) recover (wk_ty 1 Raw)) /\
    derivable Sigma (j_tm (Raw :: Gamma) unit (returns recover)) /\
    derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 (covers recover))).
End Level.
