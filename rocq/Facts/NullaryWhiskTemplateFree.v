(* The declarations and displayed result of a nullary whisk are operation-free. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointTyping
  ContractionReflexivityTyping RenamingSyntax.
Import ListNotations.

Local Lemma nullary_whisk_free_context_stars n : Forall operation_free_ty (repeat star n).
Proof. induction n; cbn [repeat]; constructor; assumption || constructor. Qed.

Local Lemma nullary_whisk_free_map_indices m n o :
  operation_free_ty (wk_ty m (reflexivity_map_indices n o)).
Proof.
  rewrite reflexivity_map_indices_weaken. unfold reflexivity_map_indices.
  constructor; [apply Forall_map, Forall_forall; intros|]; constructor.
Qed.

Local Lemma nullary_whisk_free_lower_map m n l r span :
  operation_free_ty (wk_ty m (maps (map (lower n) (vs 0 l ++ vs r span)) (var 2))).
Proof.
  change (operation_free_ty (maps (map (wk m) (map (lower n) (vs 0 l ++ vs r span))) (var (m+2)))).
  constructor; [|constructor].
  rewrite !map_app. apply Forall_app; split; unfold vs; rewrite !map_map;
    apply Forall_map, Forall_forall; intros; constructor.
Qed.

Local Lemma nullary_whisk_free_coh m D R x d :
  Forall operation_free_ty D -> operation_free_ty R ->
  operation_free (wk m (coh D R (var x :: vs 3 d))).
Proof.
  intros D_free R_free.
  change (operation_free (coh D R (var (m+x) :: map (wk m) (vs 3 d)))).
  constructor; try assumption. constructor; [constructor|].
  unfold vs. rewrite map_map. apply Forall_map, Forall_forall; intros; constructor.
Qed.

Local Lemma nullary_whisk_template_free_weakened left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall operation_free_ty (nullary_template_A H :: nullary_template_D H) /\
  (forall n, operation_free_ty (wk_ty n (nullary_template_A H))) /\
  (forall n, operation_free_ty (wk_ty n (nullary_template_result H))).
Proof.
  cbn zeta. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct (nullary_template_base (left ++ X :: right) Z (length left)) as (D & A).
    cbn zeta in D, A. rewrite D, A, nullary_template_result_base.
    split.
    + constructor; [apply nullary_whisk_free_map_indices|].
      constructor; [constructor; constructor|apply nullary_whisk_free_context_stars].
    + split.
      * intros n. rewrite wk_ty_plus. apply nullary_whisk_free_map_indices.
      * intros n. unfold nullary_template_left, nullary_template_right.
        apply nullary_whisk_free_lower_map.
  - change (Hom (Some (left ++ X :: right,Z)) (length left) (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) k t u).
    rewrite nullary_D_snoc, nullary_A_snoc, nullary_template_result_snoc.
    pose proof (nullary_symbolic_endpoint_lower left X right Z fs false) as src.
    pose proof (nullary_symbolic_endpoint_lower left X right Z fs true) as tgt.
    cbn zeta in src, tgt.
    cbn iota in src, tgt. rewrite src, tgt.
    set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    destruct IH as (context & A_free & R_free). split.
    + constructor.
      * constructor; [apply A_free|constructor|constructor].
      * constructor; [apply A_free|exact context].
    + split.
      * intros n. change (operation_free_ty (cell k (length left)
          (wk_ty n (wk_ty 2 (nullary_template_A H))) (var (n+1)) (var (n+0)))).
        constructor; [rewrite wk_ty_plus; apply A_free|constructor|constructor].
      * intros n. change (operation_free_ty (cell k (length left)
          (wk_ty n (wk_ty 2 (nullary_template_result H)))
          (wk n (coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
            (var 2 :: vs 3 (nullary_template_depth H))))
          (wk n (coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
            (var 1 :: vs 3 (nullary_template_depth H)))))).
        assert (old_free : operation_free_ty (nullary_template_result H)).
        { specialize (R_free 0). unfold wk_ty in R_free. now rewrite ren_ty_id in R_free. }
        constructor; [rewrite wk_ty_plus; apply R_free| |];
          now apply nullary_whisk_free_coh.
Qed.

Lemma nullary_whisk_template_free left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall operation_free_ty (nullary_template_A H :: nullary_template_D H) /\
  operation_free_ty (nullary_template_result H).
Proof.
  cbn zeta.
  destruct (nullary_whisk_template_free_weakened left X right Z fs) as (context & _ & result).
  split; [exact context|]. specialize (result 0).
  unfold wk_ty in result. now rewrite ren_ty_id in result.
Qed.

Lemma nullary_whisk_template_nonstar left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  nullary_template_result H <> star.
Proof.
  destruct fs as [|[[k t] u] fs] using rev_ind; cbn zeta.
  - rewrite nullary_template_result_base. discriminate.
  - change (Hom (Some (left ++ X :: right,Z)) (length left) (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) k t u).
    rewrite nullary_template_result_snoc. discriminate.
Qed.
