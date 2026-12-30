(* Replacing the leaves of a grafted tree is the same as replacing the
   leaves of its arguments before inserting them into the host. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import GraftBoundary GraftedBoundaryParts.
Import ListNotations.

Local Lemma regraft_marked T :
  forall replacements,
  exists U unused,
    graft_host U = graft_host T /\
    graft_forest (graft_args T) replacements = (graft_args U,unused) /\
    graft (graft_result T) replacements = (graft_result U,unused).
Proof.
  induction T as [X K|c Ts IH] using grafted_tree_ind_nested; intro replacements.
  - destruct (graft K replacements) as [J unused] eqn:filled.
    exists (graft_input X J), unused.
    cbn [graft_host graft_args graft_forest graft_result]. now rewrite filled.
  - assert (regraft_forest : forall replacements,
      exists Us unused,
        map graft_host Us = map graft_host Ts /\
        graft_forest (graft_forest_args Ts) replacements = (graft_forest_args Us,unused) /\
        graft_forest (map graft_result Ts) replacements = (map graft_result Us,unused)).
    { clear replacements. induction IH as [|T Ts head _ tail]; intro replacements.
      - now exists [], replacements.
      - destruct (head replacements) as (U & next & host & args & result).
        destruct (tail next) as (Us & unused & hosts & arguments & results).
        exists (U :: Us), unused. split; [cbn [map]; now rewrite host, hosts|].
        split.
        + change (graft_forest (graft_args T ++ graft_forest_args Ts) replacements =
            (graft_args U ++ graft_forest_args Us,unused)).
          now rewrite graft_forest_app, args, arguments.
        + cbn [map graft_forest]. now rewrite result, results. }
    destruct (regraft_forest replacements) as (Us & unused & hosts & arguments & results).
    exists (graft_node c Us), unused.
    split; [cbn [graft_host]; now rewrite hosts|].
    split; [exact arguments|].
    cbn [graft_result graft]. fold graft_forest. now rewrite results.
Qed.

Theorem graft_associative H Ks replacements :
  length Ks = leaves H ->
  let '(args, unused) := graft_forest Ks replacements in
  graft (fst (graft H Ks)) replacements = graft H (args ++ unused).
Proof.
  intro width.
  destruct (grafted_tree_complete H Ks width) as (T & host & args).
  destruct (regraft_marked T replacements) as (U & unused & same_host & regraft_args & regraft_result).
  pose proof (graft_realize T []) as first.
  rewrite app_nil_r in first.
  rewrite <- host, <- args, first.
  cbn [fst]. rewrite regraft_args, regraft_result, <- same_host.
  symmetry. apply graft_realize.
Qed.

Local Lemma graft_result_leaves T :
  leaves (graft_result T) = sum leaves (graft_args T).
Proof.
  induction T as [X K|c Ts IH] using grafted_tree_ind_nested.
  - cbn [graft_result graft_args sum fold_right]. now rewrite Nat.add_0_r.
  - change (sum leaves (map graft_result Ts) = sum leaves (graft_forest_args Ts)).
    induction IH as [|T Ts arity _ tail]; [reflexivity|].
    change (leaves (graft_result T) + sum leaves (map graft_result Ts) =
      sum leaves (graft_args T ++ graft_forest_args Ts)).
    now rewrite sum_app, arity, tail.
Qed.

Lemma graft_result_leaf_count H Ks :
  length Ks = leaves H ->
  leaves (fst (graft H Ks)) = sum leaves Ks.
Proof.
  intros width.
  destruct (grafted_tree_complete H Ks width) as (T & host & args).
  pose proof (graft_realize T []) as filled.
  rewrite app_nil_r in filled.
  rewrite <- host, <- args, filled. apply graft_result_leaves.
Qed.
