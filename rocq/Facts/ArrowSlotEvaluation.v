(* Evaluating a coherence whose top generator grafts a nullary slot. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowTensorMapShape ArrowTensorTopCells CompositeEvaluation
  NullaryWhiskCoherence RenamingSyntax.
Import ListNotations.

Definition named_term names t := exists x, t = var x /\ In x names.

Lemma slot_argument_word pre o L X R :
  length pre = S o ->
  map (fun i => nth i (pre ++ rev (map var (L ++ X :: R))) (var 0))
    (arrow_map_sources o (length L) (length R)) = map var (L ++ X :: R).
Proof.
  intro width. rewrite arrow_map_sources_seq, <- width.
  pose proof (reversed_argument_block tm (var 0) pre (map var (L ++ X :: R))) as block.
  rewrite length_map, length_app in block. exact block.
Qed.

Lemma slot_value_application D names (label : nat -> list gcell) C A pre o k j L X R c e :
  length pre = S o ->
  let s := pre ++ rev (map var (L ++ X :: R)) in
  let st := State var (seq 0 (length C)) in
  length s = length C ->
  Forall (named_term names) s ->
  (forall x, In x names -> value_of D names (var x) (label x)) ->
  (forall x, In x (L ++ R) -> label x = [GE x]) ->
  nth k s (var 0) = var c -> label c = [GN c (map GE (L ++ X :: R))] ->
  nth j s (var 0) = var e -> label e = [GN e []] ->
  ct C st ->
  the_cell (now C st) (rest st) A
    [arrow_tensor_generator (arrow_map_left o (length L) (length R)) (arrow_map_right o (length R)) k j] ->
  value_of D names (coh C A s) [arrow_tensor_generator L R c e].
Proof.
  intro width. cbn zeta. set (s := pre ++ rev (map var (L ++ X :: R))).
  intros size args var_value edges top top_value plug plug_value pasted schema.
  set (rho := fun i => match nth i s (var 0) with var x => x | _ => 0 end).
  set (v := fun i => label (rho i)).
  set (Ln := arrow_map_left o (length L) (length R)).
  set (Rn := arrow_map_right o (length R)).
  set (Xn := arrow_map_slot o (length R)).
  pose proof (slot_argument_word pre o L X R width) as word. fold s in word.
  change (map (fun i => nth i s (var 0)) (Ln ++ Xn :: Rn) = map var (L ++ X :: R)) in word.
  assert (blocks : map rho Ln = L /\ rho Xn = X /\ map rho Rn = R).
  { assert (indices : map rho (Ln ++ Xn :: Rn) = L ++ X :: R).
    { set (decode := fun t => match t with var x => x | _ => 0 end).
      change (map (fun i => decode (nth i s (var 0))) (Ln ++ Xn :: Rn) = L ++ X :: R).
      rewrite <- (map_map (fun i => nth i s (var 0)) decode), word, map_map. apply map_id. }
    rewrite map_app in indices. cbn [map] in indices.
    assert (sizes : length (map rho Ln) = length L).
    { unfold Ln, arrow_map_left. now rewrite length_map, length_rev, length_seq. }
    assert (left : map rho Ln = L).
    { apply (f_equal (firstn (length L))) in indices.
      rewrite !firstn_app, sizes, !Nat.sub_diag in indices.
      cbn [firstn app] in indices. rewrite !app_nil_r, !firstn_all2 in indices by lia.
      exact indices. }
    rewrite left in indices. apply app_inv_head in indices. now inversion indices. }
  destruct blocks as (left & slot & right).
  assert (island : forall x, In x (Ln ++ Rn) -> v x = [GE (rho x)]).
  { intros x present. unfold v. apply edges. rewrite <- left, <- right, <- map_app. now apply in_map. }
  assert (top_name : rho k = c) by (unfold rho; now rewrite top).
  assert (plug_name : rho j = e) by (unfold rho; now rewrite plug).
  assert (outer : v k = [GN (rho k) (map GE (map rho (Ln ++ Xn :: Rn)))]).
  { unfold v. rewrite map_app. cbn [map]. now rewrite left, slot, right, top_name. }
  assert (inner : v j = [GN (rho j) []]) by (unfold v; now rewrite plug_name).
  pose proof (nullary_whisk_value_image v rho j Ln Xn Rn k island inner outer) as image.
  rewrite left, right, top_name, plug_name in image.
  unfold arrow_tensor_generator in *. rewrite <- image.
  eapply value_coh with (st := State var (seq 0 (length C))).
  - exact pasted.
  - cbn [kappa]. rewrite sub_ty_identity by (intro i; reflexivity). exact schema.
  - intros i bound. apply in_seq in bound. cbn [rest] in bound.
    assert (present : In (nth i s (var 0)) s) by (apply nth_In; lia).
    apply Forall_forall with (x := nth i s (var 0)) in args; [|exact present].
    destruct args as (x & arg & declared).
    unfold v, rho. now rewrite arg; apply var_value.
Qed.
