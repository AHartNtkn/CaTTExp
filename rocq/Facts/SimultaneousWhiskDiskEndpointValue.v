(* The disk contraction and the values of the recursive endpoint coherences. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping ReflexivityDeclarations
  SimultaneousWhiskCoherence SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SimultaneousWhiskTemplate
  SimultaneousWhiskValueImages SimultaneousWhiskValueVariables Substitution.
From Stdlib Require Import Lia.
Import ListNotations.

Local Lemma directed_whisk_disk_types Xs Z g fs ps :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall directed (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros _. rewrite whisk_disk_context_base.
    pose proof (SimultaneousWhiskCoherence.whisk_map_context_shapes (length Xs) ps) as shapes.
    eapply Forall_impl; [|exact shapes]. intros A [->|(Ns & W & ->)]; exact I.
  - intro directed. apply Forall_app in directed as [tail top].
    pose proof (Forall_inv top) as kind. cbn in kind. subst k.
    change (Hom (Some (Xs,Z)) g (fs ++ [(To,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) To t u).
    rewrite whisk_disk_context_snoc. specialize (IH tail).
    pose proof (Forall_inv IH) as directed_A.
    unfold whisk_disk_context in directed_A.
    constructor; [|constructor; [|exact IH]].
    + cbn [directed]. split; [reflexivity|]. apply ContractionReflexivityTyping.reflexivity_directed_weaken. exact directed_A.
    + apply ContractionReflexivityTyping.reflexivity_directed_weaken. exact directed_A.
Qed.

Lemma directed_whisk_disk_contraction Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let C := whisk_disk_context ps H in
  ct C (State var (seq 0 (length C))).
Proof.
  intros width gap kinds H C.
  assert (no_eq : Forall (fun A => ~ is_eq A) C).
  { eapply Forall_impl; [|exact (directed_whisk_disk_types Xs Z g fs ps kinds)].
    intros [|Xs' Q|[|] h A t u]; cbn [is_eq directed]; intuition discriminate. }
  apply (Logic.proj2 (equality_free_contraction _ _ no_eq)).
  split; [reflexivity|].
  destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap kinds)
    as (P & globe & formed & names).
  lazymatch type of formed with planar _ ?T => exists T end.
  exact (conj formed names).
Qed.

(* Values of the two recursive endpoint coherences of the whisk disk. *)
Definition whisk_endpoint_name (last : bool) c :=
  match c with 0 => if last then 1 else 2 | S _ => 2+c end.

Local Lemma whisk_endpoint_argument n (last : bool) c : c < S n ->
  nth c (var (if last then 1 else 2) :: vs 3 n) (var 0) = var (whisk_endpoint_name last c).
Proof.
  destruct c as [|c]; intro inside; [reflexivity|].
  unfold vs. cbn [nth whisk_endpoint_name].
  rewrite (@nth_indep tm _ c (var 0) (var (nth c (seq 3 n) 0))) by (rewrite length_map, length_seq; lia).
  now rewrite map_nth, seq_nth by lia.
Qed.

Lemma whisk_disk_lower_endpoint_value Xs Z g fs ps x y (last : bool) G ins out :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H To x y in
  let C := whisk_disk_context ps H in let N := seq 0 (length C) in
  let D := tyat C in let E := tyat (whisk_disk_context ps K) in
  let st := State var N in
  piece D N G ins out ->
  the_cell (now C st) (rest st) (sub_ty var (whisk_disk_result ps H)) [G] ->
  let G' := whisk_disk_hom ps H in let qs := whisk_disk_generic_plugs ps H in
  let n := length (whisk_disk_levels ps H) in
  let R := lower (3+n) (term (whisk qs None (Cel G' (var (if last then S n else n))))) in
  value_of E (seq 0 (length (whisk_disk_context ps K))) R [rename_generator (whisk_endpoint_name last) G].
Proof.
  intros width gap directed active H K C N D E st original old_cell G' qs n R.
  assert (endpoint : R = coh C (whisk_disk_result ps H) (var (if last then 1 else 2) :: vs 3 n)).
  { exact (whisk_disk_lower_endpoint Xs Z g fs ps last active). }
  rewrite endpoint.
  set (r := whisk_endpoint_name last).
  set (targets := seq 0 (length (whisk_disk_context ps K))).
  fold H n targets.
  assert (top_lookup : D 0 <> star).
  { unfold D, C, H. destruct fs as [|[[k t] u] fs] using rev_ind.
    - rewrite whisk_disk_context_base, whisk_map_root_lookup by exact width. discriminate.
    - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with
        (with_face (Hom (Some (Xs,Z)) g fs) k t u).
      rewrite whisk_disk_context_snoc. discriminate. }
  assert (rho_objects : forall c, D c = star -> r c = 2+c).
  { intros [|c] object; [contradiction|reflexivity]. }
  assert (target_width : length (whisk_disk_context ps K) = 2 + length C).
  { unfold K, H, C. now rewrite whisk_disk_context_snoc. }
  assert (member : forall c, In c N -> In (r c) targets).
  { unfold N, targets. intros [|c] found; apply in_seq in found; apply in_seq;
      unfold r, whisk_endpoint_name; rewrite target_width; destruct last; lia. }
  assert (lookup : forall c, In c N -> E (r c) = wk_ty 2 (D c)).
  { assert (context_shape : whisk_disk_context ps K =
      cell To g (wk_ty 2 (whisk_disk_type ps H)) (var 1) (var 0) ::
      wk_ty 1 (whisk_disk_type ps H) :: C).
    { exact (whisk_disk_context_snoc Xs Z g fs ps To x y). }
    destruct (reflexivity_ladder_lookup_snoc To g (whisk_disk_type ps H)
      (whisk_disk_argument_context ps H)) as [shift [parallel _]].
    assert (shifted : forall c, E (S (S c)) = wk_ty 2 (D c)).
    { intros j. unfold E. rewrite context_shape. exact (shift j). }
    assert (paired : E 1 = E 2).
    { unfold E. rewrite context_shape. exact parallel. }
    intros [|c] _.
    - unfold r, whisk_endpoint_name. destruct last.
      + rewrite paired. exact (shifted 0).
      + exact (shifted 0).
    - exact (shifted (S c)). }
  assert (contracted : ct C st) by apply (directed_whisk_disk_contraction Xs Z g fs ps width gap directed).
  assert (variables : forall c, In c N -> value_of E targets (var (r c)) (whisk_variable_value D r c)).
  { apply (renamed_whisk_variable_values D); try assumption.
    destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap directed) as (P & _ & tree & names).
    lazymatch type of tree with planar _ ?T => exists T end. exact (conj tree names). }
  assert (symbolic_image : image (whisk_variable_value D r) G = [rename_generator r G]).
  { eapply image_of_variable_arguments; [| |exact original].
    - intros X _ object. unfold whisk_variable_value. now rewrite object.
    - intros c Xs' Z' _ base. now apply whisk_variable_value_base with (Z := Z'). }
  replace [rename_generator r G] with (flat_map (image (whisk_variable_value D r)) [G]).
  2: { simpl flat_map. now rewrite app_nil_r, symbolic_image. }
  eapply value_coh with (st := st) (z := [G]); [exact contracted|exact old_cell|].
  intros c found. change (In c N) in found.
  assert (size : c < S n).
  { apply in_seq in found. unfold C, whisk_disk_context, whisk_disk_argument_context in found.
    cbn [length] in found. now rewrite NamedScope.tel_ctx_length in found. }
  rewrite whisk_endpoint_argument by exact size. now apply variables.
Qed.
