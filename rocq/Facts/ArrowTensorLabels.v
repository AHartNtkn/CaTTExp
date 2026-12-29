(* Variable values and generator shapes in a tensor-template context. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowTensorMapShape ArrowTensorTemplate ArrowTensorTopCells
  NullaryWhiskCoherence.
Import ListNotations.

Definition tensor_label_value H l r c :=
  let o := arrow_tensor_template_output H in
  if c <? 3 then [GN c []]
  else if c <? o then [GN c (map GE (arrow_map_sources o l r))]
  else [GE c].

Lemma tensor_label_interval H l r c :
  c < 3 -> tensor_label_value H l r c = [GN c []].
Proof. intro lower. unfold tensor_label_value. now rewrite (Logic.proj2 (Nat.ltb_lt _ _) lower). Qed.

Lemma tensor_label_outer H l r c :
  3 <= c < arrow_tensor_template_output H ->
  tensor_label_value H l r c = [GN c (map GE (arrow_map_sources (arrow_tensor_template_output H) l r))].
Proof.
  intros [lower upper]. unfold tensor_label_value.
  now rewrite (Logic.proj2 (Nat.ltb_ge _ _) lower), (Logic.proj2 (Nat.ltb_lt _ _) upper).
Qed.

Lemma tensor_label_object H l r c :
  arrow_tensor_template_output H <= c -> tensor_label_value H l r c = [GE c].
Proof.
  intro above. unfold tensor_label_value.
  pose proof (Logic.proj2 (Nat.ltb_ge c 3) ltac:(unfold arrow_tensor_template_output in above; lia)) as lower.
  now rewrite lower, (Logic.proj2 (Nat.ltb_ge _ _) above).
Qed.

Section Labels.
Context (left : list tm) (X : tm) (right : list tm) (Z : tm) (fs : list (kind * tm * tm)).
Context (directed : Forall (fun f => fst (fst f) = To) fs).
Let H := Hom (Some (left ++ X :: right,Z)) (length left) fs.
Let o := arrow_tensor_template_output H.
Let l := length left.
Let r := length right.
Let L := arrow_map_left o l r.
Let R := arrow_map_right o r.
Let I := arrow_map_slot o r.
Let ns := arrow_tensor_template_names H.
Context (D : look) (lookup : forall c, D c = arrow_tensor_template_look H c).

Lemma tensor_label_member c : c < o + S (S (l+r)) -> In c ns.
Proof.
  change (c < arrow_tensor_template_output H + S (S (length left + length right)) ->
    In c (arrow_tensor_template_names H)).
  intros bound. unfold arrow_tensor_template_names. apply in_seq.
  pose proof (arrow_tensor_template_context_length left X right Z fs) as width.
  cbn zeta in width. fold H o in width.
  change (0 <= c < length (arrow_tensor_template_ctx H)). rewrite width. lia.
Qed.

Lemma tensor_label_outer_inputs :
  Forall (fun c => In c ns /\ D c = star) (arrow_map_sources o l r).
Proof.
  rewrite arrow_map_sources_seq. apply Forall_forall. intros c appears.
  apply in_rev, in_seq in appears.
  destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as [_ objs].
  fold H o in objs. split.
  - apply tensor_label_member. unfold l, r. lia.
  - rewrite lookup. apply objs. lia.
Qed.

Lemma tensor_label_external :
  Forall (fun c => In c ns /\ D c = star) (L ++ R).
Proof.
  apply Forall_forall. intros c appears.
  pose proof tensor_label_outer_inputs as roots.
  apply Forall_forall with (x := c) in roots; [exact roots|].
  unfold arrow_map_sources. fold L R I. apply in_app_or in appears. apply in_or_app.
  destruct appears as [before|after]; [now left|now right; right].
Qed.

Lemma tensor_label_values c :
  In c ns -> value_of D ns (var c) (tensor_label_value H l r c).
Proof.
  intro present.
  destruct (Nat.lt_ge_cases c 3) as [interval|not_interval].
  - rewrite tensor_label_interval by exact interval.
    destruct (arrow_tensor_template_interval_lookup left X right Z fs) as (arrow & ending & starting).
    fold H o in arrow, ending, starting.
    assert (typed : base_of (view (D c)) = Some ([], var I) /\ all_to (D c)).
    { rewrite lookup. destruct c as [|[|[|c]]]; try lia.
      - rewrite arrow. now split.
      - rewrite ending. now split.
      - rewrite starting. now split. }
    destruct typed as [base only_to]. apply value_var with (Xs := []) (Y := I); try assumption.
    + constructor.
    + apply tensor_label_member. unfold I, arrow_map_slot. lia.
  - destruct (Nat.lt_ge_cases c o) as [vertex|object].
    + rewrite tensor_label_outer by lia.
      destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as [outer _].
      destruct (outer c ltac:(fold H o; lia)) as (base & directs & _).
      fold H o in base, directs. apply value_var with (Y := o); try assumption.
      * eapply Forall_impl; [|exact tensor_label_outer_inputs]. intros x [inside _]. exact inside.
      * apply tensor_label_member. lia.
      * now rewrite lookup, base.
      * rewrite lookup. now apply directs.
    + rewrite tensor_label_object by exact object. apply value_ob; [exact present|].
      destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as [_ objs].
      rewrite lookup. now apply objs.
Qed.

Local Lemma labeled_slot_forest D' names left' right' I' e :
  Forall (fun c => In c names /\ D' c = star) (left' ++ right') ->
  piece D' names (GN e []) [] I' ->
  pieces D' names (map GE left' ++ GN e [] :: map GE right') (left' ++ right') (left' ++ I' :: right').
Proof.
  intros labels plugged. induction left' as [|c left' IH]; cbn [app map] in *.
  - apply pieces_cons with (ins := []). exact plugged. now apply edge_forest_exists.
  - inversion labels as [|? ? [present object] rest]; subst.
    apply pieces_cons with (ins := [c]); [now constructor|now apply IH].
Qed.

Lemma tensor_label_piece c e :
  3 <= c < o -> e < 3 ->
  piece D ns (arrow_tensor_generator L R c e) (L ++ R) o.
Proof.
  intros vertex interval.
  destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as [outer _].
  destruct (outer c ltac:(exact vertex)) as (base & directs & _).
  fold H o in base, directs.
  assert (inside : In I ns) by (apply tensor_label_member; unfold I, arrow_map_slot; lia).
  assert (inner : piece D ns (GN e []) [] I).
  { apply piece_vertex with (Xs := []).
    - apply tensor_label_member. unfold o, arrow_tensor_template_output. lia.
    - exact inside.
    - destruct (arrow_tensor_template_interval_lookup left X right Z fs) as (a & b & c').
      fold H o in a, b, c'. rewrite lookup.
      destruct e as [|[|[|e]]]; try lia; first [now rewrite a|now rewrite b|now rewrite c'].
    - destruct (arrow_tensor_template_interval_lookup left X right Z fs) as (a & b & c').
      fold H o in a, b, c'. rewrite lookup.
      destruct e as [|[|[|e]]]; try lia; first [now rewrite a|now rewrite b|now rewrite c'].
    - constructor. }
  unfold arrow_tensor_generator.
  apply piece_vertex with (Xs := L ++ I :: R).
  - apply tensor_label_member. lia.
  - apply tensor_label_member. lia.
  - now rewrite lookup, base.
  - rewrite lookup. now apply directs.
  - now apply labeled_slot_forest; [apply tensor_label_external|].
Qed.
End Labels.
