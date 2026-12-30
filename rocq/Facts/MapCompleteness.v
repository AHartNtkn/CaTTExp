(* The parser enumerates each generator at most once, even when its input
   list has a suffix left over. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import TreeChecks TreeEnumeration.

Local Lemma map_flat_map_eq {A B C} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof. induction xs as [|x xs IH]; cbn [map flat_map]; [reflexivity|]. now rewrite map_app, IH. Qed.

Local Lemma flat_map_nodup {A B} (f : A -> list B) xs :
  NoDup xs ->
  (forall x, In x xs -> NoDup (f x)) ->
  (forall x y b, In x xs -> In y xs -> In b (f x) -> In b (f y) -> x = y) ->
  NoDup (flat_map f xs).
Proof.
  induction 1 as [|x xs absent distinct IH]; intros branches disjoint; cbn [flat_map].
  - constructor.
  - apply NoDup_app.
    + apply branches. now left.
    + apply IH.
      * intros y present. apply branches. now right.
      * intros y y' b in_y in_y'. apply disjoint; now right.
    + intros b in_head in_tail.
      apply in_flat_map in in_tail as (y & occurs & inside).
      apply absent. enough (x = y) by now subst.
      eapply disjoint; try eassumption; [now left|now right].
Qed.

Local Lemma map_nodup_injective {A B} (f : A -> B) xs :
  (forall x y, f x = f y -> x = y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros injective distinct. induction distinct as [|x xs absent distinct IH]; cbn [map].
  - constructor.
  - constructor; [|exact IH].
    intros inside. apply in_map_iff in inside as (y & same & inside).
    apply injective in same. now subst y.
Qed.

Local Lemma keys_identify {A B} (key : A -> B) xs :
  NoDup (map key xs) ->
  forall x y, In x xs -> In y xs -> key x = key y -> x = y.
Proof.
  induction xs as [|head tail IH]; [intros _ x y []|].
  intros distinct x y in_x in_y same.
  inversion distinct as [|? ? absent tail_distinct].
  destruct in_x as [<-|in_x], in_y as [<-|in_y]; [reflexivity| | |].
  - exfalso. apply absent. rewrite same. now apply in_map.
  - exfalso. apply absent. rewrite <- same. now apply in_map.
  - now apply IH.
Qed.

Local Lemma tree_arguments_nodup parse roots inputs :
  (forall Y ins, NoDup (map fst (parse Y ins))) ->
  NoDup (map fst (tree_arguments parse roots inputs)).
Proof.
  intros parse_nodup. revert inputs.
  induction roots as [|Y roots IH]; intros inputs; cbn [tree_arguments fold_right].
  - cbn [map]. constructor; [now intros []|constructor].
  - rewrite map_flat_map_eq. apply flat_map_nodup.
    + eapply NoDup_map_inv. apply parse_nodup.
    + intros [G remaining] _. cbn [fst snd]. fold tree_arguments.
      rewrite map_map.
      change (NoDup (map (fun p => G :: fst p) (tree_arguments parse roots remaining))).
      rewrite <- (map_map fst (cons G)).
      apply map_nodup_injective; [now injection 1|apply IH].
    + intros [G remaining] [H remaining'] Gs left right from_left from_right.
      rewrite map_map in from_left, from_right.
      apply in_map_iff in from_left as ((tail, rest) & same_left & _).
      apply in_map_iff in from_right as ((tail', rest') & same_right & _).
      cbn [fst snd] in same_left, same_right.
      assert (same_head : G = H).
      { rewrite <- same_right in same_left. now injection same_left. }
      exact (keys_identify fst _ (parse_nodup Y inputs) _ _ left right same_head).
Qed.

Theorem trees_nodup D xs fuel Z inputs :
  NoDup xs -> NoDup (map fst (trees D xs fuel Z inputs)).
Proof.
  intros distinct. revert Z inputs.
  induction fuel as [|fuel IH]; intros Z inputs; cbn [trees]; [constructor|].
  destruct (mem Z xs); [|constructor].
  lazymatch goal with
  | |- NoDup (map fst (?edge ++ flat_map ?vertex xs)) =>
      set (as_edge := edge); set (as_vertex := vertex)
  end.
  assert (edges : NoDup (map fst as_edge) /\
    Forall (fun G => exists X, G = GE X) (map fst as_edge)).
  { unfold as_edge.
    destruct (D Z); try (split; constructor).
    destruct inputs as [|X ins]; [split; constructor|].
    destruct (X =? Z); [|split; constructor].
    cbn [map fst]. split.
    - constructor; [now intros []|constructor].
    - constructor; [now exists X|constructor]. }
  assert (vertices : forall c, NoDup (map fst (as_vertex c)) /\
    Forall (fun G => exists Gs, G = GN c Gs) (map fst (as_vertex c))).
  { intros c. unfold as_vertex.
    destruct (all_to_b (D c)); [|split; constructor].
    destruct (base_of (view (D c))) as [[sources T]|]; [|split; constructor].
    destruct T as [Y| | | | | | | | |]; try (split; constructor).
    destruct (Y =? Z); [|split; constructor].
    destruct (VariableNames.names sources) as [roots|]; [|split; constructor].
    rewrite map_map. change (NoDup (map (fun p => GN c (fst p))
      (tree_arguments (trees D xs fuel) roots inputs)) /\
      Forall (fun G => exists Gs, G = GN c Gs)
        (map (fun p => GN c (fst p)) (tree_arguments (trees D xs fuel) roots inputs))).
    rewrite <- (map_map fst (GN c)).
    split.
    - apply map_nodup_injective; [now injection 1|]. now apply tree_arguments_nodup.
    - apply Forall_forall. intros G member. apply in_map_iff in member as (Gs & <- & _).
      now exists Gs. }
  destruct edges as [edge_nodup edge_tags].
  rewrite map_app, map_flat_map_eq. apply NoDup_app.
  - exact edge_nodup.
  - apply flat_map_nodup; [exact distinct| |].
    + intros c _. exact (proj1 (vertices c)).
    + intros c d G _ _ contains_c contains_d.
      pose proof (proj1 (Forall_forall _ _) (proj2 (vertices c)) G contains_c) as tags_c.
      pose proof (proj1 (Forall_forall _ _) (proj2 (vertices d)) G contains_d) as tags_d.
      destruct tags_c as (Gs & ->). destruct tags_d as (Hs & same). now injection same.
  - intros G in_edge in_vertex.
    apply in_flat_map in in_vertex as (c & _ & in_vertex).
    pose proof (proj2 (vertices c)) as tags.
    rewrite Forall_forall in tags, edge_tags.
    destruct (edge_tags G in_edge) as (X & ->).
    destruct (tags (GE X) in_vertex) as (Gs & impossible). discriminate.
Qed.

Local Lemma finished_trees_nodup (parsed : list (gcell * list nat)) :
  NoDup (map fst parsed) ->
  NoDup (flat_map (fun p => match snd p with [] => [fst p] | _ => [] end) parsed).
Proof.
  induction parsed as [|[G rest] parsed IH]; cbn [map fst snd flat_map].
  - intros _. constructor.
  - intros distinct. inversion distinct as [|? ? absent tail].
    destruct rest; cbn [app].
    + constructor; [|now apply IH].
      intros occurs. apply absent.
      apply in_flat_map in occurs as ([K remaining] & member & occurs).
      destruct remaining; [|contradiction].
      destruct occurs as [same|[]]. cbn [fst] in same. subst K.
      exact (in_map fst parsed (G, []) member).
    + now apply IH.
Qed.

Theorem gens_of_nodup D xs Z inputs :
  NoDup xs -> NoDup (gens_of D xs Z inputs).
Proof. unfold gens_of. intros distinct. now apply finished_trees_nodup, trees_nodup. Qed.

Theorem find_map_complete D xs inputs Z z :
  NoDup xs -> pasting D xs -> exactly_one (is_map D xs inputs Z) z ->
  find_map D xs inputs Z = Some z.
Proof.
  intros distinct pasted [(G & -> & piece_G & zero) unique].
  unfold find_map.
  set (selected := filter (fun H => degree D H =? 0) (gens_of D xs Z inputs)).
  assert (present : In G selected).
  { apply filter_In. split; [now apply gens_of_complete|now apply Nat.eqb_eq]. }
  assert (only_G : forall H, In H selected -> H = G).
  { intros H chosen. apply filter_In in chosen as [generated deg].
    assert (valid : is_map D xs inputs Z [H]).
    { exists H. repeat split; [now apply gens_of_sound|now apply Nat.eqb_eq]. }
    apply unique in valid. apply Permutation_length_1_inv in valid. now injection valid. }
  assert (same : Permutation [G] selected).
  { apply NoDup_Permutation.
    - constructor; [now intros []|constructor].
    - apply NoDup_filter. now apply gens_of_nodup.
    - intros H. split.
      + intros [<-|[]]. exact present.
      + intro found. left. symmetry. now apply only_G. }
  apply Permutation_length_1_inv in same. now rewrite same.
Qed.
