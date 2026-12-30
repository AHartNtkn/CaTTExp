(* The generator search returns pieces with exactly the inputs it consumes. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists GeneratorChecks TreeEnumeration.
Import ListNotations.

Local Lemma tree_arguments_sound D xs parse
    (parse_sound : forall Z inputs G rest,
      In (G, rest) (parse Z inputs) ->
      exists used, inputs = used ++ rest /\ piece D xs G used Z)
    roots inputs Gs rest :
  In (Gs, rest) (tree_arguments parse roots inputs) ->
  exists used, inputs = used ++ rest /\ pieces D xs Gs used roots.
Proof.
  revert inputs Gs rest.
  induction roots as [|Y roots IH]; intros inputs Gs rest; cbn [tree_arguments fold_right].
  - intros [same|[]]. injection same as <- <-.
    exists []. split; [reflexivity|constructor].
  - intros built.
    apply in_flat_map in built as ((G, remaining) & found & built).
    apply in_map_iff in built as ((tail, unused) & same & built).
    cbn [fst snd] in same, built.
    injection same as <- <-.
    destruct (parse_sound _ _ _ _ found) as (left & left_inputs & first).
    fold tree_arguments in built.
    destruct (IH _ _ _ built) as (right & right_inputs & later).
    exists (left ++ right). split.
    + now rewrite left_inputs, right_inputs, app_assoc.
    + now apply pieces_cons.
Qed.

Lemma trees_sound D xs fuel Z inputs G rest :
  In (G, rest) (trees D xs fuel Z inputs) ->
  exists used, inputs = used ++ rest /\ piece D xs G used Z.
Proof.
  revert Z inputs G rest.
  induction fuel as [|fuel IH]; intros Z inputs G rest; cbn [trees]; [contradiction|].
  destruct (mem Z xs) eqn:target; [|contradiction].
  apply mem_true_iff in target.
  intros built. apply in_app_or in built as [edge|vertex].
  - destruct (D Z) eqn:declaration; try contradiction.
    destruct inputs as [|X inputs]; [contradiction|].
    destruct (X =? Z) eqn:same; [|contradiction].
    apply Nat.eqb_eq in same. subst X.
    destruct edge as [same|[]]. injection same as <- <-.
    exists [Z]. split; [reflexivity|now apply piece_edge].
  - apply in_flat_map in vertex as (c & occurs & vertex).
    destruct (all_to_b (D c)) eqn:directed; [|contradiction].
    destruct (base_of (view (D c))) as [[sources T]|] eqn:base; [|contradiction].
    destruct T as [Y| | | | | | | | |]; try contradiction.
    destruct (Y =? Z) eqn:same; [|contradiction].
    apply Nat.eqb_eq in same. subst Y.
    destruct (VariableNames.names sources) as [roots|] eqn:decoded; [|contradiction].
    apply in_map_iff in vertex as ((Gs, unused) & output & built).
    cbn [fst snd] in output.
    injection output as <- <-.
    destruct (tree_arguments_sound D xs (trees D xs fuel) IH _ _ _ _ built)
      as (used & split_inputs & children).
    exists used. split; [exact split_inputs|].
    apply names_sound in decoded. subst sources.
    apply piece_vertex with roots; [exact occurs|exact target|exact base|now apply all_to_b_sound|exact children].
Qed.

Lemma gens_of_sound D xs Z inputs G :
  In G (gens_of D xs Z inputs) -> piece D xs G inputs Z.
Proof.
  unfold gens_of. intros built.
  apply in_flat_map in built as ((H, rest) & tree & complete).
  destruct rest; [|contradiction].
  cbn [fst snd In] in complete.
  destruct complete as [->|[]].
  apply trees_sound in tree as (used & split_inputs & piece_of_H).
  now rewrite split_inputs, app_nil_r.
Qed.

Lemma find_map_valid D xs inputs Z z :
  find_map D xs inputs Z = Some z -> is_map D xs inputs Z z.
Proof.
  unfold find_map.
  destruct (filter _ _) as [|G [|H tail]] eqn:selected; try discriminate.
  intros [= <-].
  assert (belongs : In G (filter (fun G => degree D G =? 0) (gens_of D xs Z inputs))).
  { rewrite selected. now left. }
  apply filter_In in belongs as [generated zero].
  exists G. repeat split; [now apply gens_of_sound|now apply Nat.eqb_eq].
Qed.

Theorem find_map_sound D xs inputs Z z :
  NoDup xs -> pasting D xs -> find_map D xs inputs Z = Some z ->
  exactly_one (is_map D xs inputs Z) z.
Proof.
  intros fresh planar accepted. split; [now apply find_map_valid|].
  unfold find_map in accepted.
  destruct (filter _ _) as [|G [|extra tail]] eqn:selected; try discriminate.
  injection accepted as <-.
  intros z' (H & -> & generated & zero).
  assert (belongs : In H (filter (fun G => degree D G =? 0) (gens_of D xs Z inputs))).
  { apply filter_In. split; [now apply gens_of_complete|now apply Nat.eqb_eq]. }
  rewrite selected in belongs.
  destruct belongs as [->|[]]. reflexivity.
Qed.
