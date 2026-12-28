(* Reconstruct a planar tree from a successful pasting-context check. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import Equality CheckerLists.

Section PastingCheck.
Context (lookup : look) (xs : list nat).
Local Abbreviation declarations := (map (fun x => (x, lookup x)) xs).

Local Lemma typed_sound A x :
  In x (typed declarations A) -> In x xs /\ lookup x = A.
Proof.
  unfold typed. intros H.
  apply in_map_iff in H as ([j B] & H & selected). cbn in H. subst j.
  apply filter_In in selected as (declared & checked).
  apply in_map_iff in declared as (i & H & inside).
  injection H as <- <-.
  split; [exact inside|now apply eqty_eq].
Qed.

Local Lemma glob_along_sound next g A m x acc l
    (next_sound : forall B names, next B = Some names ->
      exists P, globular lookup g B P /\ globe_vars P = names /\ incl names xs) :
  In x xs ->
  incl acc xs ->
  glob_along declarations next g A (typed declarations A) m x acc = Some l ->
  exists Ps, globulars lookup g A x Ps /\ l = acc ++ globe_vars (Glob x Ps) /\ incl l xs.
Proof.
  revert x acc l. induction m as [|m IH]; [intros x acc l _ _ H; discriminate H|].
  intros x acc l inside accumulated. cbn [glob_along].
  lazymatch goal with
  | |- (match ?successors with [] => _ | _ :: _ => _ end) = _ -> _ =>
      destruct successors as [|y ys]
  end.
  - intros H. injection H as <-.
    exists []. split; [apply ps_nil|]. split; [reflexivity|].
    apply incl_app; [exact accumulated|].
    intros j [->|[]]. exact inside.
  - destruct (mem y (typed declarations A)) eqn:y_typed; [|discriminate].
    apply mem_true_iff in y_typed. apply typed_sound in y_typed as [y_inside y_type].
    destruct (next (cell To g A (var x) (var y))) as [names|] eqn:nested; [|discriminate].
    apply next_sound in nested as (P & nested & variables & names_inside).
    assert (extended : incl (acc ++ x :: names) xs).
    { apply incl_app; [exact accumulated|]. intros j [<-|belongs]; auto. }
    intros H. destruct (IH y _ _ y_inside extended H) as (Ps & tail & out & all_inside).
    exists ((P, y) :: Ps). split.
    + now apply ps_cons.
    + split; [|exact all_inside].
      rewrite out, <- app_assoc, <- variables. reflexivity.
Qed.

Local Lemma glob_sound n g A used names :
  glob declarations n g A used = Some names ->
  exists P, globular lookup g A P /\ globe_vars P = names /\ incl names xs.
Proof.
  revert g A used names. induction n as [|n IH]; [discriminate|].
  intros g A used names. cbn [glob].
  lazymatch goal with
  | |- context [filter ?free (filter ?unused (typed declarations A))] =>
      destruct (filter free (filter unused (typed declarations A))) as [|x [|y roots]] eqn:root; try discriminate
  end.
  assert (x_typed : In x (typed declarations A)).
  { lazymatch type of root with
    | ?candidates = _ => assert (eligible : In x candidates) by (rewrite root; now left)
    end.
    apply filter_In in eligible as [eligible _].
    now apply filter_In in eligible as [eligible _]. }
  apply typed_sound in x_typed as [inside type].
  intros checked.
  assert (empty : incl [] xs) by (intros j H; contradiction).
  destruct (glob_along_sound _ g A _ x [] names (fun B => IH g B used) inside empty checked)
    as (Ps & tail & variables & all_inside).
  cbn in variables. subst names.
  exists (Glob x Ps). split; [now apply pss|].
  exact (conj eq_refl all_inside).
Qed.


Local Lemma inputs_sound next
    (next_sound : forall Y l, next Y = Some l ->
      exists T, root T = Y /\ planar lookup T /\ tree_vars T = l /\ incl l xs) Xs names :
  fold_right (fun X rest => match X, rest with
    | var Y, Some l => match next Y with Some l' => Some (l' ++ l) | None => None end
    | _, _ => None end) (Some []) Xs = Some names ->
  exists Ts, map (fun T => var (root T)) Ts = Xs /\ Forall (planar lookup) Ts /\
    flat_map tree_vars Ts = names /\ incl names xs.
Proof.
  revert names. induction Xs as [|X Xs IH]; cbn [fold_right]; intros names.
  - intro H. injection H as <-. exists []. repeat split; [constructor|].
    intros x H. contradiction.
  - destruct X as [Y| | | | | | | | |]; try discriminate.
    lazymatch goal with
    | |- context [fold_right ?f (Some []) Xs] =>
        destruct (fold_right f (Some []) Xs) as [after|] eqn:rest; [|discriminate]
    end.
    destruct (next Y) as [before|] eqn:found; [|discriminate].
    intro H. injection H as <-.
    apply next_sound in found as (T & out & planar & vars & inside).
    destruct (IH _ eq_refl) as (Ts & outs & children & vars' & inside').
    exists (T :: Ts); cbn [map flat_map]. repeat split.
    + now rewrite out, outs.
    + now constructor.
    + now rewrite vars, vars'.
    + now apply incl_app.
Qed.

Local Lemma grow_sound n Y names :
  grow declarations n Y = Some names ->
  exists T, root T = Y /\ planar lookup T /\ tree_vars T = names /\ incl names xs.
Proof.
  revert Y names. induction n as [|n IH]; [discriminate|].
  intros Y names. cbn [grow].
  destruct (mem Y (typed declarations star)) eqn:object; [|discriminate].
  apply mem_true_iff in object. apply typed_sound in object as [Y_inside Y_type].
  lazymatch goal with
  | |- context [nodup Nat.eq_dec ?targets] => set (incoming := targets)
  end.
  destruct (nodup Nat.eq_dec incoming) as [|c cs] eqn:maps_into.
  - intros H. injection H as <-.
    exists (Edge Y). repeat split; [now apply planar_edge|].
    intros x [<-|[]]. exact Y_inside.
  - assert (target : exists Xs, lookup c = maps Xs (var Y)).
    { assert (chosen : In c incoming).
      { apply nodup_In with (decA := Nat.eq_dec). rewrite maps_into. now left. }
      unfold incoming in chosen. apply in_flat_map in chosen as ([j A] & decl & chosen).
      apply in_map_iff in decl as (i & H & _). injection H as <- <-.
      destruct (lookup i) as [|Xs Z|] eqn:decl; try contradiction.
      destruct Z as [Z| | | | | | | | |]; try contradiction.
      cbn [fst snd] in chosen.
      destruct (Z =? Y) eqn:same; [|contradiction].
      apply Nat.eqb_eq in same. subst Z.
      destruct chosen as [<-|[]]. now exists Xs. }
    destruct target as [Xs target].
    destruct (find (fun p => fst p =? c) declarations) as [[j A]|] eqn:find_map;
      [|discriminate].
    apply find_some in find_map as [declared same].
    cbn in same. apply Nat.eqb_eq in same. subst j.
    apply in_map_iff in declared as (j & H & _). injection H as <- <-.
    rewrite target.
    lazymatch goal with
    | |- context [glob declarations _ ?gap (maps Xs (var Y)) []] => set (g := gap)
    end.
    destruct (glob declarations (S (length declarations)) g (maps Xs (var Y)) [])
      as [body|] eqn:globe; [|discriminate].
    lazymatch goal with
    | |- context [fold_right ?f (Some []) Xs] =>
        destruct (fold_right f (Some []) Xs) as [children|] eqn:inputs; [|discriminate]
    end.
    destruct (g <=? length Xs) eqn:gap; [|discriminate].
    intro H. injection H as <-. apply Nat.leb_le in gap.
    apply glob_sound in globe as (P & globular & globe_vars_eq & inside).
    apply (inputs_sound _ IH) in inputs as (Ts & <- & planar & tree_vars_eq & inside').
    exists (Vertex P g Y Ts). repeat split.
    + apply planar_vertex; try assumption. now rewrite length_map in gap.
    + cbn [tree_vars]. now rewrite globe_vars_eq, tree_vars_eq.
    + intros x [<-|in_children]; [exact Y_inside|].
      apply in_app_or in in_children as [in_body|in_children].
      * now apply inside.
      * now apply inside'.
Qed.

Local Lemma nodup_length_sound names :
  length (nodup Nat.eq_dec names) = length names -> NoDup names.
Proof.
  induction names as [|x names IH]; [constructor|].
  cbn [nodup]. destruct (in_dec Nat.eq_dec x names) as [duplicate|fresh].
  - intro same.
    assert (bound : length (nodup Nat.eq_dec names) <= length names).
    { apply NoDup_incl_length; [apply NoDup_nodup|].
      intros y belongs. now apply nodup_In in belongs. }
    cbn [length] in same. lia.
  - intro same. injection same as same.
    constructor; [exact fresh|now apply IH].
Qed.

Theorem is_pasting_sound :
  is_pasting declarations = true -> pasting lookup xs.
Proof.
  unfold is_pasting.
  lazymatch goal with
  | |- context [filter ?free (typed declarations star)] =>
      destruct (filter free (typed declarations star)) as [|Y [|Y' candidates]]; try discriminate
  end.
  destruct (grow declarations (S (length declarations)) Y) as [names|] eqn:parsed;
    [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros [[count _] unique].
  apply grow_sound in parsed as (T & _ & planar & vars & inside).
  exists T. split; [exact planar|]. rewrite vars.
  apply NoDup_Permutation_bis; [now apply nodup_length_sound| |exact inside].
  now rewrite count, length_map.
Qed.

End PastingCheck.
