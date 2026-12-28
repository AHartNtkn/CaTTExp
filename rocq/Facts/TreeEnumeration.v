(* The declaration order of a planar tree bounds the depth of every piece
   it supports, including pieces with no input leaves. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists GeneratorChecks.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.

Lemma globe_bases D g :
  (forall A P, globular D g A P ->
    forall c, In c (globe_vars P) -> base_of (view (D c)) = base_of (view A)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A ->
    forall c, In c (globe_vars (Glob x Ps)) -> base_of (view (D c)) = base_of (view A)).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type c [<-|[]]. now rewrite type.
  - intros A x P y Ps _ inside ty_y _ tail ty_x c occurs.
    apply local_faces_cons in occurs as [->|[occurs|occurs]].
    + now rewrite ty_x.
    + exact (inside c occurs).
    + now apply tail.
Qed.

Definition occurs_after (order : list nat) (Y X : nat) : Prop :=
  exists pre middle post, order = pre ++ Y :: middle ++ X :: post.

Lemma occurs_after_app order pre post Y X :
  occurs_after order Y X -> occurs_after (pre ++ order ++ post) Y X.
Proof.
  intros (left & middle & right & ->).
  exists (pre ++ left), middle, (right ++ post).
  rewrite <- !app_assoc. cbn [app]. now rewrite <- app_assoc.
Qed.

Local Lemma planar_inputs_after D T c Xs Y :
  planar D T -> In c (tree_vars T) -> base_of (view (D c)) = Some (map var Xs, var Y) ->
  Forall (occurs_after (tree_vars T) Y) Xs.
Proof.
  revert c Xs Y. induction T as [X|P g Z Ts children] using nested_tree_ind.
  - intros c Xs Y typed [<-|[]] base.
    pose proof (planar_root _ _ typed) as type. cbn [root] in type. rewrite type in base. discriminate.
  - intros c Xs Y typed declared base.
    inversion typed as [|? ? ? ? Z_type _ globe branches]; subst.
    cbn [tree_vars] in declared |- *.
    destruct declared as [<-|declared].
    { rewrite Z_type in base. discriminate. }
    apply in_app_or in declared as [local|subtree].
    + pose proof (proj1 (globe_bases D g) _ P globe c local) as same.
      rewrite base in same. cbn [view base_of] in same.
      injection same as inputs ->.
      replace (map (fun T => var (root T)) Ts) with (map var (map root Ts)) in inputs
        by now rewrite map_map.
      apply (f_equal names) in inputs. rewrite !names_vars in inputs. injection inputs as ->.
      apply Forall_forall. intros X occurs.
      apply in_map_iff in occurs as (T & <- & child).
      assert (below : In (root T) (globe_vars P ++ flat_map tree_vars Ts)).
      { apply in_or_app. right. apply in_flat_map.
        exists T. split; [exact child|apply root_declared]. }
      destruct (in_split _ _ below) as (middle & post & order).
      exists [], middle, post. cbn [app]. now rewrite <- order.
    + apply in_flat_map in subtree as (T & child & occurs).
      apply Forall_forall with (x := T) in children, branches; [|exact child|exact child].
      specialize (children c Xs Y branches occurs base).
      destruct (in_split _ _ child) as (pre & post & ->).
      rewrite flat_map_app. cbn [flat_map].
      eapply Forall_impl; [|exact children]. intros X below.
      replace (Z :: globe_vars P ++ flat_map tree_vars pre ++ tree_vars T ++ flat_map tree_vars post)
        with ((Z :: globe_vars P ++ flat_map tree_vars pre) ++ tree_vars T ++ flat_map tree_vars post)
        by (cbn [app]; now rewrite <- app_assoc).
      now apply occurs_after_app.
Qed.

Fixpoint declaration_rank (order : list nat) (x : nat) : nat :=
  match order with
  | [] => 0
  | y :: ys => if x =? y then S (length ys) else declaration_rank ys x
  end.

Lemma declaration_rank_bounded order x : declaration_rank order x <= length order.
Proof.
  induction order as [|y ys IH]; [reflexivity|].
  cbn [declaration_rank length]. destruct (x =? y); lia.
Qed.

Local Lemma rank_at pre post x :
  NoDup (pre ++ x :: post) -> declaration_rank (pre ++ x :: post) x = S (length post).
Proof.
  induction pre as [|y pre IH]; cbn [app declaration_rank].
  - now rewrite Nat.eqb_refl.
  - intros distinct. inversion distinct as [|? ? absent tail]; subst.
    destruct (x =? y) eqn:same.
    + apply Nat.eqb_eq in same. subst y. exfalso. apply absent. apply in_or_app. now right; left.
    + now apply IH.
Qed.

Lemma declaration_rank_after order Y X :
  NoDup order -> occurs_after order Y X -> declaration_rank order X < declaration_rank order Y.
Proof.
  intros distinct (pre & middle & post & ->).
  pose proof (rank_at pre (middle ++ X :: post) Y distinct) as at_Y.
  assert (at_X : declaration_rank (pre ++ Y :: middle ++ X :: post) X = S (length post)).
  { replace (pre ++ Y :: middle ++ X :: post) with ((pre ++ Y :: middle) ++ X :: post) in *.
    - now apply rank_at.
    - now rewrite <- app_assoc. }
  rewrite at_Y, at_X, length_app. cbn [length]. lia.
Qed.

Local Lemma tree_arguments_complete D xs parse Gs used Xs :
  pieces D xs Gs used Xs ->
  Forall (fun Y => forall G inputs rest, piece D xs G inputs Y ->
    In (G, rest) (parse Y (inputs ++ rest))) Xs ->
  forall rest, In (Gs, rest) (tree_arguments parse Xs (used ++ rest)).
Proof.
  induction 1 as [|G Gs ins ins' X Xs piece_G _ IH].
  - intros _ rest. cbn [tree_arguments fold_right app]. now left.
  - intros enumerates rest.
    pose proof (Forall_inv enumerates) as first.
    pose proof (Forall_inv_tail enumerates) as others.
    cbn [tree_arguments fold_right]. rewrite <- app_assoc.
    apply in_flat_map. exists (G, ins' ++ rest). split.
    + now apply first.
    + apply in_map_iff. exists (Gs, rest). split; [reflexivity|].
      exact (IH others rest).
Qed.

Local Lemma trees_complete_with_rank D xs (weight : nat -> nat)
    (decreases : forall c Xs Y, In c xs ->
      base_of (view (D c)) = Some (map var Xs, var Y) ->
      Forall (fun X => weight X < weight Y) Xs) fuel :
  forall G inputs Z rest, piece D xs G inputs Z -> weight Z < fuel ->
  In (G, rest) (trees D xs fuel Z (inputs ++ rest)).
Proof.
  induction fuel as [|fuel IH].
  { intros G inputs Z rest _ bound. lia. }
  intros G inputs Z rest part bound.
  destruct part as [X declared object|c Xs Z Gs inputs declared target base directed children].
  - apply mem_true_iff in declared. cbn [trees app].
    rewrite declared, object, Nat.eqb_refl. apply in_or_app. now left; left.
  - apply mem_true_iff in target. cbn [trees].
    rewrite target. apply in_or_app. right.
    apply in_flat_map. exists c. split; [exact declared|].
    rewrite (all_to_check _ directed), base, Nat.eqb_refl, names_vars.
    apply in_map_iff. exists (Gs, rest). split; [reflexivity|].
    eapply tree_arguments_complete; [exact children|].
    eapply Forall_impl; [|exact (decreases c Xs Z declared base)].
    intros X smaller K used tail child.
    apply IH; [exact child|].
    eapply Nat.lt_le_trans; [exact smaller|exact (proj1 (Nat.lt_succ_r _ _) bound)].
Qed.

Theorem trees_complete D xs Z inputs G rest :
  NoDup xs -> pasting D xs -> piece D xs G inputs Z ->
  In (G, rest) (trees D xs (S (length xs)) Z (inputs ++ rest)).
Proof.
  intros distinct (T & typed & variables) part.
  assert (distinct_tree : NoDup (tree_vars T)).
  { eapply Permutation_NoDup; [apply Permutation_sym, variables|exact distinct]. }
  assert (decreases : forall c Xs Y, In c xs ->
    base_of (view (D c)) = Some (map var Xs, var Y) ->
    Forall (fun X => declaration_rank (tree_vars T) X < declaration_rank (tree_vars T) Y) Xs).
  { intros c Xs Y declared base.
    apply (Permutation_in c (Permutation_sym variables)) in declared.
    eapply Forall_impl; [|exact (planar_inputs_after D T c Xs Y typed declared base)].
    intros X later. now apply declaration_rank_after. }
  eapply trees_complete_with_rank; [exact decreases|exact part|].
  rewrite <- (Permutation_length variables). apply Nat.lt_succ_r, declaration_rank_bounded.
Qed.

Theorem gens_of_complete D xs Z inputs G :
  NoDup xs -> pasting D xs -> piece D xs G inputs Z -> In G (gens_of D xs Z inputs).
Proof.
  intros distinct pasted part. unfold gens_of. apply in_flat_map.
  exists (G, []). split; [|now left].
  rewrite <- (app_nil_r inputs) at 1.
  now apply trees_complete.
Qed.
