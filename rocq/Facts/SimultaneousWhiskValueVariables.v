(* Transport the variable values from a whisk disk to one of its two faces in the next disk. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowMoveScope KernelPieces PastingOrder ReflexivityDeclarations TreeEnumeration.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma planar_retained_vertex D T U :
  planar D T -> In U (tree_vertices T) -> planar D U /\ incl (tree_vars U) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - now intros _ [].
  - intros typed [<-|inside].
    + split; [exact typed|apply incl_refl].
    + inversion typed as [|? ? ? ? object gap dome children]; subst.
      apply in_flat_map in inside as (V & member & child).
      apply Forall_forall with (x := V) in IH, children; try exact member.
      destruct (IH children child) as [good declared].
      split; [exact good|]. intros c belongs.
      cbn [tree_vars]. right. apply in_or_app. right. apply in_flat_map.
      exists V. now split; [exact member|apply declared].
Qed.

Definition whisk_variable_value (D : look) (rho : nat -> nat) c : list gcell :=
  match D c with
  | star => [GE (rho c)]
  | A => match base_of (view A) with
         | Some (Xs, _) => [GN (rho c) (map (fun t => GE (rho (match t with var X => X | _ => 0 end))) Xs)]
         | None => []
         end
  end.

Lemma whisk_variable_value_base D rho c Xs Z :
  base_of (view (D c)) = Some (map var Xs, var Z) ->
  whisk_variable_value D rho c = [GN (rho c) (map GE (map rho Xs))].
Proof.
  unfold whisk_variable_value. destruct (D c); intro base; [discriminate| |].
  all: rewrite base, !map_map; reflexivity.
Qed.

Lemma renamed_whisk_variable_values D E names targets rho :
  pasting D names ->
  (forall c, In c names -> In (rho c) targets) ->
  (forall c, In c names -> E (rho c) = wk_ty 2 (D c)) ->
  (forall c, D c = star -> rho c = 2+c) ->
  forall c, In c names -> value_of E targets (var (rho c)) (whisk_variable_value D rho c).
Proof.
  intros (T & typed & order) active declarations object_shift c member.
  assert (original : In c (tree_vars T)) by exact (Permutation_in c (Permutation_sym order) member).
  destruct (planar_declaration_site D T c typed original)
    as [object|(P & g & Y & Ts & vertex & globe & present & _)].
  - unfold whisk_variable_value. rewrite object.
    apply value_ob; [now apply active|now rewrite declarations, object].
  - destruct (planar_retained_vertex D T (Vertex P g Y Ts) typed vertex) as [retained labels].
    inversion retained as [|? ? ? ? target gap local children]; subst.
    assert (root_names : forall X, In X (map root Ts) -> D X = star /\ In X names).
    { intros X inside. apply in_map_iff in inside as (U & <- & branch).
      split.
      - apply planar_root. exact (Logic.proj1 (Forall_forall _ _) children U branch).
      - apply (Permutation_in (root U) order), labels.
        cbn [tree_vars]. right. apply in_or_app. right. apply in_flat_map.
        exists U. split; [exact branch|apply root_declared]. }
    assert (target_name : In Y names).
    { apply (Permutation_in Y order), labels. now left. }
    assert (base : base_of (view (D c)) = Some (map var (map root Ts), var Y)).
    { rewrite (Logic.proj1 (globe_bases D g) _ P globe c present).
      cbn [view base_of]. now rewrite map_map. }
    rewrite (whisk_variable_value_base D rho c (map root Ts) Y base).
    apply value_var with (Y := rho Y).
    + now apply active.
    + apply Forall_map, Forall_forall. intros X found. apply active. exact (Logic.proj2 (root_names X found)).
    + now apply active.
    + rewrite declarations by exact member. unfold wk_ty. rewrite view_ren_base, base.
      cbn [option_map]. rewrite !map_map. rewrite object_shift by exact target.
      f_equal. f_equal. apply map_ext_in. intros X found.
      destruct (root_names (root X) (in_map root _ _ found)) as [obj _].
      now rewrite object_shift by exact obj.
    + rewrite declarations by exact member. apply (Logic.proj2 (Logic.proj1 (lookup_wk_shape 2 (D c)))).
      exact (Logic.proj1 (KernelPieces.globe_labels_directed D g) _ P globe I c present).
Qed.
