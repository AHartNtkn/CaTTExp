(* The named declaration order of a pasting context. The globular rules
   introduce each target before the cells leading to it (pse). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Export PastingDeclarations.
From CaTTExp.Facts Require Import ContractionNameSupport.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
Import ListNotations.

Local Lemma globe_declarations_cons x P y Ps :
  globe_declarations (Glob x ((P, y) :: Ps)) =
    x :: y :: globe_declarations P ++ tl (globe_declarations (Glob y Ps)).
Proof. reflexivity. Qed.

Local Lemma globe_vars_cons x P y Ps :
  globe_vars (Glob x ((P, y) :: Ps)) = x :: globe_vars P ++ globe_vars (Glob y Ps).
Proof. reflexivity. Qed.

Lemma globe_declarations_permutation P : Permutation (globe_declarations P) (globe_vars P).
Proof.
  revert P. fix IH 1. intros [x Ps]. revert x.
  induction Ps as [|[P y] Ps tail]; intros x; [reflexivity|].
  rewrite globe_declarations_cons, globe_vars_cons. apply perm_skip.
  transitivity (globe_declarations P ++ globe_declarations (Glob y Ps)).
  - apply Permutation_middle.
  - now apply Permutation_app; [apply IH|apply tail].
Qed.

Lemma tree_declarations_permutation T : Permutation (tree_declarations T) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts branches] using nested_tree_ind; [reflexivity|].
  cbn [tree_declarations tree_vars].
  transitivity ((Y :: globe_declarations P) ++ flat_map tree_declarations Ts).
  - apply Permutation_app_comm.
  - apply perm_skip. apply Permutation_app; [apply globe_declarations_permutation|].
    induction branches; cbn [flat_map]; [reflexivity|]. now apply Permutation_app.
Qed.

Local Definition type_scope n names A := incl (ty_names n A) names.

Local Lemma type_scope_of_fixed n names A :
  (forall x, ~ In x names -> sub_ty (omit_name x) A = A) -> type_scope n names A.
Proof.
  intros fixed x used. destruct (in_dec Nat.eq_dec x names) as [inside|outside]; [exact inside|].
  assert (bound : x < n).
  { apply filter_In in used as [bound _]. apply in_seq in bound. lia. }
  exact (False_rect _ (proj2 (ty_name_detection n A x bound) (fixed x outside) used)).
Qed.

Local Lemma var_omission names x a : In a names -> ~ In x names -> omit_name x a = var a.
Proof.
  intros inside outside. unfold omit_name. destruct (Nat.eqb_spec a x); congruence.
Qed.

Local Lemma star_scope n names : type_scope n names star.
Proof. apply type_scope_of_fixed. reflexivity. Qed.

Local Lemma cell_scope n names g A x y :
  type_scope n names A -> In x names -> In y names ->
  type_scope n names (cell To g A (var x) (var y)).
Proof.
  intros under from to a used. destruct (in_dec Nat.eq_dec a names) as [inside|outside];
    [exact inside|]. exfalso.
  assert (bound : a < n).
  { apply filter_In in used as [bound _]. apply in_seq in bound. lia. }
  refine (proj2 (ty_name_detection n _ a bound) _ used).
  change (cell To g (sub_ty (omit_name a) A) (omit_name a x) (omit_name a y) = cell To g A (var x) (var y)).
  rewrite (var_omission names a x from outside), (var_omission names a y to outside).
  f_equal. apply (proj1 (ty_name_detection n A a bound)). intros present.
  exact (outside (under a present)).
Qed.

Local Lemma maps_scope n names Xs Y :
  incl Xs names -> In Y names -> type_scope n names (maps (map var Xs) (var Y)).
Proof.
  intros children output. apply type_scope_of_fixed. intros a absent.
  change (maps (map (sub (omit_name a)) (map var Xs)) (omit_name a Y) = maps (map var Xs) (var Y)).
  rewrite map_map.
  change (maps (map (omit_name a) Xs) (omit_name a Y) = maps (map var Xs) (var Y)).
  rewrite (var_omission names a Y output absent). f_equal.
  apply map_ext_in. intros x present. exact (var_omission names a x (children x present) absent).
Qed.

Local Fixpoint declarations_scope D n before names : Prop :=
  match names with
  | [] => True
  | c :: rest => type_scope n before (D c) /\ declarations_scope D n (c :: before) rest
  end.

Local Lemma declarations_scope_app D n before xs ys :
  declarations_scope D n before (xs ++ ys) <->
  declarations_scope D n before xs /\ declarations_scope D n (rev xs ++ before) ys.
Proof.
  revert before. induction xs as [|x xs IH]; intros before; cbn [app rev declarations_scope].
  - tauto.
  - rewrite IH, <- app_assoc. cbn [app]. tauto.
Qed.

Local Lemma globe_declarations_scope D n g :
  (forall A P, globular D g A P -> forall before, type_scope n before A ->
    declarations_scope D n before (globe_declarations P)) /\
  (forall A x Ps, globulars D g A x Ps -> forall before,
    In x before -> type_scope n before A ->
    declarations_scope D n before (tl (globe_declarations (Glob x Ps)))).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH before scope. cbn [globe_declarations declarations_scope].
    split; [now rewrite type|]. apply IH; [now left|].
    intros z used. right. now apply scope.
  - intros. exact I.
  - intros A x P y Ps _ inner type _ tail before source scope.
    change (declarations_scope D n before
      (y :: globe_declarations P ++ tl (globe_declarations (Glob y Ps)))).
    cbn [declarations_scope]. split; [now rewrite type|].
    apply declarations_scope_app. split.
    + apply inner, cell_scope; [|now right|now left].
      intros z used. right. now apply scope.
    + apply tail.
      * apply in_or_app. right. now left.
      * intros z used. apply in_or_app. right. right. now apply scope.
Qed.

Local Lemma root_in_declarations T : In (root T) (tree_declarations T).
Proof.
  destruct T; [now left|]. cbn [root tree_declarations]. apply in_or_app. right. now left.
Qed.

Local Lemma declared_children Ts :
  incl (map root Ts) (rev (flat_map tree_declarations Ts)).
Proof.
  intros x inside. apply in_map_iff in inside as (child & <- & found).
  apply (proj1 (in_rev _ _)), in_flat_map. exists child. now split; [|apply root_in_declarations].
Qed.

Local Lemma tree_declarations_scope_from D T n :
  planar D T -> forall before, declarations_scope D n before (tree_declarations T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - inversion 1 as [? type|]; subst. intros before. cbn [tree_declarations declarations_scope].
    split; [rewrite type; apply star_scope|exact I].
  - inversion 1 as [|? ? ? ? type _ globe children]; subst. intros before.
    cbn [tree_declarations]. apply declarations_scope_app. split.
    + clear - children IH. revert before. induction IH as [|T Ts branch _ IH]; intros before.
      * exact I.
      * inversion children as [|? ? typed rest]; subst.
        cbn [flat_map]. apply declarations_scope_app. split; [now apply branch|exact (IH rest _)].
    + cbn [declarations_scope]. split; [rewrite type; apply star_scope|].
      eapply (proj1 (globe_declarations_scope D n g)); [exact globe|].
      rewrite <- map_map. apply maps_scope; [|now left].
      intros x inside. right. apply in_or_app. left. now apply declared_children.
Qed.

Theorem tree_declarations_scope D T n :
  planar D T -> forall pre c post, tree_declarations T = pre ++ c :: post ->
  incl (ty_names n (D c)) pre.
Proof.
  intros typed pre c post split.
  pose proof (tree_declarations_scope_from D T n typed []) as scope.
  rewrite split in scope. apply declarations_scope_app in scope as [_ [scope _]].
  rewrite app_nil_r in scope. intros x used. apply (proj2 (in_rev _ _)). now apply scope.
Qed.
