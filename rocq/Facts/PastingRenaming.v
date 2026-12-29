(* Relabeling a pasting tree preserves its local declarations and gaps. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
Import ListNotations.

Fixpoint rename_globe (ρ : nat -> nat) (P : globe) : globe :=
  match P with
  | Glob x Ps => Glob (ρ x) (map (fun '(Q, y) => (rename_globe ρ Q, ρ y)) Ps)
  end.

Fixpoint rename_tree (ρ : nat -> nat) (T : tree) : tree :=
  match T with
  | Edge x => Edge (ρ x)
  | Vertex P g y Ts => Vertex (rename_globe ρ P) g (ρ y) (map (rename_tree ρ) Ts)
  end.

Lemma globe_vars_rename ρ P : globe_vars (rename_globe ρ P) = map ρ (globe_vars P).
Proof.
  revert P. fix IH 1. intros [x Ps]. revert x.
  induction Ps as [|[P y] Ps tail]; intros x; [reflexivity|].
  change (ρ x :: globe_vars (rename_globe ρ P) ++ globe_vars (rename_globe ρ (Glob y Ps)) =
    map ρ (x :: globe_vars P ++ globe_vars (Glob y Ps))).
  cbn [map]. now rewrite map_app, (IH P), (tail y).
Qed.

Lemma tree_vars_rename ρ T : tree_vars (rename_tree ρ T) = map ρ (tree_vars T).
Proof.
  induction T as [x|P g y Ts IH] using nested_tree_ind; [reflexivity|].
  assert (forest : flat_map tree_vars (map (rename_tree ρ) Ts) = map ρ (flat_map tree_vars Ts)).
  { induction IH as [|T Ts head _ tail]; [reflexivity|].
    cbn [map flat_map]. now rewrite map_app, head, tail. }
  cbn [rename_tree tree_vars map]. now rewrite globe_vars_rename, map_app, forest.
Qed.

Local Lemma globular_rename_on D E g ρ :
  (forall A P, globular D g A P ->
    (forall x, In x (globe_vars P) -> E (ρ x) = ren_ty ρ (D x)) ->
    globular E g (ren_ty ρ A) (rename_globe ρ P)) /\
  (forall A x Ps, globulars D g A x Ps ->
    (forall c, In c (globe_vars (Glob x Ps)) -> E (ρ c) = ren_ty ρ (D c)) ->
    globulars E g (ren_ty ρ A) (ρ x) (map (fun '(Q, y) => (rename_globe ρ Q, ρ y)) Ps)).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ tail agrees. constructor.
    + rewrite agrees; [now rewrite type|now left].
    + exact (tail agrees).
  - intros. constructor.
  - intros A x P y Ps _ inner type _ tail agrees. cbn [map]. constructor.
    + change (globular E g (ren_ty ρ (cell To g A (var x) (var y))) (rename_globe ρ P)).
      apply inner. intros c inside. apply agrees, local_faces_cons. now right; left.
    + rewrite agrees; [now rewrite type|]. apply local_faces_cons. right. right. now left.
    + apply tail. intros c inside. apply agrees, local_faces_cons. now right; right.
Qed.

Local Lemma root_rename_tree ρ T : root (rename_tree ρ T) = ρ (root T).
Proof. now destruct T. Qed.

Local Lemma vertex_type_rename ρ Ts y :
  maps (map (fun T => var (root T)) (map (rename_tree ρ) Ts)) (var (ρ y)) =
  ren_ty ρ (maps (map (fun T => var (root T)) Ts) (var y)).
Proof.
  change (maps (map (fun T => var (root T)) (map (rename_tree ρ) Ts)) (var (ρ y)) =
    maps (map (ren ρ) (map (fun T => var (root T)) Ts)) (var (ρ y))).
  rewrite !map_map. f_equal. apply map_ext. intros T. now rewrite root_rename_tree.
Qed.

Lemma planar_rename_on D E ρ T : planar D T ->
  (forall x, In x (tree_vars T) -> E (ρ x) = ren_ty ρ (D x)) ->
  planar E (rename_tree ρ T).
Proof.
  induction T as [x|P g y Ts IH] using nested_tree_ind; intros typed agrees.
  - inversion typed as [? type|]; subst. constructor.
    rewrite agrees; [now rewrite type|now left].
  - inversion typed as [|? ? ? ? type gap shape children]; subst.
    cbn [rename_tree]. constructor.
    + rewrite agrees; [now rewrite type|now left].
    + now rewrite length_map.
    + rewrite vertex_type_rename. apply (proj1 (globular_rename_on D E g ρ)); [exact shape|].
      intros c inside. apply agrees. right. apply in_or_app. now left.
    + rewrite Forall_map. rewrite Forall_forall in IH, children |- *.
      intros child inside. apply (IH child inside (children child inside)).
      intros c label. apply agrees. right. apply in_or_app. right.
      apply in_flat_map. now exists child.
Qed.

Theorem pasting_rename_on D E xs ρ : pasting D xs ->
  (forall x, In x xs -> E (ρ x) = ren_ty ρ (D x)) -> pasting E (map ρ xs).
Proof.
  intros (T & typed & perm) agrees. exists (rename_tree ρ T). split.
  - apply (planar_rename_on D E ρ T typed).
    intros x inside. exact (agrees x (Permutation_in x perm inside)).
  - rewrite tree_vars_rename. now apply Permutation_map.
Qed.
