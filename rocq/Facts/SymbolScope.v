(* Scope of built-in operation types and of a well-formed opaque registry. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope RuleScope ScopeTraversal Substitution.
From CaTTExp.Facts Require Export ScopeReflection.
Import ListNotations.

Local Lemma signature_template_scope n d k es s :
  scoped_sg k (Sg d (fold_left (fun es e => record es
              (lower_entry (k + total entry_size es) e) :: es) es [])) ->
  length s = k -> scoped_args n s -> scoped_sg n (sig d k es s).
Proof.
  intros template width args.
  unfold sig, sig_with.
  change (scoped_tm n (sub (at_ (rev s)) (gen
    (Sg d (fold_left (fun es e => record es
      (lower_entry (k + total entry_size es) e) :: es) es [])) 0))).
  eapply substitute_tm_scope; [|exact template].
  intros i bound. apply scoped_args_nth.
  - now apply scoped_all_iff_Forall, Forall_rev, scoped_all_iff_Forall.
  - now rewrite length_rev, width.
Qed.

Local Lemma compose_map_scope n X Y Z f g :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n Z -> scoped_tm n f -> scoped_tm n g ->
  scoped_tm n (thenm X Y Z f g).
Proof.
  intros X_scope Y_scope Z_scope f_scope g_scope.
  assert (template : scoped_tm 5 (thenm (var 4) (var 3) (var 2) (var 1) (var 0)))
    by (apply check_tm_scope_sound; vm_compute; reflexivity).
  destruct template as [context [result _]].
  exact (conj context (conj result (conj g_scope (conj f_scope
    (conj X_scope (conj Z_scope (conj Y_scope I))))))).
Qed.

Local Lemma object_congruence_scope n X Y c :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n c ->
  scoped_tm n (cong_T star X Y c).
Proof.
  intros X_scope Y_scope c_scope.
  assert (template : scoped_tm 3 (cong_T star (var 2) (var 1) (var 0)))
    by (apply check_tm_scope_sound; vm_compute; reflexivity).
  destruct template as [context [result _]].
  exact (conj context (conj result (conj c_scope (conj Y_scope (conj X_scope I))))).
Qed.

Local Lemma core_scope n X : scoped_tm n X -> scoped_tm n (core X).
Proof.
  intro X_scope. change (scoped_sg n (core_sg X)).
  unfold core_sg.
  eapply signature_template_scope; [|reflexivity|now split].
  apply check_sg_scope_sound.
  vm_compute. reflexivity.
Qed.

Local Lemma core_map_scope n X Y f :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n f -> scoped_tm n (core_map X Y f).
Proof.
  intros X_scope Y_scope f_scope.
  pose proof (core_scope n X X_scope) as src.
  pose proof (core_scope n Y Y_scope) as dst.
  change (scoped_sg n (core_sg X)) in src.
  change (scoped_sg n (core_sg Y)) in dst.
  split; [exact dst|].
  set (P := core_sg X) in *.
  change (scoped_sg n P /\ scoped_sg n P /\ scoped_sg n P /\ scoped_sg n P /\
    scoped_tm n (thenm (gen P 0) X Y (gen P 1) f) /\ scoped_sg n P /\ True).
  refine (conj src (conj src (conj src (conj src (conj _ (conj src I)))))).
  apply compose_map_scope; assumption.
Qed.

(* Elaborating a signature lowers each level in its own context. The source
   records filled in by the elaborator do not contribute to scope. *)
Local Fixpoint entry_levels_b n es := match es with
  | [] => true
  | e :: es => check_entry_scope n e && entry_levels_b (entry_size e + n) es
  end.

Local Lemma lowered_entry_scope n es e :
  scoped_entry n e -> scoped_entry n (record es (lower_entry n e)).
Proof.
  intro input.
  assert (lowered : scoped_entry n (lower_entry n e)).
  { apply (rename_entry_scope e n n (fun i => n - 1 - i)); [|exact input].
    intros i within. change (n - 1 - i < n). lia. }
  now destruct (lower_entry n e).
Qed.

Local Lemma recorded_entry_size n es e :
  entry_size (record es (lower_entry n e)) = entry_size e.
Proof.
  transitivity (entry_size (lower_entry n e)).
  - now destruct (lower_entry n e).
  - apply entry_size_tr.
Qed.

Local Lemma signature_level_template_scope k es acc :
  entry_levels_b (k + total entry_size acc) es = true ->
  scoped_bindings (total entry_size) scoped_entry k acc ->
  scoped_bindings (total entry_size) scoped_entry k
    (fold_left (fun es e => record es (lower_entry (k + total entry_size es) e) :: es) es acc).
Proof.
  revert acc. induction es as [|e es IH]; intros acc computed scoped; [exact scoped|].
  cbn [entry_levels_b fold_left] in *.
  apply andb_true_iff in computed as [head tail].
  apply IH.
  - cbn [total]. rewrite recorded_entry_size.
    replace (k + (entry_size e + total entry_size acc)) with (entry_size e + (k + total entry_size acc)) by lia.
    exact tail.
  - split; [|exact scoped].
    replace (total entry_size acc + k) with (k + total entry_size acc) by lia.
    apply lowered_entry_scope.
    now apply check_entry_scope_sound.
Qed.

(* The source records computed by shortest carry no terms. *)
Local Opaque shortest.

Local Lemma image_signature_scope n G L g :
  scoped_tm n G -> scoped_tm n L -> scoped_tm n g -> scoped_sg n (Img_sg G L g).
Proof.
  intros G_scope L_scope g_scope. unfold Img_sg.
  apply (signature_template_scope n First 3); [|reflexivity|now repeat split].
  apply signature_level_template_scope; [|exact I].
  vm_compute. reflexivity.
Qed.

Local Lemma image_result_scopes :
  scoped_ty 5 (fst (img_type (var 0) (var 1) (var 2) (op 4 (rev (vs 0 5))))) /\
  scoped_ty 5 (snd (img_type (var 0) (var 1) (var 2) (op 4 (rev (vs 0 5))))).
Proof.
  unfold img_type.
  set (G := var 1). set (L := var 0).
  set (g := thenm G (core L) L (var 2) (incl L)).
  assert (G_scope : scoped_tm 5 G) by (unfold G; cbn [scoped_tm]; lia).
  assert (L_scope : scoped_tm 5 L) by (unfold L; cbn [scoped_tm]; lia).
  assert (g_scope : scoped_tm 5 g).
  { unfold g. apply compose_map_scope; try assumption.
    - now apply core_scope.
    - cbn [scoped_tm]. lia.
    - exact (core_scope 5 L L_scope). }
  pose proof (image_signature_scope 5 G L g G_scope L_scope g_scope) as image.
  assert (I_scope : scoped_tm 5 (Img G L g)) by exact image.
  cbn [fst snd]. split.
  - apply eqT_scope; [exact I|now apply core_scope|now apply core_scope].
  - apply eqT_scope.
    + exact (conj (conj (core_scope 5 G G_scope) I) (core_scope _ _ I_scope)).
    + apply object_congruence_scope; [exact (core_scope 5 G G_scope)|exact (core_scope _ _ I_scope)|].
      cbn [scoped_tm scoped_all vs seq map rev app]. repeat split; lia.
    + apply core_map_scope; assumption.
Qed.

Theorem kernel_symbols_scoped : scoped_kernel_symbols.
Proof.
  unfold scoped_kernel_symbols.
  intros [|[|[|[|[|[|[|[|h]]]]]]]] range.
  all: try (exfalso; unfold symbol_count in range; lia).
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - change (scoped_ty 5 (lower_ty 5 (fst (img_type (var 0) (var 1) (var 2)
      (op 4 (rev (vs 0 5))))))).
    apply (rename_ty_scope _ 5 5); [lia|exact (Logic.proj1 image_result_scopes)].
  - change (scoped_ty 5 (lower_ty 5 (snd (img_type (var 0) (var 1) (var 2)
      (op 4 (rev (vs 0 5))))))).
    apply (rename_ty_scope _ 5 5); [lia|exact (Logic.proj2 image_result_scopes)].
  - change (scoped_ty 5 (lower_ty 5 (Inv1 (var 0) (var 1)))).
    apply check_ty_scope_sound. vm_compute. reflexivity.
  - change (scoped_ty 5 (lower_ty 5 (Inv2 (var 0) (var 1) (var 2) (op 6 (rev (vs 0 5)))))).
    apply check_ty_scope_sound. vm_compute. reflexivity.
Qed.

Theorem definitions_ok_scoped_registry
    (results : forall Σ, scoped_opaque_registry Σ -> term_result_scope Σ) Σ :
  definitions_ok Σ -> scoped_opaque_registry Σ.
Proof.
  intros defined. induction defined as [|Σ D A t earlier IH typed formed nonvar].
  - constructor.
  - unfold scoped_opaque_registry in *. apply Forall_app. split; [exact IH|].
    constructor; [|constructor].
    exact (Logic.proj2 (derivable_type_scope Σ (results Σ IH) D A formed)).
Qed.
