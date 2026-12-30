(* Existence of kernel chains for typed operation-free terms. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import ContractionChecks GeneratorWord KernelPieces
  PastingOrder Presupposition RenamingInduction Substitution TreeEnumeration.
Import ListNotations.

Lemma choose_on_names {A : Type} (default : A) (ok : nat -> A -> Prop) xs :
  (forall x, In x xs -> exists a, ok x a) ->
  exists choose, forall x, In x xs -> ok x (choose x).
Proof.
  induction xs as [|x xs IH]; intros all.
  - exists (fun _ => default). now intros y [].
  - destruct (all x (or_introl eq_refl)) as (a & head).
    destruct (IH ltac:(intros y present; apply all; now right)) as (choose & tail).
    exists (fun y => if Nat.eq_dec y x then a else choose y).
    intros y present. destruct (Nat.eq_dec y x) as [->|different]; [exact head|].
    apply tail. destruct present; [congruence|assumption].
Qed.

Local Lemma vertex_subtree_names T U :
  In U (tree_vertices T) -> List.incl (tree_vars U) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [contradiction|].
  intros [<-|inside]; [apply incl_refl|].
  apply in_flat_map in inside as (V & child & contains).
  rewrite Forall_forall in IH. intros x declared.
  right. apply in_or_app. right. apply in_flat_map. exists V.
  split; [exact child|exact (IH V child contains x declared)].
Qed.

Theorem pasting_variable_has_value D xs c :
  pasting D xs -> In c xs -> exists z, value_of D xs (var c) z.
Proof.
  intros (T & tree & names) declared.
  pose proof (Permutation_in c (Permutation_sym names) declared) as in_tree.
  destruct (planar_declaration_site D T c tree in_tree)
    as [object|(P & g & Y & Ts & vertex & globe & in_globe & _)].
  - exists [GE c]. now constructor.
  - pose proof (Logic.proj1 (globe_bases D g) _ P globe c in_globe) as base.
    assert (base_names : base_of (view (D c)) = Some (map var (map root Ts), var Y)).
    { rewrite base. cbn [view base_of]. now rewrite map_map. }
    assert (directed : all_to (D c)).
    { exact (Logic.proj1 (KernelPieces.globe_labels_directed D g) _ P globe I c in_globe). }
    assert (vertex_names : List.incl (tree_vars (Vertex P g Y Ts)) xs).
    { intros x inside. apply (Permutation_in x names).
      exact (vertex_subtree_names _ _ vertex x inside). }
    exists [GN c (map GE (map root Ts))].
    apply value_var with (Y := Y); try assumption.
    + apply Forall_forall. intros x inside.
      apply in_map_iff in inside as (U & <- & child).
      apply vertex_names. right. apply in_or_app. right. apply in_flat_map.
      exists U. now split; [|apply root_declared].
    + apply vertex_names. now left.
Qed.

Section ValuesUnderSubstitution.
Context (E : look) (ys : list nat).
Local Definition has_values (Γ : list ty) (f : nat -> tm) :=
  forall x, x < length Γ -> exists z, value_of E ys (f x) z.

Local Definition evaluates J :=
  match J with
  | j_tm Γ t _ => operation_free t -> forall f, has_values Γ f ->
      exists z, value_of E ys (sub f t) z
  | j_args Γ s Θ | j_sub Γ s Θ => length s = length Θ /\
      (Forall operation_free s -> forall f, has_values Γ f ->
        Forall (fun t => exists z, value_of E ys (sub f t) z) s)
  | _ => True
  end.

Local Lemma typed_evaluates Σ J : derivable Σ J -> evaluates J.
Proof.
  apply (derivable_induction Σ evaluates).
  intros judgment ps row premises IH. destruct row as [| | | | | | | |Δ u C qs row| |];
    cbn [evaluates] in *; try exact I.
  - split; [reflexivity|constructor].
  - destruct (Forall_inv IH) as [width tail]. split; [now cbn; f_equal|].
    intros free f argument_values. constructor.
    + exact (Forall_inv (Forall_inv_tail IH) (Forall_inv free) f argument_values).
    + exact (tail (Forall_inv_tail free) f argument_values).
  - exact (Forall_inv (Forall_inv_tail IH)).
  - intros free f argument_values.
    apply rule_tm_iff in row.
    inversion free as [x|Θ B s _ _ free_args]; subst u.
    + cbn [rule_tm] in row.
      destruct (nth_error Δ x) eqn:declared; [|discriminate].
      apply argument_values, nth_error_Some. now rewrite declared.
    + cbn [rule_tm] in row. injection row as <- <-.
      pose proof (derivable_side_holds Σ _
        (Forall_inv (Forall_inv_tail premises))) as side.
      change (coherent Θ B) in side.
      destruct side as (_ & _ & _ & st & contracted & z & witness).
      destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))) as [width arguments].
      specialize (arguments free_args f argument_values).
      assert (each : forall x, In x (rest st) ->
        exists a, value_of E ys (nth x (sub_args f s) (var 0)) a).
      { intros x survives.
        assert (bound : x < length s).
        { rewrite width. eapply contracts_rest_in_range; [exact (Logic.proj1 contracted)|exact survives]. }
        unfold sub_args.
        rewrite (nth_indep _ (var 0) (sub f (var 0))) by now rewrite length_map.
        rewrite map_nth. rewrite Forall_forall in arguments. apply arguments, nth_In, bound. }
      destruct (choose_on_names [] _ (rest st) each) as (v & values).
      change (exists a, value_of E ys (coh Θ B (sub_args f s)) a).
      exists (flat_map (image v) z). exact (value_coh E ys Θ B _ st z v contracted witness values).
Qed.

Theorem typed_operation_free_substitution_has_value Σ Γ t A :
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  forall f, (forall x, x < length Γ -> exists z, value_of E ys (f x) z) ->
  exists z, value_of E ys (sub f t) z.
Proof. exact (typed_evaluates Σ (j_tm Γ t A)). Qed.
End ValuesUnderSubstitution.

Theorem typed_operation_free_pasting_has_value Σ Γ t A :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, value_of (tyat Γ) (seq 0 (length Γ)) t z.
Proof.
  intros diagram typed free.
  pose proof (typed_operation_free_substitution_has_value (tyat Γ) (seq 0 (length Γ)) Σ Γ t A typed free var) as value.
  rewrite (sub_tm_identity t var (fun x => eq_refl)) in value.
  apply value. intros x bound. apply pasting_variable_has_value; [exact diagram|apply in_seq; lia].
Qed.

Theorem typed_operation_free_pasting_arguments_have_values Σ Γ Θ s :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  forall x, x < length Θ ->
  exists z, value_of (tyat Γ) (seq 0 (length Γ)) (nth x s (var 0)) z.
Proof.
  intros diagram typed free x within.
  destruct (typed_evaluates (tyat Γ) (seq 0 (length Γ)) Σ _ typed) as [width arguments].
  assert (variables : has_values (tyat Γ) (seq 0 (length Γ)) Γ var).
  { intros y bound. apply pasting_variable_has_value; [exact diagram|apply in_seq; lia]. }
  specialize (arguments free var variables). rewrite Forall_forall in arguments.
  assert (inside : In (nth x s (var 0)) s) by (apply nth_In; now rewrite width).
  destruct (arguments _ inside) as (z & value).
  exists z. now rewrite (sub_tm_identity _ var (fun _ => eq_refl)) in value.
Qed.
