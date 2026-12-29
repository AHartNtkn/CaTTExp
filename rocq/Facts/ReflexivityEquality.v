(* Reflexivity for any typed hom, including an arbitrary suffix of equality faces. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ReflexivityTemplate ReflexivityDirected
  ReflexivityEqualitySteps ReflexivityEqualityValues ContractionReflexivityTyping
  ContractionTrace ContractionTraceSolutions ContractionIdentity PastingRenaming RenamingSyntax Presupposition.
From CaTTExp.FreeStructure Require Import PlanarPieces.

Local Lemma reflexivity_directed_lookup_agree D E xs x z :
  (forall i, In i xs -> D i = E i) -> value_of D xs (var x) z -> value_of E xs (var x) z.
Proof.
  intros same value. inversion value; subst.
  - apply value_ob; [assumption|now rewrite <- same by assumption].
  - eapply value_var; try eassumption; now rewrite <- same by assumption.
Qed.

Inductive reflexivity_shape : hom -> nat -> Prop :=
| reflexivity_shape_object : reflexivity_shape (Hom None 0 []) 0
| reflexivity_shape_directed H :
    all_to (ty_of H) -> gap_of H <= length (inputs H) -> reflexivity_shape H 0
| reflexivity_shape_equality H t u n :
    reflexivity_shape H n -> reflexivity_shape (with_face H Eq t u) (S n).

Local Definition reflexivity_names (P : list ty) H n :=
  seq (length P + 2*n) (length (reflexivity_context H) - 2*n).

Local Definition reflexivity_reduced H n P (f : nat -> tm) st :=
  let C := reflexivity_context H in
  let D := P ++ C in
  steps D (State f (seq (length P) (length C))) st /\
  rest st = reflexivity_names P H n /\
  (forall i, length P + 2*n <= i -> kappa st i = var i) /\
  (forall i, In i (rest st) -> ~ is_eq (now D st i)) /\
  pasting (now D st) (rest st) /\
  exists z, value_of (now D st) (rest st) (kappa st (length P)) z.

Local Lemma reflexivity_zero_names P H :
  reflexivity_names P H 0 = seq (length P) (length (reflexivity_context H)).
Proof. unfold reflexivity_names. now rewrite Nat.mul_0_r, Nat.add_0_r, Nat.sub_0_r. Qed.

Local Lemma reflexivity_reduced_base H P f :
  (forall i, length P <= i -> f i = var i) ->
  let C := reflexivity_context H in let names := seq (length P) (length C) in
  (forall i, In i names -> ~ is_eq (tyat (P ++ C) i)) ->
  pasting (tyat (P ++ C)) names ->
  (exists z, value_of (tyat (P ++ C)) names (var (length P)) z) ->
  reflexivity_reduced H 0 P f (State f names).
Proof.
  intros fixed C names no_equalities pasting_names (z & value).
  unfold reflexivity_reduced; cbn [kappa rest]; rewrite reflexivity_zero_names.
  assert (same : forall i, In i names -> tyat (P ++ C) i = now (P ++ C) (State f names) i).
  { intros i inside. apply in_seq in inside.
    replace i with (length P + (i - length P)) by lia.
    symmetry. exact (reflexivity_now_fixed P C f names _ fixed). }
  split; [constructor|]. split; [reflexivity|].
  split; [intros i inside; apply fixed; lia|].
  split; [intros i inside bad; apply (no_equalities i inside); now rewrite (same i inside)|].
  split.
  - pose proof (pasting_rename_on _ (now (P ++ C) (State f names)) _ (fun i => i) pasting_names) as renamed.
    rewrite map_id in renamed. apply renamed. intros i inside.
    rewrite ren_ty_id. symmetry. now apply same.
  - exists z. rewrite fixed by lia. eapply reflexivity_directed_lookup_agree; eassumption.
Qed.

Local Lemma reflexivity_reduced_object P f :
  (forall i, length P <= i -> f i = var i) ->
  exists st, reflexivity_reduced (Hom None 0 []) 0 P f st.
Proof.
  intros fixed. eexists. apply reflexivity_reduced_base; [exact fixed| | |].
  all: change (seq (length P) (length (reflexivity_context (Hom None 0 [])))) with [length P].
  all: change (reflexivity_context (Hom None 0 [])) with [star].
  - intros i [<-|[]]. rewrite reflexivity_tyat_top. cbn [wk_ty ren_ty tr_ty is_eq]. tauto.
  - exists (Edge (length P)). split; [|reflexivity].
    constructor. rewrite reflexivity_tyat_top. reflexivity.
  - exists [GE (length P)]. apply value_ob; [now left|].
    rewrite reflexivity_tyat_top. reflexivity.
Qed.

Local Lemma reflexivity_result_has_cell H n f st :
  reflexivity_reduced H n [] f st ->
  the_cell (now (reflexivity_context H) st) (rest st)
    (sub_ty (kappa st) (reflexivity_result H)) [].
Proof.
  intros (_ & _ & _ & _ & _ & z & value).
  unfold reflexivity_result. cbn [sub_ty tr_ty tr_tm].
  eapply one_eq; [exact value|exact value|reflexivity].
Qed.

Local Lemma reflexivity_reduced_contract H n st :
  reflexivity_reduced H n [] var st -> ct (reflexivity_context H) st.
Proof.
  intros (steps & _ & _ & no_equalities & pasting & _). now repeat split.
Qed.

Local Lemma reflexivity_solved_top H t u P st :
  solves_equality (P ++ reflexivity_context (with_face H Eq t u)) (kappa st) (length P) ->
  kappa st (length P) =
  coh (reflexivity_context H) (reflexivity_result H)
    (map (kappa st) (seq (S (S (length P))) (length (reflexivity_context H)))).
Proof.
  unfold solves_equality. rewrite reflexivity_eq_tyat_top.
  cbn [sub_ty tr_ty tr_tm]. intros [_ ->].
  match goal with |- _ = ?rhs =>
    change (refl_at (gap_of H) (sub_ty (kappa st)
      (wk_ty (S (S (S (length P)))) (reflexivity_shape_type H)))
      (sub (kappa st) (var (S (S (length P))))) = rhs) end.
  rewrite <- (subst_refl_at (kappa st) (gap_of H)
    (wk_ty (S (S (S (length P)))) (reflexivity_shape_type H)) (var (S (S (length P))))).
  rewrite reflexivity_at_template_variables.
  change (coh (reflexivity_context H) (reflexivity_result H)
    (map (sub (kappa st)) (map var (seq (S (S (length P))) (length (reflexivity_context H))))) =
    coh (reflexivity_context H) (reflexivity_result H)
      (map (kappa st) (seq (S (S (length P))) (length (reflexivity_context H))))).
  now rewrite map_map.
Qed.

Local Lemma reflexivity_argument_at (f : nat -> tm) o l x :
  x < l -> nth x (map f (seq o l)) (var 0) = f (o+x).
Proof.
  intros inside.
  rewrite (@nth_indep tm _ x (var 0) (f 0)) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth by exact inside.
Qed.

Local Definition generator_at D x :=
  match base_of (view (D x)) with
  | None => [GE x]
  | Some (Xs, _) => [GN x (map (fun t => match t with var i => GE i | _ => GE 0 end) Xs)]
  end.

Local Lemma reflexivity_globe_generator D g :
  (forall A P, globular D g A P ->
    all_to A -> forall x, In x (globe_vars P) ->
    base_of (view (D x)) = base_of (view A) /\ all_to (D x)) /\
  (forall A c Ps, globulars D g A c Ps ->
    D c = A -> all_to A -> forall x, In x (globe_vars (Glob c Ps)) ->
    base_of (view (D x)) = base_of (view A) /\ all_to (D x)).
Proof.
  apply (globular_mutual_induction D g
    (fun A P _ => all_to A -> forall x, In x (globe_vars P) ->
      base_of (view (D x)) = base_of (view A) /\ all_to (D x))
    (fun A c Ps _ => D c = A -> all_to A -> forall x, In x (globe_vars (Glob c Ps)) ->
      base_of (view (D x)) = base_of (view A) /\ all_to (D x))).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type directed c [<-|[]]. now rewrite type.
  - intros A x P y Ps _ head type_y _ tail type_x directed c inside.
    change (x = c \/ In c (globe_vars P ++ globe_vars (Glob y Ps))) in inside.
    destruct inside as [<-|inside]; [now rewrite type_x|].
    apply in_app_or in inside as [inside|inside].
    + now apply head.
    + now apply tail.
Qed.

Local Lemma reflexivity_planar_generator D xs T :
  planar D T -> List.incl (tree_vars T) xs ->
  forall x, In x (tree_vars T) -> value_of D xs (var x) (generator_at D x).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intros typed included x inside.
  - inversion typed as [? object|]; subst. destruct inside as [<-|[]].
    unfold generator_at. rewrite object. apply value_ob; [apply included; now left|exact object].
  - inversion typed as [|? ? ? ? object gap globe children]; subst.
    destruct inside as [<-|inside].
    + unfold generator_at. rewrite object. apply value_ob; [apply included; now left|exact object].
    + apply in_app_or in inside as [inside|inside].
      * destruct (Logic.proj1 (reflexivity_globe_generator D g) _ _ globe I x inside) as (base & directed).
        cbn [view base_of] in base. rewrite <- map_map in base.
        unfold generator_at. rewrite base, map_map.
        change (value_of D xs (var x) [GN x (map GE (map root Ts))]).
        apply value_var with (Y := Y); [apply included; right; apply in_or_app; now left| |apply included; now left|exact base|exact directed].
        apply Forall_forall. intros a argument. apply in_map_iff in argument as (T & <- & child).
        apply included. right. apply in_or_app. right. apply in_flat_map.
        exists T. split; [exact child|apply root_declared].
      * apply in_flat_map in inside as (T & child & inside).
        rewrite Forall_forall in IH, children.
        apply (IH T child (children T child)); [|exact inside].
        intros a present. apply included. right. apply in_or_app. right.
        apply in_flat_map. now exists T.
Qed.

Local Lemma reflexivity_pasting_generator D xs x :
  pasting D xs -> In x xs -> value_of D xs (var x) (generator_at D x).
Proof.
  intros (T & typed & names) inside.
  apply (reflexivity_planar_generator D xs T typed).
  - intros y here. exact (Permutation_in y names here).
  - exact (Permutation_in x (Permutation_sym names) inside).
Qed.

Local Lemma reflexivity_reduction H n :
  reflexivity_shape H n ->
  forall P f, (forall i, length P <= i -> f i = var i) ->
  exists st, reflexivity_reduced H n P f st.
Proof.
  induction 1 as [|H directed gap|H t u n _ IH]; intros P f fixed.
  - now apply reflexivity_reduced_object.
  - destruct (reflexivity_directed_template H P directed gap) as (pasting & values).
    eexists. apply reflexivity_reduced_base; [exact fixed| |exact pasting|exact values].
    intros i inside. exact (reflexivity_directed_lookup_no_eq H P i directed inside).
  - set (K := with_face H Eq t u).
    set (prefix := P ++ [reflexivity_shape_type K; wk_ty 1 (reflexivity_shape_type H)]).
    destruct (reflexivity_remove_top_eq P H t u f fixed) as (next & first & shape & names & higher & solved).
    fold K prefix in first, shape, names, higher, solved.
    destruct (IH prefix (kappa next) higher) as
      (finish & tail & final_names & final_fixed & no_equalities & pasting & _).
    change (steps (prefix ++ reflexivity_context H)
      (State (kappa next) (seq (length prefix) (length (reflexivity_context H)))) finish) in tail.
    rewrite <- names, <- shape in tail. destruct next as [next_sub next_rest]; cbn [kappa rest] in tail.
    pose proof (equality_solution_survives _ _ _ _ tail solved) as final_solution.
    assert (offset : length prefix = S (S (length P))) by (unfold prefix; rewrite length_app; cbn [length]; lia).
    assert (same_names : reflexivity_names prefix H n = reflexivity_names P K (S n)).
    { unfold reflexivity_names, K. rewrite offset, reflexivity_context_add_face.
      cbn [length]. f_equal; lia. }
    exists finish. unfold reflexivity_reduced; cbn zeta.
    split; [exact (steps_one _ _ _ _ first tail)|].
    split; [now rewrite <- same_names|].
    split; [intros i inside; apply final_fixed; rewrite offset; lia|].
    rewrite shape. split; [exact no_equalities|]. split; [exact pasting|].
    exists [].
    change (value_of (now (prefix ++ reflexivity_context H) finish) (rest finish) (kappa finish (length P)) []).
    rewrite (reflexivity_solved_top H t u P finish final_solution), <- offset.
    destruct (IH [] var (fun _ _ => eq_refl)) as (canonical & reduced).
    pose proof (reflexivity_reduced_contract _ _ _ reduced) as contracted.
    pose proof (reflexivity_result_has_cell _ _ _ _ reduced) as result.
    set (lookup := now (prefix ++ reflexivity_context H) finish).
    set (values := fun x => generator_at lookup (length prefix + x)).
    change (value_of lookup (rest finish)
      (coh (reflexivity_context H) (reflexivity_result H)
        (map (kappa finish) (seq (length prefix) (length (reflexivity_context H)))))
      (flat_map (image values) [])).
    eapply value_coh; [exact contracted|exact result|].
    intros x inside.
    destruct reduced as (_ & survivors & _ & _ & _ & _).
    rewrite survivors in inside. unfold reflexivity_names in inside. cbn [length Nat.add] in inside.
    apply in_seq in inside. rewrite reflexivity_argument_at by lia.
    rewrite final_fixed by lia.
    apply reflexivity_pasting_generator; [exact pasting|].
    rewrite final_names. unfold reflexivity_names. apply in_seq. lia.
Qed.

Theorem reflexivity_shape_coherent H n :
  reflexivity_shape H n -> coherent (reflexivity_context H) (reflexivity_result H).
Proof.
  intros shape. destruct (reflexivity_reduction H n shape [] var (fun _ _ => eq_refl)) as (st & reduced).
  destruct (reflexivity_template_operation_free H) as (context & result).
  split; [discriminate|]. split; [exact context|]. split; [exact result|].
  exists st. split; [exact (reflexivity_reduced_contract H n st reduced)|].
  exists []. exact (reflexivity_result_has_cell H n var st reduced).
Qed.
