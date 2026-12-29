(* Formation and instantiation of a tensor coherence's generic telescope. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel ArrowRuleSubstitution ArrowTensorMapShape ArrowTensorMapTyping
  ArrowTensorTemplate CompositeScope ConeSubstitution ContractionReflexivityTyping GenericTemplateInstantiation
  NamedScope NamedTermSubstitution ReflexivityTemplate RenamingSyntax Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Definition arrow_tensor_template_arguments I H t :=
  I_i I :: I_1 I :: I_0 I :: t :: rev (shape_args H).

Local Lemma tensor_outer_context_prefix left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  exists P, length P = S (2 * dim H) /\
    reflexivity_context H = P ++ arrow_map_object_ctx (length left) (length right).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. destruct (reflexivity_shape_map_base (left ++ X :: right) Z (length left)) as (context & type & _).
    exists [reflexivity_map_indices (length (left ++ X :: right)) 0]. split; [reflexivity|].
    unfold reflexivity_context. rewrite context, type. unfold arrow_map_object_ctx.
    rewrite length_app. cbn [length]. now replace (S (length left + S (length right))) with (S (S (length left + length right))) by lia.
  - set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    change (let K := with_face H k t u in
      exists P, length P = S (2 * dim K) /\
        reflexivity_context K = P ++ arrow_map_object_ctx (length left) (length right)).
    cbn zeta in *. destruct IH as (P & width & context).
    exists (reflexivity_shape_type (with_face H k t u) :: wk_ty 1 (reflexivity_shape_type H) :: P).
    split.
    + cbn [length]. rewrite width. unfold dim, with_face. cbn [faces]. rewrite length_app. cbn [length]. lia.
    + now rewrite reflexivity_context_add_face, reflexivity_shape_type_add_face, context.
Qed.

Local Lemma tensor_outer_context_formed Σ Γ H :
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_ctx (reflexivity_context H)).
Proof.
  intros formed. destruct (reflexivity_shape_formed Σ Γ H formed) as [context prefix].
  pose proof (prefix [] context) as top.
  change (derivable Σ (j_ty (reflexivity_shape_context H) (ren_ty (fun i => i) (reflexivity_shape_type H)))) in top.
  rewrite ren_ty_id in top. now apply reflexivity_context_extend.
Qed.

Theorem arrow_tensor_template_context_formed Σ Γ left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_ctx (arrow_tensor_template_ctx H)).
Proof.
  cbn zeta. set (H := Hom _ _ _). intros formed.
  destruct (tensor_outer_context_prefix left X right Z fs) as (P & width & context).
  cbn zeta in width, context. fold H in width, context.
  pose proof (arrow_tensor_template_context left X right Z fs) as template.
  cbn zeta in template. fold H in template. rewrite template.
  pose proof (tensor_outer_context_formed Σ Γ H formed) as outer.
  rewrite context in outer |- *.
  pose proof (arrow_tensor_interval_ctx_formed Σ P (length left) (length right) outer) as extended.
  rewrite width in extended. exact extended.
Qed.

Local Lemma tensor_face_args_length H : length (face_args H) = 2 * dim H.
Proof.
  destruct H as [base g fs]. unfold face_args, dim. cbn [faces].
  induction fs as [|[[k s] t] fs IH]; cbn [flat_map length app] in *; lia.
Qed.

Theorem arrow_tensor_template_arguments_typed Σ Γ left right Z fs t I :
  let H := Hom (Some (left ++ (I_ob I) :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ (I_0 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_1 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_i I) (cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I))) ->
  derivable Σ (j_args Γ (arrow_tensor_template_arguments I H t) (arrow_tensor_template_ctx H)).
Proof.
  cbn zeta. set (H := Hom _ _ _). intros formed typed start finish arrow.
  destruct (reflexivity_shape_arguments Σ Γ H formed) as [args instance].
  assert (outer : derivable Σ (j_args Γ (t :: rev (shape_args H)) (reflexivity_context H))).
  { unfold reflexivity_context. apply arguments_ext_iff. now rewrite instance. }
  destruct (tensor_outer_context_prefix left (I_ob I) right Z fs) as (P & width & context).
  cbn zeta in width, context. fold H in width, context.
  assert (word : t :: rev (shape_args H) = (t :: rev (face_args H)) ++ Z :: rev (left ++ (I_ob I) :: right)).
  { unfold H at 1. unfold shape_args. cbn [base_of].
    rewrite !rev_app_distr. reflexivity. }
  rewrite word, context in outer.
  pose proof (arrow_tensor_template_context left (I_ob I) right Z fs) as template.
  cbn zeta in template. fold H in template.
  unfold arrow_tensor_template_arguments. rewrite word, template, context.
  pose proof (arrow_tensor_interval_arguments_typed Σ Γ P (t :: rev (face_args H))
    left (I_ob I) right Z (I_0 I) (I_1 I) (I_i I)) as extended.
  assert (equal_length : length P = length (t :: rev (face_args H))).
  { rewrite width. cbn [length]. now rewrite length_rev, tensor_face_args_length. }
  specialize (extended equal_length outer start finish arrow).
  cbn zeta in extended. now rewrite width in extended.
Qed.

Local Definition tensor_named_type I H t :=
  ty_of (tens I H (term (at_end I false (Cel H t))) (term (at_end I true (Cel H t)))).

Local Lemma tensor_named_type_substitution f I H t :
  base_of H <> None ->
  sub_ty f (tensor_named_type I H t) = tensor_named_type (sub_slot f I) (sub_hom f H) (sub f t).
Proof.
  intros based. unfold tensor_named_type.
  rewrite <- ty_of_substitution, tens_substitution by exact based.
  pose proof (f_equal term (at_end_substitution f I false H t based)) as start.
  pose proof (f_equal term (at_end_substitution f I true H t based)) as finish.
  cbn [sub_cel term] in start, finish. now rewrite start, finish.
Qed.

Theorem arrow_tensor_template_result_instantiated Σ Γ left right Z fs t I :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  I_at I = length left -> derivable Σ (j_ty Γ (ty_of H)) ->
  (arrow_tensor_template_result H)[^ arrow_tensor_template_arguments I H t] =
  ty_of (hom_of (at_arrow I (Cel H t))).
Proof.
  cbn zeta. set (H := Hom _ _ _). intros placement formed.
  set (o := shape_size H).
  set (tail := [t; I_0 I; I_1 I; I_i I]).
  set (s := shape_args H ++ tail).
  set (σ := template_level_instance s).
  assert (reversed : rev s = arrow_tensor_template_arguments I H t).
  { unfold s, tail, arrow_tensor_template_arguments. now rewrite rev_app_distr. }
  assert (width : length s = 4 + o).
  { unfold s, tail, o. rewrite length_app, template_shape_args_length. cbn [length]. lia. }
  assert (outer : sub_hom σ (generic 0 H) = H)
    by exact (template_generic_instance Σ Γ H tail formed).
  assert (fresh : forall i v, nth_error tail i = Some v -> σ (o+i) = v).
  { intros i v found. unfold σ, s, o. rewrite <- template_shape_args_length.
    now apply template_level_extension. }
  assert (outer_term : σ o = t).
  { rewrite <- Nat.add_0_r at 1. now apply fresh. }
  assert (slot_object : σ (gap_of H) = I_ob I).
  { unfold σ, s. apply template_level_argument. unfold H, shape_args.
    cbn [base_of gap_of]. rewrite <- !app_assoc, nth_error_app2 by lia.
    now rewrite Nat.sub_diag. }
  assert (slot : sub_slot σ (arrow_tensor_template_slot H) = I).
  { unfold arrow_tensor_template_slot, sub_slot. cbn [I_ob I_0 I_1 I_i I_at sub tr_tm].
    fold o. rewrite slot_object. change (gap_of H) with (length left).
    replace (S o) with (o+1) by lia.
    replace (S (o+1)) with (o+2) by lia.
    replace (S (o+2)) with (o+3) by lia.
    rewrite (fresh 1 (I_0 I) eq_refl), (fresh 2 (I_1 I) eq_refl), (fresh 3 (I_i I) eq_refl).
    now rewrite <- placement; destruct I. }
  rewrite <- reversed. unfold arrow_tensor_template_result. fold o.
  rewrite <- width, template_lower_instance. fold σ.
  change (sub_ty σ (tensor_named_type (arrow_tensor_template_slot H) (generic 0 H) (var o)) =
    ty_of (hom_of (at_arrow I (Cel H t)))).
  rewrite tensor_named_type_substitution by (unfold generic, H; discriminate).
  cbn [I_ob I_0 I_1 I_i I_at sub tr_tm]. rewrite slot, outer, outer_term, at_arrow_hom. reflexivity.
Qed.

Local Definition tensor_template_lower H i := var (4 + shape_size H - 1 - i).

Definition arrow_tensor_template_local_hom H :=
  sub_hom (tensor_template_lower H) (generic 0 H).

Definition arrow_tensor_template_local_slot H :=
  sub_slot (tensor_template_lower H) (arrow_tensor_template_slot H).

Lemma arrow_tensor_template_local_slot_indices left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  arrow_tensor_template_local_slot H =
    Slot (var (arrow_map_slot (arrow_tensor_template_output H) (length right)))
      (var 2) (var 1) (var 0) (length left).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  set (o := shape_size H). set (l := length left). set (r := length right).
  assert (width : o = S (l + S r) + 2*dim H).
  { unfold o, H, l, r, shape_size. cbn [base_of]. now rewrite length_app. }
  unfold arrow_tensor_template_local_slot, arrow_tensor_template_slot, sub_slot, tensor_template_lower.
  cbn [I_ob I_0 I_1 I_i I_at sub tr_tm]. fold o. change (gap_of H) with l.
  unfold arrow_map_slot, arrow_tensor_template_output.
  replace (4 + o - 1 - l) with (S (4 + 2 * dim H + r)) by lia.
  replace (4 + o - 1 - S o) with 2 by lia.
  replace (4 + o - 1 - S (S o)) with 1 by lia.
  now replace (4 + o - 1 - S (S (S o))) with 0 by lia.
Qed.

Lemma arrow_tensor_template_result_local H :
  base_of H <> None ->
  arrow_tensor_template_result H =
  ty_of (hom_of (at_arrow (arrow_tensor_template_local_slot H)
    (Cel (arrow_tensor_template_local_hom H) (var 3)))).
Proof.
  intros based. unfold arrow_tensor_template_result, lower_ty. rewrite ren_ty_as_sub.
  fold (tensor_template_lower H).
  change (sub_ty (tensor_template_lower H) (tensor_named_type (arrow_tensor_template_slot H)
    (generic 0 H) (var (shape_size H))) = ty_of (hom_of (at_arrow (arrow_tensor_template_local_slot H) (Cel (arrow_tensor_template_local_hom H) (var 3))))).
  rewrite tensor_named_type_substitution by (unfold generic; now destruct (base_of H)).
  fold (arrow_tensor_template_local_hom H) (arrow_tensor_template_local_slot H).
  change (sub (tensor_template_lower H) (var (shape_size H))) with (var (4 + shape_size H - 1 - shape_size H)).
  replace (4 + shape_size H - 1 - shape_size H) with 3 by lia.
  now rewrite at_arrow_hom.
Qed.

Local Lemma tensor_template_local_type H :
  ty_of (arrow_tensor_template_local_hom H) = wk_ty 4 (reflexivity_shape_type H).
Proof.
  unfold arrow_tensor_template_local_hom, reflexivity_shape_type.
  rewrite ty_of_substitution. unfold tensor_template_lower.
  rewrite <- ren_ty_as_sub.
  change (lower_ty (4 + shape_size H) (ty_of (generic 0 H)) =
    wk_ty 4 (lower_ty (shape_size H) (ty_of (generic 0 H)))).
  replace (4 + shape_size H) with (shape_size H + 4) by lia.
  rewrite reflexivity_lower_ambient; [reflexivity|apply ty_of_scope, generic_hom_scope].
Qed.

Lemma arrow_tensor_template_local_hom_shape left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let K := arrow_tensor_template_local_hom H in let n := arrow_tensor_template_output H in
  let l := length left in let r := length right in
  base_of K = Some (map var (arrow_map_sources n l r), var n) /\
  gap_of K = l /\ dim K = dim H.
Proof.
  cbn zeta. set (H := Hom _ _ _). set (K := arrow_tensor_template_local_hom H).
  set (n := arrow_tensor_template_output H). set (l := length left). set (r := length right).
  split.
  - assert (base : base_ty (base_of K) = arrow_map_base n l r).
    { change (maps (map (sub (fun i => var (4 + shape_size H - 1 - i))) (vs 0 (length (left ++ X :: right))))
        (var (4 + shape_size H - 1 - length (left ++ X :: right))) = arrow_map_base n l r).
      rewrite length_app. cbn [length]. fold l r.
      replace (map (sub (fun i => var (4 + shape_size H - 1 - i))) (vs 0 (l + S r))) with
        (map (lower (4 + shape_size H)) (vs 0 (l + S r)))
        by (unfold lower; apply map_ext; intro argument; apply ren_tm_as_sub).
      change (lower_ty (4 + shape_size H) (maps (vs 0 (l + S r)) (var (l + S r))) = arrow_map_base n l r).
      replace (4 + shape_size H) with (n + S (l + S r)).
      - apply arrow_map_lower_base.
      - unfold n, arrow_tensor_template_output, H, shape_size, l, r. cbn [base_of].
        rewrite length_app. cbn [length]. lia. }
    unfold arrow_map_base in base. destruct (base_of K) as [[args target]|]; cbn [base_ty] in base; [|discriminate].
    now injection base as -> ->.
  - split; [reflexivity|]. unfold K, arrow_tensor_template_local_hom.
    now rewrite subst_hom_dim, generic_dimension.
Qed.

Theorem arrow_tensor_template_local_inputs Σ Γ left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let C := arrow_tensor_template_ctx H in
  let K := arrow_tensor_template_local_hom H in let J := arrow_tensor_template_local_slot H in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty C (ty_of K)) /\ derivable Σ (j_tm C (var 3) (ty_of K)) /\
  derivable Σ (j_tm C (I_0 J) (maps [] (I_ob J))) /\
  derivable Σ (j_tm C (I_1 J) (maps [] (I_ob J))) /\
  derivable Σ (j_tm C (I_i J) (cell To 0 (maps [] (I_ob J)) (I_0 J) (I_1 J))).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (C := arrow_tensor_template_ctx H).
  set (A := reflexivity_shape_type H). set (r := length right). set (o := 2 * dim H).
  intros formed. pose proof (arrow_tensor_template_context_formed Σ Γ left X right Z fs formed) as context.
  fold H C in context.
  assert (shape : C = [cell To 0 (arrow_map_nullary (3+o) r) (var 1) (var 0);
    arrow_map_nullary (2+o) r; arrow_map_nullary (1+o) r; A] ++ reflexivity_shape_context H)
    by (unfold C, A, H, o, r; apply arrow_tensor_template_context).
  assert (variable : forall i, i < 4 -> derivable Σ (j_tm C (var i) (arrow_tensor_template_look H i))).
  { intros i inside. change (derivable Σ (j_tm C (var i) (tyat C i))).
    unfold tyat. destruct (nth_error C i) as [B|] eqn:found.
    - now apply variable_derivable.
    - apply nth_error_None in found. rewrite shape, length_app in found. cbn [length] in found. lia. }
  pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as slot.
  cbn zeta in slot. fold H in slot. rewrite slot, tensor_template_local_type.
  destruct (reflexivity_shape_formed Σ Γ H formed) as [_ enough]. fold A in enough.
  assert (outer_type : derivable Σ (j_ty C (wk_ty 4 A))).
  { rewrite shape in context |- *. exact (enough _ context). }
  assert (outer_term : derivable Σ (j_tm C (var 3) (wk_ty 4 A))).
  { pose proof (variable 3 ltac:(lia)) as typed.
    change (derivable Σ (j_tm C (var 3) (tyat C 3))) in typed.
    rewrite shape in typed at 2. exact typed. }
  destruct (arrow_tensor_template_interval_lookup left X right Z fs) as [arrow [finish start]].
  fold H r in arrow, finish, start.
  cbn [I_ob I_0 I_1 I_i]. fold r. unfold arrow_map_nullary in arrow, finish, start.
  split; [exact outer_type|]. split; [exact outer_term|].
  split; [rewrite <- start; apply variable; lia|].
  split; [rewrite <- finish; apply variable; lia|].
  rewrite <- arrow. apply variable. lia.
Qed.

Theorem arrow_tensor_template_substitution_typed Σ Γ left right Z fs t I :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ (I_0 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_1 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_i I) (cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I))) ->
  derivable Σ (j_sub Γ (arrow_tensor_template_arguments I H t) (arrow_tensor_template_ctx H)).
Proof.
  cbn zeta. intros formed typed start finish arrow. apply substitution_iff. split.
  - exact (arrow_tensor_template_context_formed Σ Γ left (I_ob I) right Z fs formed).
  - exact (arrow_tensor_template_arguments_typed Σ Γ left right Z fs t I formed typed start finish arrow).
Qed.

Lemma arrow_tensor_template_local_directed H :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces (arrow_tensor_template_local_hom H)).
Proof.
  intros directed. unfold arrow_tensor_template_local_hom, sub_hom, generic. cbn [faces].
  apply Forall_map, Forall_map, Forall_forall. intros [i [[k t] u]] occurs.
  cbn [fst snd]. apply in_combine_r in occurs. now apply Forall_forall with (x := (k,t,u)) in directed.
Qed.

Theorem arrow_tensor_typing_from_template Σ Γ left right Z fs t I :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  let C := arrow_tensor_template_ctx H in let B := arrow_tensor_template_result H in
  I_at I = length left ->
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ (I_0 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_1 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_i I) (cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I))) ->
  derivable Σ (j_ty C B) -> coherent C B ->
  derivable Σ (j_tm Γ (term (at_arrow I (Cel H t))) (ty_of (hom_of (at_arrow I (Cel H t))))).
Proof.
  cbn zeta. intros placement formed typed start finish arrow result scoped.
  rewrite at_arrow_as_template by exact placement.
  rewrite <- (arrow_tensor_template_result_instantiated Σ Γ left right Z fs t I placement formed).
  apply reflexivity_apply_coherence; [exact result|exact scoped|].
  exact (arrow_tensor_template_substitution_typed Σ Γ left right Z fs t I formed typed start finish arrow).
Qed.
