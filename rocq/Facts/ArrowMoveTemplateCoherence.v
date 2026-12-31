(* The moved cylinder contracts back to its ordinary cylinder context. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowMoveTemplate ArrowTensorTemplate
  ArrowTensorTemplateCoherence ArrowTensorTemplateFree ArrowTensorTemplatePasting
  ArrowTensorTemplateTyping ArrowTensorMapShape ArrowRuleSubstitution CoherenceValueRenaming CompositeScope ConeSubstitution ArrowEndpointFormation ArrowFuel ContractionTrace PastingRenaming ReflexivityEquality
  Presupposition ReflexivityTemplate RenamingSyntax SimultaneousWhiskLookup SourceSubstitution Substitution WhiskScope.
Import ListNotations.

Local Lemma move_fixed_type f n A :
  (forall i, n <= i -> f i = var i) -> sub_ty f (wk_ty n A) = wk_ty n A.
Proof.
  intros fixed. unfold wk_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intros i. cbn [sub tr_ty]. apply fixed. lia.
Qed.

Local Lemma move_fixed_term f n t :
  (forall i, n <= i -> f i = var i) -> sub f (wk n t) = wk n t.
Proof.
  intros fixed. rewrite wk_as_sub. apply sub_tm_comp.
  intros i. cbn [sub tr_ty]. apply fixed. lia.
Qed.

Local Lemma move_update_above c y g A t i :
  c < i -> y < i -> contraction_update c y g A t i = var i.
Proof.
  intros after_c after_y. unfold contraction_update.
  assert ((i =? c) = false) by (apply Nat.eqb_neq; lia).
  assert ((i =? y) = false) by (apply Nat.eqb_neq; lia). now rewrite H, H0.
Qed.

Local Lemma move_remove_first_pair i n :
  without i (S i) (seq i (S (S n))) = seq (S (S i)) n.
Proof.
  unfold without. cbn [seq filter]. rewrite Nat.eqb_refl. cbn [orb negb filter].
  rewrite Nat.eqb_refl, Bool.orb_true_r. cbn [negb filter].
  assert (filter_all : forall (s : list nat) (f : nat -> bool),
    (forall j, In j s -> f j = true) -> filter f s = s).
  { induction s as [|j s IH]; intros f each; [reflexivity|].
    cbn [filter]. rewrite each by now left. f_equal. apply IH. intros k here. now apply each; right. }
  apply filter_all. intros j present. apply in_seq in present.
  apply Bool.negb_true_iff, Bool.orb_false_iff. split; apply Nat.eqb_neq; lia.
Qed.

Local Lemma move_weaken_misses y n t : y < n -> misses y (wk n t).
Proof.
  intro below. exists (wk (Nat.pred n) t). unfold wk at 1.
  rewrite ren_ren with (h := Nat.add n); [reflexivity|].
  intros i. unfold skip. assert ((Nat.pred n + i <? y) = false) by (apply Nat.ltb_ge; lia).
  rewrite H. now f_equal; lia.
Qed.

Local Lemma move_weaken_variable y n t z : y < n -> wk n t = var z -> y < z.
Proof.
  intro below. rewrite wk_as_sub. intro variable.
  apply variable_before_substitution in variable as (i & _ & same). injection same as <-. lia.
Qed.

Local Lemma move_no_eq_rename f A : is_eq (ren_ty f A) <-> is_eq A.
Proof. now destruct A as [| | [|] ]. Qed.

Section Contraction.
Context (left : list tm) (X : tm) (right : list tm) (Z : tm) (fs : list (kind * tm * tm)).
Let H := Hom (Some (left ++ X :: right, Z)) (length left) fs.
Let C := arrow_tensor_template_ctx H.
Let D := arrow_move_template_ctx H.
Let A := move_local_end H false.
Let B := move_local_end H true.
Let a := move_local_end_term H false.
Let b := move_local_end_term H true.
Let g := length left.
Let width := length C.

Let first := contraction_update 0 1 g (wk_ty 4 B) (wk 4 b).
Let second := contraction_update 2 3 g (wk_ty 4 A) (wk 4 a).
Definition move_initial := State var (seq 0 (length D)).
Definition move_middle := State first (seq 2 (S (S width))).
Definition move_final := State (fun i => sub second (first i)) (seq 4 width).

Local Lemma move_context_layout :
  D = [cell Eq g (wk_ty 3 B) (wk 3 b) (var 0); wk_ty 2 B;
       cell Eq g (wk_ty 1 A) (wk 1 a) (var 0); A] ++ C.
Proof.
  unfold D. pose proof (arrow_move_template_context left X right Z fs) as layout.
  cbn zeta in layout. fold H in layout. rewrite layout.
  unfold arrow_move_template_prefix, move_local_eq.
  fold H A B a b g C.
  reflexivity.
Qed.

Local Lemma move_core_lookup i : tyat D (4+i) = wk_ty 4 (tyat C i).
Proof.
  unfold D. pose proof (arrow_move_template_context left X right Z fs) as layout.
  cbn zeta in layout. fold H in layout. rewrite layout.
  fold H C. exact (reflexivity_prefix_lookup (arrow_move_template_prefix H) C i).
Qed.

Local Lemma move_first_fixed i : 2 <= i -> first i = var i.
Proof. intros. apply move_update_above; lia. Qed.

Local Lemma move_second_fixed i : 4 <= i -> second i = var i.
Proof. intros. apply move_update_above; lia. Qed.

Local Lemma move_final_fixed i : 4 <= i -> kappa move_final i = var i.
Proof.
  intros inside. cbn [move_final kappa]. rewrite move_first_fixed by lia.
  exact (move_second_fixed i inside).
Qed.

Local Lemma move_above_lookup f names i :
  (forall j, 4 <= j -> f j = var j) ->
  now D (State f names) (4+i) = wk_ty 4 (tyat C i).
Proof.
  intro fixed. unfold now. cbn [kappa]. rewrite move_core_lookup.
  now apply move_fixed_type.
Qed.

Lemma move_final_lookup i : now D move_final (4+i) = wk_ty 4 (tyat C i).
Proof. apply move_above_lookup. exact move_final_fixed. Qed.

Local Lemma move_initial0 : now D move_initial 0 = cell Eq g (wk_ty 4 B) (wk 4 b) (var 1).
Proof.
  unfold now. cbn [move_initial kappa]. rewrite sub_ty_identity by (intro; reflexivity).
  rewrite move_context_layout.
  change (cell Eq g (wk_ty 1 (wk_ty 3 B)) (wk 1 (wk 3 b)) (var 1) = (cell Eq g (wk_ty 4 B) (wk 4 b) (var 1))).
  now rewrite wk_ty_plus, wk_add.
Qed.

Local Lemma move_initial2 : now D move_initial 2 = cell Eq g (wk_ty 4 A) (wk 4 a) (var 3).
Proof.
  unfold now. cbn [move_initial kappa]. rewrite sub_ty_identity by (intro; reflexivity).
  rewrite move_context_layout.
  change (cell Eq g (wk_ty 3 (wk_ty 1 A)) (wk 3 (wk 1 a)) (var 3) = (cell Eq g (wk_ty 4 A) (wk 4 a) (var 3))).
  now rewrite wk_ty_plus, wk_add.
Qed.

Local Lemma move_middle2 : now D move_middle 2 = cell Eq g (wk_ty 4 A) (wk 4 a) (var 3).
Proof.
  assert (row : tyat D 2 = cell Eq g (wk_ty 4 A) (wk 4 a) (var 3)).
  { pose proof move_initial2 as same. unfold now, move_initial in same. cbn [kappa] in same.
    now rewrite sub_ty_identity in same by (intro; reflexivity). }
  unfold now. cbn [move_middle kappa]. rewrite row.
  change (cell Eq g (sub_ty first (wk_ty 4 A)) (sub first (wk 4 a)) (first 3) = (cell Eq g (wk_ty 4 A) (wk 4 a) (var 3))).
  rewrite move_fixed_type, move_fixed_term by (intros; apply move_first_fixed; lia).
  now rewrite move_first_fixed by lia.
Qed.

Local Lemma move_context_width : length D = 4 + width.
Proof. unfold width. rewrite move_context_layout, length_app. reflexivity. Qed.

Local Lemma move_tail_no_eq :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  forall i, i < width -> ~ is_eq (tyat C i).
Proof.
  intros directed i within.
  destruct (arrow_tensor_template_ct left X right Z fs directed) as [[_ last] _].
  specialize (last i). fold H C in last.
  assert (name : In i (rest (arrow_tensor_template_state H))).
  { unfold arrow_tensor_template_state, arrow_tensor_template_names. cbn [rest].
    fold C. apply in_seq. unfold width in within. lia. }
  specialize (last name). change (~ is_eq (now (arrow_tensor_template_ctx H) (arrow_tensor_template_state H) i)) in last.
  now rewrite arrow_tensor_template_now in last.
Qed.

Local Lemma move_endpoint_rank :
  contraction_dimension (wk_ty 4 A) = contraction_dimension (wk_ty 4 B).
Proof.
  unfold wk_ty. rewrite !ren_ty_as_sub, !contraction_dimension_substitution.
  assert (based_dimension : forall J, base_of J <> None -> contraction_dimension (ty_of J) = S (dim J)).
  { intros [base gap cells] has_base. destruct base as [[ins out]|]; [|contradiction].
    induction cells as [|[[k s] t] cells IH] using rev_ind; [reflexivity|].
    change (contraction_dimension (ty_of (with_face (Hom (Some (ins,out)) gap cells) k s t)) =
      S (dim (with_face (Hom (Some (ins,out)) gap cells) k s t))).
    rewrite reflexivity_type_add_face, with_face_dimension. cbn [contraction_dimension].
    now rewrite IH. }
  assert (places : forall end_, base_of (move_local_end_hom H end_) <> None).
  { intro end_.
    destruct (arrow_tensor_local_slot_presentation left X right Z fs) as (L & R & slot & shape & _).
    cbn zeta in slot, shape. fold H in slot, shape.
    unfold move_local_end_hom, move_end_hom.
    rewrite shape. unfold end_hom.
    rewrite arrow_tensor_at_end_as_whisk by exact slot.
    rewrite nullary_end_hom_independent, (Logic.proj1 (nullary_end_hom_shape _ _ _ _ _ _)).
    discriminate. }
  unfold A, B, move_local_end. rewrite !based_dimension by apply places.
  unfold move_local_end_hom, move_end_hom. now rewrite !end_hom_dimension.
Qed.

Local Lemma move_initial_priority i :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  In i (rest move_initial) -> is_eq (now D move_initial i) ->
  contraction_dimension (now D move_initial i) <= contraction_dimension (now D move_initial 0).
Proof.
  intros directed here cell. rewrite move_initial0.
  destruct i as [|[|[|[|i]]]].
  - now rewrite move_initial0.
  - unfold now. cbn [move_initial kappa]. rewrite sub_ty_identity by (intro; reflexivity).
    rewrite move_context_layout.
    change (contraction_dimension (wk_ty 2 (wk_ty 2 B)) <= S (contraction_dimension (wk_ty 4 B))).
    rewrite wk_ty_plus. apply Nat.le_succ_diag_r.
  - rewrite move_initial2. cbn [contraction_dimension]. now rewrite move_endpoint_rank.
  - unfold now. cbn [move_initial kappa]. rewrite sub_ty_identity by (intro; reflexivity).
    rewrite move_context_layout.
    change (contraction_dimension (wk_ty 4 A) <= S (contraction_dimension (wk_ty 4 B))).
    rewrite move_endpoint_rank. lia.
  - exfalso. apply in_seq in here. cbn [move_initial rest] in here.
    rewrite move_context_width in here.
    change (is_eq (now D (State var (seq 0 (length D))) (4+i))) in cell.
    rewrite move_above_lookup in cell by reflexivity.
    apply (move_tail_no_eq directed i ltac:(lia)).
    now apply move_no_eq_rename in cell.
Qed.

Local Lemma move_middle_priority i :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  In i (rest move_middle) -> is_eq (now D move_middle i) ->
  contraction_dimension (now D move_middle i) <= contraction_dimension (now D move_middle 2).
Proof.
  intros directed here cell. rewrite move_middle2.
  change (In i (seq 2 (S (S width)))) in here. apply in_seq in here.
  destruct i as [|[|[|[|i]]]]; try lia.
  - now rewrite move_middle2.
  - unfold now. cbn [move_middle kappa]. rewrite move_context_layout.
    change (contraction_dimension (sub_ty first (wk_ty 4 A)) <= S (contraction_dimension (wk_ty 4 A))).
    rewrite contraction_dimension_substitution. lia.
  - exfalso.
    change (is_eq (now D (State first (seq 2 (S (S width)))) (4+i))) in cell.
    rewrite move_above_lookup in cell by (intros; apply move_first_fixed; lia).
    apply (move_tail_no_eq directed i ltac:(lia)).
    now apply move_no_eq_rename in cell.
Qed.

Local Lemma move_first_step :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  step D move_initial move_middle.
Proof.
  intros directed.
  assert (names : without 0 1 (rest move_initial) = rest move_middle).
  { cbn [move_initial move_middle rest]. rewrite move_context_width. apply move_remove_first_pair. }
  change (step D move_initial (State first (rest move_middle))). rewrite <- names.
  apply (step_at D move_initial 0 1 (wk 4 b) g (wk_ty 4 B) (wk 4 b) (var 1)).
  - cbn [move_initial rest]. rewrite move_context_width. apply in_seq. lia.
  - cbn [move_initial rest]. rewrite move_context_width. apply in_seq. lia.
  - exact move_initial0.
  - now left.
  - apply move_weaken_misses. lia.
  - intros i here cell. now apply move_initial_priority.
  - intros z same. exact (move_weaken_variable 1 4 b z ltac:(lia) same).
Qed.

Local Lemma move_second_step :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  step D move_middle move_final.
Proof.
  intros directed. unfold move_final.
  assert (names : without 2 3 (rest move_middle) = seq 4 width)
    by (cbn [move_middle rest]; apply move_remove_first_pair).
  rewrite <- names.
  apply (step_at D move_middle 2 3 (wk 4 a) g (wk_ty 4 A) (wk 4 a) (var 3)).
  - cbn [move_middle rest]. apply in_seq. lia.
  - cbn [move_middle rest]. apply in_seq. lia.
  - exact move_middle2.
  - now left.
  - apply move_weaken_misses. lia.
  - intros i here cell. now apply move_middle_priority.
  - intros z same. exact (move_weaken_variable 3 4 a z ltac:(lia) same).
Qed.

Lemma move_final_contracts :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> ct D move_final.
Proof.
  intros directed. split.
  - split.
    + eapply steps_one; [now apply move_first_step|].
      eapply steps_one; [now apply move_second_step|constructor].
    + intros i here bad. cbn [move_final rest] in here. apply in_seq in here.
      replace i with (4+(i-4)) in bad by lia. rewrite move_final_lookup in bad.
      apply (move_tail_no_eq directed (i-4) ltac:(lia)).
      now apply move_no_eq_rename in bad.
  - pose proof (arrow_tensor_template_pasting left X right Z fs directed) as pasted.
    fold H in pasted.
    change (pasting (tyat C) (seq 0 width)) in pasted.
    replace (rest move_final) with (map (Nat.add 4) (seq 0 width)).
    + apply (pasting_rename_on (tyat C)); [exact pasted|].
      intros i _. exact (move_final_lookup i).
    + change (map (Nat.add 4) (seq 0 width) = seq 4 width).
      unfold width. generalize (length C) as n. clear.
      induction n as [|n IH]; [reflexivity|]. rewrite !seq_S, map_app, IH. reflexivity.
Qed.

Lemma move_final_endpoints :
  kappa move_final 3 = wk 4 a /\ kappa move_final 1 = wk 4 b.
Proof.
  cbn [move_final kappa]. unfold first, second, contraction_update.
  cbn [Nat.eqb sub tr_tm]. split; [reflexivity|].
  apply move_fixed_term. intros i inside. apply move_second_fixed in inside. exact inside.
Qed.
End Contraction.

Lemma move_result_contracted left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  sub_ty (kappa (move_final left X right Z fs)) (arrow_move_template_result H) =
  wk_ty 4 (arrow_tensor_template_result H).
Proof.
  intros H.
  set (st := move_final left X right Z fs).
  set (J := arrow_tensor_template_local_slot H).
  set (K := arrow_tensor_template_local_hom H).
  set (f := fun i => var (4+i)).
  pose proof (move_result_local left X right Z fs) as local.
  cbn zeta in local. fold H J K f in local. rewrite local.
  rewrite arrow_tensor_template_result_local by (unfold H; discriminate).
  rewrite at_arrow_hom. cbn [hom_of]. fold J K.
  change (sub_ty (kappa st) (ty_of (tens (sub_slot f J) (sub_hom f K) (var 3) (var 1))) =
    wk_ty 4 (ty_of (tens J K (move_local_end_term H false) (move_local_end_term H true)))).
  rewrite <- ty_of_substitution, tens_substitution by
    (unfold K, arrow_tensor_template_local_hom, sub_hom, H; discriminate).
  unfold wk_ty. rewrite ren_ty_as_sub. fold f.
  rewrite <- ty_of_substitution, tens_substitution by
    (unfold K, arrow_tensor_template_local_hom, sub_hom, H; discriminate).
  assert (fixed : forall t, sub (kappa st) (sub f t) = sub f t).
  { intro t. apply sub_tm_comp. intros i. cbn [f sub tr_tm].
    apply move_final_fixed. lia. }
  assert (slots : sub_slot (kappa st) (sub_slot f J) = sub_slot f J).
  { unfold sub_slot. cbn [I_ob I_0 I_1 I_i I_at]. now rewrite !fixed. }
  assert (homs : sub_hom (kappa st) (sub_hom f K) = sub_hom f K).
  { unfold sub_hom, sub_args. cbn [base_of gap_of faces].
    destruct (base_of K) as [[Xs out]|]; cbn [option_map].
    - f_equal.
      + rewrite fixed, map_map. f_equal. f_equal. apply map_ext. exact fixed.
      + rewrite map_map. apply map_ext. intros [[k t] u]. cbn beta iota. now rewrite !fixed.
    - f_equal. rewrite map_map. apply map_ext. intros [[k t] u]. cbn beta iota. now rewrite !fixed. }
  rewrite slots, homs.
  destruct (move_final_endpoints left X right Z fs) as [start finish]. fold H st in start, finish.
  cbn [sub tr_tm]. now rewrite start, finish, !wk_as_sub.
Qed.

From CaTTExp.Facts Require Import SimultaneousWhiskDiskResultShape.

Local Lemma move_local_end_free left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  operation_free_ty (move_local_end H b) /\ operation_free (move_local_end_term H b).
Proof.
  intros H.
  set (J := arrow_tensor_template_local_slot H).
  set (K := arrow_tensor_template_local_hom H).
  destruct (arrow_tensor_local_slot_presentation left X right Z fs)
    as (L & R & placed & shaped & _).
  cbn zeta in placed, shaped. fold H J K in placed, shaped.
  pose proof (arrow_tensor_local_hom_free left X right Z fs) as free.
  cbn zeta in free. fold H K in free.
  pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as indices.
  cbn zeta in indices. fold H J in indices.
  assert (end_free : operation_free (if b then I_1 J else I_0 J)) by (rewrite indices; destruct b; constructor).
  unfold move_local_end, move_local_end_hom, move_end_hom, move_local_end_term, move_end_term.
  fold J K. rewrite shaped in free |- *.
  split.
  - unfold end_hom. rewrite arrow_tensor_at_end_as_whisk by exact placed.
    rewrite nullary_end_hom_independent. now apply free_tensor_nullary_hom.
  - exact (free_tensor_end_term J L (I_ob J) R (var (arrow_tensor_template_output H))
      (faces K) b (var 3) placed free (free_var 3) end_free).
Qed.

Local Lemma arrow_move_template_free_context left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall operation_free_ty (arrow_move_template_ctx H).
Proof.
  intros H. pose proof (arrow_move_template_context left X right Z fs) as shape.
  cbn zeta in shape. fold H in shape. rewrite shape.
  destruct (move_local_end_free left X right Z fs false) as [A a].
  destruct (move_local_end_free left X right Z fs true) as [B b].
  fold H in A, a, B, b.
  unfold arrow_move_template_prefix, move_local_eq. cbn [app].
  repeat constructor; try (now apply operation_free_type_renaming);
    try (now apply operation_free_term_renaming); try assumption.
  exact (arrow_tensor_template_free_context left X right Z fs).
Qed.

Lemma arrow_move_template_free_result left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  operation_free_ty (arrow_move_template_result H).
Proof.
  intros H.
  set (J := arrow_tensor_template_local_slot H).
  set (K := arrow_tensor_template_local_hom H).
  set (f := fun i => var (4+i)).
  set (J4 := sub_slot f J).
  set (K4 := sub_hom f K).
  pose proof (move_result_local left X right Z fs) as local.
  cbn zeta in local. fold H J K f J4 K4 in local. rewrite local.
  destruct (arrow_tensor_local_slot_presentation left X right Z fs)
    as (L & R & placed & shaped & _).
  cbn zeta in placed, shaped. fold H J K in placed, shaped.
  assert (K4_shape : K4 = Hom
      (Some (map (sub f) L ++ I_ob J4 :: map (sub f) R, sub f (var (arrow_tensor_template_output H))))
      (length (map (sub f) L)) (faces K4)).
  { unfold K4 at 1. rewrite shaped at 1. unfold sub_hom at 1. cbn [base_of gap_of faces option_map]. unfold sub_args.
    rewrite map_app, length_map. reflexivity. }
  assert (J4_place : I_at J4 = length (map (sub f) L)).
  { unfold J4. cbn [sub_slot I_at]. now rewrite length_map. }
  assert (K4_free : operation_free_ty (ty_of K4)).
  { unfold K4, f. rewrite ty_of_substitution, <- ren_ty_as_sub.
    apply operation_free_type_renaming. exact (arrow_tensor_local_hom_free left X right Z fs). }
  pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as indices.
  cbn zeta in indices. fold H J in indices.
  assert (J4_free : operation_free (I_0 J4) /\ operation_free (I_1 J4) /\ operation_free (I_i J4)).
  { unfold J4. rewrite indices. repeat constructor. }
  destruct J4_free as (start & finish & arrow).
  pose proof (arrow_tensor_display_free (map (sub f) L) (I_ob J4) (map (sub f) R)
    (sub f (var (arrow_tensor_template_output H))) (faces K4) J4 (var 3) (var 1)) as free.
  cbn zeta in free. rewrite <- K4_shape in free.
  exact (free J4_place K4_free start finish arrow (free_var 3) (free_var 1)).
Qed.

Lemma arrow_move_template_coherent_from_shift left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let C := arrow_tensor_template_ctx H in
  let D := arrow_move_template_ctx H in
  let st := move_final left X right Z fs in
  let A := arrow_tensor_template_result H in
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  (SC (tyat C) (seq 0 (length C)) A ->
    SC (now D st) (rest st) (wk_ty 4 A)) ->
  coherent D (arrow_move_template_result H).
Proof.
  intros H C D st A directed shift.
  split.
  - pose proof (move_result_local left X right Z fs) as result.
    cbn zeta in result. fold H in result. rewrite result.
    intro impossible. apply (f_equal levels) in impossible.
    rewrite ArrowTensorTemplateCoherence.tensor_hom_levels, tens_dimension in impossible. discriminate.
  - split; [exact (arrow_move_template_free_context left X right Z fs)|].
    split; [exact (arrow_move_template_free_result left X right Z fs)|].
    exists st. split; [now apply move_final_contracts|].
    pose proof (move_result_contracted left X right Z fs) as result.
    cbn zeta in result. fold H st A in result. rewrite result.
    apply shift.
    pose proof (ArrowTensorTemplateCoherence.arrow_tensor_template_the_cell left X right Z fs directed) as evaluated.
    unfold ArrowTensorTemplateCoherence.arrow_tensor_template_cell_claim in evaluated.
    cbn zeta in evaluated. fold H C A in evaluated.
    unfold SC.
    eexists. eapply SimultaneousWhiskLookup.the_cell_equal_lookup; [|exact evaluated].
    apply arrow_tensor_template_now.
Qed.

Local Definition complete_args_judgment J := match J with
  | j_tm _ t _ => operation_free t -> value_args_complete t
  | j_ty _ A => operation_free_ty A -> cell_value_args_complete A
  | j_args _ s Θ | j_sub _ s Θ => length s = length Θ /\ (Forall operation_free s -> Forall value_args_complete s)
  | _ => True
  end.

Lemma typed_free_cell_args_complete Σ C A :
  derivable Σ (j_ty C A) -> operation_free_ty A -> cell_value_args_complete A.
Proof.
  change (derivable Σ (j_ty C A) -> complete_args_judgment (j_ty C A)).
  apply (derivable_induction Σ complete_args_judgment).
  intros J ps r _ forms. destruct r; cbn [complete_args_judgment cell_value_args_complete] in *;
    try solve [exact I | intro; exact I].
  - inversion 1; subst. split; [apply (Forall_inv (Forall_inv_tail forms)) |
    apply (Forall_inv (Forall_inv_tail (Forall_inv_tail forms)))]; assumption.
  - split; [reflexivity|constructor].
  - destruct (Forall_inv forms) as [width tails]. split.
    + cbn [length]. now f_equal.
    + intro free. constructor.
      * exact (Forall_inv (Forall_inv_tail forms) (Forall_inv free)).
      * exact (tails (Forall_inv_tail free)).
  - exact (Forall_inv (Forall_inv_tail forms)).
  - intro free. inversion free as [x|Θ head_ty args _ _ free_args]; subst.
    + constructor.
    + match goal with
      | row : term_row_holds _ _ _ _ _ |- _ => apply rule_tm_iff in row;
          cbn [rule_tm] in row; injection row as <- <-
      end.
      destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail forms))) as [width complete].
      constructor; [exact width|now apply complete].
Qed.

Lemma arrow_move_template_coherent Σ left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Σ (j_ty (arrow_tensor_template_ctx H) (arrow_tensor_template_result H)) ->
  coherent (arrow_move_template_ctx H) (arrow_move_template_result H).
Proof.
  intros H directed formed. apply arrow_move_template_coherent_from_shift; [exact directed|].
  intros [z evaluated]. unfold SC.
  replace (rest (move_final left X right Z fs)) with
    (map (Nat.add 4) (seq 0 (length (arrow_tensor_template_ctx H)))).
  - eexists. eapply the_cell_wk; [| |exact evaluated].
    + intros i _. exact (move_final_lookup left X right Z fs i).
    + eapply typed_free_cell_args_complete; [exact formed|].
      exact (arrow_tensor_template_result_free left X right Z fs directed).
  - cbn [move_final rest]. fold H. generalize (length (arrow_tensor_template_ctx H)) as n.
    clear. induction n; [reflexivity|]. rewrite !seq_S, map_app, IHn. reflexivity.
Qed.
