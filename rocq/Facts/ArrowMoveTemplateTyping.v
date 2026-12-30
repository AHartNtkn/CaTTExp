(* Typing the generic moved cylinder and substituting its actual inputs. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel ArrowMoveTemplate
  ArrowRuleSubstitution ArrowTensorBoundarySyntax ArrowTensorTemplate ArrowTensorTemplateFree
  ArrowTensorTemplateTyping ArrowTensorTemplateCoherence CompositeScope ConeSubstitution NamedTermSubstitution
  ContractionReflexivityTyping GenericTemplateInstantiation Presupposition ReflexivityTemplate
  RenamingInduction RenamingSound RenamingSyntax SourceSubstitution Substitution SubstitutionJudgment TypedRenaming WhiskScope.
From CaTTExp.Facts Require Import ArrowTensorTyping.
Import ListNotations.

Local Lemma move_weaken_type Σ Δ F A :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Δ)) -> derivable Σ (j_ty Δ A) ->
  derivable Σ (j_ty (F ++ Δ) (wk_ty (length F) A)).
Proof.
  intros checked formed base.
  pose proof (derivable_renaming_aligned Σ checked _ base Δ (F ++ Δ) []
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Δ F formed)) as image.
  change (derivable Σ (j_ty (F ++ Δ)
    (ren_ty (up_ren 0 (Nat.add (length F))) A))) in image.
  now rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add (length F)))) in image.
Qed.

Local Lemma move_weaken_term Σ Δ F t A :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Δ)) -> derivable Σ (j_tm Δ t A) ->
  derivable Σ (j_tm (F ++ Δ) (wk (length F) t) (wk_ty (length F) A)).
Proof. apply weaken_typed_term_aligned. Qed.

Local Lemma move_local_end_shape left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  fs <> [] -> gap_of (move_local_end_hom H b) = length left.
Proof.
  intros H positive.
  destruct (arrow_tensor_local_slot_presentation left X right Z fs) as (L & R & place & shape & depth).
  cbn zeta in place, shape, depth. fold H in place, shape, depth.
  unfold move_local_end_hom, move_end_hom, end_hom. rewrite shape at 1.
  rewrite arrow_tensor_at_end_as_whisk by exact place.
  rewrite nullary_end_hom_independent, (Logic.proj2 (nullary_end_hom_shape _ _ _ _ _ _)).
  destruct (faces (arrow_tensor_template_local_hom H)) as [|f rest] eqn:rows.
  - unfold dim in depth. rewrite rows in depth. destruct fs; [contradiction|discriminate].
  - rewrite <- place.
    pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as local.
    cbn zeta in local. fold H in local. now rewrite local.
Qed.

Local Lemma move_set_gap_local left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  fs <> [] ->
  set_gap (I_at (arrow_tensor_template_local_slot H)) (move_local_end_hom H b) = move_local_end_hom H b.
Proof.
  intros H positive.
  pose proof (move_local_end_shape left X right Z fs b positive) as eq_gap.
  pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as slot.
  cbn zeta in eq_gap, slot. fold H in eq_gap, slot.
  rewrite slot. cbn [I_at]. rewrite <- eq_gap. now destruct (move_local_end_hom H b).
Qed.

Local Lemma move_end_typed_local Σ Γ left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let C := arrow_tensor_template_ctx H in
  definitions_ok Σ -> fs <> [] ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty C (move_local_end H b)) /\ derivable Σ (j_tm C (move_local_end_term H b) (move_local_end H b)).
Proof.
  intros H C checked positive directed formed.
  destruct (arrow_tensor_template_local_inputs Σ Γ left X right Z fs formed)
    as (shape & typed & start & finish & edge).
  cbn zeta in shape, typed, start, finish, edge. fold H C in shape, typed, start, finish, edge.
  set (J := arrow_tensor_template_local_slot H) in *.
  set (K := arrow_tensor_template_local_hom H) in *.
  destruct (arrow_tensor_local_slot_presentation left X right Z fs) as (L & R & place & K_shape & depth).
  cbn zeta in place, K_shape, depth. fold H J K in place, K_shape, depth.
  rewrite K_shape in shape, typed.
  pose proof (arrow_tensor_template_local_directed H directed) as K_directed.
  fold K in K_directed.
  pose proof (tensor_endpoint_cell_typed Σ C J L R (var (arrow_tensor_template_output H))
    (faces K) b (var 3) checked place K_directed (conj start (conj finish edge)) shape typed) as end_typed.
  cbn zeta in end_typed. rewrite <- K_shape in end_typed.
  destruct end_typed as [end_formed end_typed _].
  cbn [arrow_tensor_endpoint hom_of term] in end_formed, end_typed.
  pose proof (move_set_gap_local left X right Z fs b positive) as gap.
  cbn zeta in gap. fold H J K in gap. unfold move_local_end_hom, move_end_hom in gap. fold J K in gap.
  rewrite gap in end_formed, end_typed. now split.
Qed.

Local Lemma move_positive_eq_gap H g :
  0 < dim H -> gap_of H = g -> side_holds (s_gap Eq g (ty_of H)).
Proof.
  intros positive <-. destruct H as [base g fs].
  destruct fs as [|[[k t] u] fs] using rev_ind; [unfold dim in positive; cbn in positive; lia|].
  change (side_holds (s_gap Eq g (ty_of (with_face (Hom base g fs) k t u)))).
  rewrite reflexivity_type_add_face. cbn [side_holds gap_of]. split; [discriminate|reflexivity].
Qed.

Local Lemma move_eq_gap left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  fs <> [] -> side_holds (s_gap Eq (length left) (move_local_end H b)).
Proof.
  intros H positive. unfold move_local_end.
  apply move_positive_eq_gap.
  - unfold move_local_end_hom, move_end_hom. rewrite end_hom_dimension. unfold arrow_tensor_template_local_hom. rewrite subst_hom_dim, generic_dimension.
    unfold H, dim. cbn [faces]. destruct fs; [contradiction|cbn [length]; lia].
  - exact (move_local_end_shape left X right Z fs b positive).
Qed.

Local Lemma move_extend_type Σ C g A a :
  definitions_ok Σ -> derivable Σ (j_ty C A) -> derivable Σ (j_tm C a A) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_ctx (cell Eq g (wk_ty 1 A) (wk 1 a) (var 0) :: A :: C)).
Proof.
  intros checked formed typed gap.
  pose proof (reflexivity_context_extend Σ C A formed) as source.
  apply reflexivity_context_extend.
  apply reflexivity_cell_formation.
  - exact (move_weaken_type Σ C [A] A checked source formed).
  - exact (move_weaken_term Σ C [A] a A checked source typed).
  - exact (variable_derivable Σ (A :: C) 0 A source eq_refl).
  - now apply rename_gap.
Qed.

Lemma arrow_move_template_context_formed Σ Γ left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  definitions_ok Σ -> fs <> [] ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_ctx (arrow_move_template_ctx H)).
Proof.
  intros H checked positive directed formed.
  pose proof (arrow_move_template_context left X right Z fs) as layout.
  cbn zeta in layout. fold H in layout. rewrite layout.
  set (C := arrow_tensor_template_ctx H).
  set (A := move_local_end H false). set (B := move_local_end H true).
  set (a := move_local_end_term H false). set (b := move_local_end_term H true).
  set (g := length left).
  destruct (move_end_typed_local Σ Γ left X right Z fs false checked positive directed formed) as [A_formed a_typed].
  destruct (move_end_typed_local Σ Γ left X right Z fs true checked positive directed formed) as [B_formed b_typed].
  fold H C A a in A_formed, a_typed. fold H C B b in B_formed, b_typed.
  pose proof (move_eq_gap left X right Z fs false positive) as A_gap.
  pose proof (move_eq_gap left X right Z fs true positive) as B_gap.
  fold H A g in A_gap. fold H B g in B_gap.
  set (F := [move_local_eq H false; A]).
  assert (first : derivable Σ (j_ctx (F ++ C)))
    by exact (move_extend_type Σ C g A a checked A_formed a_typed A_gap).
  pose proof (move_weaken_type Σ C F B checked first B_formed) as B_shifted.
  pose proof (move_weaken_term Σ C F b B checked first b_typed) as b_shifted.
  change (derivable Σ (j_ty (F ++ C) (wk_ty 2 B))) in B_shifted.
  change (derivable Σ (j_tm (F ++ C) (wk 2 b) (wk_ty 2 B))) in b_shifted.
  assert (B_gap_shifted : side_holds (s_gap Eq g (wk_ty 2 B))) by now apply rename_gap.
  pose proof (move_extend_type Σ (F ++ C) g (wk_ty 2 B) (wk 2 b) checked
    B_shifted b_shifted B_gap_shifted) as second.
  rewrite wk_ty_plus, wk_add in second. exact second.
Qed.

Lemma arrow_move_template_result_formed Σ Γ left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  definitions_ok Σ -> fs <> [] ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty (arrow_move_template_ctx H) (arrow_move_template_result H)).
Proof.
  intros H checked positive directed formed.
  set (C := arrow_tensor_template_ctx H).
  set (F := arrow_move_template_prefix H).
  set (J := arrow_tensor_template_local_slot H).
  set (K := arrow_tensor_template_local_hom H).
  set (A := move_local_end H false).
  set (B := move_local_end H true).
  pose proof (arrow_move_template_context left X right Z fs) as context.
  pose proof (move_result_local left X right Z fs) as result.
  cbn zeta in context, result. fold H F C J K in context, result.
  rewrite context, result.
  pose proof (arrow_move_template_context_formed Σ Γ left X right Z fs checked positive directed formed) as good.
  fold H in good. rewrite context in good.
  destruct (arrow_tensor_template_local_inputs Σ Γ left X right Z fs formed)
    as (shape & typed & start & finish & edge).
  fold H C J K in shape, typed, start, finish, edge.
  set (f := fun i => var (4+i)).
  set (J4 := sub_slot f J).
  set (K4 := sub_hom f K).
  fold J4 K4.
  assert (Ktyped : derivable Σ (j_ty (F ++ C) (ty_of K4))).
  { pose proof (move_weaken_type Σ C F (ty_of K) checked good shape) as weakened.
    change (derivable Σ (j_ty (F ++ C) (wk_ty 4 (ty_of K)))) in weakened.
    now unfold K4, f; rewrite ty_of_substitution, <- ren_ty_as_sub. }
  assert (slot_typed : arrow_tensor_slot_typed Σ (F ++ C) J4).
  { pose proof (move_weaken_term Σ C F _ _ checked good start) as source.
    pose proof (move_weaken_term Σ C F _ _ checked good finish) as target.
    pose proof (move_weaken_term Σ C F _ _ checked good edge) as cell.
    unfold arrow_tensor_slot_typed, J4, sub_slot. cbn [I_0 I_1 I_i I_ob].
    unfold f. rewrite <- !wk_as_sub.
    split; [exact source|]. now split. }
  assert (p_typed : derivable Σ (j_tm (F ++ C) (var 3) (wk_ty 4 A)))
    by exact (variable_derivable Σ (F ++ C) 3 A good eq_refl).
  assert (q_typed : derivable Σ (j_tm (F ++ C) (var 1) (wk_ty 4 B))).
  { pose proof (variable_derivable Σ (F ++ C) 1 (wk_ty 2 B) good eq_refl) as q.
    change (derivable Σ (j_tm (F ++ C) (var 1) (wk_ty 2 (wk_ty 2 B)))) in q.
    now rewrite wk_ty_plus in q. }
  assert (based : base_of K <> None)
    by (unfold K, arrow_tensor_template_local_hom, sub_hom, H; discriminate).
  assert (endpoint : forall b v,
    ty_of (hom_of (arrow_tensor_endpoint J4 K4 b v)) = wk_ty 4 (move_local_end H b)).
  { intros b v.
    pose proof (move_set_gap_local left X right Z fs b positive) as gap.
    cbn zeta in gap. fold H J K in gap.
    unfold move_local_end, move_local_end_hom, move_end_hom in gap |- *. fold J K in gap |- *.
    unfold J4, K4, arrow_tensor_endpoint. cbn [hom_of sub_slot I_at].
    rewrite <- end_hom_substitution by exact based.
    rewrite <- subst_hom_set_gap, gap, ty_of_substitution. unfold f. now rewrite <- ren_ty_as_sub. }
  destruct (arrow_tensor_local_slot_presentation left X right Z fs) as (L & R & at_slot & K_shape & depth).
  cbn zeta in at_slot, K_shape, depth. fold H J K in at_slot, K_shape, depth.
  assert (K4_shape : K4 = Hom
      (Some (map (sub f) L ++ I_ob J4 :: map (sub f) R, sub f (var (arrow_tensor_template_output H))))
      (length (map (sub f) L)) (faces K4)).
  { unfold K4 at 1. rewrite K_shape at 1. unfold sub_hom at 1. cbn [base_of gap_of faces option_map]. unfold sub_args.
    rewrite map_app, length_map. reflexivity. }
  assert (placed : I_at J4 = length (map (sub f) L)).
  { unfold J4. cbn [sub_slot I_at]. now rewrite length_map. }
  assert (directed4 : Forall (fun x : kind * tm * tm => fst (fst x) = To) (faces K4)).
  { unfold K4, sub_hom. cbn [faces]. apply Forall_map, Forall_forall.
    intros [[k s] t] occurs. cbn [fst].
    exact (Logic.proj1 (Forall_forall _ _) (arrow_tensor_template_local_directed H directed) _ occurs). }
  pose proof (Logic.proj1 (tensor_typing_by_dimension Σ checked arrow_tensor_template_coherent (dim K4))
    (F ++ C) (map (sub f) L) (map (sub f) R) (sub f (var (arrow_tensor_template_output H)))
    (faces K4) J4 (var 3) (var 1) placed) as formation.
  cbn zeta in formation. rewrite <- K4_shape in formation.
  specialize (formation eq_refl directed4 slot_typed Ktyped).
  rewrite !endpoint in formation.
  exact (Logic.proj1 (formation p_typed q_typed)).
Qed.

Local Lemma move_substitute_outer_term t (p s : list tm) :
  (wk (length p) t)[! p ++ s] = t[! s].
Proof.
  pose proof (reflexivity_substitute_outer (maps [] t) p s) as same.
  exact (f_equal (fun A => match A with maps _ u => u | _ => var 0 end) same).
Qed.

Lemma arrow_move_template_args_typed Σ Γ left right Z fs I c p k0 q k1 :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  let s := arrow_tensor_template_arguments I H c in
  I_at I = length left ->
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ c (ty_of H)) ->
  arrow_tensor_slot_typed Σ Γ I ->
  derivable Σ (j_tm Γ p (ty_of (move_end_hom I H false))) ->
  derivable Σ (j_tm Γ q (ty_of (move_end_hom I H true))) ->
  derivable Σ (j_tm Γ k0 (cell Eq (length left) (ty_of (move_end_hom I H false)) (move_end_term I H false c) p)) ->
  derivable Σ (j_tm Γ k1 (cell Eq (length left) (ty_of (move_end_hom I H true)) (move_end_term I H true c) q)) ->
  derivable Σ (j_args Γ ([k1; q; k0; p] ++ s) (arrow_move_template_ctx H)).
Proof.
  intros H s placement formed typed (start & finish & edge) p_typed q_typed eq_start eq_finish.
  pose proof (arrow_move_template_context left (I_ob I) right Z fs) as layout.
  cbn zeta in layout. fold H in layout. rewrite layout.
  destruct (move_template_end_instance Σ Γ left right Z fs I c false placement formed) as [type0 end0].
  destruct (move_template_end_instance Σ Γ left right Z fs I c true placement formed) as [type1 end1].
  fold H s in type0, type1, end0, end1.
  unfold arrow_move_template_prefix, move_local_eq.
  change (gap_of H) with (length left).
  cbn [app].
  repeat match goal with
  | |- derivable _ (j_args _ (_ :: _) (_ :: _)) => apply arguments_ext_iff; split
  end.
  - exact (arrow_tensor_template_arguments_typed Σ Γ left right Z fs c I formed typed start finish edge).
  - now rewrite type0.
  - change (derivable Σ (j_tm Γ k0
      (cell Eq (length left) ((wk_ty (length [p]) (move_local_end H false))[^ [p] ++ s])
        ((wk (length [p]) (move_local_end_term H false))[! [p] ++ s]) p))).
    rewrite reflexivity_substitute_outer, move_substitute_outer_term.
    now rewrite type0, end0.
  - change (derivable Σ (j_tm Γ q ((wk_ty (length [k0;p]) (move_local_end H true))[^ [k0;p] ++ s]))).
    now rewrite reflexivity_substitute_outer, type1.
  - change (derivable Σ (j_tm Γ k1
      (cell Eq (length left) ((wk_ty (length [q;k0;p]) (move_local_end H true))[^ [q;k0;p] ++ s])
        ((wk (length [q;k0;p]) (move_local_end_term H true))[! [q;k0;p] ++ s]) q))).
    rewrite reflexivity_substitute_outer, move_substitute_outer_term.
    now rewrite type1, end1.
Qed.

Lemma arrow_move_core_result_formed Σ Γ left right Z fs I c :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  definitions_ok Σ -> I_at I = length left ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  arrow_tensor_slot_typed Σ Γ I ->
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_ty (arrow_tensor_template_ctx H) (arrow_tensor_template_result H)).
Proof.
  intros H checked placed directed slot formed typed.
  pose proof (Logic.proj2 (tensor_typing_by_dimension Σ checked arrow_tensor_template_coherent (dim H))
    Γ left right Z fs I c placed eq_refl directed slot formed typed) as arrow.
  destruct arrow as [_ arrow _]. cbn [hom_of] in arrow.
  pose proof (at_arrow_as_template I H c placed) as template.
  fold H in arrow. rewrite template in arrow.
  apply term_derivation_iff in arrow as (qs & row & premises).
  cbn [rule_tm] in row. injection row as <- _.
  exact (Forall_inv premises).
Qed.

Lemma arrow_move_higher_from_template Σ Γ left right Z fs I c p k0 q k1 :
  let H := Hom (Some (left ++ I_ob I :: right, Z)) (length left) fs in
  definitions_ok Σ -> I_at I = length left -> fs <> [] ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  coherent (arrow_move_template_ctx H) (arrow_move_template_result H) ->
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ c (ty_of H)) ->
  arrow_tensor_slot_typed Σ Γ I ->
  derivable Σ (j_tm Γ p (ty_of (move_end_hom I H false))) ->
  derivable Σ (j_tm Γ q (ty_of (move_end_hom I H true))) ->
  derivable Σ (j_tm Γ k0 (cell Eq (length left) (ty_of (move_end_hom I H false)) (move_end_term I H false c) p)) ->
  derivable Σ (j_tm Γ k1 (cell Eq (length left) (ty_of (move_end_hom I H true)) (move_end_term I H true c) q)) ->
  derivable Σ (j_tm Γ (mv_higher I (Cel H c) p k0 q k1) (ty_of (tens I H p q))).
Proof.
  intros H checked placed positive directed side formed typed interval source target equal0 equal1.
  pose proof (move_result_instantiated Σ Γ left right Z fs I c p k0 q k1 placed formed) as result.
  cbn zeta in result. fold H in result. rewrite <- result.
  unfold mv_higher, gencoh. cbn [hom_of term]. rewrite rev_app_distr. fold (arrow_tensor_template_arguments I H c).
  change (derivable Σ (j_tm Γ
    (coh (arrow_move_template_ctx H) (arrow_move_template_result H)
      ([k1;q;k0;p] ++ arrow_tensor_template_arguments I H c))
    ((arrow_move_template_result H)[^ [k1;q;k0;p] ++ arrow_tensor_template_arguments I H c]))).
  apply reflexivity_apply_coherence.
  - exact (arrow_move_template_result_formed Σ Γ left (I_ob I) right Z fs checked positive directed formed).
  - exact side.
  - apply substitution_iff. split.
    + exact (arrow_move_template_context_formed Σ Γ left (I_ob I) right Z fs checked positive directed formed).
    + exact (arrow_move_template_args_typed Σ Γ left right Z fs I c p k0 q k1
        placed formed typed interval source target equal0 equal1).
Qed.
