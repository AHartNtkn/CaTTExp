(* Formation of the arrow contraction context, its point and the beta result. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowRuleSubstitution ArrowRuleZero
  ContractionReflexivityTyping EqualityTelescopeFormation Presupposition RenamingInduction
  RenamingSound RenamingSyntax SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

(* Thm 6 for the point and beta result of arrow contraction. *)

Local Lemma arrow_point_part Xs Ys A bs p q r s :
  let i := length s in
  (arr_part (wks i Xs) (wks i Ys) (wk i A) (wkp i bs) (wk i p) (wk i q) (wk i r)
    i (var (i - 1)) (var (i - 2)) (var (i - 3)))[^ s] =
  arr_part Xs Ys A bs p q r i (at_ s (i - 1)) (at_ s (i - 2)) (at_ s (i - 3)).
Proof.
  cbn zeta. rewrite arr_part_substitution, !SourceSubstitution.subst_args_cancel_wk,
    !point_substitution_cancel_wks.
  assert (cancel_faces : sub_arrow_faces (at_ s) (wkp (length s) bs) = bs).
  { unfold sub_arrow_faces, wkp. rewrite map_map.
    transitivity (map (fun b => b) bs); [|apply map_id].
    apply map_ext. intros [u v]. cbn [fst snd].
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  now rewrite cancel_faces.
Qed.

Theorem arrow_contraction_point_typing Σ Γ Xs Ys A bs p q r T δ :
  telescope_contracts Σ Γ (eArr Xs Ys A bs p q r) T δ -> derivable Σ (j_args Γ δ T).
Proof.
  intros [K row inputs].
  (* Project the option before rewriting to keep the row's types folded. *)
  pose proof (f_equal (fun result => match result with Some data => data | None => K end) row) as same.
  cbv beta iota zeta delta [contracts_to] in same. subst K.
  cbv beta iota zeta delta [telescope point_ premises map] in *.
  repeat (apply arguments_ext_iff; split).
  all: try solve [apply arguments_empty_iff; exact (type_context Σ Γ _ (Forall_inv inputs))].
  all: match goal with |- derivable _ (j_tm _ _ (_ [^ ?s])) =>
    let instantiated := fresh "instantiated" in
    pose proof (arrow_point_part Xs Ys A bs p q r s) as instantiated;
    cbv beta iota zeta delta [length] in instantiated;
    rewrite instantiated
  end.
  all: refine (derive Σ _ _ _ inputs); apply r_tm; reflexivity.
Qed.

Theorem arrow_contraction_beta_formation Σ Γ Xs Ys A bs p q r D t B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (conb (eArr Xs Ys A bs p q r) D t) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked.
  apply contraction_beta_formation_from_point; [exact checked|].
  exact (arrow_contraction_point_typing Σ Γ Xs Ys A bs p q r).
Qed.

(* Formation of arrow contraction contexts from the endpoint and comparison types. *)

Local Definition arrow_entry Xs Ys Z bs p q r i :=
  arr_part (wks i Xs) (wks i Ys) (wk i Z) (wkp i bs) (wk i p) (wk i q) (wk i r)
    i (var (i - 1)) (var (i - 2)) (var (i - 3)).

Local Lemma arrow_weakening_arguments n :
  (forall Xs, sub_args (fun i => var (n + i)) Xs = wks n Xs) /\
  (forall bs, sub_arrow_faces (fun i => var (n + i)) bs = wkp n bs).
Proof.
  split.
  - intro Xs. apply map_ext. intro X. symmetry. apply wk_as_sub.
  - intro bs. apply map_ext. intros [u v]. cbn [fst snd]. now rewrite <- !wk_as_sub.
Qed.

Local Lemma arrow_part_weaken n Xs Ys Z bs p q r i c k0 k1 :
  wk_ty n (arr_part Xs Ys Z bs p q r i c k0 k1) =
    arr_part (wks n Xs) (wks n Ys) (wk n Z) (wkp n bs) (wk n p) (wk n q) (wk n r)
      i (wk n c) (wk n k0) (wk n k1).
Proof.
  destruct (arrow_weakening_arguments n) as [inputs faces].
  unfold wk_ty. now rewrite ren_ty_as_sub, arr_part_substitution, !inputs, faces, <- !wk_as_sub.
Qed.

Local Lemma weaken_arrow_entry n Xs Ys Z bs p q r i : i < 3 ->
  wk_ty n (arrow_entry Xs Ys Z bs p q r i) =
    arr_part (wks (n + i) Xs) (wks (n + i) Ys) (wk (n + i) Z) (wkp (n + i) bs)
      (wk (n + i) p) (wk (n + i) q) (wk (n + i) r) i
      (var (n + i - 1)) (var (n + i - 2)) (var (n + i - 3)).
Proof.
  intros before. unfold arrow_entry. rewrite arrow_part_weaken, !wk_add.
  assert (inputs : forall Us, wks n (wks i Us) = wks (n + i) Us).
  { intro Us. unfold wks. rewrite map_map. apply map_ext, wk_add. }
  assert (faces : wkp n (wkp i bs) = wkp (n + i) bs).
  { unfold wkp. rewrite map_map. apply map_ext. intros [u v]. cbn [fst snd]. now rewrite !wk_add. }
  rewrite !inputs, faces.
  destruct i as [|[|[|i]]]; [reflexivity| | |lia].
  - replace (n + 1 - 1) with (n + 0) by lia. reflexivity.
  - replace (n + 2 - 1) with (n + 1) by lia. reflexivity.
Qed.

Local Lemma arrow_entry_variable Σ Δ Xs Ys Z bs p q r n i :
  i < n -> i < 3 ->
  nth_error Δ (n - S i) = Some (arrow_entry Xs Ys Z bs p q r i) ->
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (var (n - S i))
    (arr_part (wks n Xs) (wks n Ys) (wk n Z) (wkp n bs) (wk n p) (wk n q) (wk n r)
      i (var (n - 1)) (var (n - 2)) (var (n - 3)))).
Proof.
  intros before bound declared context.
  pose proof (variable_derivable Σ Δ _ _ context declared) as typed.
  rewrite weaken_arrow_entry in typed by exact bound.
  now replace (S (n - S i) + i) with n in typed by lia.
Qed.

Local Lemma arrow_premise_weakened_types n Xs Ys Z bs p q :
  let i := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let H' := arr_hom (wks n Xs) (wks n Ys) (wk n Z) (wkp n bs) in
  let i' := length (wks n Xs) in
  wk_ty n (ty_of H) = ty_of H' /\
  wk_ty n (ty_of (arr_end i H false)) = ty_of (arr_end i' H' false) /\
  wk_ty n (ty_of (arr_end i H true)) = ty_of (arr_end i' H' true) /\
  wk_ty n (ty_of (tens (the_I i) H p q)) = ty_of (tens (the_I i') H' (wk n p) (wk n q)).
Proof.
  cbn zeta. unfold wk_ty. rewrite !ren_ty_as_sub.
  assert (len : length (wks n Xs) = length Xs) by apply length_map.
  rewrite len.
  destruct (arrow_weakening_arguments n) as [inputs faces].
  rewrite !wk_as_sub, <- !inputs, <- faces, <- arr_hom_substitution.
  apply ArrowRuleSubstitution.arrow_row_hom_types. discriminate.
Qed.

Local Lemma arrow_premises_weaken Σ Γ F Xs Ys Z bs p q r :
  let i := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let n := length F in
  let i' := length (wks n Xs) in
  let H' := arr_hom (wks n Xs) (wks n Ys) (wk n Z) (wkp n bs) in
  definitions_ok Σ ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  Forall (derivable Σ)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end i H false));
     j_tm Γ q (ty_of (arr_end i H true)); j_tm Γ r (ty_of (tens (the_I i) H p q))] ->
  derivable Σ (j_ty (F ++ Γ) (ty_of H')) /\
  derivable Σ (j_tm (F ++ Γ) (wk n p) (ty_of (arr_end i' H' false))) /\
  derivable Σ (j_tm (F ++ Γ) (wk n q) (ty_of (arr_end i' H' true))) /\
  derivable Σ (j_tm (F ++ Γ) (wk n r) (ty_of (tens (the_I i') H' (wk n p) (wk n q)))).
Proof.
  cbn zeta. intros checked context inputs.
  rewrite !Forall_cons_iff in inputs. destruct inputs as (base & start & finish & target & _).
  destruct (arrow_premise_weakened_types (length F) Xs Ys Z bs p q)
    as (base_type & start_type & finish_type & target_type).
  rewrite <- base_type, <- start_type, <- finish_type, <- target_type.
  split; [|repeat split; now apply weaken_typed_term_aligned].
  pose proof (derivable_renaming_aligned Σ checked _ base Γ (F ++ Γ) []
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Γ F context)) as image.
  change (derivable Σ (j_ty (F ++ Γ)
    (ren_ty (up_ren 0 (Nat.add (length F))) (ty_of (arr_hom Xs Ys Z bs))))) in image.
  now rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add (length F)))) in image.
Qed.

Local Lemma arrow_contraction_prefix Σ Γ Xs Ys Z bs p q r :
  let H := arr_hom Xs Ys Z bs in
  let i := length Xs in
  let entry := arrow_entry Xs Ys Z bs p q r in
  definitions_ok Σ ->
  Forall (derivable Σ)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end i H false));
     j_tm Γ q (ty_of (arr_end i H true)); j_tm Γ r (ty_of (tens (the_I i) H p q))] ->
  derivable Σ (j_ctx (entry 2 :: entry 1 :: entry 0 :: Γ)).
Proof.
  cbn zeta. intros checked inputs.
  set (entry := arrow_entry Xs Ys Z bs p q r).
  assert (first : derivable Σ (j_ctx (entry 0 :: Γ))).
  { apply reflexivity_context_extend.
    change (derivable Σ (j_ty Γ (arr_part (wks 0 Xs) (wks 0 Ys) (wk 0 Z) (wkp 0 bs)
      (wk 0 p) (wk 0 q) (wk 0 r) 0 (wk 0 (var 0)) (wk 0 (var 0)) (wk 0 (var 0))))).
    rewrite <- arrow_part_weaken. unfold wk_ty. rewrite ren_ty_id.
    exact (Forall_inv inputs). }
  assert (second : derivable Σ (j_ctx (entry 1 :: entry 0 :: Γ))).
  { apply reflexivity_context_extend.
    destruct (arrow_premises_weaken Σ Γ [entry 0] Xs Ys Z bs p q r checked first inputs)
      as (base & start & finish & _).
    pose proof (arrow_entry_variable Σ (entry 0 :: Γ) Xs Ys Z bs p q r 1 0
      ltac:(lia) ltac:(lia) eq_refl first) as c.
    exact (Logic.proj1 (arrow_endpoint_parts_formed Σ _ _ _ _ _ _ _ (wk 1 r) _ (var 0) (var 0)
      checked base c start finish)). }
  apply reflexivity_context_extend.
  destruct (arrow_premises_weaken Σ Γ [entry 1; entry 0] Xs Ys Z bs p q r checked second inputs)
    as (base & start & finish & _).
  pose proof (arrow_entry_variable Σ (entry 1 :: entry 0 :: Γ) Xs Ys Z bs p q r 2 0
    ltac:(lia) ltac:(lia) eq_refl second) as c.
  exact (Logic.proj2 (arrow_endpoint_parts_formed Σ _ _ _ _ _ _ _ (wk 2 r) _ (var 0) (var 0)
    checked base c start finish)).
Qed.

Local Lemma arrow_contraction_data Σ Γ Xs Ys Z bs p q r T δ :
  let H := arr_hom Xs Ys Z bs in
  let i := length Xs in
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  T = map (arrow_entry Xs Ys Z bs p q r) [3; 2; 1; 0] /\
  Forall (derivable Σ)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end i H false));
     j_tm Γ q (ty_of (arr_end i H true)); j_tm Γ r (ty_of (tens (the_I i) H p q))].
Proof.
  intros H i [K row inputs].
  pose proof (f_equal (fun result => match result with Some data => data | None => K end) row) as same.
  cbv beta iota zeta delta [contracts_to] in same. subst K.
  split; [reflexivity|exact inputs].
Qed.

Theorem arrow_telescope_prefix_formation Σ Γ Xs Ys Z bs p q r T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  derivable Σ (j_ctx (skipn 1 T ++ Γ)).
Proof.
  intros checked contracted.
  destruct (arrow_contraction_data Σ Γ Xs Ys Z bs p q r T δ contracted) as [-> inputs].
  exact (arrow_contraction_prefix Σ Γ Xs Ys Z bs p q r checked inputs).
Qed.

(* The same comparison theorem works for both the rule point and fresh variables. *)
Definition arrow_comparison_types_formed Σ bs :=
  forall Γ Xs Ys Z p q r c k0 k1,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ c (ty_of H)) ->
    derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
    derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
    derivable Σ (j_tm Γ k0 (arr_part Xs Ys Z bs p q r 1 c k0 k1)) ->
    derivable Σ (j_tm Γ k1 (arr_part Xs Ys Z bs p q r 2 c k0 k1)) ->
    derivable Σ (j_tm Γ r (ty_of (tens (the_I n) H p q))) ->
    derivable Σ (j_ty Γ (arr_part Xs Ys Z bs p q r 3 c k0 k1)).

Theorem arrow_telescope_formation_from_comparison Σ Γ Xs Ys Z bs p q r T δ :
  definitions_ok Σ ->
  arrow_comparison_types_formed Σ (wkp 3 bs) ->
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked compare contracted. split.
  2: exact (arrow_contraction_point_typing Σ Γ Xs Ys Z bs p q r T δ contracted).
  pose proof (arrow_telescope_prefix_formation Σ Γ Xs Ys Z bs p q r T δ checked contracted) as prefix.
  destruct (arrow_contraction_data Σ Γ Xs Ys Z bs p q r T δ contracted) as [-> inputs].
  set (entry := arrow_entry Xs Ys Z bs p q r).
  change (derivable Σ (j_ctx (entry 3 :: entry 2 :: entry 1 :: entry 0 :: Γ))).
  apply reflexivity_context_extend.
  destruct (arrow_premises_weaken Σ Γ [entry 2; entry 1; entry 0] Xs Ys Z bs p q r checked prefix inputs)
    as (base & start & finish & target).
  refine (compare _ _ _ _ _ _ _ (var 2) (var 1) (var 0) checked base _ start finish _ _ target).
  - exact (arrow_entry_variable Σ (entry 2 :: entry 1 :: entry 0 :: Γ) Xs Ys Z bs p q r 3 0
      ltac:(lia) ltac:(lia) eq_refl prefix).
  - exact (arrow_entry_variable Σ (entry 2 :: entry 1 :: entry 0 :: Γ) Xs Ys Z bs p q r 3 1
      ltac:(lia) ltac:(lia) eq_refl prefix).
  - exact (arrow_entry_variable Σ (entry 2 :: entry 1 :: entry 0 :: Γ) Xs Ys Z bs p q r 3 2
      ltac:(lia) ltac:(lia) eq_refl prefix).
Qed.

Theorem arrow_map_telescope_formation Σ Γ Xs Ys Z p q r T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eArr Xs Ys Z [] p q r) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked.
  apply arrow_telescope_formation_from_comparison; [exact checked|].
  exact (arrow_map_comparison_formation Σ).
Qed.
