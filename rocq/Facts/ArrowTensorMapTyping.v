(* Typing the free-arrow construction on maps, in every input slot. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowFuel ArrowMapShape ArrowTensorMapShape ArrowIntervalFormation ArrowTensorMapCoherence
  ContractionReflexivityTyping
  Presupposition ResidualFormation SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma arrow_object_context Σ n : derivable Σ (j_ctx (repeat star n)).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor].
Qed.

Lemma arrow_map_objects_lookup P l r i :
  length P <= i < length P + S (S (l + r)) ->
  nth_error (P ++ arrow_map_object_ctx l r) i = Some star.
Proof.
  intros range. rewrite nth_error_app2 by lia.
  unfold arrow_map_object_ctx. apply nth_error_repeat. lia.
Qed.

Local Lemma arrow_map_formed_named Σ P l r ins z :
  derivable Σ (j_ctx (P ++ arrow_map_object_ctx l r)) ->
  (forall i, In i (z :: ins) -> length P <= i < length P + S (S (l + r))) ->
  derivable Σ (j_ty (P ++ arrow_map_object_ctx l r) (maps (map var ins) (var z))).
Proof.
  intros formed bounds. eapply derive; [apply r_maps|].
  constructor; [exact formed|]. apply Forall_map.
  change (Forall (fun x => derivable Σ (j_tm (P ++ arrow_map_object_ctx l r) x star)) (map var (z :: ins))).
  apply Forall_map, Forall_forall. intros i inside.
  apply (variable_derivable Σ _ _ star); [exact formed|].
  now apply arrow_map_objects_lookup, bounds.
Qed.

Local Lemma arrow_map_base_formed Σ P l r :
  derivable Σ (j_ctx (P ++ arrow_map_object_ctx l r)) ->
  derivable Σ (j_ty (P ++ arrow_map_object_ctx l r) (arrow_map_base (length P) l r)).
Proof.
  intros formed. apply arrow_map_formed_named; [exact formed|].
  intros i [<-|inside]; [lia|apply arrow_map_sources_range in inside; lia].
Qed.

Local Lemma arrow_map_nullary_formed Σ P l r :
  derivable Σ (j_ctx (P ++ arrow_map_object_ctx l r)) ->
  derivable Σ (j_ty (P ++ arrow_map_object_ctx l r) (arrow_map_nullary (length P) r)).
Proof.
  intros formed. change (derivable Σ (j_ty (P ++ arrow_map_object_ctx l r)
    (maps (map var []) (var (arrow_map_slot (length P) r))))).
  apply arrow_map_formed_named; [exact formed|].
  intros i [<-|[]]. unfold arrow_map_slot. lia.
Qed.

Local Lemma arrow_map_result_formed Σ P l r :
  derivable Σ (j_ctx (P ++ arrow_map_object_ctx l r)) ->
  derivable Σ (j_ty (P ++ arrow_map_object_ctx l r) (arrow_map_result (length P) l r)).
Proof.
  intros formed. apply arrow_map_formed_named; [exact formed|].
  intros i [<-|inside]; [lia|apply arrow_map_external_range in inside; lia].
Qed.

Lemma arrow_map_end_ctx_formed Σ l r :
  derivable Σ (j_ctx (arrow_map_end_ctx l r)).
Proof.
  unfold arrow_map_end_ctx.
  apply reflexivity_context_extend.
  exact (arrow_map_base_formed Σ [arrow_map_nullary 0 r] l r
    (reflexivity_context_extend _ _ _ (arrow_map_nullary_formed Σ [] l r (arrow_object_context Σ _)))).
Qed.

Lemma arrow_tensor_interval_ctx_formed Σ P l r :
  let C := P ++ arrow_map_object_ctx l r in let n := length P in
  derivable Σ (j_ctx C) ->
  derivable Σ (j_ctx (cell To 0 (arrow_map_nullary (2+n) r) (var 1) (var 0) ::
    arrow_map_nullary (1+n) r :: arrow_map_nullary n r :: C)).
Proof.
  cbn zeta. intros context.
  set (A := arrow_map_nullary (length P) r). set (B := arrow_map_nullary (1 + length P) r).
  assert (left_ctx : derivable Σ (j_ctx ((A :: P) ++ arrow_map_object_ctx l r))).
  { exact (reflexivity_context_extend _ _ _ (arrow_map_nullary_formed Σ P l r context)). }
  assert (right_ctx : derivable Σ (j_ctx ((B :: A :: P) ++ arrow_map_object_ctx l r))).
  { exact (reflexivity_context_extend _ _ _ (arrow_map_nullary_formed Σ (A :: P) l r left_ctx)). }
  apply reflexivity_context_extend, reflexivity_cell_formation.
  - exact (arrow_map_nullary_formed Σ (B :: A :: P) l r right_ctx).
  - change (derivable Σ (j_tm ((B :: A :: P) ++ arrow_map_object_ctx l r) (var 1) (wk_ty 2 A))).
    exact (variable_derivable Σ _ 1 A right_ctx eq_refl).
  - change (derivable Σ (j_tm ((B :: A :: P) ++ arrow_map_object_ctx l r) (var 0) (wk_ty 1 B))).
    exact (variable_derivable Σ _ 0 B right_ctx eq_refl).
  - split; [exact (fun _ => I)|exact (le_n 0)].
Qed.

Lemma arrow_map_tensor_ctx_formed Σ l r :
  derivable Σ (j_ctx (arrow_map_tensor_ctx l r)).
Proof.
  apply (arrow_tensor_interval_ctx_formed Σ [arrow_map_base 0 l r] l r).
  exact (reflexivity_context_extend _ _ _ (arrow_map_base_formed Σ [] l r (arrow_object_context Σ _))).
Qed.

Local Lemma arrow_map_read_segment before segment after :
  map (at_ (rev (before ++ segment ++ after))) (rev (seq (length after) (length segment))) = segment.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_rev, length_seq.
  - rewrite length_map, length_rev, length_seq. intros i bound.
    rewrite (@nth_indep tm _ i (var 0) (at_ (rev (before ++ segment ++ after)) 0))
      by now rewrite length_map, length_rev, length_seq.
    rewrite map_nth, rev_nth by now rewrite length_seq.
    rewrite length_seq, seq_nth by lia. unfold at_.
    rewrite rev_nth by (rewrite !length_app; lia).
    rewrite !length_app.
    replace (length before + (length segment + length after) -
      S (length after + (length segment - S i))) with (length before + i) by lia.
    rewrite app_nth2 by lia. replace (length before + i - length before) with i by lia.
    rewrite app_nth1 by exact bound. now apply nth_indep.
Qed.

Local Lemma arrow_map_substitute_map f ns z :
  sub_ty f (maps (map var ns) (var z)) = maps (map f ns) (f z).
Proof. cbn [sub_ty tr_ty tr_tm]. now rewrite map_map. Qed.

Local Lemma arrow_map_substitute_sources prefix Xs X Ys Z :
  map (at_ (prefix ++ Z :: rev (Xs ++ X :: Ys)))
    (arrow_map_sources (length prefix) (length Xs) (length Ys)) = Xs ++ X :: Ys.
Proof.
  rewrite arrow_map_sources_seq.
  replace (length Xs + S (length Ys)) with (length (Xs ++ X :: Ys)) by now rewrite length_app.
  replace (prefix ++ Z :: rev (Xs ++ X :: Ys)) with
    (rev ([] ++ (Xs ++ X :: Ys) ++ Z :: rev prefix)).
  - replace (S (length prefix)) with (length (Z :: rev prefix)) by (cbn [length]; now rewrite length_rev).
    apply arrow_map_read_segment.
  - cbn [app]. rewrite !rev_app_distr. cbn [rev]. now rewrite rev_involutive, <- app_assoc.
Qed.

Local Lemma arrow_map_substitute_slot prefix Xs X Ys Z :
  at_ (prefix ++ Z :: rev (Xs ++ X :: Ys)) (arrow_map_slot (length prefix) (length Ys)) = X.
Proof.
  unfold arrow_map_slot, at_. rewrite app_nth2 by lia.
  replace (S (length prefix + length Ys) - length prefix) with (S (length Ys)) by lia.
  cbn [nth]. rewrite rev_app_distr. cbn [rev].
  rewrite <- app_assoc, app_nth2 by (rewrite length_rev; lia).
  now rewrite length_rev, Nat.sub_diag.
Qed.

Local Lemma arrow_map_substitute_output prefix Xs X Ys Z :
  at_ (prefix ++ Z :: rev (Xs ++ X :: Ys)) (length prefix) = Z.
Proof. unfold at_. now rewrite app_nth2, Nat.sub_diag by lia. Qed.

Local Lemma arrow_map_observation_reverse (prefix all : list tm) Z :
  prefix ++ Z :: rev all = rev (all ++ Z :: rev prefix).
Proof. rewrite rev_app_distr. cbn [rev]. now rewrite rev_involutive, <- app_assoc. Qed.

Local Lemma arrow_map_substitute_external prefix Xs X Ys Z :
  map (at_ (prefix ++ Z :: rev (Xs ++ X :: Ys)))
    (arrow_map_external (length prefix) (length Xs) (length Ys)) = Xs ++ Ys.
Proof.
  unfold arrow_map_external, arrow_map_left, arrow_map_right. rewrite map_app. f_equal.
  - replace (prefix ++ Z :: rev (Xs ++ X :: Ys)) with (rev ([] ++ Xs ++ X :: Ys ++ Z :: rev prefix)).
    + replace (S (S (length prefix + length Ys))) with (length (X :: Ys ++ Z :: rev prefix))
        by (cbn [length]; rewrite length_app; cbn [length]; rewrite length_rev; lia).
      apply arrow_map_read_segment.
    + symmetry. rewrite arrow_map_observation_reverse. now rewrite <- app_assoc.
  - replace (prefix ++ Z :: rev (Xs ++ X :: Ys)) with
      (rev ((Xs ++ [X]) ++ Ys ++ Z :: rev prefix)).
    + replace (S (length prefix)) with (length (Z :: rev prefix)) by (cbn [length]; now rewrite length_rev).
      apply arrow_map_read_segment.
    + symmetry. rewrite arrow_map_observation_reverse. repeat rewrite <- app_assoc. reflexivity.
Qed.

Local Lemma arrow_map_base_instance prefix Xs X Ys Z :
  (arrow_map_base (length prefix) (length Xs) (length Ys))[^ prefix ++ Z :: rev (Xs ++ X :: Ys)] =
    maps (Xs ++ X :: Ys) Z.
Proof.
  unfold arrow_map_base. rewrite arrow_map_substitute_map, arrow_map_substitute_sources.
  now rewrite arrow_map_substitute_output.
Qed.

Local Lemma arrow_map_nullary_instance prefix Xs X Ys Z :
  (arrow_map_nullary (length prefix) (length Ys))[^ prefix ++ Z :: rev (Xs ++ X :: Ys)] = maps [] X.
Proof.
  change (maps [] (at_ (prefix ++ Z :: rev (Xs ++ X :: Ys)) (arrow_map_slot (length prefix) (length Ys))) = maps [] X).
  now rewrite arrow_map_substitute_slot.
Qed.

Local Lemma arrow_map_result_instance prefix Xs X Ys Z :
  (arrow_map_result (length prefix) (length Xs) (length Ys))[^ prefix ++ Z :: rev (Xs ++ X :: Ys)] =
    maps (Xs ++ Ys) Z.
Proof.
  unfold arrow_map_result. rewrite arrow_map_substitute_map, arrow_map_substitute_external.
  now rewrite arrow_map_substitute_output.
Qed.

Local Lemma arrow_map_objects_arguments Σ Γ Xs X Ys Z :
  derivable Σ (j_ty Γ (maps (Xs ++ X :: Ys) Z)) ->
  derivable Σ (j_args Γ (Z :: rev (Xs ++ X :: Ys)) (arrow_map_object_ctx (length Xs) (length Ys))).
Proof.
  intros formed.
  pose proof (reflexivity_shape_arguments Σ Γ (Hom (Some (Xs ++ X :: Ys,Z)) (length Xs) []) formed) as [args _].
  destruct (reflexivity_shape_map_base (Xs ++ X :: Ys) Z (length Xs)) as (ctx & _ & nts).
  rewrite ctx, nts, rev_app_distr in args.
  unfold arrow_map_object_ctx. replace (S (S (length Xs + length Ys))) with (S (length (Xs ++ X :: Ys)))
    by (rewrite length_app; cbn [length]; lia). exact args.
Qed.

Local Lemma arrow_map_end_typed Σ Γ Xs X Ys Z t f :
  derivable Σ (j_ty Γ (maps (Xs ++ X :: Ys) Z)) ->
  derivable Σ (j_tm Γ t (maps (Xs ++ X :: Ys) Z)) ->
  derivable Σ (j_tm Γ f (maps [] X)) ->
  let l := length Xs in let r := length Ys in
  derivable Σ (j_tm Γ (coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
    (t :: f :: Z :: rev (Xs ++ X :: Ys))) (maps (Xs ++ Ys) Z)).
Proof.
  intros formed typed plug. cbn zeta.
  rewrite <- (arrow_map_result_instance [t;f] Xs X Ys Z).
  apply reflexivity_apply_coherence.
  - apply (arrow_map_result_formed Σ [arrow_map_base 1 (length Xs) (length Ys);
      arrow_map_nullary 0 (length Ys)]); apply arrow_map_end_ctx_formed.
  - apply arrow_map_end_coherent.
  - apply substitution_iff. split; [apply arrow_map_end_ctx_formed|].
    unfold arrow_map_end_ctx. cbn [app]. rewrite !arguments_ext_iff.
    split; [split|].
    + now apply arrow_map_objects_arguments.
    + change (derivable Σ (j_tm Γ f ((arrow_map_nullary (length ([] : list tm)) (length Ys))[^ [] ++ Z :: rev (Xs ++ X :: Ys)]))).
      now rewrite arrow_map_nullary_instance.
    + change (derivable Σ (j_tm Γ t ((arrow_map_base (length [f]) (length Xs) (length Ys))[^ [f] ++ Z :: rev (Xs ++ X :: Ys)]))).
      now rewrite arrow_map_base_instance.
Qed.

Local Lemma arrow_map_tensor_type_formed Σ l r :
  derivable Σ (j_ty (arrow_map_tensor_ctx l r) (arrow_map_tensor_type l r)).
Proof.
  set (C := arrow_map_tensor_ctx l r).
  assert (ctx : derivable Σ (j_ctx C)) by apply arrow_map_tensor_ctx_formed.
  assert (outer : derivable Σ (j_tm C (var 3) (arrow_map_base 4 l r))).
  { pose proof (variable_derivable Σ C 3 (arrow_map_base 0 l r) ctx eq_refl) as t.
    rewrite arrow_map_base_weaken in t. exact t. }
  assert (plug : forall p, p = 1 \/ p = 2 -> derivable Σ (j_tm C (var p) (arrow_map_nullary 4 r))).
  { intros p [->| ->].
    - pose proof (variable_derivable Σ C 1 (arrow_map_nullary 2 r) ctx eq_refl) as t.
      rewrite arrow_map_nullary_weaken in t. exact t.
    - pose proof (variable_derivable Σ C 2 (arrow_map_nullary 1 r) ctx eq_refl) as t.
      rewrite arrow_map_nullary_weaken in t. exact t. }
  assert (ends : forall p, p = 1 \/ p = 2 ->
    derivable Σ (j_tm C (arrow_map_generic_endpoint l r p) (arrow_map_result 4 l r))).
  { intros p which.
    set (L := map var (arrow_map_left 4 l r)). set (R := map var (arrow_map_right 4 r)).
    set (X := var (arrow_map_slot 4 r)).
    assert (left_size : length L = l) by (unfold L, arrow_map_left; now rewrite length_map, length_rev, length_seq).
    assert (right_size : length R = r) by (unfold R, arrow_map_right; now rewrite length_map, length_rev, length_seq).
    assert (outer' : derivable Σ (j_tm C (var 3) (maps (L ++ X :: R) (var 4)))).
    { unfold L, R, X. unfold arrow_map_base, arrow_map_sources in outer.
      now rewrite map_app in outer. }
    assert (formed : derivable Σ (j_ty C (maps (L ++ X :: R) (var 4)))).
    { pose proof (arrow_map_base_formed Σ [cell To 0 (arrow_map_nullary 3 r) (var 1) (var 0);
        arrow_map_nullary 2 r; arrow_map_nullary 1 r; arrow_map_base 0 l r] l r ctx) as generic.
      change (derivable Σ (j_ty C (arrow_map_base 4 l r))) in generic.
      unfold L, R, X. unfold arrow_map_base, arrow_map_sources in generic.
      now rewrite map_app in generic. }
    pose proof (arrow_map_end_typed Σ C L X R (var 4) (var 3) (var p) formed outer' (plug p which)) as result.
    cbn zeta in result. rewrite left_size, right_size in result.
    unfold arrow_map_generic_endpoint, arrow_map_result, arrow_map_external, arrow_map_sources.
    rewrite !map_app. cbn [map]. unfold arrow_map_result, arrow_map_external in result. rewrite !map_app in result. exact result. }
  unfold arrow_map_tensor_type.
  apply reflexivity_cell_formation.
  - exact (arrow_map_result_formed Σ [cell To 0 (arrow_map_nullary 3 r) (var 1) (var 0);
      arrow_map_nullary 2 r; arrow_map_nullary 1 r; arrow_map_base 0 l r] l r ctx).
  - apply ends. now right.
  - apply ends. now left.
  - split; [exact (fun _ => I)|]. cbn [side_holds levels].
    unfold arrow_map_result, arrow_map_external, arrow_map_left, arrow_map_right.
    rewrite length_map, length_app, !length_rev, !length_seq. lia.
Qed.

Lemma arrow_tensor_interval_arguments_typed Σ Γ P s Xs X Ys Z p q e :
  let l := length Xs in let r := length Ys in
  let objects := Z :: rev (Xs ++ X :: Ys) in let n := length P in
  length P = length s ->
  derivable Σ (j_args Γ (s ++ objects) (P ++ arrow_map_object_ctx l r)) ->
  derivable Σ (j_tm Γ p (maps [] X)) ->
  derivable Σ (j_tm Γ q (maps [] X)) ->
  derivable Σ (j_tm Γ e (cell To 0 (maps [] X) p q)) ->
  derivable Σ (j_args Γ (e :: q :: p :: s ++ objects)
    (cell To 0 (arrow_map_nullary (2+n) r) (var 1) (var 0) ::
      arrow_map_nullary (1+n) r :: arrow_map_nullary n r :: P ++ arrow_map_object_ctx l r)).
Proof.
  cbn zeta. intros width args start finish arrow.
  rewrite width, !arguments_ext_iff.
  split; [split; [split; [exact args|]|]|].
  - now rewrite arrow_map_nullary_instance.
  - change (derivable Σ (j_tm Γ q
      ((arrow_map_nullary (length (p :: s)) (length Ys))[^ (p :: s) ++ Z :: rev (Xs ++ X :: Ys)]))).
    now rewrite arrow_map_nullary_instance.
  - change (derivable Σ (j_tm Γ e (cell To 0
      ((arrow_map_nullary (length (q :: p :: s)) (length Ys))[^ (q :: p :: s) ++ Z :: rev (Xs ++ X :: Ys)]) p q))).
    now rewrite arrow_map_nullary_instance.
Qed.

Local Lemma arrow_map_apply_arguments Σ Γ Xs X Ys Z c p q e :
  derivable Σ (j_ty Γ (maps (Xs ++ X :: Ys) Z)) ->
  derivable Σ (j_tm Γ c (maps (Xs ++ X :: Ys) Z)) ->
  derivable Σ (j_tm Γ p (maps [] X)) ->
  derivable Σ (j_tm Γ q (maps [] X)) ->
  derivable Σ (j_tm Γ e (cell To 0 (maps [] X) p q)) ->
  derivable Σ (j_sub Γ (e :: q :: p :: c :: Z :: rev (Xs ++ X :: Ys))
    (arrow_map_tensor_ctx (length Xs) (length Ys))).
Proof.
  intros formed typed start finish arrow.
  apply substitution_iff. split; [apply arrow_map_tensor_ctx_formed|].
  apply (arrow_tensor_interval_arguments_typed Σ Γ
    [arrow_map_base 0 (length Xs) (length Ys)] [c] Xs X Ys Z p q e);
    [reflexivity| |exact start|exact finish|exact arrow].
  apply arguments_ext_iff. split; [now apply arrow_map_objects_arguments|].
  change (derivable Σ (j_tm Γ c ((arrow_map_base (length ([] : list tm)) (length Xs) (length Ys))[^
    [] ++ Z :: rev (Xs ++ X :: Ys)]))).
  now rewrite arrow_map_base_instance.
Qed.

Local Lemma arrow_map_tensor_instantiated Xs X Ys Z c p q e :
  (arrow_map_tensor_type (length Xs) (length Ys))[^ [e;q;p;c] ++ Z :: rev (Xs ++ X :: Ys)] =
  cell To (length Xs) (maps (Xs ++ Ys) Z)
    (coh (arrow_map_end_ctx (length Xs) (length Ys)) (arrow_map_result 2 (length Xs) (length Ys))
      (c :: p :: Z :: rev (Xs ++ X :: Ys)))
    (coh (arrow_map_end_ctx (length Xs) (length Ys)) (arrow_map_result 2 (length Xs) (length Ys))
      (c :: q :: Z :: rev (Xs ++ X :: Ys))).
Proof.
  set (s := [e;q;p;c] ++ Z :: rev (Xs ++ X :: Ys)).
  unfold arrow_map_tensor_type.
  match goal with |- _ = ?R =>
    change (cell To (length Xs) ((arrow_map_result (length [e;q;p;c]) (length Xs) (length Ys))[^ s])
      (sub (at_ s) (arrow_map_generic_endpoint (length Xs) (length Ys) 2))
      (sub (at_ s) (arrow_map_generic_endpoint (length Xs) (length Ys) 1)) = R)
  end.
  unfold s at 1. rewrite arrow_map_result_instance.
  assert (names : map (sub (at_ s)) (rev (map var (arrow_map_sources 4 (length Xs) (length Ys)))) =
    rev (Xs ++ X :: Ys)).
  { rewrite map_rev, map_map. change (rev (map (at_ s) (arrow_map_sources (length [e;q;p;c]) (length Xs) (length Ys))) = rev (Xs ++ X :: Ys)).
    unfold s. now rewrite arrow_map_substitute_sources. }
  unfold arrow_map_generic_endpoint. cbn [sub tr_tm map]. now rewrite !names.
Qed.

Theorem arrow_map_at_arrow_slot_typed Σ Γ Xs Ys Z c I :
  let H := Hom (Some (Xs ++ I_ob I :: Ys,Z)) (length Xs) [] in
  I_at I = length Xs ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ (I_0 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_1 I) (maps [] (I_ob I))) ->
  derivable Σ (j_tm Γ (I_i I) (cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I))) ->
  derivable Σ (j_tm Γ (term (at_arrow I (Cel H c))) (ty_of (hom_of (at_arrow I (Cel H c))))).
Proof.
  cbn zeta. intros slot formed typed start finish arrow.
  rewrite at_arrow_hom. cbn [hom_of].
  set (H := Hom (Some (Xs ++ I_ob I :: Ys,Z)) (length Xs) []).
  assert (result : forall p q, ty_of (tens I H p q) =
    cell To (length Xs) (maps (Xs ++ Ys) Z) p q).
  { intros p q.
    change (ty_of (with_face (set_gap (I_at I) (end_hom I false H)) To p q) =
      cell To (length Xs) (maps (Xs ++ Ys) Z) p q).
    unfold end_hom, H. rewrite nullary_at_end_map_shape by exact slot.
    now rewrite slot. }
  rewrite result. unfold H.
  rewrite arrow_map_dim0_at_arrow, !nullary_at_end_map_term by exact slot.
  replace (rev (Xs ++ I_ob I :: Ys ++ [Z])) with (Z :: rev (Xs ++ I_ob I :: Ys)).
  - rewrite <- (arrow_map_tensor_instantiated Xs (I_ob I) Ys Z c (I_0 I) (I_1 I) (I_i I)).
    apply reflexivity_apply_coherence; [apply arrow_map_tensor_type_formed|apply arrow_map_tensor_coherent|].
    now apply arrow_map_apply_arguments.
  - replace (Xs ++ I_ob I :: Ys ++ [Z]) with ((Xs ++ I_ob I :: Ys) ++ [Z]) by now rewrite <- app_assoc.
    now rewrite (rev_app_distr (Xs ++ I_ob I :: Ys) [Z]).
Qed.

Theorem arrow_map_at_arrow_typed Σ Γ Xs Ys Z c :
  let H := arr_hom Xs Ys Z [] in
  let I := the_I (length Xs) in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ (term (at_arrow I (Cel H c))) (ty_of (hom_of (at_arrow I (Cel H c))))).
Proof.
  cbn zeta. intros formed typed.
  destruct (free_arrow_typed Σ Γ (type_context Σ _ _ formed)) as (_ & ends & arrow).
  exact (arrow_map_at_arrow_slot_typed Σ Γ Xs Ys Z c (the_I (length Xs))
    eq_refl formed typed (ends false) (ends true) arrow).
Qed.

(* The carrier of the resulting directed cell follows from the formed input
   map and the two endpoint typings. *)
Theorem arrow_map_tensor_formation Σ Γ Xs Ys Z p q :
  let H := arr_hom Xs Ys Z [] in
  let n := length Xs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
  derivable Σ (j_ty Γ (ty_of (tens (the_I n) H p q))).
Proof.
  cbn zeta. intros formed source target.
  rewrite arrow_tensor_map_shape.
  unfold arr_end in source, target. rewrite arrow_endpoint_map_shape in source, target.
  change (derivable Σ (j_ty Γ (maps (Xs ++ I_ :: Ys) Z))) in formed.
  apply reflexivity_cell_formation; [|exact source|exact target|].
  - apply maps_formation_iff in formed as (ctx & output & inputs).
    apply Forall_app in inputs as [before with_slot].
    apply maps_formation_iff. split; [exact ctx|]. split; [exact output|].
    apply Forall_app. split; [exact before|exact (Forall_inv_tail with_slot)].
  - split; [exact (fun _ => I)|].
    change (length Xs <= length (Xs ++ Ys)). rewrite length_app. lia.
Qed.
