(* Typing the generic coherence used by reflexivity in contraction. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import Presupposition ReflexivityTemplate
  RenamingInduction SubstitutionJudgment TypedRenaming.

Local Lemma reflexivity_cell_formation Σ Γ k g B u v :
  derivable Σ (j_ty Γ B) ->
  derivable Σ (j_tm Γ u B) -> derivable Σ (j_tm Γ v B) -> side_holds (s_gap k g B) ->
  derivable Σ (j_ty Γ (cell k g B u v)).
Proof.
  intros B_formed u_typed v_typed gap.
  eapply derive; [apply r_cell|].
  constructor; [exact B_formed|]. constructor; [exact u_typed|].
  constructor; [exact v_typed|]. constructor; [|constructor].
  eapply derive; [now apply r_side|constructor].
Qed.

Local Lemma reflexivity_map_arguments Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) ->
  Forall (fun t => derivable Σ (j_tm Γ t star)) (Z :: Xs).
Proof.
  inversion 1 as [? ? row premises]; subst.
  inversion row; subst. apply Forall_map. exact (Forall_inv_tail premises).
Qed.

Local Lemma reflexivity_star_context Σ n : derivable Σ (j_ctx (repeat star n)).
Proof.
  induction n as [|n formed].
  - eapply derive; [apply r_empty|constructor].
  - cbn [repeat]. eapply derive; [apply r_ext|constructor; [|constructor]].
    eapply derive; [apply r_star|now constructor; [exact formed|constructor]].
Qed.

Local Lemma reflexivity_rev_seq_nth o n i : i < n -> nth i (rev (seq o n)) 0 = o + n - 1 - i.
Proof.
  intros inside. rewrite rev_nth by now rewrite length_seq. rewrite length_seq.
  rewrite seq_nth by lia. lia.
Qed.

Local Lemma reflexivity_reverse_indices n o :
  map (fun i => o+n-1-i) (seq 0 n) = rev (seq o n).
Proof.
  apply nth_ext with (d := (o+n-1)) (d' := 0).
  - now rewrite length_map, length_rev, !length_seq.
  - rewrite length_map, length_seq. intros i inside.
    rewrite (@nth_indep nat (map (fun j => o+n-1-j) (seq 0 n)) i (o+n-1) (o+n-1-0))
      by now rewrite length_map, length_seq.
    rewrite (map_nth (fun j => o+n-1-j) (seq 0 n) 0 i), seq_nth, reflexivity_rev_seq_nth by assumption.
    lia.
Qed.

Local Lemma reflexivity_tel_stars n i acc :
  tel_ctx_from i (repeat star n) acc = repeat star n ++ acc.
Proof.
  revert i acc. induction n as [|n IH]; intros i acc; [reflexivity|].
  cbn [repeat tel_ctx_from lower_ty ren_ty tr_ty].
  rewrite IH. change (repeat star n ++ [star] ++ acc = repeat star (S n) ++ acc).
  rewrite app_assoc. f_equal. change (repeat star n ++ repeat star 1 = repeat star (S n)).
  rewrite <- repeat_app. now replace (n+1) with (S n) by lia.
Qed.

Local Lemma reflexivity_objects_as_arguments Σ Γ s :
  derivable Σ (j_ctx Γ) -> Forall (fun t => derivable Σ (j_tm Γ t star)) s ->
  derivable Σ (j_args Γ s (repeat star (length s))).
Proof.
  intros formed. induction 1 as [|t s typed _ args].
  - now apply arguments_empty_iff.
  - apply arguments_ext_iff. now split.
Qed.

Local Lemma reflexivity_map_input_indices n o :
  map (lower (o+n)) (vs 0 n) = map var (rev (seq o n)).
Proof.
  unfold vs, lower. rewrite map_map, <- reflexivity_reverse_indices, map_map. reflexivity.
Qed.

Local Lemma reflexivity_map_input_arguments (Xs s : list tm) :
  map (at_ (rev (Xs ++ s))) (rev (seq (length s) (length Xs))) = Xs.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_rev, length_seq.
  - rewrite length_map, length_rev, length_seq. intros i inside.
    rewrite (@nth_indep tm _ i (var 0) (at_ (rev (Xs ++ s)) 0)) by now rewrite length_map, length_rev, length_seq.
    rewrite map_nth, reflexivity_rev_seq_nth by assumption.
    unfold at_. rewrite rev_nth by (rewrite length_app; lia).
    rewrite length_app. replace (length Xs + length s - S (length s + length Xs - 1 - i)) with i by lia.
    rewrite app_nth1 by exact inside. apply nth_indep. exact inside.
Qed.

Definition reflexivity_map_indices n o := maps (map var (rev (seq (S o) n))) (var o).

Local Lemma reflexivity_generic_map_formed Σ Γ n o :
  derivable Σ (j_ctx Γ) ->
  (forall i, o <= i <= o+n -> nth_error Γ i = Some star) ->
  derivable Σ (j_ty Γ (reflexivity_map_indices n o)).
Proof.
  intros formed lookup. unfold reflexivity_map_indices.
  eapply derive; [apply r_maps|]. constructor; [exact formed|].
  apply Forall_map. constructor.
  - apply (variable_derivable Σ Γ _ star); [exact formed|apply lookup; lia].
  - apply Forall_map, Forall_forall. intros i present.
    apply in_rev, in_seq in present. apply (variable_derivable Σ Γ _ star); [exact formed|apply lookup; lia].
Qed.

Local Lemma reflexivity_apply_coherence Σ Γ D A s :
  derivable Σ (j_ty D A) -> coherent D A -> derivable Σ (j_sub Γ s D) ->
  derivable Σ (j_tm Γ (coh D A s) (A[^ s])).
Proof.
  intros formed coherent args. eapply derive; [apply r_tm; reflexivity|].
  constructor; [exact formed|]. constructor; [|now constructor].
  eapply derive; [now apply r_side|constructor].
Qed.

Local Lemma reflexivity_cell_premises Σ Γ k g B u v :
  derivable Σ (j_ty Γ (cell k g B u v)) ->
  derivable Σ (j_ty Γ B) /\ derivable Σ (j_tm Γ u B) /\
  derivable Σ (j_tm Γ v B) /\ side_holds (s_gap k g B).
Proof.
  inversion 1 as [? ? row premises]; subst. inversion row; subst.
  rewrite !Forall_cons_iff in premises. destruct premises as (? & ? & ? & gap & _).
  apply derivable_side_holds in gap. tauto.
Qed.

Local Lemma reflexivity_context_extend Σ Γ B :
  derivable Σ (j_ty Γ B) -> derivable Σ (j_ctx (B :: Γ)).
Proof. intros formed. eapply derive; [apply r_ext|now constructor; [exact formed|constructor]]. Qed.

(* A multimap template binds its inputs and then its output as objects. *)
Lemma reflexivity_shape_map_base Xs Z g :
  reflexivity_shape_context (Hom (Some (Xs,Z)) g []) = repeat star (S (length Xs)) /\
  reflexivity_shape_type (Hom (Some (Xs,Z)) g []) = reflexivity_map_indices (length Xs) 0 /\
  shape_args (Hom (Some (Xs,Z)) g []) = Xs ++ [Z].
Proof.
  unfold reflexivity_shape_context, reflexivity_shape_type, shape_args,
    generic_ctx, generic_faces, shape_size, dim, generic. cbn [faces length seq combine map
    flat_map app inputs face_args base_of ty_of fold_left base_ty gap_of].
  repeat rewrite app_nil_r. rewrite Nat.add_0_r.
  repeat split.
  - unfold tel_ctx. rewrite reflexivity_tel_stars. now rewrite app_nil_r.
  - unfold reflexivity_map_indices.
    change (maps (map (lower (1 + length Xs)) (vs 0 (length Xs)))
      (var (1 + length Xs - 1 - length Xs)) = maps (map var (rev (seq 1 (length Xs)))) (var 0)).
    rewrite reflexivity_map_input_indices. f_equal. f_equal. lia.
Qed.

Lemma reflexivity_map_indices_weaken n o m :
  wk_ty m (reflexivity_map_indices n o) = reflexivity_map_indices n (m+o).
Proof.
  induction m as [|m IH] in o |- *.
  - unfold wk_ty. apply ren_ty_id.
  - change (wk_ty (1+m) (reflexivity_map_indices n o) = reflexivity_map_indices n (1+m+o)).
    rewrite <- wk_ty_plus, IH.
    unfold reflexivity_map_indices, wk_ty, ren_ty. cbn [tr_ty tr_tm].
    f_equal. rewrite !map_map. change (map (fun i => var (S i)) (rev (seq (S (m+o)) n)) =
      map var (rev (seq (S (S (m+o))) n))).
    now rewrite <- (map_map S var), map_rev, seq_shift.
Qed.

Local Lemma reflexivity_directed_weaken m A : directed (wk_ty m A) <-> directed A.
Proof. induction A; cbn [wk_ty ren_ty tr_ty directed] in *; tauto. Qed.

Local Lemma reflexivity_shape_gap H k g :
  side_holds (s_gap k g (reflexivity_shape_type H)) <-> side_holds (s_gap k g (ty_of H)).
Proof.
  assert (directed_same : forall H, directed (reflexivity_shape_type H) <-> directed (ty_of H)).
  { intros [base gap fs]. induction fs as [|[[r t] u] fs IH] using rev_ind.
    - destruct base as [[Xs Z]|].
      + rewrite (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z gap))). reflexivity.
      + reflexivity.
    - change (directed (reflexivity_shape_type (with_face (Hom base gap fs) r t u)) <->
        directed (ty_of (with_face (Hom base gap fs) r t u))).
      rewrite reflexivity_type_add_face, reflexivity_shape_type_add_face.
      cbn [directed]. now rewrite reflexivity_directed_weaken, IH. }
  destruct H as [base gap fs]. destruct (rev fs) as [|[[r t] u] rest] eqn:rev_faces.
  - apply (f_equal (@rev _)) in rev_faces. rewrite rev_involutive in rev_faces. cbn [rev] in rev_faces. subst fs.
    destruct base as [[Xs Z]|]; [|reflexivity].
    rewrite (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z gap))).
    unfold reflexivity_map_indices. cbn [ty_of base_of faces base_ty fold_left side_holds].
    now rewrite length_map, length_rev, length_seq.
  - apply (f_equal (@rev _)) in rev_faces. rewrite rev_involutive in rev_faces.
    cbn [rev] in rev_faces. subst fs.
    change (side_holds (s_gap k g (reflexivity_shape_type (with_face (Hom base gap (rev rest)) r t u))) <->
      side_holds (s_gap k g (ty_of (with_face (Hom base gap (rev rest)) r t u)))).
    pose proof (directed_same (with_face (Hom base gap (rev rest)) r t u)) as directed_faces.
    rewrite reflexivity_type_add_face, reflexivity_shape_type_add_face in *. cbn [side_holds].
    now rewrite directed_faces.
Qed.

(* Every face contributes two bindings of the preceding type. The prefix
   accounts for the extra bindings as the induction extends the context. *)
Local Lemma reflexivity_shape_formed Σ Γ H :
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ctx (reflexivity_shape_context H)) /\
  forall Δ, derivable Σ (j_ctx (Δ ++ reflexivity_shape_context H)) ->
    derivable Σ (j_ty (Δ ++ reflexivity_shape_context H) (wk_ty (length Δ) (reflexivity_shape_type H))).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|].
    + destruct (reflexivity_shape_map_base Xs Z g) as (context & kind & args).
      rewrite context, kind. intros _. split; [apply reflexivity_star_context|].
      intros Δ formed. rewrite reflexivity_map_indices_weaken, Nat.add_0_r.
      apply reflexivity_generic_map_formed; [exact formed|]. intros i inside.
      rewrite nth_error_app2 by lia. apply nth_error_repeat. lia.
    + change (derivable Σ (j_ty Γ star) -> derivable Σ (j_ctx []) /\
        forall Δ, derivable Σ (j_ctx (Δ ++ [])) -> derivable Σ (j_ty (Δ ++ []) star)).
      intros _. split; [eapply derive; [apply r_empty|constructor]|].
      intros Δ formed. eapply derive; [apply r_star|now constructor; [exact formed|constructor]].
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_type_add_face, reflexivity_shape_context_add_face, reflexivity_shape_type_add_face.
    intros formed. destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (weaker & _ & _ & gap).
    destruct (IH weaker) as (typed_context & weaken).
    set (D := reflexivity_shape_context (Hom base g fs)) in *.
    set (A := reflexivity_shape_type (Hom base g fs)) in *.
    assert (A_formed : derivable Σ (j_ty D A)).
    { pose proof (weaken [] typed_context) as formed_A.
      change (derivable Σ (j_ty D (ren_ty (fun i => i) A))) in formed_A.
      now rewrite (ren_ty_id A) in formed_A. }
    assert (new_context : derivable Σ (j_ctx (wk_ty 1 A :: A :: D))).
    { apply reflexivity_context_extend. exact (weaken [A] (reflexivity_context_extend _ _ _ A_formed)). }
    split; [exact new_context|]. intros Δ typed.
    change (derivable Σ (j_ty (Δ ++ wk_ty 1 A :: A :: D)
      (cell k g (wk_ty (length Δ) (wk_ty 2 A)) (var (length Δ + 1)) (var (length Δ + 0))))).
    apply reflexivity_cell_formation.
    + rewrite wk_ty_plus. pose proof (weaken (Δ ++ [wk_ty 1 A;A])) as extension.
      rewrite <- app_assoc, length_app in extension. exact (extension typed).
    + replace (wk_ty (length Δ) (wk_ty 2 A)) with (wk_ty (S (length Δ+1)) A)
        by (rewrite wk_ty_plus; f_equal; lia).
      apply variable_derivable; [exact typed|]. rewrite nth_error_app2 by lia.
      replace (length Δ + 1 - length Δ) with 1 by lia. reflexivity.
    + replace (wk_ty (length Δ) (wk_ty 2 A)) with (wk_ty (S (length Δ+0)) (wk_ty 1 A))
        by (rewrite !wk_ty_plus; f_equal; lia).
      apply variable_derivable; [exact typed|]. rewrite nth_error_app2 by lia.
      replace (length Δ + 0 - length Δ) with 0 by lia. reflexivity.
    + apply rename_gap, rename_gap, (reflexivity_shape_gap (Hom base g fs)). exact gap.
Qed.

Local Lemma reflexivity_substitute_outer A p s :
  (wk_ty (length p) A)[^ p ++ s] = A[^ s].
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. intros i.
  change (at_ (p ++ s) (length p + i) = at_ s i).
  unfold at_. rewrite app_nth2 by lia. rewrite length_app.
  replace (length p + i - length p) with i by lia.
  now replace (length p + i - (length p + length s)) with (i - length s) by lia.
Qed.

(* Substituting the original arguments into the template recovers its type. *)
Local Lemma reflexivity_shape_arguments Σ Γ H :
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_args Γ (rev (shape_args H)) (reflexivity_shape_context H)) /\
  (reflexivity_shape_type H)[^ rev (shape_args H)] = ty_of H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|].
    + cbn [ty_of faces base_of base_ty fold_left].
      destruct (reflexivity_shape_map_base Xs Z g) as (context & kind & args).
      rewrite context, kind, args. intros formed. split.
      * replace (S (length Xs)) with (length (rev (Xs ++ [Z]))) by
          (rewrite length_rev, length_app; cbn [length]; lia).
        apply reflexivity_objects_as_arguments; [exact (type_context Σ Γ _ formed)|].
        rewrite rev_app_distr. cbn [rev app].
        pose proof (reflexivity_map_arguments _ _ _ _ formed) as typed.
        constructor; [exact (Forall_inv typed)|]. apply Forall_rev. exact (Forall_inv_tail typed).
      * unfold reflexivity_map_indices. cbn [sub_ty tr_ty tr_tm]. rewrite map_map.
        change (maps (map (at_ (rev (Xs ++ [Z]))) (rev (seq (length [Z]) (length Xs))))
          (at_ (rev (Xs ++ [Z])) 0) = maps Xs Z).
        now rewrite reflexivity_map_input_arguments, rev_app_distr.
    + change (derivable Σ (j_ty Γ star) -> derivable Σ (j_args Γ [] []) /\ star = star).
      intros formed. split; [apply arguments_empty_iff; exact (type_context _ _ _ formed)|reflexivity].
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_type_add_face, reflexivity_shape_context_add_face, reflexivity_shape_type_add_face,
      reflexivity_shape_args_add_face, rev_app_distr.
    cbn [rev app]. intros formed.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base_typed & left_typed & right_typed & _).
    destruct (IH base_typed) as (arguments & result). split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. now rewrite result.
      * change (derivable Σ (j_tm Γ u ((wk_ty (length [t]) (reflexivity_shape_type (Hom base g fs)))
          [^ [t] ++ rev (shape_args (Hom base g fs))]))).
        rewrite reflexivity_substitute_outer, result. exact right_typed.
    + cbn [sub_ty tr_ty tr_tm]. f_equal.
      change ((wk_ty (length [u;t]) (reflexivity_shape_type (Hom base g fs)))
        [^ [u;t] ++ rev (shape_args (Hom base g fs))] = ty_of (Hom base g fs)).
      now rewrite reflexivity_substitute_outer, result.
Qed.

Theorem reflexivity_typing_from_template Σ Γ H u :
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ u (ty_of H)) ->
  side_holds (s_gap Eq (gap_of H) (ty_of H)) ->
  coherent (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0)) ->
  derivable Σ (j_tm Γ (refl H u) (eq_ H u u)).
Proof.
  intros formed typed gap coherence. rewrite reflexivity_template.
  set (Δ := reflexivity_shape_context H).
  set (B := reflexivity_shape_type H).
  set (args := rev (shape_args H)).
  set (result := cell Eq (gap_of H) (wk_ty 1 B) (var 0) (var 0)).
  destruct (reflexivity_shape_arguments _ _ _ formed) as (arguments & result_type).
  destruct (reflexivity_shape_formed _ _ _ formed) as (Δ_formed & weaken).
  fold Δ B args in arguments, result_type, Δ_formed, weaken.
  pose proof (weaken [] Δ_formed) as B_formed.
  change (derivable Σ (j_ty Δ (ren_ty (fun i => i) B))) in B_formed.
  rewrite ren_ty_id in B_formed. pose proof (reflexivity_context_extend _ _ _ B_formed) as context.
  assert (binding : derivable Σ (j_tm (B::Δ) (var 0) (wk_ty 1 B))) by
    (apply variable_derivable; [exact context|reflexivity]).
  assert (instantiate : result[^ u :: args] = eq_ H u u).
  { unfold result, eq_. cbn [sub_ty tr_ty tr_tm]. f_equal.
    change ((wk_ty (length [u]) B)[^ [u] ++ args] = ty_of H).
    now rewrite reflexivity_substitute_outer, result_type. }
  rewrite <- instantiate. apply reflexivity_apply_coherence; [|exact coherence|].
  - apply reflexivity_cell_formation; [|exact binding|exact binding|].
    + exact (weaken [B] context).
    + apply rename_gap, reflexivity_shape_gap. exact gap.
  - apply substitution_iff. split; [exact context|].
    apply arguments_ext_iff. now rewrite result_type.
Qed.

Lemma reflexivity_template_coherence_necessary Σ Γ H u A :
  derivable Σ (j_tm Γ (refl H u) A) ->
  coherent (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0)).
Proof.
  rewrite reflexivity_template. inversion 1 as [? ? row premises]; subst.
  inversion row; subst.
  match goal with computed : rule_tm _ _ _ = _ |- _ =>
    cbn [rule_tm] in computed; injection computed as <- _
  end.
  exact (derivable_side_holds Σ _ (Forall_inv (Forall_inv_tail premises))).
Qed.

Lemma reflexivity_view_at_formed Σ Γ k g B u v :
  derivable Σ (j_ty Γ (cell k g B u v)) ->
  ty_of (set_gap g (view B)) = B.
Proof.
  revert k g u v. induction B as [|Xs Z|k' g' B IH t r]; intros k g u v formed; try reflexivity.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & _ & _ & gap).
  cbn [side_holds] in gap. destruct gap as [_ ->].
  change (ty_of (with_face (set_gap g' (view B)) k' t r) = cell k' g' B t r).
  rewrite reflexivity_type_add_face, (IH k' g' t r base). reflexivity.
Qed.

(* At a formed equality the ambient typing premises follow from formation.
   The remaining condition is coherence of the generic context and result. *)
Theorem refl_at_typed_iff_template Σ Γ g B u v :
  derivable Σ (j_ty Γ (cell Eq g B u v)) ->
  let H := set_gap g (view B) in
  derivable Σ (j_tm Γ (refl_at g B u) (cell Eq g B u u)) <->
  coherent (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq g (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0)).
Proof.
  intros formed H. destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & typed & _ & gap).
  assert (type_match : ty_of H = B) by exact (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
  assert (same : refl_at g B u = refl H u).
  { unfold H. destruct B as [|Xs Z|k h A t r]; try reflexivity.
    destruct gap as [_ <-]. unfold refl_at. cbn [view faces].
    destruct (view A) as [base_shape h fs]. unfold set_gap. cbn [base_of gap_of faces].
    now destruct fs. }
  rewrite same. split.
  - exact (reflexivity_template_coherence_necessary Σ Γ H u _).
  - intros coherence.
    assert (formed_H : derivable Σ (j_ty Γ (ty_of H))) by now rewrite type_match.
    assert (typed_H : derivable Σ (j_tm Γ u (ty_of H))) by now rewrite type_match.
    assert (gap_H : side_holds (s_gap Eq (gap_of H) (ty_of H))) by now rewrite type_match.
    pose proof (reflexivity_typing_from_template _ _ _ _ formed_H typed_H gap_H coherence) as derived.
    unfold eq_ in derived. now rewrite type_match in derived.
Qed.
