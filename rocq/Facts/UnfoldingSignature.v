(* Signature types, fibration premises and generator rows under opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingCell UnfoldingFibration
  UnfoldingHom UnfoldingNaturalData UnfoldingPlaceLookups UnfoldingPlacementData
  UnfoldingSubstitution UnfoldingTransport UnfoldingTraversal UnfoldingValues UnfoldingWhisk.
Import ListNotations.

Section Signature.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation F' := (unfold_fam h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation J' := (unfold_judgment h b).
Local Abbreviation Pairs := (map (fun xy : tm * tm => (U (fst xy), U (snd xy)))).

Lemma unfold_gens P : Args (gens P) = gens (Sg' P).
Proof. unfold gens, unfold_args. now rewrite unfold_sg_size, map_map. Qed.

Lemma unfold_lifts P σ i : Args (lifts P σ i) = lifts (Sg' P) (Args σ) i.
Proof. unfold lifts, unfold_args. now rewrite map_map. Qed.

Local Lemma unfold_nth xs i : U (nth i xs (var 0)) = nth i (Args xs) (var 0).
Proof. unfold unfold_args. symmetry. exact (map_nth U xs (var 0) i). Qed.

Local Lemma unfold_nth_ty As i : T (nth i As star) = nth i (Ctx As) star.
Proof. unfold unfold_ctx. symmetry. exact (map_nth T As star i). Qed.

Lemma unfold_into_pull E0 S X p t W e x α :
  U (into_pull E0 S X p t W e x α) =
  into_pull (U E0) (U S) (U X) (U p) (U t) (U W) (U e) (U x) (U α).
Proof.
  unfold into_pull.
  change (U (lft (pull_sg E0 S X p t) [α; x; e; W] 0)) with
    (lft (Sg' (pull_sg E0 S X p t)) [U α; U x; U e; U W] 0).
  now rewrite unfold_pull_sg.
Qed.

Local Lemma unfold_star_boundary A B bs :
  star_boundary_types (T A) (T B) (Pairs bs) =
  let '(A, B) := star_boundary_types A B bs in (T A, T B).
Proof.
  revert bs A B. fix IH 1. intros [|a [|c bs]] A B; [reflexivity|reflexivity|].
  set (p := Pair A B (fst a) (snd a)).
  set (q := Pair A B (fst c) (snd c)).
  change (star_boundary_types (eq_fst (unfold_pair h b p) (unfold_pair h b q))
    (eq_snd_over (unfold_pair h b p) (unfold_pair h b q)) (Pairs bs) =
    let '(A', B') := star_boundary_types (eq_fst p q) (eq_snd_over p q) bs in (T A', T B')).
  rewrite <- unfold_eq_fst, <- unfold_eq_snd_over.
  apply IH.
Qed.

Local Lemma unfold_star_types F G bs :
  star_types (V F) (V G) (Pairs bs) = let '(A, B) := star_types F G bs in (T A, T B).
Proof.
  unfold star_types. rewrite unfold_star_ends. destruct (star_ends F G) as [L R].
  unfold wkv. rewrite <- !unfold_wk_value, <- !unfold_val_total, <- !unfold_val_map, <- !unfold_val_source.
  set (A := maps [val_total L] (val_total R)).
  set (B := eqT (maps [val_total (wk_value 1 L)] (val_source (wk_value 1 L)))
    (thenm (val_total (wk_value 1 L)) (val_total (wk_value 1 R))
      (val_source (wk_value 1 L)) (var 0) (val_map (wk_value 1 R))) (val_map (wk_value 1 L))).
  rewrite <- (unfold_star_boundary A B).
  unfold A, B. rewrite unfold_eqT, unfold_thenm. reflexivity.
Qed.

Local Lemma unfold_first_star_type F G bs :
  T (star_first_type F G bs) = star_first_type (V F) (V G) (Pairs bs).
Proof.
  unfold star_first_type. rewrite unfold_star_ends. destruct (star_ends F G) as [L R].
  rewrite <- !unfold_val_total.
  change (maps [U (val_total L)] (U (val_total R))) with (T (maps [val_total L] (val_total R))).
  generalize (maps [val_total L] (val_total R)) as A.
  induction bs as [|[x y] bs IH]; intros A; [reflexivity|].
  cbn [map fold_left fst snd]. rewrite <- unfold_eqT. apply IH.
Qed.

Hypothesis body_nonvariable : not_var b.

Lemma unfold_part_ty es e i : T (part_ty es e i) = part_ty (Es es) (E e) i.
Proof.
  destruct e as [|B|v s|A r|w|w r|w c inverse r|k F G r bs|w r|w r|F G r bs];
    cbn [part_ty unfold_entry]; fold (unfold_tm h b) (unfold_ty h b) (unfold_value h b).
  - reflexivity.
  - reflexivity.
  - rewrite unfold_fib_ty. now destruct es as [|e es]; [|destruct e].
  - reflexivity.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    rewrite unfold_target_of, unfold_proj_of by exact body_nonvariable.
    destruct (proj_of es (target_of A)) as [[p B]|]; [|reflexivity].
    rewrite unfold_eqT, unfold_ty_of.
    change (eqT (ty_of (hom_of (C' (postc (Cel (view A) (var o)) B p))))
      (term (C' (postc (Cel (view A) (var o)) B p))) (U w) =
      eqT (ty_of (hom_of (postc (Cel (view (T A)) (var o)) (U B) (U p))))
        (term (postc (Cel (view (T A)) (var o)) (U B) (U p))) (U w)).
    rewrite unfold_postc. unfold unfold_cel. cbn [hom_of term].
    now rewrite unfold_view.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    rewrite unfold_target_of, unfold_target_fam by exact body_nonvariable.
    unfold wkv. rewrite <- unfold_wk_value, <- unfold_wk_fam.
    rewrite <- unfold_val_total, <- unfold_val_source, <- unfold_val_map,
      <- unfold_family_total, <- unfold_family_map.
    destruct i as [|[|[|i]]]; [reflexivity| | |].
    + rewrite unfold_eqT, !unfold_thenm. reflexivity.
    + rewrite unfold_Inv1, unfold_pull. reflexivity.
    + rewrite unfold_Inv2, unfold_pull, unfold_into_pull. reflexivity.
  - unfold cell_over. rewrite <- unfold_cell_transport by exact body_nonvariable.
    destruct i; [apply unfold_eq_fst|apply unfold_eq_snd_over].
  - rewrite unfold_star_types, unfold_star_ends. destruct (star_types F G bs) as [A B].
    destruct (star_ends F G) as [L R]. destruct i as [|[|[|i]]]; [reflexivity|reflexivity| |].
    + now rewrite unfold_Inv1, !unfold_wk, !unfold_val_total.
    + now rewrite unfold_Inv2, !unfold_wk, !unfold_val_total.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    rewrite unfold_target_fam by exact body_nonvariable. unfold wkv.
    rewrite <- unfold_wk_value, <- unfold_wk_fam.
    rewrite <- unfold_val_total, <- unfold_family_total. reflexivity.
  - rewrite <- unfold_cell_transport by exact body_nonvariable. apply unfold_eqT.
  - apply unfold_first_star_type.
Qed.

Lemma unfold_sg_ctx es : Ctx (sg_ctx es) = sg_ctx (Es es).
Proof.
  induction es as [|e es IH]; [reflexivity|].
  change (Ctx (map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es) =
    map (part_ty (Es es) (E e)) (rev (seq 0 (entry_size (E e)))) ++ sg_ctx (Es es)).
  unfold unfold_ctx in *. rewrite map_app, IH, unfold_entry_size, map_map.
  f_equal. apply map_ext, unfold_part_ty.
Qed.

Lemma unfold_entry_families e :
  entry_families (E e) = map (unfold_fibration h b) (entry_families e).
Proof.
  destruct e; cbn [unfold_entry entry_families]; fold (unfold_value h b);
    now rewrite ?map_app, ?unfold_value_families.
Qed.

Local Definition unfold_value_map_data (m : tm * tm * tm) :=
  let '(P, Q, f) := m in (U P, U Q, U f).

Lemma unfold_value_map es w c : unfold_value_map_data (value_map es w c) = value_map (Es es) (U w) (U c).
Proof.
  unfold value_map. rewrite unfold_declared. destruct (declared es) as [[A rs] o].
  rewrite unfold_target_fam by exact body_nonvariable.
  rewrite <- unfold_view. rewrite unfold_place_output, unfold_inputs, <- unfold_nth.
  set (F := target_fam es A). set (H := view A).
  pose proof (unfold_family_total h b F) as total_image.
  pose proof (unfold_family_map h b F) as map_image.
  destruct F as [[|] s G|v]; cbn [unfold_fam] in total_image, map_image;
    cbn beta iota zeta delta [unfold_fam unfold_value_map_data].
  all: rewrite <- total_image, <- map_image.
  all: rewrite unfold_pull_part, unfold_pull, unfold_into_pull, ?unfold_pull_part, ?unfold_src, ?unfold_tgt.
  all: reflexivity.
Qed.

Lemma unfold_inverse_ok Γ es e : inverse_ok (Ctx Γ) (Es es) (E e) = map J' (inverse_ok Γ es e).
Proof.
  destruct e as [| | | | | |w c inverse r| | | |]; try reflexivity.
  destruct inverse as [|i2 [|i1 [|i3 inverse]]]; try reflexivity.
  change ((let '(P, Q, m) := value_map (Es es) (U w) (U c) in
    [j_tm (Ctx Γ) (U i1) (Inv1 P Q); j_tm (Ctx Γ) (U i2) (Inv2 P Q m (U i1))]) =
    map J' (inverse_ok Γ es (over_cell w c [i2; i1] r))).
  rewrite <- unfold_value_map. unfold inverse_ok.
  destruct (value_map es w c) as [[P Q] m].
  cbn [unfold_value_map_data map unfold_judgment].
  now rewrite unfold_Inv1, unfold_Inv2.
Qed.

Lemma unfold_entry_premises Γ es : entry_premises (Ctx Γ) (Es es) = map J' (entry_premises Γ es).
Proof.
  induction es as [|e es IH]; [reflexivity|].
  change (families_ok (sg_ctx (Es es) ++ Ctx Γ) (entry_families (E e)) ++
    inverse_ok (sg_ctx (Es es) ++ Ctx Γ) (Es es) (E e) ++ entry_premises (Ctx Γ) (Es es) =
    map J' (entry_premises Γ (e :: es))).
  rewrite unfold_entry_families, <- unfold_sg_ctx.
  change (Ctx (sg_ctx es) ++ Ctx Γ) with (map T (sg_ctx es) ++ map T Γ).
  rewrite <- map_app. fold (unfold_ctx h b (sg_ctx es ++ Γ)).
  cbn [entry_premises].
  now rewrite unfold_families_ok, unfold_inverse_ok, IH, !map_app.
Qed.

Lemma unfold_sg_ok Γ P : sg_ok (Ctx Γ) (Sg' P) = map J' (sg_ok Γ P).
Proof.
  destruct P as [d es]. unfold sg_ok.
  change (j_ctx (sg_ctx (Es es) ++ Ctx Γ) :: entry_premises (Ctx Γ) (Es es) =
    j_ctx (Ctx (sg_ctx es ++ Γ)) :: map J' (entry_premises Γ es)).
  rewrite <- unfold_sg_ctx, unfold_entry_premises. unfold unfold_ctx. now rewrite map_app.
Qed.

Lemma unfold_gen_row Σ Σ' Γ P i A ps :
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  rule_tm Σ' (Ctx Γ) (U (gen P i)) = Some (map J' ps, T A).
Proof.
  change (U (gen P i)) with (gen (Sg' P) i).
  cbn [rule_tm].
  destruct (i <? sg_size P) eqn:inside; [|discriminate].
  intros [= <- <-]. rewrite unfold_sg_size, inside, unfold_sg_ok, unfold_instantiate_ty.
  rewrite unfold_nth_ty. destruct P as [d es].
  change (Ctx (sg_ctx es)) with (Ctx (sg_ctx (entries (Sg d es)))).
  rewrite unfold_sg_ctx. unfold unfold_args. rewrite map_map. reflexivity.
Qed.
Lemma unfold_subst_ok Γ s Δ :
  subst_ok (Ctx Γ) (Args s) (Ctx Δ) = option_map (map J') (subst_ok Γ s Δ).
Proof.
  induction s as [|t s IH] in Δ |- *; destruct Δ as [|A Δ]; try reflexivity.
  change (option_map (cons (j_tm (Ctx Γ) (U t) ((T A)[^ Args s])))
    (subst_ok (Ctx Γ) (Args s) (Ctx Δ)) =
    option_map (map J') (subst_ok Γ (t :: s) (A :: Δ))).
  rewrite IH. cbn [subst_ok]. destruct (subst_ok Γ s Δ); [|reflexivity].
  cbn [option_map map unfold_judgment]. now rewrite unfold_instantiate_ty.
Qed.
End Signature.
