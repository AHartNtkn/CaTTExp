(* Opaque unfolding on computed signature morphisms and lift rows. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import CheckedRegistryHeadBounds NamedHeadBounds SelfPullSubstitution
  UnfoldingBuilders UnfoldingCell UnfoldingContractionRows UnfoldingFibration UnfoldingHeadBounds
  UnfoldingHom UnfoldingPlaceLookups UnfoldingPlacementData UnfoldingSignature UnfoldingSourceMaps
  UnfoldingSubstitution UnfoldingTraversal UnfoldingValues.
Import ListNotations.

(* The self-pullback witness is a fixed template instantiated at its arguments. *)

Section SelfPull.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Definition self_pull_template := self_pull (var 0) (var 1) (var 2).

Theorem unfold_self_pull E X p :
  (U (fst (self_pull E X p)), U (snd (self_pull E X p))) = self_pull (U E) (U X) (U p).
Proof.
  pose proof (self_pull_pair_substitution (at_ [E; X; p]) (var 0) (var 1) (var 2)) as instantiate.
  change (((fst self_pull_template)[! [E; X; p]], (snd self_pull_template)[! [E; X; p]]) =
    self_pull E X p) in instantiate.
  rewrite <- instantiate.
  change ((U ((fst self_pull_template)[! [E; X; p]]), U ((snd self_pull_template)[! [E; X; p]])) =
    self_pull (U E) (U X) (U p)).
  rewrite !unfold_instantiate_tm.
  destruct (bounded_identity_pull_all h (var 0) (var 1) (var 2)
    (bounded_var h 0) (bounded_var h 1) (bounded_var h 2)) as [first second].
  pose proof (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b))) as stable.
  assert (first_fixed : U (fst self_pull_template) = fst self_pull_template) by exact (stable _ first).
  assert (second_fixed : U (snd self_pull_template) = snd self_pull_template) by exact (stable _ second).
  rewrite first_fixed, second_fixed.
  exact (self_pull_pair_substitution (at_ [U E; U X; U p]) (var 0) (var 1) (var 2)).
Qed.
End SelfPull.

(* Unfolding on the identity and morphism contexts computed from a signature. *)

Section Morphisms.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).
Local Abbreviation Src := (unfold_source h b).
Local Abbreviation Atom' := (unfold_atom h b).
Local Abbreviation Pairs := (map (fun xy : tm * tm => (U (fst xy), U (snd xy)))).

Local Lemma unfold_args_skipn n s : Args (skipn n s) = skipn n (Args s).
Proof. unfold unfold_args. symmetry. apply skipn_map. Qed.

Local Lemma unfold_args_nth s i : U (nth i s (var 0)) = nth i (Args s) (var 0).
Proof. unfold unfold_args. symmetry. exact (map_nth U s (var 0) i). Qed.

Local Lemma unfold_el_at es σ :
  el_at (Es es) (Args σ) = let '(X,total_source,p) := el_at es σ in (U X,U total_source,U p).
Proof.
  unfold el_at. rewrite <- !unfold_args_nth. now destruct es as [|e es]; [|destruct e].
Qed.

Local Lemma unfold_first_star_faces bs : first_star_faces (Pairs bs) = Pairs (first_star_faces bs).
Proof.
  revert bs. fix IH 1. intros [|a [|c bs]]; [reflexivity|reflexivity|].
  cbn [map first_star_faces fst snd]. now rewrite IH.
Qed.

Local Lemma unfold_first_part e : E (first_part e) = first_part (E e).
Proof.
  destruct e; try reflexivity.
  cbn [first_part unfold_entry]. now rewrite unfold_first_star_faces.
Qed.

Lemma unfold_cut e j es : Es (cut e j es) = cut (E e) j (Es es).
Proof.
  destruct j as [|[|j]]; try reflexivity.
  change (E (first_part e) :: Es es = first_part (E e) :: Es es).
  now rewrite unfold_first_part.
Qed.

Local Lemma unfold_with_records Xs rs :
  map Src (with_records Xs rs) = with_records (Args Xs) rs.
Proof.
  unfold with_records, unfold_args. induction Xs as [|X Xs IH] in rs |- *;
    destruct rs; cbn [combine map unfold_source]; now rewrite ?IH.
Qed.

Local Lemma unfold_wk_list j Xs : Args (map (wk j) Xs) = map (wk j) (Args Xs).
Proof. apply unfold_wks. Qed.

Hypothesis body_nonvariable : not_var b.

Lemma unfold_part_sources es e j : map Src (part_sources es e j) = part_sources (Es es) (E e) j.
Proof.
  destruct e as [|B|v s|A r|w|w r|w c inverse r|k F G r bs|w r|w r|F G r bs];
    cbn [unfold_entry part_sources]; fold (unfold_value h b) (unfold_ty h b).
  - reflexivity.
  - unfold unfold_entries. now rewrite length_map.
  - reflexivity.
  - now rewrite unfold_with_records, <- unfold_view, unfold_inputs.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    now rewrite unfold_with_records, <- unfold_view, unfold_inputs.
  - cbn [map unfold_source]. unfold wkv. now rewrite unfold_wk_value.
  - now rewrite unfold_with_records, unfold_wk_list, unfold_cell_transport_inputs by exact body_nonvariable.
  - cbn [map unfold_source]. unfold wkv. rewrite unfold_wk_value, unfold_star_ends. now destruct star_ends.
  - cbn [map unfold_source]. unfold wkv. now rewrite unfold_wk_value.
  - now rewrite unfold_with_records, unfold_wk_list, unfold_cell_transport_inputs by exact body_nonvariable.
  - cbn [map unfold_source]. unfold wkv. rewrite unfold_wk_value, unfold_star_ends. now destruct star_ends.
Qed.

Local Lemma unfold_swap_one E0 X p :
  U (swap_one E0 X p) = swap_one (U E0) (U X) (U p).
Proof.
  unfold swap_one. rewrite unfold_gencoh. unfold eqm, mapT.
  cbn [unfold_ctx map unfold_args].
  now rewrite unfold_eqT, !unfold_thenm, !unfold_id_ob.
Qed.

Local Lemma unfold_self_pull_first W X p :
  U (fst (self_pull W X p)) = fst (self_pull (U W) (U X) (U p)).
Proof. exact (f_equal fst (unfold_self_pull h b W X p)). Qed.

Lemma unfold_comp_ty d es e j σ τ hs ones :
  T (comp_ty d es e j σ τ hs ones) = comp_ty d (Es es) (E e) j (Args σ) (Args τ) (Args hs) (Args ones).
Proof.
  destruct e.
  all: try lazymatch goal with
    | |- T (comp_ty ?d0 ?es0 ?e ?j0 ?σ0 ?τ0 ?hs0 ?ones0) = _ =>
      let k := constr:(entry_size e - j0) in
      let e' := constr:(E e) in
      let k' := constr:(entry_size e' - j0) in
      change (T (comp_at self_pull d0 (cut e j0 es0) (Atom (part_ty es0 e j0) (part_sources es0 e j0))
        (skipn k σ0) (skipn k τ0) hs0 ones0 (nth (k - 1) σ0 (var 0)) (nth (k - 1) τ0 (var 0))) =
        comp_at self_pull d0 (cut e' j0 (Es es0)) (Atom (part_ty (Es es0) e' j0) (part_sources (Es es0) e' j0))
          (skipn k' (Args σ0)) (skipn k' (Args τ0)) (Args hs0) (Args ones0)
          (nth (k' - 1) (Args σ0) (var 0)) (nth (k' - 1) (Args τ0) (var 0)));
      rewrite (unfold_comp_at h b self_pull body_nonvariable unfold_self_pull_first),
        unfold_cut, unfold_entry_size, <- !unfold_args_skipn, <- !unfold_args_nth;
      unfold unfold_atom; cbn [atom_ty sources]; now rewrite unfold_part_ty, unfold_part_sources
    end.
  - change (T (maps [nth 0 σ (var 0)] (nth 0 τ (var 0))) =
      maps [nth 0 (Args σ) (var 0)] (nth 0 (Args τ) (var 0))).
    now rewrite <- !unfold_args_nth.
  - cbv beta iota zeta delta [comp_ty unfold_entry]. rewrite !unfold_el_at.
    destruct (el_at es σ) as [[X total_source] p], (el_at es τ) as [[X' total_target] p'].
    assert (marker : match Es es with proj _ :: _ => 1 | _ => 0 end =
      match es with proj _ :: _ => 1 | _ => 0 end) by now destruct es as [|e es]; [|destruct e].
    rewrite marker, <- !unfold_args_nth.
    destruct j as [|[|[|j]]]; [reflexivity| | |].
    + rewrite unfold_eqT, !unfold_thenm. reflexivity.
    + now rewrite unfold_Inv1, unfold_pull.
    + now rewrite unfold_Inv2, unfold_into_pull, unfold_pull.
Qed.

Lemma unfold_one_comp d es e j σ ones :
  U (one_comp d es e j σ ones) = one_comp d (Es es) (E e) j (Args σ) (Args ones).
Proof.
  destruct e.
  all: try lazymatch goal with
    | |- U (one_comp ?d0 ?es0 ?e ?j0 ?σ0 ?ones0) = _ =>
      let k := constr:(entry_size e - j0) in
      let e' := constr:(E e) in
      let k' := constr:(entry_size e' - j0) in
      change (U (one_at self_pull d0 (cut e j0 es0) (Atom (part_ty es0 e j0) (part_sources es0 e j0))
        (skipn k σ0) ones0 (nth (k - 1) σ0 (var 0))) =
        one_at self_pull d0 (cut e' j0 (Es es0)) (Atom (part_ty (Es es0) e' j0) (part_sources (Es es0) e' j0))
          (skipn k' (Args σ0)) (Args ones0) (nth (k' - 1) (Args σ0) (var 0)));
      rewrite (unfold_one_at h b self_pull body_nonvariable unfold_self_pull_first),
        unfold_cut, unfold_entry_size, <- !unfold_args_skipn, <- !unfold_args_nth;
      unfold unfold_atom; cbn [atom_ty sources]; now rewrite unfold_part_ty, unfold_part_sources
    end.
  - change (U (id_ob (nth 0 σ (var 0))) = id_ob (nth 0 (Args σ) (var 0))).
    rewrite <- unfold_args_nth. apply unfold_id_ob.
  - cbv beta iota zeta delta [one_comp unfold_entry]. rewrite unfold_el_at.
    destruct (el_at es σ) as [[X total_source] p].
    destruct j as [|[|[|j]]].
    + apply unfold_id_ob.
    + apply unfold_swap_one.
    + exact (f_equal fst (unfold_self_pull h b total_source X p)).
    + exact (f_equal snd (unfold_self_pull h b total_source X p)).
Qed.

Lemma unfold_one_mor d es σ :
  Args (one_mor d es σ) = one_mor d (Es es) (Args σ).
Proof.
  induction es as [|e es IH] in σ |- *; [reflexivity|].
  change (Args (fold_left (fun acc j => one_comp d es e j σ acc :: acc) (seq 0 (mor_size e))
    (one_mor d es (skipn (entry_size e) σ))) =
    fold_left (fun acc j => one_comp d (Es es) (E e) j (Args σ) acc :: acc) (seq 0 (mor_size (E e)))
      (one_mor d (Es es) (skipn (entry_size (E e)) (Args σ)))).
  rewrite unfold_mor_size, unfold_entry_size, <- unfold_args_skipn, <- IH.
  generalize (one_mor d es (skipn (entry_size e) σ)) as acc.
  induction (seq 0 (mor_size e)) as [|j js step]; intros acc; [reflexivity|].
  cbn [fold_left]. rewrite step.
  change (Args (one_comp d es e j σ acc :: acc)) with (U (one_comp d es e j σ acc) :: Args acc).
  now rewrite unfold_one_comp.
Qed.

Lemma unfold_mor_ty d es i σ τ hs ones :
  T (mor_ty d es i σ τ hs ones) = mor_ty d (Es es) i (Args σ) (Args τ) (Args hs) (Args ones).
Proof.
  induction es as [|e es IH] in σ, τ, ones |- *; [reflexivity|].
  change (T (mor_ty d (e :: es) i σ τ hs ones) =
    mor_ty d (E e :: Es es) i (Args σ) (Args τ) (Args hs) (Args ones)).
  cbn [mor_ty]. rewrite unfold_morphism_width, unfold_mor_size, unfold_entry_size, <- !unfold_args_skipn.
  destruct (total mor_size es <=? i); [apply unfold_comp_ty|apply IH].
Qed.

Lemma unfold_mor_ctx P σ τ ones :
  Ctx (mor_ctx P σ τ ones) = mor_ctx (Sg' P) (Args σ) (Args τ) (Args ones).
Proof.
  unfold mor_ctx, unfold_ctx. rewrite unfold_sg_mor, map_map. apply map_ext. intros i.
  rewrite unfold_mor_ty, !unfold_wk_list, unfold_vs.
  destruct P as [d es]. change (Es (entries (wk_sg i (Sg d es)))) with
    (entries (Sg' (wk_sg i (Sg d es)))).
  now rewrite unfold_wk_sg.
Qed.
End Morphisms.

(* The lift and morphism contraction rows under opaque unfolding. *)

Section Rows.
Context (h : nat) (b : tm).
Hypothesis body_nonvariable : not_var b.
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

Lemma unfold_lft_row Σ Σ' Γ P s i A ps :
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  rule_tm Σ' (Ctx Γ) (U (lft P s i)) = Some (map J' ps, T A).
Proof.
  change (U (lft P s i)) with (lft (Sg' P) (Args s) i).
  cbn [rule_tm]. rewrite unfold_sg_mor.
  destruct (i <? sg_mor P); [|discriminate].
  replace (dir_of (Sg' P)) with (dir_of P) by now destruct P.
  replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  destruct (dir_of P).
  all: intros [= <- <-]; rewrite unfold_sg_ok by exact body_nonvariable.
  all: cbn [map unfold_judgment unfold_side]; rewrite ?map_app; cbn [map unfold_judgment].
  all: rewrite unfold_mor_ty, unfold_one_mor, unfold_lifts, !unfold_gens, unfold_sg_ctx by exact body_nonvariable.
  all: reflexivity.
Qed.

Lemma unfold_lift_contraction Γ P s :
  contraction_computation_unfolds h b Γ (eLift P s).
Proof.
  unfold contraction_computation_unfolds. intros K computes.
  destruct (dir_of P) eqn:direction.
  all: unfold contracts_to in computes; rewrite direction in computes; cbn beta iota zeta in computes.
  all: destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:arguments; [|discriminate].
  all: injection computes as <-.
  all: change (unfold_tel h b (eLift P s)) with (eLift (Sg' P) (Args s)).
  all: unfold contracts_to;
    replace (dir_of (Sg' P)) with (dir_of P) by now destruct P;
    rewrite direction; cbn beta iota zeta.
  all: replace (sg_ctx (entries (Sg' P))) with (Ctx (sg_ctx (entries P))) by
    (destruct P; now apply unfold_sg_ctx).
  all: rewrite unfold_subst_ok, arguments, ?direction; cbn beta iota zeta.
  all: eexists; split; [reflexivity|].
  all: unfold contraction_unfolds; cbn [premises telescope point_ condition].
  all: replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  all: rewrite unfold_sg_ok, unfold_mor_ctx, unfold_one_mor by exact body_nonvariable.
  all: rewrite unfold_lifts, !unfold_gens, unfold_sg_mor.
  all: cbn [map unfold_judgment unfold_side]; rewrite ?map_app; repeat split; reflexivity.
Qed.

Lemma unfold_mor_contraction Γ P s :
  contraction_computation_unfolds h b Γ (eMor P s).
Proof.
  unfold contraction_computation_unfolds. intros K computes.
  cbn [contracts_to] in computes.
  destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:arguments; [|discriminate].
  injection computes as <-.
  change (unfold_tel h b (eMor P s)) with (eMor (Sg' P) (Args s)).
  cbn [contracts_to].
  assert (ctx_image : sg_ctx (entries (Sg' P)) = Ctx (sg_ctx (entries P))).
  { destruct P. symmetry. now apply unfold_sg_ctx. }
  rewrite ctx_image, unfold_subst_ok, arguments.
  eexists; split; [reflexivity|].
  unfold contraction_unfolds. cbn [premises telescope point_ condition].
  rewrite unfold_sg_ok, unfold_sg_size, <- unfold_wk_sg by exact body_nonvariable.
  replace (dir_of (Sg' P)) with (dir_of P) by now destruct P.
  replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  rewrite <- unfold_one_mor, <- !unfold_wks, <- (unfold_vs h b), <- unfold_mor_ctx by exact body_nonvariable.
  unfold unfold_args, unfold_ctx. cbn [map unfold_judgment unfold_side unfold_natural_data].
  rewrite !map_app. fold (unfold_args h b). rewrite !(unfold_vs h b). repeat split; try reflexivity.
  intros C. unfold unfold_ctx. now rewrite !map_app.
Qed.
End Rows.
