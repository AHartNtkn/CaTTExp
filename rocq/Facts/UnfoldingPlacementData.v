(* Readouts of declarations used by the placement grammar. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import PartSourceArity PlacesAmbientSyntax UnfoldingBuilders UnfoldingHom
  UnfoldingPlaceLookups UnfoldingSubstitution UnfoldingTraversal
  UnfoldingValues.
Import ListNotations.

Section Data.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation F' := (unfold_fam h b).
Local Abbreviation H' := (unfold_hom h b).
Hypothesis body_nonvariable : not_var b.

Lemma unfold_family_total F : U (fam_total F) = fam_total (F' F).
Proof. destruct F; apply unfold_part_of || apply unfold_val_total. Qed.

Lemma unfold_family_map F : U (fam_map F) = fam_map (F' F).
Proof. destruct F; apply unfold_part_of || apply unfold_val_map. Qed.

Lemma unfold_target_fam es A : target_fam (Es es) (T A) = F' (target_fam es A).
Proof.
  unfold target_fam. rewrite unfold_target_family_lookup by exact body_nonvariable.
  now destruct (el_of es (target_of A)).
Qed.

Lemma unfold_star_ends F G :
  star_ends (V F) (V G) = let '(F', G') := star_ends F G in (V F', V G').
Proof. unfold star_ends, star_sign. rewrite !unfold_value_sign. destruct (value_sign F) as [[[|] s]|], (value_sign G) as [[[|] s']|]; reflexivity. Qed.

Lemma unfold_star_source F G :
  val_total (fst (star_ends (V F) (V G))) = U (val_total (fst (star_ends F G))).
Proof. rewrite unfold_star_ends. destruct star_ends. symmetry. apply unfold_val_total. Qed.

Lemma unfold_star_target F G :
  val_total (snd (star_ends (V F) (V G))) = U (val_total (snd (star_ends F G))).
Proof. rewrite unfold_star_ends. destruct star_ends. symmetry. apply unfold_val_total. Qed.

Local Lemma unfold_first_input H :
  nth 0 (inputs (H' H)) (var 0) = U (nth 0 (inputs H) (var 0)).
Proof. rewrite unfold_inputs. now destruct (inputs H). Qed.

Local Lemma transport_input_eq_fst P Q :
  inputs (view (eq_fst P Q)) = inputs (view (pT P)).
Proof. unfold inputs, eq_fst. now rewrite eqT_base. Qed.

Local Lemma unfold_transport_inputs n F H t :
  inputs (view (pT (transport n (F' F) (H' H) (U t)))) =
  Args (inputs (view (pT (transport n F H t)))).
Proof.
  induction n as [|n IH] in H, t |- *; [reflexivity|].
  assert (faces_image : rev (faces (H' H)) =
    map (fun '(k,x,y) => (k,U x,U y)) (rev (faces H))).
  { destruct H. symmetry. apply map_rev. }
  cbn [transport]. rewrite faces_image.
  destruct (rev (faces H)) as [|[[k a] c] [|head tail]]; [reflexivity| |].
  - pose proof (unfold_family_total F) as total_image.
    pose proof (unfold_family_map F) as map_image.
    destruct F as [[|] s G|w]; cbn [unfold_fam] in total_image, map_image;
      cbn [unfold_fam map comma_pair pT].
    all: rewrite <- total_image, <- map_image, unfold_first_input, unfold_place_output.
    all: cbn [view inputs base_of unfold_args map]; unfold pull; now rewrite unfold_pull_part.
  - cbn [map pT]. rewrite !transport_input_eq_fst, <- unfold_upto.
    apply IH.
Qed.

Lemma unfold_cell_transport_inputs es :
  inputs (view (pT (cell_transport (Es es)))) =
  Args (inputs (view (pT (cell_transport es)))).
Proof.
  unfold cell_transport. rewrite unfold_declared. destruct (declared es) as [[A rs] o].
  rewrite unfold_target_fam, <- unfold_view, unfold_dim.
  apply (unfold_transport_inputs _ _ _ (var o)).
Qed.

Lemma unfold_cell_transport_records es r :
  Forall (fun X => recorded es X r) (inputs (view (pT (cell_transport es)))) ->
  Forall (fun X => recorded (Es es) X r) (inputs (view (pT (cell_transport (Es es))))).
Proof.
  rewrite unfold_cell_transport_inputs. unfold unfold_args. rewrite Forall_map.
  apply Forall_impl. intros X. apply unfold_recorded.
Qed.

Lemma unfold_field_unprojected es :
  (match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end) ->
  match Es es with field A _ :: es => proj_of es (target_of A) = None | _ => True end.
Proof.
  destruct es as [|e es]; [exact (fun H => H)|]. destruct e; try exact (fun H => H).
  apply unfold_target_projection. exact body_nonvariable.
Qed.

Lemma unfold_declared_value es w X v s G :
  (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
  let '(A, _, _) := declared (Es es) in
    A = maps [val_source (V w)] (var X) /\ el_of (Es es) X = Some (Fam v s (Args G)).
Proof.
  rewrite unfold_declared. destruct (declared es) as [[A rs] o].
  intros [-> family]. split.
  - change (maps [U (val_source w)] (var X) = maps [val_source (V w)] (var X)). now rewrite unfold_val_source.
  - now rewrite unfold_el_of, family.
Qed.

Local Lemma star_boundary_first_cell T S_ bs :
  (exists k g A t u, T = cell k g A t u) ->
  exists k g A t u, fst (star_boundary_types T S_ bs) = cell k g A t u.
Proof.
  revert bs T S_. fix IH 1. intros [|a [|c bs]] T S_ shape; try exact shape.
  cbn [star_boundary_types]. apply IH.
  unfold eq_fst, eqT. do 5 eexists. reflexivity.
Qed.

Local Lemma star_first_type_cell bs A :
  (exists k g B t u, A = cell k g B t u) ->
  exists k g B t u,
    fold_left (fun T ab => eqT T (fst ab) (snd ab)) bs A = cell k g B t u.
Proof.
  induction bs as [|[x y] bs IH] in A |- *; [exact (fun H => H)|].
  intro cell_shape. cbn [fold_left]. apply IH.
  unfold eqT. do 5 eexists. reflexivity.
Qed.

Local Lemma unfold_part_zero_map es e Xs Z :
  part_ty es e 0 = maps Xs Z ->
  part_ty (Es es) (E e) 0 = maps (Args Xs) (U Z).
Proof.
  destruct e as [|B|v s|A r|w|w r|w c inverse r|k F0 G0 r bs|w r|w r|F0 G0 r bs];
    cbn [part_ty unfold_entry]; fold (unfold_tm h b) (unfold_ty h b) (unfold_value h b).
  - discriminate.
  - now intros [= <- <-].
  - destruct es as [|e es]; [discriminate|]; now destruct e.
  - now intros ->.
  - destruct (declared es) as [[A rs] o]. destruct (proj_of es (target_of A)); [destruct p|]; discriminate.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    intros [= <- <-]. unfold wkv. now rewrite unfold_target_fam, <- !unfold_wk_fam,
      <- !unfold_wk_value, <- unfold_family_total, <- unfold_val_total.
  - unfold cell_over. discriminate.
  - unfold star_types. rewrite unfold_star_ends.
    destruct (star_ends F0 G0) as [F G]. destruct bs as [|a [|c bs]]; cbn [map star_boundary_types];
      try (intros [= <- <-]; cbn [unfold_args map]; now rewrite <- !unfold_val_total).
    intro shape. exfalso.
    match type of shape with
    | context [star_boundary_types ?A ?B ?tail] =>
      change (fst (star_boundary_types A B tail) = maps Xs Z) in shape;
      destruct (star_boundary_first_cell A B tail) as (k' & g & T0 & t & u & cell_type)
    end.
    + unfold eq_fst, eqT. do 5 eexists. reflexivity.
    + rewrite cell_type in shape. discriminate.
  - rewrite unfold_declared. destruct (declared es) as [[A rs] o].
    intros [= <- <-]. unfold wkv. now rewrite unfold_target_fam, <- !unfold_wk_fam,
      <- !unfold_wk_value, <- unfold_family_total, <- unfold_val_total.
  - discriminate.
  - unfold star_first_type. rewrite unfold_star_ends.
    destruct (star_ends F0 G0) as [F G]. destruct bs as [|[x y] bs]; cbn [map fold_left fst snd].
    + intros [= <- <-]. cbn [unfold_args map]. now rewrite <- !unfold_val_total.
    + destruct (star_first_type_cell bs (eqT (maps [val_total F] (val_total G)) x y))
        as (k & g & A & t & u & ->); [|discriminate].
      unfold eqT. do 5 eexists. reflexivity.
Qed.

Local Lemma positive_entry_width e : 0 < entry_size e.
Proof.
  destruct e as [| | | | | | |k F G r bs| | |]; cbn [entry_size fib_size]; try lia.
  - unfold fib_size. lia.
  - now destruct k, bs; cbn; lia.
Qed.

Local Lemma unfold_adjacent_part_zero es e :
  nth_error (sg_ctx (e :: es)) (entry_size e - 1) = Some (part_ty es e 0).
Proof.
  assert (positive : 0 < entry_size e) by apply positive_entry_width.
  destruct (entry_size e) as [|n] eqn:size; [lia|].
  cbn [sg_ctx]. rewrite size.
  change (nth_error (map (part_ty es e) (rev (seq 1 n) ++ [0]) ++ sg_ctx es) (S n - 1) =
    Some (part_ty es e 0)).
  rewrite map_app, <- app_assoc, nth_error_app2.
  - rewrite length_map, length_rev, length_seq. now replace (S n - 1 - n) with 0 by lia.
  - rewrite length_map, length_rev, length_seq. lia.
Qed.

Local Lemma signature_prefix_lookup later es i :
  nth_error (sg_ctx (later ++ es)) (total entry_size later + i) = nth_error (sg_ctx es) i.
Proof.
  induction later as [|e later IH]; [reflexivity|].
  cbn [app sg_ctx total]. rewrite nth_error_app2.
  - rewrite length_map, length_rev, length_seq.
    replace (entry_size e + total entry_size later + i - entry_size e)
      with (total entry_size later + i) by lia. exact IH.
  - rewrite length_map, length_rev, length_seq. lia.
Qed.

Lemma unfold_carrier_map_lookup vis i A Xs Z :
  carrier_at vis (S i) ->
  nth_error (sg_ctx vis) i = Some A ->
  wk_ty (S i) A = maps Xs Z ->
  nth_error (sg_ctx (Es vis)) i = Some (T A).
Proof.
  intros located lookup shape. inversion located as [pre post prefix_entries prefix_width]. subst vis.
  assert (nonempty : pre <> []) by now intros ->.
  destruct (exists_last nonempty) as (later & e & ->).
  assert (index : i = total entry_size later + (entry_size e - 1)).
  { rewrite total_entry_size_app in prefix_width. cbn [total] in prefix_width.
    assert (0 < entry_size e) by apply positive_entry_width. lia. }
  rewrite <- app_assoc, index, signature_prefix_lookup in lookup.
  cbn [app] in lookup. rewrite unfold_adjacent_part_zero in lookup.
  injection lookup as <-. destruct (part_ty (carrier :: post) e 0) as [|S_ W|] eqn:root; try discriminate.
  rewrite <- app_assoc, unfold_places_app. change (Es ([e] ++ carrier :: post)) with (E e :: carrier :: Es post).
  rewrite index, <- (unfold_entry_width h b later), <- (unfold_entry_size h b e),
    signature_prefix_lookup, unfold_adjacent_part_zero.
  exact (f_equal (@Some ty) (unfold_part_zero_map _ _ _ _ root)).
Qed.
End Data.
