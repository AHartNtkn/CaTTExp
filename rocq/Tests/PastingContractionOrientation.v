(* The in-place raw mirror cannot be used unchanged for higher reflexivity. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import PastingDuality PastingOrientedContractions PastingReflexivityReindexing.
Import ListNotations.

Local Definition generator_context : list ty :=
  tel_ctx [star; star; star;
    maps [var 0; var 1] (var 2);
    maps [var 0; var 1] (var 2);
    cell Eq 0 (maps [var 0; var 1] (var 2)) (var 3) (var 4)].

Local Definition lower_map := maps [var 5; var 4] (var 3).
Local Definition start := State var [0; 1; 2; 3; 4; 5].
Local Definition finish_at g B :=
  State (fun n => sub (fun m =>
    if m =? 1 then var 2 else if m =? 0 then refl_at g B (var 2) else var m)
    (kappa start n)) [2; 3; 4; 5].

Local Lemma original_step : step generator_context start (finish_at 0 lower_map).
Proof.
  apply (step_at generator_context start 0 1 (var 2) 0 lower_map (var 2) (var 1)).
  - now left.
  - now right; left.
  - reflexivity.
  - now left.
  - exists (var 1). reflexivity.
  - intros c [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; cbn [now tyat is_eq]; try contradiction. lia.
  - intros z same. injection same as <-. lia.
Qed.

Local Lemma mirror_step :
  step (map (orient_free_ty Mirror) generator_context) start
    (finish_at 2 (orient_free_ty Mirror lower_map)).
Proof.
  apply (step_at (map (orient_free_ty Mirror) generator_context) start 0 1 (var 2) 2 (orient_free_ty Mirror lower_map) (var 2) (var 1)).
  - now left.
  - now right; left.
  - reflexivity.
  - now left.
  - exists (var 1). reflexivity.
  - intros c [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; cbn [now tyat is_eq]; try contradiction. lia.
  - intros z same. injection same as <-. lia.
Qed.

Example mirror_in_place_does_not_preserve_selected_reflexivity :
  step generator_context start (finish_at 0 lower_map) /\
  step (map (orient_free_ty Mirror) generator_context) start
    (finish_at 2 (orient_free_ty Mirror lower_map)) /\
  orient_free_tm Mirror (kappa (finish_at 0 lower_map) 0) <>
  kappa (finish_at 2 (orient_free_ty Mirror lower_map)) 0.
Proof. split; [apply original_step|]. split; [apply mirror_step|]. vm_compute. discriminate. Qed.

Example mirror_reindexed_preserves_selected_reflexivity :
  orient_reindexed_tm Mirror (kappa (finish_at 0 lower_map) 0) =
  kappa (finish_at 2 (orient_free_ty Mirror lower_map)) 0.
Proof.
  exact (orient_reindexed_reflexivity Mirror 0 lower_map (var 2)
    (fun _ => eq_refl) (fun _ _ => Nat.le_0_l _)).
Qed.

Local Lemma original_contraction : ct generator_context (finish_at 0 lower_map).
Proof.
  split.
  - split.
    + eapply steps_one; [exact original_step|constructor].
    + intros c [<-|[<-|[<-|[<-|[]]]]]; vm_compute; tauto.
  - exists (Vertex (Glob 2 []) 0 3 [Edge 5; Edge 4]). split.
    + constructor.
      * reflexivity.
      * cbn. lia.
      * constructor; [reflexivity|constructor].
      * repeat constructor.
    + cbn. transitivity [2; 3; 5; 4].
      * apply perm_swap.
      * apply perm_skip, perm_skip, perm_swap.
Qed.

Example mirror_reindexed_contracts_the_multimap_equality :
  exists st',
    ct (map (orient_reindexed_ty Mirror) generator_context) st' /\
    reindexed_contraction_state Mirror (finish_at 0 lower_map) st'.
Proof.
  apply orient_reindexed_contraction_pasting; [| |exact original_contraction].
  - vm_compute. repeat constructor.
  - vm_compute. repeat constructor.
Qed.

(* Removing an equality between two directed cells also keeps an actual
   pasting witness. It exercises the indexed lower-face pairs. *)
Local Definition directed_cell_context : list ty :=
  let A := maps [] (var 0) in
  let B := cell To 0 A (var 1) (var 2) in
  tel_ctx [star; A; A; B; B; cell Eq 0 B (var 3) (var 4)].

Local Definition directed_cell_base :=
  cell To 0 (maps [] (var 5)) (var 4) (var 3).

Local Lemma directed_cell_step : step directed_cell_context start (finish_at 0 directed_cell_base).
Proof.
  apply (step_at directed_cell_context start 0 1 (var 2) 0 directed_cell_base (var 2) (var 1)).
  - now left.
  - now right; left.
  - reflexivity.
  - now left.
  - exists (var 1). reflexivity.
  - intros c [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; cbn [now tyat is_eq]; try contradiction. lia.
  - intros z same. injection same as <-. lia.
Qed.

Local Lemma directed_cell_contraction : ct directed_cell_context (finish_at 0 directed_cell_base).
Proof.
  split.
  - split.
    + eapply steps_one; [exact directed_cell_step|constructor].
    + intros c [<-|[<-|[<-|[<-|[]]]]]; vm_compute; tauto.
  - exists (Vertex (Glob 4 [(Glob 2 [], 3)]) 0 5 []). split.
    + constructor; [reflexivity|cbn; lia| |constructor].
      constructor; [reflexivity|]. constructor.
      * constructor; [reflexivity|constructor].
      * reflexivity.
      * constructor.
    + cbn.
      transitivity [4; 2; 3; 5].
      * symmetry. change (Permutation ([4; 2; 3] ++ [5]) (5 :: [4; 2; 3])).
        symmetry. apply Permutation_cons_append.
      * transitivity [2; 4; 3; 5]; [apply perm_swap|].
        apply perm_skip, perm_swap.
Qed.

Example reindexed_contraction_transports_a_directed_cell_equality sym :
  exists st',
    ct (map (orient_reindexed_ty sym) directed_cell_context) st' /\
    reindexed_contraction_state sym (finish_at 0 directed_cell_base) st'.
Proof.
  apply orient_reindexed_contraction_pasting; [| |exact directed_cell_contraction].
  - vm_compute. repeat constructor.
  - vm_compute. repeat constructor.
Qed.

Local Definition two_dimensional_base :=
  cell To 2 (cell To 2 (maps [var 8; var 7] (var 6)) (var 5) (var 4)) (var 3) (var 2).

Local Definition reflected_two_dimensional_base :=
  cell To 0 (cell To 0 (maps [var 7; var 8] (var 6)) (var 5) (var 4)) (var 2) (var 3).

Example mirror_nonnullary_reflexivity_reverses_inputs_and_swaps_even_faces :
  let reflected := orient_reindexed_tm Mirror (refl_at 2 two_dimensional_base (var 0)) in
  reflected = refl_at 0 reflected_two_dimensional_base (var 0) /\
  match reflected with
  | coh _ _ args => args = [var 0; var 3; var 2; var 4; var 5; var 6; var 8; var 7]
  | _ => False
  end.
Proof.
  cbv zeta. split.
  - exact (orient_reindexed_reflexivity Mirror 2 two_dimensional_base (var 0)
      (fun _ => eq_refl) (fun _ _ => Nat.le_refl _)).
  - vm_compute. reflexivity.
Qed.
