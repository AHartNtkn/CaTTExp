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
  exact (mirror_reindexed_multimap_reflexivity 0 [var 5; var 4] (var 3) (var 2)
    (Nat.le_0_l _)).
Qed.
