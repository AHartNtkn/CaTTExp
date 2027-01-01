(* Formation of the actual filler annotation from its typed comparison. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FullStarChosenArrowVariables FullStarClassifierFormation
  FullStarDeclarations FullStarFillerComparison FullStarFillerPlacement FullStarFillers FullStarSourceRecords
  HigherTransportAnnotationFormation Presupposition RelativeElAtCut RelativePlaceLookup RelativePlacementFrame SourceSubstitution.
Import ListNotations.

Theorem full_star_filler_annotation_context_formed Σ Γ es i v s G chosen f c :
  definitions_ok Σ -> el_of es i = Some (Fam v s G) -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx es ++ Γ in
  Forall (derivable Σ) (families_ok Δ [Fibration (var i) v s G]) ->
  let Θ := sg_ctx chosen ++ Γ in
  let A := full_star_filler_type v s (var i) G 3 (var 2) in
  let T := transport 2 (wk_fam 3 (Fam v s G)) (view A) (var 0) in
  derivable Σ (j_ty Θ A) ->
  derivable Σ (j_tm Θ f (pT T)) -> derivable Σ (j_tm Θ c (ty_at (pS T) f)) ->
  full_star_filler_value v s G (var i) 3 (var 2) (var 1) (var 0) = (f,c) ->
  derivable Σ (j_ctx (sg_ctx (full_star_chosen_filler chosen v s (var i) G) ++ Γ)).
Proof.
  intros checked lookup width entries Δ family Θ A T A_type f_type c_type value.
  destruct (full_star_chosen_arrow_context_extension es i v s G chosen lookup entries) as (D & depth & ctx_shape).
  assert (context_eq : Θ = D ++ Δ) by (unfold Θ, Δ; rewrite ctx_shape, app_assoc; reflexivity).
  pose proof (type_context _ _ _ A_type) as context.
  rewrite context_eq in context.
  pose proof (full_star_family_weakening Σ Δ D (var i) v s G checked width context family) as shifted_family.
  rewrite <- context_eq, depth in shifted_family.
  destruct (FullStarFillerPlacement.chosen_arrow_detached_prefix es i v s G chosen lookup entries)
    as (prefix & entry_shape & size & detached).
  set (X := var i).
  set (F := Fam v s G).
  set (F3 := Fam v s (map (wk 3) G)).
  set (H := gen (wk_sg 3 (full_star_arrows X F))).
  set (Q := gen (wk_sg 3 (full_star_fillers v s X G))).
  set (W := Q 0).
  set (l := thenm W (H 0) (wk 3 X) (Q 1) (H 1)).
  set (r := thenm W (H 0) (wk 3 X) (Q 1) (H 2)).
  set (base := cell To (gap_at s) (mapT W (wk 3 X)) l r).
  set (a := term (pre W (Q 1) (Cel (view (cell To (gap_at s) (maps [H 0] (wk 3 X)) (H 1) (H 2))) (var 2)))).
  assert (width3 : length (map (wk 3) G) = fib_size) by now rewrite length_map.
  pose proof (higher_transport_annotation_context_formed Σ Θ v s (map (wk 3) G) W (wk 3 X)
    l r a (Q 2) f c checked width3 shifted_family A_type f_type c_type) as annotation.
  set (e := record chosen (field A [])).
  set (next := e :: chosen).
  assert (next_el : el_of next (1+(3+i)) = Some (wk_fam 1 F3)).
  { pose proof (el_of_shifted_present (e :: prefix) es i F lookup) as shifted.
    cbn [total] in shifted. rewrite size in shifted.
    unfold next. rewrite entry_shape.
    change (wk_fam 1 F3) with (wk_fam 1 (wk_fam 3 F)).
    rewrite RelativePlacementFrame.wk_fam_add. exact shifted. }
  assert (transported : cell_transport next = transport 2 (wk_fam 1 F3) (view (wk_ty 1 A)) (var 0)).
  { unfold cell_transport. change (declared next) with (wk_ty 1 A,[shortest chosen W],0).
    cbv zeta. unfold target_fam. change (target_of (wk_ty 1 A)) with (1+(3+i)).
    now rewrite next_el. }
  unfold full_star_chosen_filler. cbv beta iota zeta. fold X in value. rewrite value.
  fold X A e next.
  change (derivable Σ (j_ctx (eq_snd_over (cell_transport next)
    (Pair (pT (cell_transport next)) (pS (cell_transport next)) (wk 1 f) (wk 1 c)) ::
    eq_fst (cell_transport next)
    (Pair (pT (cell_transport next)) (pS (cell_transport next)) (wk 1 f) (wk 1 c)) :: A :: Θ))).
  rewrite transported. exact annotation.
Qed.
