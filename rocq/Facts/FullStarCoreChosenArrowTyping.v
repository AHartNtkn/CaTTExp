(* The ordinary Core comparison of d at the displayed projected endpoints (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping EqualityTelescopeFormation FibrationUnaryWhiskering
  FullStarCoreProduct FullStarCoreProductTyping FullStarCoreBoundaries FullStarClassifierFormation FullStarChosenArrowFormation LastCommaCovariance Presupposition ProductProjectionTyping
  RelativeElAtCut RelativePlaceLookup RenamingSound ResidualFormation SourceMap SourceSubstitution TypedRenaming.
Import ListNotations.

Local Lemma unary_arrow_formed Σ Γ s W X a b :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_ty Γ (arrv Cocart s W X a b)).
Proof.
  intros W_type X_type a_type b_type. apply reflexivity_cell_formation; try assumption.
  - apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_type)|].
    split; [exact X_type|now constructor].
  - cbn. split; [intros _; constructor|destruct s; cbn; lia].
Qed.

Lemma core_directed_annotation_context Σ Γ s W X C a b p q g o :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ p (mapT X C)) -> derivable Σ (j_tm Γ q (mapT W C)) ->
  let aC := thenm W X C a p in let bC := thenm W X C b p in
  derivable Σ (j_tm Γ g (arrv Cocart s W C aC bC)) ->
  derivable Σ (j_tm Γ o (eqm W C aC q)) ->
  let A := arrv Cocart s W X a b in let posted := followed A C p in
  let value := based (hom_of posted) (wk 1 g) (wk 1 q) (wk 1 o) in
  let B := eqT (ty_of (hom_of posted)) (term posted) value in
  derivable Σ (j_ctx (B :: A :: Γ)).
Proof.
  intros checked W_type C_type X_type a_type b_type p_type q_type aC bC g_type o_type A posted value B.
  assert (A_type : derivable Σ (j_ty Γ A)) by now apply unary_arrow_formed.
  pose proof (reflexivity_context_extend Σ Γ A A_type) as frame.
  pose proof (variable_derivable Σ _ 0 A frame eq_refl) as d_type.
  pose proof (fun t T h => weaken_typed_term_aligned Σ Γ [A] t T checked frame h) as shift.
  pose proof (shift _ _ C_type) as C'.
  pose proof (shift _ _ X_type) as X'.
  pose proof (shift _ _ W_type) as W'.
  pose proof (shift _ _ p_type) as p'.
  pose proof (shift _ _ a_type) as a'.
  pose proof (shift _ _ b_type) as b'.
  pose proof (shift _ _ q_type) as q'.
  pose proof (shift _ _ g_type) as g'.
  pose proof (shift _ _ o_type) as o'.
  change (derivable Σ (j_tm (A :: Γ) (var 0)
    (arrv Cocart s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b)))) in d_type.
  pose proof (post_lift_cell_typed Σ (A :: Γ) Cocart s _ _ _ _ _ _ _
    checked W' X' C' a' b' d_type p') as post_type.
  set (aC' := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 p)).
  set (bC' := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 b) (wk 1 p)).
  set (T := arrv Cocart s (wk 1 W) (wk 1 C) aC' bC').
  assert (aC'_type : derivable Σ (j_tm (A :: Γ) aC' (mapT (wk 1 W) (wk 1 C)))) by now apply thenm_typed.
  assert (bC'_type : derivable Σ (j_tm (A :: Γ) bC' (mapT (wk 1 W) (wk 1 C)))) by now apply thenm_typed.
  assert (T_type : derivable Σ (j_ty (A :: Γ) T)) by now apply unary_arrow_formed.
  assert (post_shape : hom_of posted = view T).
  { unfold posted, A, T, aC', bC'. apply FullStarCoreBoundaries.unary_followed_hom. }
  assert (value_type : derivable Σ (j_tm (A :: Γ) value T)).
  { unfold value. rewrite post_shape.
    exact (core_unary_based_typed Σ _ s _ _ _ _ _ _ _ W' C' aC'_type bC'_type g' q' o'). }
  assert (post_term : term posted =
    post_lift_cell Cocart s (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 b) (var 0) (wk 1 p)).
  { reflexivity. }
  unfold B. rewrite post_shape, post_term.
  assert (base : ty_of (view T) = T) by (now destruct s). rewrite base.
  exact (reflexivity_context_extend _ _ _
    (equality_type_formation_at_last_gap _ _ _ _ _ T_type post_type value_type)).
Qed.

Theorem full_star_core_arrow_comparison_context Σ Γ C X p v s G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [X] C)) ->
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  let A := arrv Cocart s (H 0) X (H 2) (H 4) in
  let posted := followed A C p in
  let B := eqT (ty_of (hom_of posted)) (term posted) (full_star_core_arrow_over C X p s H) in
  derivable Σ (j_tm Γ (H 0) star) ->
  derivable Σ (j_ctx (B :: A :: Γ)).
Proof.
  intros checked C_type X_type p_type H A posted B H_type.
  destruct (full_star_core_arrows_base_generators Σ Γ C X p v s G H_type)
    as (q_type & a_type & b_type & oa_type & ob_type).
  pose proof (thenm_typed _ _ _ _ _ _ _ H_type X_type C_type a_type p_type) as aC_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ H_type X_type C_type b_type p_type) as bC_type.
  pose proof (full_star_core_arrow_typed Σ Γ s _ _ _ _ _ _ _
    H_type C_type aC_type bC_type q_type oa_type ob_type) as g_type.
  exact (core_directed_annotation_context Σ Γ s _ _ _ _ _ _ _ _ _
    checked H_type C_type X_type a_type b_type p_type q_type g_type oa_type).
Qed.

Local Lemma projection_lookup_after_prefix before es i p C :
  proj_of es i = Some (p,C) ->
  proj_of (before ++ es) (total entry_size before+i) =
    Some (wk (total entry_size before) p,wk (total entry_size before) C).
Proof.
  unfold proj_of, locate.
  rewrite RelativePlaceLookup.locate_past_prefix, app_nil_r, (RelativePlaceLookup.locate_accumulated (rev before) es i).
  destruct (locate_ [] es i) as [[[[a e] b] j]|] eqn:location; [|discriminate].
  destruct a as [|d a].
  - destruct e; discriminate.
  - destruct d; try discriminate. destruct e; try discriminate.
    intros [= <- <-]. cbn [app].
    destruct (locate_decomposition _ _ _ _ _ _ _ location) as (_ & _ & offset).
    cbn [total entry_size] in offset.
    replace (total entry_size before + i - 1) with (total entry_size before + (i-1)) by lia.
    change (Some (var (total entry_size before + (i-1)), wk (total entry_size before+i) B) =
      Some (var (total entry_size before+(i-1)), wk (total entry_size before) (wk i B))).
    now rewrite wk_add.
Qed.

Lemma projected_field_context_after_over es A r w p C :
  proj_of (field A r :: es) (target_of (wk_ty 1 A)) = Some (wk 1 p,wk 1 C) ->
  let posted := followed A C p in
  sg_ctx (over w :: field A r :: es) =
  eqT (ty_of (hom_of posted)) (term posted) w :: A :: sg_ctx es.
Proof.
  intros projection posted.
  change ((match proj_of (field A r :: es) (target_of (wk_ty 1 A)) with
    | Some (p',C') =>
      let c := postc (Cel (view (wk_ty 1 A)) (var 0)) C' p' in
      eqT (ty_of (hom_of c)) (term c) w
    | None => star
    end) :: A :: sg_ctx es =
    eqT (ty_of (hom_of posted)) (term posted) w :: A :: sg_ctx es).
  now rewrite projection.
Qed.

Theorem full_star_core_chosen_arrow_context_formed Σ Γ es i p C v s G chosen :
  definitions_ok Σ -> length G = fib_size ->
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  full_star_core_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_tm Δ C star) -> derivable Σ (j_tm Δ (var i) star) ->
  derivable Σ (j_tm Δ p (maps [var i] C)) ->
  Forall (derivable Σ) (families_ok Δ [Fibration (var i) v s G]) ->
  derivable Σ (j_ctx (sg_ctx chosen ++ Γ)).
Proof.
  intros checked width projection lookup selected Δ C_type X_type p_type family.
  set (X := var i).
  set (F := Fam v s G).
  set (P := full_star_core_arrows C X p F).
  set (H := gen P).
  set (A := arrv Cocart s (H 0) X (H 2) (H 4)).
  set (B := eqT (ty_of (hom_of (followed A C p))) (term (followed A C p))
    (full_star_core_arrow_over C X p s H)).
  set (d := record es (field A [])).
  set (od := over (full_star_core_arrow_over C X p s H)).
  set (prefix := od :: d :: es).
  pose proof (full_star_core_arrows_formed Σ Δ C X p v s G checked width C_type X_type p_type family) as H_type.
  pose proof (full_star_core_arrow_comparison_context Σ Δ C X p v s G checked C_type X_type p_type H_type) as frame.
  change (derivable Σ (j_ctx (B :: A :: Δ))) in frame.
  set (D := [B;A]).
  set (Θ := D ++ Δ).
  assert (prefix_shape : sg_ctx prefix ++ Γ = Θ).
  { assert (p_shift := projection_lookup_after_prefix [d] es i p C projection).
    change (proj_of (d :: es) (1+i) = Some (wk 1 p,wk 1 C)) in p_shift.
    exact (f_equal (fun ctx => ctx ++ Γ)
      (projected_field_context_after_over es A [shortest es (H 0)]
        (full_star_core_arrow_over C X p s H) p C p_shift)). }
  pose proof (fun t T h => weaken_typed_term_aligned Σ Δ D t T checked frame h) as shift.
  pose proof (shift _ _ X_type) as X'.
  pose proof (shift _ _ H_type) as H_object.
  pose proof (full_star_family_weakening Σ Δ D X v s G checked width frame family) as F'.
  destruct (full_star_core_arrows_base_generators Σ Δ C X p v s G H_type)
    as (_ & a_type & b_type & _).
  pose proof (shift _ _ a_type) as a'.
  pose proof (shift _ _ b_type) as b'.
  pose proof (variable_derivable Σ Θ 1 A frame eq_refl) as d_type.
  set (G' := map (wk 2) G).
  assert (width' : length G' = fib_size) by (unfold G'; now rewrite length_map).
  set (P' := wk_sg 2 P).
  set (H' := gen P').
  change (derivable Σ (j_tm Θ (H' 0) star)) in H_object.
  change (derivable Σ (j_tm Θ (H' 2) (mapT (H' 0) (wk 2 X)))) in a'.
  change (derivable Σ (j_tm Θ (H' 4) (mapT (H' 0) (wk 2 X)))) in b'.
  change (derivable Σ (j_tm Θ (var 1) (arrv Cocart s (H' 0) (wk 2 X) (H' 2) (H' 4)))) in d_type.
  assert (weakening : P' = full_star_core_arrows (wk 2 C) (wk 2 X) (wk 2 p) (Fam v s G')).
  { apply full_star_core_classifier_weaken. }
  assert (H'_object : derivable Σ (j_tm Θ
    (gen (full_star_core_arrows (wk 2 C) (wk 2 X) (wk 2 p) (Fam v s G')) 0) star)).
  { rewrite <- weakening. exact H_object. }
  pose proof (full_star_core_classifier_value_typed Σ Θ (wk 2 C) (wk 2 X) (wk 2 p) v s G'
    checked width' X' F' H'_object) as value_type.
  cbv zeta in value_type. rewrite <- weakening in value_type. fold H' in value_type.
  pose proof (full_star_core_classifier_value_weaken 2 P X v s G width) as value_shift.
  cbv zeta in value_shift.
  unfold full_star_core_chosen_arrow in selected. rewrite projection, lookup in selected.
  change ((let '(w,c) := full_star_core_classifier_value H X F in
    Some (over_cell (wk 2 w) (wk 2 c) []
      (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) :: prefix)) =
    Some chosen) in selected.
  destruct (full_star_core_classifier_value H X F) as [w c] eqn:observed.
  cbv beta iota in selected. injection selected as <-.
  fold H F in value_shift. rewrite observed in value_shift.
  change ((wk 2 w,wk 2 c) = full_star_core_classifier_value H' (wk 2 X) (Fam v s G')) in value_shift.
  rewrite <- value_shift in value_type.
  set (T := cell_transport prefix).
  set (V := Pair (pT T) (pS T) (wk 2 w) (wk 2 c)).
  change (derivable Σ (j_ctx (eq_snd_over T V :: eq_fst T V :: (sg_ctx prefix ++ Γ)))).
  rewrite prefix_shape.
  assert (transported : T = transport 1 (Fam v s G') (view (wk_ty 2 A)) (var 1)).
  { unfold T, cell_transport.
    change (declared prefix) with (wk_ty 2 A,[shortest es (H 0)],1).
    cbv zeta. unfold target_fam. change (target_of (wk_ty 2 A)) with (2+i).
    exact (f_equal (fun o => transport 1
      (match o with Some F => F | None => no_fam end) (view (wk_ty 2 A)) (var 1))
      (el_of_shifted_present [od;d] es i F lookup)). }
  unfold V. rewrite transported.
  clearbody P.
  destruct v; cbv beta iota zeta in value_type |- *;
    destruct value_type as [w_type c_type].
  - exact (FullStarChosenArrowFormation.full_star_chosen_arrow_comparison_context Σ Θ Cocart s G'
      (wk 2 X) (H' 0) (H' 4) (H' 2) (var 1) (wk 2 w) (wk 2 c)
      checked F' X' H_object b' a' d_type w_type c_type).
  - exact (FullStarChosenArrowFormation.full_star_chosen_arrow_comparison_context Σ Θ Cart s G'
      (wk 2 X) (H' 0) (H' 2) (H' 4) (var 1) (wk 2 w) (wk 2 c)
      checked F' X' H_object a' b' d_type w_type c_type).
Qed.
