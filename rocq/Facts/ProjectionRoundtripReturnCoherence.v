(* Read a projected left return through the forward restricted comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition ProductProjectionTyping
  PullbackConeComparison RoundtripReadback SelfPullCellCoherences SelfPullProjectionCoherences
  SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryPathAlgebra
  UnaryWhiskPathCongruence WhiskeredReturnPostcomposition.

Local Definition post W X Y a b p h := term (postc (Cel (Hm W X a b) h) Y p).
Local Opaque thenm postc pre glue reverse_map_equality.
Section Return.
Context (A B C D f g p q F G first second l desired alignment : tm).
Local Definition qG := thenm B D C q G.
Local Definition FG := thenm C D C F G.
Local Definition I := id_ob C.
Local Definition start := thenm A A C (thenm A B A f g) p.
Local Definition middle := thenm A B C f (thenm B A C g p).
Local Definition x0 := thenm A B C f qG.
Local Definition x1 := thenm A D C (thenm A B D f q) G.
Local Definition x2 := thenm A D C (thenm A C D p F) G.
Local Definition x3 := thenm A C C p FG.
Local Definition x4 := thenm A C C p I.
Local Definition left_return := projection_roundtrip A B C D f g p q F G first second l.
Local Definition chain := cylinder_endpoint_chain A C.
Local Definition post_forward m n h := post A C D m n F h.
Local Definition prefix_first := chain start middle x0
  (assoc3 A B A C f g p) (wh A B C f (thenm B A C g p) qG second).
Local Definition prefix_second := chain x0 x2 x3
  (chain x0 x1 x2 (RoundtripReadback.step01 A B C D f q G)
    (RoundtripReadback.step12 A B C D f p q F G first))
  (assoc3 A C D C p F G).
Local Definition head := chain start x0 x3 prefix_first prefix_second.
Local Definition tail := chain x3 x4 p (wh A C C p FG I l) (unit_r A C p).
Local Definition regrouped := chain start x3 p head tail.
Local Definition regroup := unary_path_associativity_reverse A C start x0 x3 p prefix_first prefix_second tail.
Local Definition left_map := thenm A C D start F.
Local Definition right_map := thenm A C D p F.
Local Definition posted := post_forward start p left_return.
Local Definition posted_regrouped := post_forward start p regrouped.
Local Definition normalized :=
  whiskered_return_postcomposition_route A C C D p F FG I start p head l (unit_r A C p).
Local Definition x3_F := thenm A C D x3 F.
Local Definition x4_F := thenm A C D x4 F.
Local Definition middle_start := thenm A C D p (thenm C C D FG F).
Local Definition middle_finish := thenm A C D p (thenm C C D I F).
Local Definition normalized_head := cylinder_endpoint_chain A D left_map x3_F middle_start
  (post_forward start x3 head) (assoc3 A C C D p FG F).
Local Definition normalized_tail := cylinder_endpoint_chain A D middle_finish x4_F right_map
  (reverse_map_equality A D x4_F middle_finish (assoc3 A C C D p I F)) (post_forward x4 p (unit_r A C p)).
Local Definition posted_l := post C C D FG I F l.
Local Definition whisked_l := wh A C D p (thenm C C D FG F) (thenm C C D I F) posted_l.
Local Definition whisked_desired := wh A C D p (thenm C C D FG F) (thenm C C D I F) desired.
Local Definition middle_change :=
  unary_pre_path_congruence A C D (thenm C C D FG F) (thenm C C D I F) p posted_l desired alignment.
Local Definition changed_tail := cylinder_endpoint_chain A D middle_start middle_finish right_map whisked_desired normalized_tail.
Local Definition original_tail := cylinder_endpoint_chain A D middle_start middle_finish right_map whisked_l normalized_tail.

Definition projection_roundtrip_normalized_post :=
  cylinder_endpoint_chain A D left_map middle_start right_map normalized_head changed_tail.
Definition projection_roundtrip_normalized_post_coherence :=
  PullbackConeComparison.square_chain A D left_map right_map posted posted_regrouped projection_roundtrip_normalized_post
    (unary_post_path_congruence A C D start p F left_return regrouped regroup)
    (PullbackConeComparison.square_chain A D left_map right_map posted_regrouped normalized projection_roundtrip_normalized_post
      (whiskered_return_postcomposition A C C D p F FG I start p head l (unit_r A C p))
      (unary_path_tail_congruence A D left_map middle_start right_map normalized_head original_tail changed_tail
        (unary_path_head_congruence A D middle_start middle_finish right_map whisked_l whisked_desired normalized_tail middle_change))).

Local Lemma left_return_shape : left_return = chain start x0 p prefix_first (chain x0 x3 p prefix_second tail).
Proof. reflexivity. Qed.
Local Lemma normalized_shape : normalized = cylinder_endpoint_chain A D left_map middle_start right_map normalized_head original_tail.
Proof. reflexivity. Qed.

Theorem projection_roundtrip_normalized_post_coherence_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ F (mapT C D)) -> derivable Σ (j_tm Γ G (mapT D C)) ->
  derivable Σ (j_tm Γ first (eqm A D (thenm A B D f q) (thenm A C D p F))) ->
  derivable Σ (j_tm Γ second (eqm B C (thenm B A C g p) qG)) ->
  derivable Σ (j_tm Γ l (eqm C C FG I)) ->
  derivable Σ (j_tm Γ desired (eqm C D (thenm C C D FG F) (thenm C C D I F))) ->
  derivable Σ (j_tm Γ alignment (eqq C D (thenm C C D FG F) (thenm C C D I F) posted_l desired)) ->
  derivable Σ (j_tm Γ projection_roundtrip_normalized_post_coherence
    (eqq A D left_map right_map posted projection_roundtrip_normalized_post)).
Proof.
  intros reg At Bt Ct Dt ft gt pt qt Ft Gt first_t second_t lt desired_t alignment_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Ct gt pt) as gp_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as fg_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Ct fg_t pt) as start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft gp_t) as mid_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Ct qt Gt) as qGt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft qGt) as x0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Dt ft qt) as f_qt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt Ft) as p_Ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Dt Ct Ft Gt) as FGt.
  pose proof (object_identity_typed _ _ _ Ct) as It.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct f_qt Gt) as x1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct p_Ft Gt) as x2t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Ct pt FGt) as x3t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Ct pt It) as x4t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Ct ft gt pt) as assoc.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Bt Ct ft gp_t qGt second_t) as pre_second.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct start_t mid_t x0t assoc pre_second) as prefix_first_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt Dt Ct ft qt Gt) as a01.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ At Ct x1t x0t a01) as e01.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Dt Ct f_qt p_Ft first_t Gt) as e12.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct x0t x1t x2t e01 e12) as e02.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Dt Ct pt Ft Gt) as e23.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct x0t x2t x3t e02 e23) as prefix_second_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct start_t x0t x3t prefix_first_t prefix_second_t) as head_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Ct Ct pt FGt It lt) as whiskered_lt.
  pose proof (unit_r_typed _ _ _ _ _ At Ct pt) as unit_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct x3t x4t pt whiskered_lt unit_t) as tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct start_t x3t pt head_t tail_t) as reg_t.
  pose proof (projection_roundtrip_typed A B C D f g p q F G first second l Σ Γ reg At Bt Ct Dt ft gt pt qt Ft Gt
    first_t second_t lt) as left_t.
  pose proof (unary_path_associativity_reverse_typed Σ Γ A C start x0 x3 p prefix_first prefix_second tail
    At Ct start_t x0t x3t pt prefix_first_t prefix_second_t tail_t) as regroup_t.
  pose proof (unary_post_path_congruence_typed Σ Γ A C D start p F left_return regrouped regroup
    At Ct Dt start_t pt Ft left_t reg_t) as post_regroup.
  specialize (post_regroup (eq_rect_r
    (fun path => derivable Σ (j_tm Γ regroup (eqq A C start p path regrouped))) regroup_t left_return_shape)).
  pose proof (whiskered_return_postcomposition_typed Σ Γ A C C D p F FG I start p head l _
    At Ct Ct Dt pt Ft FGt It start_t pt head_t lt unit_t) as normalize_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt start_t pt left_t Ft) as posted_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt start_t pt reg_t Ft) as posted_regrouped_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt start_t x3t head_t Ft) as post_head_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt x4t pt unit_t Ft) as post_unit_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Ct Ct Dt FGt It lt Ft) as post_l_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Ct Dt FGt Ft) as FGFt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Ct Dt It Ft) as IFt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt FGFt) as middle_start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt IFt) as middle_finish_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt start_t Ft) as left_map_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt x3t Ft) as x3_Ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt x4t Ft) as x4_Ft.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Ct Dt pt FGt Ft) as prefix_assoc.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Ct Dt pt It Ft) as suffix_assoc.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ At Dt x4_Ft middle_finish_t suffix_assoc) as suffix_rev.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt left_map_t x3_Ft middle_start_t post_head_t prefix_assoc) as norm_head_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt middle_finish_t x4_Ft p_Ft suffix_rev post_unit_t) as norm_tail_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt pt FGFt IFt post_l_t) as whisked_l_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt pt FGFt IFt desired_t) as whisked_desired_t.
  pose proof (unary_pre_path_congruence_typed Σ Γ A C D _ _ p _ desired alignment
    At Ct Dt FGFt IFt pt post_l_t desired_t alignment_t) as middle_change_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt middle_start_t middle_finish_t p_Ft
    whisked_l_t norm_tail_t) as tail_original_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt middle_start_t middle_finish_t p_Ft
    whisked_desired_t norm_tail_t) as tail_changed_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt left_map_t middle_start_t p_Ft
    norm_head_t tail_original_t) as normalized_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _ At Dt left_map_t middle_start_t p_Ft
    norm_head_t tail_changed_t) as changed_t.
  pose proof (unary_path_head_congruence_typed Σ Γ A D _ _ _ _ _ _ _ At Dt middle_start_t middle_finish_t p_Ft
    whisked_l_t whisked_desired_t norm_tail_t middle_change_t) as tail_change_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ A D _ _ _ _ _ _ _ At Dt left_map_t middle_start_t p_Ft
    norm_head_t tail_original_t tail_changed_t tail_change_t) as normalized_change_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t p_Ft posted_regrouped_t normalized_t changed_t normalize_t normalized_change_t) as interior.
  exact (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t p_Ft posted_t posted_regrouped_t changed_t post_regroup interior).
Qed.
End Return.
