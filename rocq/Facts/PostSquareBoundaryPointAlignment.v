(* The independently constructed boundary comparison computes at the two leg identities. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  DiagonalPathSubstitution DiagonalRetractionPasting EqualityBoundaryLoopContext EqualityEndpointTransport
  EqualityEndpointTransportPointCenter EqualityIndependentPoints EqualityPathTransport EqualityPointElimination
  EqualityRebasePathCongruence EqualityTelescopeFormation EqualityTransportDifference PasteSubstitution
  PostSquareBoundaryPairPoint PostSquareBoundaryPointCenter PostUnaryCube PostUnaryEqComparison
  Presupposition RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution
  TypedRenaming UnaryPostEqualityAction UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Formula.
Context (W X B p a b l r e : tm).
Local Definition A := eqm W X a b.
Local Definition S := eqq W X a b l r.
Local Definition lx := eqq W X a b l l.
Local Definition ly := eqq W X a b r r.
Local Definition il := reflT A l.
Local Definition ir := reflT A r.
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition V := eqq W B (thenm W X B a p) (thenm W X B b p) (P l) (P r).
Local Definition post_s t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition post_cube s t c := term (post_unary_cube W X B a b l r s t c p).
Local Definition move ql qr := equality_endpoint_transport 1 A l r l r e ql qr.
Local Definition base_move := posted_boundary_move W X B p a b l r (post_s e).
Local Definition e_eta ql qr bl br := equality_endpoint_transport_point_center 1 A l r e ql qr bl br.
Local Definition base_eta ql qr bl br := post_square_boundary_point_center W X B p a b l r (post_s e) ql qr bl br.
Local Definition posted_eta ql qr bl br := post_cube (move ql qr) e (e_eta ql qr bl br).
Local Definition independent_cap := post_square_boundary_pair_point W X B p a b l r e l r.
Local Definition cap_type ql qr := eqT V (post_s (move ql qr)) (base_move ql qr).
Local Definition difference_cap ql qr bl br :=
  equality_path_rebase false 1 V (post_s (move ql qr)) (post_s e) (base_move ql qr)
    (posted_eta ql qr bl br) (base_eta ql qr bl br).
Local Definition alignment_type ql qr bl br :=
  eqT (cap_type ql qr) (independent_cap ql qr) (difference_cap ql qr bl br).

Local Definition il_beta := reflT lx il.
Local Definition ir_beta := reflT ly ir.
Local Definition el := move il ir.
Local Definition im := base_move il ir.
Local Definition original_beta := equality_endpoint_transport_beta 1 A l r e.
Local Definition original_beta_posted := post_cube el e original_beta.
Local Definition base_beta := posted_boundary_identity_transport W X B p a b l r (post_s e).
Local Definition pe := post_s e.
Local Definition p_el := post_s el.
Local Definition ei := e_eta il ir il_beta ir_beta.
Local Definition p_ei := posted_eta il ir il_beta ir_beta.
Local Definition bi := base_eta il ir il_beta ir_beta.
Local Definition cube_face := Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,l,r);(Eq,el,e)].
Local Definition source_computes := unary_post_equality B p cube_face ei original_beta
  (equality_endpoint_transport_point_center_beta 1 A l r e).
Local Definition base_computes := post_square_boundary_point_center_beta W X B p a b l r pe.
Local Definition first_compute := equality_path_difference_congruence 1 V p_el pe im bi p_ei original_beta_posted source_computes.
Local Definition second_compute := equality_path_rebase_path_change 1 V p_el pe im original_beta_posted bi base_beta base_computes.
Local Definition between := equality_path_rebase false 1 V p_el pe im original_beta_posted bi.
Local Definition end_value := equality_path_rebase false 1 V p_el pe im original_beta_posted base_beta.
Local Definition computed_difference := equality_path_rebase true 1 (cap_type il ir)
  (difference_cap il ir il_beta ir_beta) between end_value first_compute second_compute.
Local Definition point := equality_path_rebase false 1 (cap_type il ir)
  (independent_cap il ir) end_value (difference_cap il ir il_beta ir_beta)
  (post_square_boundary_pair_point_beta W X B p a b l r e) computed_difference.

Local Lemma comparison_arguments Sigma Gamma ql qr bl br :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma e S) ->
  derivable Sigma (j_tm Gamma ql lx) ->
  derivable Sigma (j_tm Gamma qr ly) ->
  derivable Sigma (j_tm Gamma bl (eqT lx ql il)) ->
  derivable Sigma (j_tm Gamma br (eqT ly qr ir)) ->
  derivable Sigma (j_ty Gamma V) /\
  derivable Sigma (j_tm Gamma (post_s e) V) /\
  derivable Sigma (j_tm Gamma (post_s (move ql qr)) V) /\
  derivable Sigma (j_tm Gamma (base_move ql qr) V) /\
  derivable Sigma (j_tm Gamma (posted_eta ql qr bl br) (eqT V (post_s (move ql qr)) (post_s e))) /\
  derivable Sigma (j_tm Gamma (base_eta ql qr bl br) (eqT V (base_move ql qr) (post_s e))) /\
  derivable Sigma (j_tm Gamma (independent_cap ql qr) (cap_type ql qr)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type
    ql_type qr_type bl_type br_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 A l r l r e ql qr
    checked A_type A_gap l_type r_type l_type r_type e_type ql_type qr_type) as move_type.
  pose proof (equality_endpoint_transport_point_center_typed 1 A l r e Sigma Gamma ql qr bl br
    checked A_type A_gap l_type r_type e_type ql_type qr_type bl_type br_type) as eta_type.
  assert (square_type : forall t, derivable Sigma (j_tm Gamma t S) -> derivable Sigma (j_tm Gamma (post_s t) V)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
      checked W_type X_type B_type p_type a_type b_type l_type r_type t_type) as result.
    cbn zeta in result. now rewrite post_unary_eq_comparison_type in result. }
  pose proof (square_type _ e_type) as pe_type.
  pose proof (square_type _ move_type) as post_moved.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pe_type)) as V_type.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r (move ql qr) e (e_eta ql qr bl br) p
    checked W_type X_type B_type p_type a_type b_type l_type r_type move_type e_type eta_type) as posted_eta_type.
  cbn zeta in posted_eta_type. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted_eta_type.
  pose proof (post_square_boundary_point_center_typed W X B p a b l r (post_s e) Sigma Gamma ql qr bl br
    checked W_type X_type B_type p_type a_type b_type l_type r_type pe_type ql_type qr_type bl_type br_type) as base_eta_type.
  pose proof (post_square_boundary_pair_point_typed W X B p a b l r e Sigma Gamma l r ql qr
    checked W_type X_type B_type p_type a_type b_type l_type r_type e_type l_type r_type ql_type qr_type) as cap.
  assert (base_moved : derivable Sigma (j_tm Gamma (base_move ql qr) V)).
  { exact (Logic.proj1 (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked base_eta_type)))). }
  repeat split; eassumption.
Qed.

Lemma alignment_type_formed Sigma Gamma ql qr bl br :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma e S) ->
  derivable Sigma (j_tm Gamma ql lx) ->
  derivable Sigma (j_tm Gamma qr ly) ->
  derivable Sigma (j_tm Gamma bl (eqT lx ql il)) ->
  derivable Sigma (j_tm Gamma br (eqT ly qr ir)) ->
  derivable Sigma (j_ty Gamma (alignment_type ql qr bl br)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type
    ql_type qr_type bl_type br_type.
  destruct (comparison_arguments Sigma Gamma ql qr bl br checked W_type X_type B_type p_type a_type b_type
    l_type r_type e_type ql_type qr_type bl_type br_type)
    as (V_type & pe_type & source_type & target_type & left_type & right_type & cap).
  assert (V_gap : derivable Sigma (j_side (s_gap Eq 1 V)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 V (post_s (move ql qr)) (post_s e) (base_move ql qr)
    (posted_eta ql qr bl br) (base_eta ql qr bl br)
    checked V_type V_gap source_type pe_type target_type left_type right_type) as difference.
  unfold alignment_type. apply equality_type_formation_at_last_gap; [|exact cap|exact difference].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked cap)).
Qed.

Local Lemma point_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma e S) ->
  derivable Sigma (j_tm Gamma point (alignment_type il ir il_beta ir_beta)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type l_type) as il_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type r_type) as ir_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked il_type)) as lx_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ir_type)) as ly_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ lx_type il_type) as il_beta_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ ly_type ir_type) as ir_beta_type.
  destruct (comparison_arguments Sigma Gamma il ir il_beta ir_beta checked W_type X_type B_type p_type a_type b_type
    l_type r_type e_type il_type ir_type il_beta_type ir_beta_type)
    as (V_type & pe_type & p_el_type & im_type & p_ei_type & bi_type & cap).
  assert (V_gap : derivable Sigma (j_side (s_gap Eq 1 V)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 A l r l r e il ir
    checked A_type A_gap l_type r_type l_type r_type e_type il_type ir_type) as el_type.
  pose proof (equality_endpoint_transport_beta_typed 1 A l r e Sigma Gamma
    checked A_type A_gap l_type r_type e_type) as source_beta_type.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r el e original_beta p
    checked W_type X_type B_type p_type a_type b_type l_type r_type el_type e_type source_beta_type) as source_beta_post_type.
  cbn zeta in source_beta_post_type. rewrite post_unary_cube_type, post_unary_eq_comparison_type in source_beta_post_type.
  pose proof (posted_boundary_identity_transport_typed W X B p a b l r pe Sigma Gamma checked W_type X_type B_type p_type
    a_type b_type l_type r_type pe_type) as base_beta_type.
  pose proof (equality_endpoint_transport_point_center_beta_typed 1 A l r e Sigma Gamma checked A_type A_gap l_type r_type e_type)
    as source_beta_cap.
  assert (all_eq : Forall (fun face : kind * tm * tm => fst (fst face) = Eq)
    [(Eq,a,b);(Eq,l,r);(Eq,el,e)]) by (repeat constructor).
  pose proof (unary_post_equality_typed Sigma Gamma W X B 1 _ p ei original_beta
    (equality_endpoint_transport_point_center_beta 1 A l r e)
    checked all_eq W_type X_type B_type p_type source_beta_cap) as source_computation.
  pose proof (post_square_boundary_point_center_beta_typed W X B p a b l r pe Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type l_type r_type pe_type) as base_computation.
  pose proof (equality_path_difference_congruence_typed 1 V p_el pe im bi Sigma Gamma
    p_ei original_beta_posted source_computes
    checked V_type V_gap p_el_type pe_type im_type bi_type p_ei_type source_beta_post_type source_computation) as first.
  pose proof (equality_path_rebase_path_change_typed 1 V p_el pe im original_beta_posted Sigma Gamma
    bi base_beta base_computes
    checked V_type V_gap p_el_type pe_type im_type source_beta_post_type bi_type base_beta_type base_computation) as second.
  pose proof (post_square_boundary_pair_point_beta_typed W X B p a b l r e Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type l_type r_type e_type) as pair_computation.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 V p_el pe im p_ei bi
    checked V_type V_gap p_el_type pe_type im_type p_ei_type bi_type) as start_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 V p_el pe im original_beta_posted bi
    checked V_type V_gap p_el_type pe_type im_type source_beta_post_type bi_type) as between_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 V p_el pe im original_beta_posted base_beta
    checked V_type V_gap p_el_type pe_type im_type source_beta_post_type base_beta_type) as end_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked cap)) as cap_ty.
  assert (cap_gap : derivable Sigma (j_side (s_gap Eq 1 (cap_type il ir))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT (cap_type il ir) x y = cell Eq 1 (cap_type il ir) x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma 1 V p_el im _ _ cap_ty)).
  change (derivable Sigma (j_tm Gamma first_compute
    (eqT (cap_type il ir) (difference_cap il ir il_beta ir_beta) between))) in first.
  change (derivable Sigma (j_tm Gamma second_compute (eqT (cap_type il ir) between end_value))) in second.
  change (derivable Sigma (j_tm Gamma (post_square_boundary_pair_point_beta W X B p a b l r e)
    (eqT (cap_type il ir) (independent_cap il ir) end_value))) in pair_computation.
  rewrite shape in first,second,pair_computation.
  assert (computation : derivable Sigma (j_tm Gamma computed_difference
    (cell Eq 1 (cap_type il ir) (difference_cap il ir il_beta ir_beta) end_value))).
  { unfold computed_difference. eapply equality_path_rebase_typed; eassumption. }
  unfold point,alignment_type.
  rewrite shape.
  eapply equality_path_rebase_typed; eassumption.
Qed.
End Formula.

Local Lemma alignment_type_substitution rho W X B p a b l r e ql qr bl br :
  sub_ty rho (alignment_type W X B p a b l r e ql qr bl br) =
  alignment_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho e) (sub rho ql) (sub rho qr) (sub rho bl) (sub rho br).
Proof.
  unfold alignment_type,cap_type,difference_cap,independent_cap,posted_eta,base_eta,e_eta.
  rewrite !subst_eqT, equality_path_rebase_substitution, post_square_boundary_pair_point_substitution.
  assert (image_action : forall t, sub rho (post_s W X B p a b l r t) =
    post_s (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho l) (sub rho r) (sub rho t)).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b l r t p)). }
  assert (cube_action : forall s t c, sub rho (post_cube W X B p a b l r s t c) =
    post_cube (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
      (sub rho l) (sub rho r) (sub rho s) (sub rho t) (sub rho c)).
  { intros. exact (f_equal term (post_unary_cube_substitution rho W X B a b l r s t c p)). }
  rewrite cube_action, !image_action, equality_endpoint_transport_point_center_substitution,
    post_square_boundary_point_center_substitution.
  unfold base_move.
  rewrite !posted_boundary_move_substitution, !image_action.
  unfold move,A,V,P,DiagonalRetractionPasting.post.
  now rewrite equality_endpoint_transport_substitution,!subst_eqq,subst_eqm,!subst_thenm,
    !DiagonalPathSubstitution.post_equation_substitution.
Qed.

Section Alignment.
Context (W X B p a b l r e : tm).
Local Definition F := boundary_loop_context 1 (A W X a b) l r.
Local Definition M :=
  alignment_type (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 l) (wk 4 r) (wk 4 e)
    (var 3) (var 1) (var 2) (var 0).
Definition post_square_boundary_point_alignment ql qr bl br :=
  equality_independent_points false false 1 1 (lx W X a b l) (ly W X a b r) (il W X a b l) (ir W X a b r)
    M (point W X B p a b l r e) ql bl qr br.
Local Lemma M_at ql qr bl br :
  M[^ [br;qr;bl;ql]] = alignment_type W X B p a b l r e ql qr bl br.
Proof.
  unfold M. rewrite alignment_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [br;qr;bl;ql]).
Qed.

Theorem post_square_boundary_point_alignment_typed Sigma Gamma ql qr bl br :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (A W X a b)) ->
  derivable Sigma (j_tm Gamma r (A W X a b)) ->
  derivable Sigma (j_tm Gamma e (S W X a b l r)) ->
  derivable Sigma (j_tm Gamma ql (lx W X a b l)) ->
  derivable Sigma (j_tm Gamma qr (ly W X a b r)) ->
  derivable Sigma (j_tm Gamma bl (eqT (lx W X a b l) ql (il W X a b l))) ->
  derivable Sigma (j_tm Gamma br (eqT (ly W X a b r) qr (ir W X a b r))) ->
  derivable Sigma (j_tm Gamma (post_square_boundary_point_alignment ql qr bl br)
    (alignment_type W X B p a b l r e ql qr bl br)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type
    ql_type qr_type bl_type br_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 (A W X a b))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (boundary_loop_context_typed 1 (A W X a b) l r Sigma Gamma
    checked A_type A_gap l_type r_type) as frame.
  destruct (boundary_loop_context_arguments 1 (A W X a b) l r Sigma Gamma
    checked frame l_type r_type) as [l' [r' [ql' [qr' [bl' br']]]]].
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e_type) as e'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 e) (wk_ty 4 (S W X a b l r)))) in e'.
  assert (refl_shift : forall t, wk 4 (reflT (A W X a b) t) = reflT (A (wk 4 W) (wk 4 X) (wk 4 a) (wk 4 b)) (wk 4 t)).
  { intro t. unfold A. rewrite !wk_as_sub, subst_reflT, subst_eqm. reflexivity. }
  change (derivable Sigma (j_tm (F ++ Gamma) (var 2)
    (cell Eq 1 (cell Eq 1 (wk_ty 4 (A W X a b)) (wk 4 l) (wk 4 l)) (var 3) (wk 4 (reflT (A W X a b) l))))) in bl'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (cell Eq 1 (wk_ty 4 (A W X a b)) (wk 4 r) (wk 4 r)) (var 1) (wk 4 (reflT (A W X a b) r))))) in br'.
  rewrite refl_shift in bl',br'.
  unfold wk_ty,A,S in l',r',ql',qr',bl',br',e'.
  rewrite ren_ty_as_sub,subst_eqm,<- !wk_as_sub in l',r',ql',qr',bl',br'.
  rewrite ren_ty_as_sub,subst_eqq,<- !wk_as_sub in e'.
  pose proof (alignment_type_formed (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 l) (wk 4 r) (wk 4 e)
    Sigma (F ++ Gamma) (var 3) (var 1) (var 2) (var 0)
    checked W' X' B' p' a' b' l' r' e' ql' qr' bl' br') as M_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ql_type)) as lx_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qr_type)) as ly_type.
  assert (lx_gap : derivable Sigma (j_side (s_gap Eq 1 (lx W X a b l))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (ly_gap : derivable Sigma (j_side (s_gap Eq 1 (ly W X a b r))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (refl_at_typed Sigma Gamma 1 (A W X a b) l l lx_type) as il_type.
  pose proof (refl_at_typed Sigma Gamma 1 (A W X a b) r r ly_type) as ir_type.
  assert (raw : derivable Sigma (j_tm Gamma (point W X B p a b l r e)
    (independent_center_type 1 1 (lx W X a b l) (ly W X a b r) (il W X a b l) (ir W X a b r) M))).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app]. rewrite M_at.
    exact (point_typed W X B p a b l r e Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type e_type). }
  pose proof (equality_independent_points_typed false false 1 1 (lx W X a b l) (ly W X a b r) (il W X a b l) (ir W X a b r)
    M (point W X B p a b l r e) Sigma Gamma ql bl qr br
    checked lx_type ly_type il_type ir_type lx_gap ly_gap ql_type qr_type bl_type br_type M_type ltac:(discriminate) raw) as result.
  now rewrite M_at in result.
Qed.
End Alignment.
