(* Compare the two transports used for the over witness of a native cube. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  DiagonalPathSubstitution DiagonalRetractionPasting EqualityDifferenceReadback EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation PostCubeReflexivity PostUnaryCube PostUnaryEqComparison
  Presupposition RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroOverSubstitution RelativeZeroOverTransport
  PasteSubstitution PullbackFormation RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section ReflexivityCenter.
Context (W X B p a b z e r : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition l := relative_zero_first_path W X B p a b z.
Local Definition u := relative_zero_second_path W X B p a b z.
Local Definition T := eqq W X a b l u.
Local Definition K := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p u).
Local Definition pe := term (post_unary_eq_comparison W X B a b l u e p).
Local Definition prescribed := relative_zero_base_comparison W X B p a b z.
Local Definition Q := eqT K pe prescribed.
Local Definition id := reflT T e.
Local Definition native := term (post_unary_cube W X B a b l u e e id p).
Local Definition M := relative_zero_over_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
  (wk 1 a) (wk 1 b) (wk 1 z) (var 0).
Local Definition in_source := equality_point_transport false 1 T e e id M r.
Local Definition source_beta := equality_point_transport_beta false 1 T e M r.
Local Definition at_target t := target_transport 1 K pe pe prescribed t r.
Local Definition target_beta :=
  equality_point_transport_beta false 1 K pe (eq_point_type false 1 K prescribed) r.
Local Definition N := eqT (wk_ty 1 Q)
  (target_transport 1 (wk_ty 1 K) (wk 1 pe) (wk 1 pe) (wk 1 prescribed) (var 0) (wk 1 r))
  (wk 1 r).
Local Definition posted_refl := post_cube_reflexivity W X B p a b l u e.
Local Definition native_beta :=
  equality_point_transport false 1 (eqT K pe pe) (reflT K pe) native posted_refl N target_beta.

Definition native_cube_transport_reflexivity :=
  equality_path_rebase false 1 Q in_source r (at_target native) source_beta native_beta.

Local Lemma M_at t : M[^ [t]] = relative_zero_over_type W X B p a b z t.
Proof.
  unfold M. rewrite relative_zero_over_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Local Lemma N_at t : N[^ [t]] = eqT Q (at_target t) r.
Proof.
  unfold N, at_target.
  rewrite subst_eqT, target_transport_substitution, !EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem native_cube_transport_reflexivity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma e T) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)) ->
  derivable Sigma (j_tm Gamma native_cube_transport_reflexivity (eqT Q in_source (at_target native))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type e_type r_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [u_type base_type]].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)) as T_type.
  assert (gap_T : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type e_type) as id_type.
  pose proof (relative_zero_over_motive_formed Sigma Gamma W X B p a b z
    checked W_type X_type B_type p_type a_type b_type z_type) as M_type.
  change (derivable Sigma (j_ty (T :: Gamma) M)) in M_type.
  assert (M_cells : derivable Sigma (j_side (s_cells (wk_ty 1 M))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (r_at : derivable Sigma (j_tm Gamma r (M[^ [e]]))) by now rewrite M_at.
  pose proof (equality_point_transport_typed Sigma Gamma false 1 T e e id M r
    checked T_type e_type gap_T M_type M_cells r_at e_type id_type) as source.
  pose proof (equality_point_transport_beta_typed Sigma Gamma false 1 T e M r
    checked T_type e_type gap_T M_type M_cells r_at) as source_step.
  rewrite M_at in source, source_step.
  unfold relative_zero_over_type in r_type, source, source_step. cbn zeta in r_type, source, source_step.
  rewrite post_unary_eq_comparison_type in r_type, source, source_step.
  change (derivable Sigma (j_tm Gamma r Q)) in r_type.
  change (derivable Sigma (j_tm Gamma in_source Q)) in source.
  change (derivable Sigma (j_tm Gamma source_beta (eqT Q in_source r))) in source_step.
  assert (Q_type : derivable Sigma (j_ty Gamma Q))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)).
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l u e p
    checked W_type X_type B_type p_type a_type b_type l_type u_type e_type) as pe_type.
  cbn zeta in pe_type. rewrite post_unary_eq_comparison_type in pe_type.
  change (derivable Sigma (j_tm Gamma pe K)) in pe_type.
  assert (K_type : derivable Sigma (j_ty Gamma K))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked pe_type)).
  assert (gap_K : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (posted_id : derivable Sigma (j_tm Gamma (reflT K pe) (eqT K pe pe)))
    by exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ K_type pe_type).
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l u e e id p
    checked W_type X_type B_type p_type a_type b_type l_type u_type e_type e_type id_type) as native_type.
  cbn zeta in native_type. rewrite post_unary_cube_type, post_unary_eq_comparison_type in native_type.
  change (derivable Sigma (j_tm Gamma native (eqT K pe pe))) in native_type.
  set (F := eq_point_type false 1 K prescribed).
  assert (F_type : derivable Sigma (j_ty (K :: Gamma) F))
    by exact (equality_point_type_formed _ _ false 1 _ _ checked K_type gap_K base_type).
  assert (F_cells : derivable Sigma (j_side (s_cells (wk_ty 1 F))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (r_base : derivable Sigma (j_tm Gamma r (F[^ [pe]]))).
  { unfold F. rewrite EqualityPointElimination.point_argument_type. exact r_type. }
  pose proof (equality_point_transport_beta_typed Sigma Gamma false 1 K pe F r
    checked K_type pe_type gap_K F_type F_cells r_base) as target_step.
  unfold F in target_step. rewrite EqualityPointElimination.point_argument_type in target_step.
  assert (target_at : derivable Sigma (j_tm Gamma target_beta (N[^ [reflT K pe]]))).
  { rewrite N_at. exact target_step. }
  (* Form N with a fresh variable for the posted loop. *)
  set (L := eqT K pe pe).
  assert (L_type : derivable Sigma (j_ty Gamma L))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked native_type)).
  assert (gap_L : derivable Sigma (j_side (s_gap Eq 1 L)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (L :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [L] _ _ checked frame pe_type) as pe'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [L] _ _ checked frame base_type) as base'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [L] _ _ checked frame r_type) as r'.
  pose proof (TypedRenaming.variable_derivable Sigma (L :: Gamma) 0 L frame eq_refl) as x'.
  assert (K' : derivable Sigma (j_ty (L :: Gamma) (wk_ty 1 K)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked pe')).
  assert (gap_K' : derivable Sigma (j_side (s_gap Eq 1 (wk_ty 1 K))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma (L :: Gamma) 1 (wk_ty 1 K) (wk 1 pe) (wk 1 pe) (wk 1 prescribed)
    (var 0) (wk 1 r) checked K' gap_K' pe' pe' base' x' r') as under.
  assert (N_type : derivable Sigma (j_ty (L :: Gamma) N)).
  { unfold N. apply equality_type_formation_at_last_gap; [|exact under|exact r'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked r')). }
  assert (N_cells : derivable Sigma (j_side (s_cells (wk_ty 1 N))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b l u e
    W_type X_type B_type p_type a_type b_type l_type u_type e_type) as reflexive_posting.
  change (derivable Sigma (j_tm Gamma posted_refl (cell Eq 1 L native (reflT K pe)))) in reflexive_posting.
  pose proof (equality_point_transport_typed Sigma Gamma false 1 L (reflT K pe) native posted_refl N target_beta
    checked L_type posted_id gap_L N_type N_cells target_at native_type reflexive_posting) as native_step.
  rewrite N_at in native_step.
  assert (target : derivable Sigma (j_tm Gamma (at_target native) Q))
    by exact (target_transport_typed Sigma Gamma 1 K pe pe prescribed native r
      checked K_type gap_K pe_type pe_type base_type native_type r_type).
  assert (gap_Q : derivable Sigma (j_side (s_gap Eq 1 Q)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape_Q : forall x y, eqT Q x y = cell Eq 1 Q x y) by reflexivity.
  rewrite shape_Q in source_step,native_step |- *.
  exact (equality_path_rebase_typed Sigma Gamma false 1 Q in_source r (at_target native)
    source_beta native_beta checked Q_type gap_Q source r_type target source_step native_step).
Qed.
End ReflexivityCenter.

Section General.
Context (W X B p a b z e r : tm).
Local Definition first_type := T W X B p a b z.
Local Definition result_type := K W X B p a b z.
Local Definition base := prescribed W X B p a b z.
Local Definition first_family := M W X B p a b z.
Local Definition post_square t :=
  term (post_unary_eq_comparison W X B a b (l W X B p a b z) (u W X B p a b z) t p).
Local Definition post_cube f c :=
  term (post_unary_cube W X B a b (l W X B p a b z) (u W X B p a b z) f e c p).

Definition native_cube_over_transport f c :=
  equality_point_transport false 1 first_type e f c first_family r.

Definition native_cube_base_transport f c :=
  target_transport 1 result_type (post_square f) (post_square e) base (post_cube f c) r.

Local Definition native_cube_transport_type f c :=
  eqT (relative_zero_over_type W X B p a b z f)
    (native_cube_over_transport f c) (native_cube_base_transport f c).

Lemma native_cube_transport_type_expansion f c :
  native_cube_transport_type f c =
  eqT (eqT result_type (post_square f) base)
    (native_cube_over_transport f c) (native_cube_base_transport f c).
Proof.
  unfold native_cube_transport_type, relative_zero_over_type. cbn zeta.
  now rewrite post_unary_eq_comparison_type.
Qed.

Local Lemma native_cube_transport_type_formed Sigma Gamma f c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma e first_type) ->
  derivable Sigma (j_tm Gamma f first_type) ->
  derivable Sigma (j_tm Gamma c (eqT first_type f e)) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)) ->
  derivable Sigma (j_ty Gamma (native_cube_transport_type f c)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d z_type e_type f_type c_type r_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)) as T_type.
  assert (gap_T : derivable Sigma (j_side (s_gap Eq 1 first_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (relative_zero_over_motive_formed Sigma Gamma W X B p a b z
    checked W_type X_type B_type p_type a_type b_type z_type) as R_type.
  change (derivable Sigma (j_ty (first_type :: Gamma) first_family)) in R_type.
  assert (R_cells : derivable Sigma (j_side (s_cells (wk_ty 1 first_family))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (r_at : derivable Sigma (j_tm Gamma r (first_family[^ [e]]))) by (unfold first_family; now rewrite M_at).
  pose proof (equality_point_transport_typed Sigma Gamma false 1 first_type e f c first_family r
    checked T_type e_type gap_T R_type R_cells r_at f_type c_type) as source.
  unfold first_family in source. rewrite M_at in source.
  fold native_cube_over_transport in source.
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [u_type base_type]].
  assert (posted : forall t, derivable Sigma (j_tm Gamma t first_type) ->
    derivable Sigma (j_tm Gamma (post_square t) result_type)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (l W X B p a b z) (u W X B p a b z) t p
      checked W_type X_type B_type p_type a_type b_type l_type u_type t_type) as post_type.
    cbn zeta in post_type. rewrite post_unary_eq_comparison_type in post_type. exact post_type. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (posted e e_type))) as K_type.
  assert (gap_K : derivable Sigma (j_side (s_gap Eq 1 result_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b (l W X B p a b z) (u W X B p a b z) f e c p
    checked W_type X_type B_type p_type a_type b_type l_type u_type f_type e_type c_type) as cube.
  cbn zeta in cube. rewrite post_unary_cube_type, post_unary_eq_comparison_type in cube.
  change (derivable Sigma (j_tm Gamma (post_cube f c)
    (cell Eq 1 result_type (post_square f) (post_square e)))) in cube.
  unfold relative_zero_over_type in r_type. cbn zeta in r_type.
  rewrite post_unary_eq_comparison_type in r_type.
  pose proof (target_transport_typed Sigma Gamma 1 result_type (post_square f) (post_square e) base
    (post_cube f c) r checked K_type gap_K (posted f f_type) (posted e e_type) base_type cube r_type) as target.
  assert (target_aligned : derivable Sigma (j_tm Gamma (native_cube_base_transport f c)
    (relative_zero_over_type W X B p a b z f))).
  { unfold relative_zero_over_type. cbn zeta. rewrite post_unary_eq_comparison_type. exact target. }
  unfold native_cube_transport_type.
  apply equality_type_formation_at_last_gap; [|exact source|exact target_aligned].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked source)).
Qed.
End General.

Local Lemma native_cube_transport_type_substitution rho W X B p a b z e r f c :
  sub_ty rho (native_cube_transport_type W X B p a b z e r f c) =
  native_cube_transport_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z) (sub rho e) (sub rho r) (sub rho f) (sub rho c).
Proof.
  unfold native_cube_transport_type, native_cube_over_transport, native_cube_base_transport.
  rewrite subst_eqT, relative_zero_over_type_substitution, equality_point_transport_substitution, target_transport_substitution.
  unfold first_family, M.
  rewrite relative_zero_over_type_substitution, !sub_wk_ambient.
  unfold post_square, post_cube.
  change (sub rho (term (post_unary_eq_comparison W X B a b (l W X B p a b z) (u W X B p a b z) e p)))
    with (term (sub_cel rho (post_unary_eq_comparison W X B a b (l W X B p a b z) (u W X B p a b z) e p))).
  change (sub rho (term (post_unary_eq_comparison W X B a b (l W X B p a b z) (u W X B p a b z) f p)))
    with (term (sub_cel rho (post_unary_eq_comparison W X B a b (l W X B p a b z) (u W X B p a b z) f p))).
  change (sub rho (term (post_unary_cube W X B a b (l W X B p a b z) (u W X B p a b z) f e c p)))
    with (term (sub_cel rho (post_unary_cube W X B a b (l W X B p a b z) (u W X B p a b z) f e c p))).
  rewrite !post_unary_eq_comparison_substitution, post_unary_cube_substitution.
  unfold first_type, result_type, T, K, base, prescribed, l, u, DiagonalRetractionPasting.post.
  rewrite !subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    relative_zero_base_comparison_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z true) as l_action.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z false) as u_action.
  cbn iota in l_action, u_action.
  now rewrite !l_action, !u_action.
Qed.

Section OpenComparison.
Context (W X B p a b z e r : tm).
Local Definition U := T W X B p a b z.
Local Definition boundary := eq_point_type false 1 U e.
Local Definition frame_delta := [boundary;U].
Local Definition motive :=
  native_cube_transport_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
    (wk 2 z) (wk 2 e) (wk 2 r) (var 1) (var 0).
Local Definition center := native_cube_transport_reflexivity W X B p a b z e r.

Definition native_cube_transport_comparison f c :=
  con (ordinary_motive (ePt false 1 U e)) motive center [c;f].

Local Lemma motive_at f c :
  motive[^ [c;f]] = native_cube_transport_type W X B p a b z e r f c.
Proof.
  unfold motive. rewrite native_cube_transport_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [c;f]).
Qed.

Theorem native_cube_transport_comparison_typed Sigma Gamma f c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma e U) ->
  derivable Sigma (j_tm Gamma f U) ->
  derivable Sigma (j_tm Gamma c (eqT U f e)) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)) ->
  derivable Sigma (j_tm Gamma (native_cube_transport_comparison f c)
    (native_cube_transport_type W X B p a b z e r f c)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d z_type e_type f_type c_type r_type.
  assert (U_type : derivable Sigma (j_ty Gamma U))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma false 1 U e f c
    checked U_type e_type gap f_type c_type) as [frame _].
  change (derivable Sigma (j_ctx (frame_delta ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame z_type) as z'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame e_type) as e'.
  pose proof (weaken_typed_term_aligned _ _ frame_delta _ _ checked frame r_type) as r'.
  pose proof (variable_derivable Sigma (frame_delta ++ Gamma) 1 U frame eq_refl) as f'.
  pose proof (variable_derivable Sigma (frame_delta ++ Gamma) 0 boundary frame eq_refl) as c'.
  change (derivable Sigma (j_tm (frame_delta ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 U)) (var 1) (wk 1 (wk 1 e))))) in c'.
  rewrite wk_ty_plus, wk_add in c'.
  change (derivable Sigma (j_tm (frame_delta ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 U) (var 1) (wk 2 e)))) in c'.
  cbn [frame_delta length] in W',X',B',p',a',b',z',e',r'.
  assert (type_action : wk_ty 2 U = T (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z)).
  { unfold U,wk_ty. rewrite ren_ty_as_sub.
    change (sub_ty (fun i => var (2+i)) (relative_zero_field_type W X B p a b z) = T (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z)).
    now rewrite relative_zero_field_type_substitution, <- !wk_as_sub. }
  rewrite type_action in e',f',c'.
  unfold wk_ty in p', a', b', z', r'.
  rewrite !ren_ty_as_sub in p',a',b',z',r'.
  unfold D,d in z'.
  rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in z'.
  rewrite relative_zero_over_type_substitution, <- !wk_as_sub in r'.
  assert (map_action : forall s t,
    sub_ty (fun i => var (2+i)) (mapT s t) = mapT (wk 2 s) (wk 2 t)).
  { intros s t. change (mapT (sub (fun i => var (2+i)) s) (sub (fun i => var (2+i)) t) = mapT (wk 2 s) (wk 2 t)).
    now rewrite <- !wk_as_sub. }
  rewrite map_action in p',a',b'.
  assert (motive_type : derivable Sigma (j_ty (frame_delta ++ Gamma) motive)).
  { exact (native_cube_transport_type_formed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 z) (wk 2 e) (wk 2 r) Sigma (frame_delta ++ Gamma) (var 1) (var 0)
      checked W' X' B' p' a' b' z' e' f' c' r'). }
  assert (motive_guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  pose proof (native_cube_transport_reflexivity_typed W X B p a b z e r Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type e_type r_type) as refcase.
  assert (point : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data 1 U e]))).
  { unfold eq_point_data. rewrite motive_at, native_cube_transport_type_expansion.
    exact refcase. }
  unfold native_cube_transport_comparison. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End OpenComparison.
