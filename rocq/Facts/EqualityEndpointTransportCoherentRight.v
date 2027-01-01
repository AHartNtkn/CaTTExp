(* Recover a right endpoint change with the prescribed comparison of transported paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityDifferenceReadback EqualityEndpointTransport EqualityPathDifferenceCoherentLift
  EqualityPathDifferenceOpen EqualityPathTransport EqualityTargetTransportLaws Presupposition
  ResultTypeFormation SquareResultCongruence EqualityEndpointTransportActions
  ConeSubstitution EqualityActionComputation RenamingSyntax RenamingSubstitution SourceSubstitution.

Section Recover.
Context (g : nat) (A0 : ty) (a b u v x y path l l' r r' lc rc : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition Field := cell Eq g A x y.
Local Definition Right := cell Eq g A y v.
Local Definition shifted p := target_transport g A x u v p path.
Local Definition before := equality_endpoint_transport g A u v x y path l r.
Local Definition intermediate := equality_endpoint_transport g A u v x y path l' r.
Local Definition after := equality_endpoint_transport g A u v x y path l' r'.
Local Definition left_cap := equality_endpoint_transport_change true g A u v x y path r l l' lc.
Local Definition residual := fixed_endpoint_transport false true g Field before intermediate after left_cap rc.
Local Definition body := difference_body g A x v y (shifted l').
Definition equality_endpoint_transport_coherent_right :=
  equality_path_difference_coherent_lift g A0 a b x v y (shifted l') r r' residual.
Local Definition mapped :=
  square_result_congruence g Right Field body r r' equality_endpoint_transport_coherent_right.

Definition equality_endpoint_transport_comparison right :=
  target_transport g Field before intermediate after left_cap
    (square_result_congruence g Right Field body r r' right).

Lemma equality_endpoint_transport_comparison_expansion right :
  equality_endpoint_transport_comparison right =
  target_transport g Field before intermediate after left_cap
    (equality_endpoint_transport_change false g A u v x y path l' r r' right).
Proof.
  unfold equality_endpoint_transport_comparison,body,difference_body.
  change (target_transport g Field before intermediate after left_cap
    (square_result_congruence g Right Field
      (equality_path_rebase false g (wk_ty 1 A) (wk 1 x) (wk 1 v) (wk 1 y)
        (wk 1 (shifted l')) (var 0)) r r' right) =
    target_transport g Field before intermediate after left_cap
      (square_result_congruence g Right Field
        (equality_path_rebase false g (wk_ty 1 A) (wk 1 x) (wk 1 v) (wk 1 y)
          (target_transport g (wk_ty 1 A) (wk 1 x) (wk 1 u) (wk 1 v) (wk 1 l') (wk 1 path)) (var 0))
        r r' right)).
  unfold shifted. rewrite (wk_as_sub 1 (target_transport g A x u v l' path)), target_transport_substitution, <- !wk_as_sub.
  assert (weakening : sub_ty (fun i => var (1+i)) A = wk_ty 1 A) by (unfold wk_ty; now rewrite ren_ty_as_sub).
  now rewrite weakening.
Qed.

Lemma equality_endpoint_transport_comparison_typed Sigma Gamma right :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma l' (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma r Right) ->
  derivable Sigma (j_tm Gamma r' Right) ->
  derivable Sigma (j_tm Gamma lc (eqT (cell Eq g A x u) l l')) ->
  derivable Sigma (j_tm Gamma right (cell Eq g Right r r')) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport_comparison right) (eqT Field before after)).
Proof.
  intros checked A_type u_type v_type x_type y_type path_type l_type l'_type r_type r'_type lc_type right_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_change_typed true g A u v x y path r Sigma Gamma l l' lc
    checked A_type gap u_type v_type x_type y_type path_type r_type l_type l'_type lc_type) as left_cap_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as Right_type.
  assert (right_shape : eqT Right r r' = cell Eq g Right r r')
    by exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Right_type).
  rewrite <- right_shape in right_type.
  pose proof (equality_endpoint_transport_change_typed false g A u v x y path l' Sigma Gamma r r' right
    checked A_type gap u_type v_type x_type y_type path_type l'_type r_type r'_type right_type) as right_cap_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l r
    checked A_type gap u_type v_type x_type y_type path_type l_type r_type) as before_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l' r
    checked A_type gap u_type v_type x_type y_type path_type l'_type r_type) as intermediate_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l' r'
    checked A_type gap u_type v_type x_type y_type path_type l'_type r'_type) as after_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked before_type)) as Field_type.
  assert (Field_gap : derivable Sigma (j_side (s_gap Eq g Field)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall a b, eqT Field a b = cell Eq g Field a b)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Field_type)).
  change (derivable Sigma (j_tm Gamma left_cap (eqT Field before intermediate))) in left_cap_type.
  rewrite shape in left_cap_type.
  change (derivable Sigma (j_tm Gamma
    (equality_endpoint_transport_change false g A u v x y path l' r r' right) (eqT Field intermediate after))) in right_cap_type.
  rewrite shape in right_cap_type.
  rewrite equality_endpoint_transport_comparison_expansion,shape.
  exact (target_transport_typed Sigma Gamma g Field before intermediate after left_cap _
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type right_cap_type).
Qed.

Theorem equality_endpoint_transport_coherent_right_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma l' (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma r Right) ->
  derivable Sigma (j_tm Gamma r' Right) ->
  derivable Sigma (j_tm Gamma lc (eqT (cell Eq g A x u) l l')) ->
  derivable Sigma (j_tm Gamma rc (cell Eq g Field before after)) ->
  derivable Sigma (j_tm Gamma equality_endpoint_transport_coherent_right (cell Eq g Right r r')) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (eqT (cell Eq g Field before after) (equality_endpoint_transport_comparison equality_endpoint_transport_coherent_right) rc)).
Proof.
  intros checked A_type u_type v_type x_type y_type path_type l_type l'_type r_type r'_type lc_type rc_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma g A x u v l' path checked A_type gap x_type u_type v_type l'_type path_type)
    as shifted_l'.
  pose proof (equality_endpoint_transport_change_typed true g A u v x y path r Sigma Gamma l l' lc
    checked A_type gap u_type v_type x_type y_type path_type r_type l_type l'_type lc_type) as left_cap_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l r
    checked A_type gap u_type v_type x_type y_type path_type l_type r_type) as before_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l' r
    checked A_type gap u_type v_type x_type y_type path_type l'_type r_type) as intermediate_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l' r'
    checked A_type gap u_type v_type x_type y_type path_type l'_type r'_type) as after_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked before_type)) as Field_type.
  assert (Field_gap : derivable Sigma (j_side (s_gap Eq g Field)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall a b, eqT Field a b = cell Eq g Field a b)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Field_type)).
  change (derivable Sigma (j_tm Gamma left_cap (eqT Field before intermediate))) in left_cap_type.
  rewrite shape in left_cap_type.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g Field before intermediate after left_cap rc
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type rc_type) as residual_type.
  destruct (equality_path_difference_coherent_lift_typed g A0 a b x v y (shifted l') r r' residual Sigma Gamma
    checked A_type x_type v_type y_type shifted_l' r_type r'_type residual_type) as [lift_type [cap cap_type]].
  split; [exact lift_type|].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as Right_type.
  assert (Right_gap : derivable Sigma (j_side (s_gap Eq g Right)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (difference_open_functions_typed g A x v y (shifted l') Sigma Gamma
    checked A_type gap x_type v_type y_type shifted_l') as [body_type _].
  pose proof (constant_result_congruence_typed Sigma Gamma g Right Field body r r' equality_endpoint_transport_coherent_right
    checked Right_type Field_type Right_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Field_type)
    body_type r_type r'_type lift_type) as mapped_type.
  unfold body in mapped_type. rewrite !difference_body_at in mapped_type.
  change (derivable Sigma (j_tm Gamma mapped (eqT Field intermediate after))) in mapped_type.
  rewrite shape in mapped_type.
  pose proof (target_transport_witness_change_typed g Field before intermediate after left_cap Sigma Gamma mapped residual cap
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type mapped_type residual_type cap_type) as compared.
  pose proof (fixed_endpoint_transport_roundtrip_typed false true g Field before after rc Sigma Gamma intermediate left_cap
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type rc_type) as returns.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rc_type)) as Out_type.
  assert (Out_gap : derivable Sigma (j_side (s_gap Eq g (cell Eq g Field before after))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma g Field _ _ _ _ _
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type mapped_type) as first_type.
  pose proof (target_transport_typed Sigma Gamma g Field _ _ _ _ _
    checked Field_type Field_gap before_type intermediate_type after_type left_cap_type residual_type) as mid_type.
  assert (Out_shape : forall a b, eqT (cell Eq g Field before after) a b = cell Eq g (cell Eq g Field before after) a b)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Out_type)).
  change (derivable Sigma (j_tm Gamma (target_transport_witness_change g Field before intermediate after left_cap mapped residual cap)
    (eqT (cell Eq g Field before after)
      (target_transport g Field before intermediate after left_cap mapped)
      (target_transport g Field before intermediate after left_cap residual)))) in compared.
  change (derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip false true g Field before after rc intermediate left_cap)
    (eqT (cell Eq g Field before after)
      (target_transport g Field before intermediate after left_cap residual) rc))) in returns.
  rewrite Out_shape in compared,returns |- *.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true g (cell Eq g Field before after) _ _ _ _ _
    checked Out_type Out_gap first_type mid_type rc_type compared returns).
Qed.
End Recover.

Local Lemma left_transport_change_substitution rho g A u v x y path r l l' c :
  sub rho (equality_endpoint_transport_change true g A u v x y path r l l' c) =
  equality_endpoint_transport_change true g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho x) (sub rho y)
    (sub rho path) (sub rho r) (sub rho l) (sub rho l') (sub rho c).
Proof.
  change (sub rho (square_result_congruence g (cell Eq g A x u) (cell Eq g A x y)
    (equality_endpoint_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y)
      (wk 1 path) (var 0) (wk 1 r)) l l' c) =
    equality_endpoint_transport_change true g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho x) (sub rho y)
      (sub rho path) (sub rho r) (sub rho l) (sub rho l') (sub rho c)).
  now rewrite constant_result_congruence_substitution, equality_endpoint_transport_substitution,
    subst_wk_ty, !sub_wk_ambient.
Qed.

Lemma equality_endpoint_transport_comparison_substitution rho g A0 a b u v x y path l l' r r' lc right :
  sub rho (equality_endpoint_transport_comparison g A0 a b u v x y path l l' r r' lc right) =
  equality_endpoint_transport_comparison g (sub_ty rho A0) (sub rho a) (sub rho b)
    (sub rho u) (sub rho v) (sub rho x) (sub rho y) (sub rho path) (sub rho l) (sub rho l')
    (sub rho r) (sub rho r') (sub rho lc) (sub rho right).
Proof.
  unfold equality_endpoint_transport_comparison,left_cap,before,intermediate,after,shifted,body,Field,Right,A.
  assert (cell_action : forall T x y, sub_ty rho (cell Eq g T x y) =
    cell Eq g (sub_ty rho T) (sub rho x) (sub rho y)) by reflexivity.
  rewrite target_transport_substitution,!equality_endpoint_transport_substitution,
    left_transport_change_substitution,
    constant_result_congruence_substitution,!cell_action.
  unfold difference_body. rewrite equality_path_rebase_substitution, subst_wk_ty, !sub_wk_ambient.
  unfold shifted,A. now rewrite !target_transport_substitution,!cell_action.
Qed.
