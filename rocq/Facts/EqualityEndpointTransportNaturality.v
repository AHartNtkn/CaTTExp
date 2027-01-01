(* Naturality in the input path of the comparison between two pairs of endpoint changes. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping ConstantResultNaturality EqualityEndpointTransport EqualityEndpointTransportCoherentRight
  EqualityDifferenceReadback EqualityPathTransport EqualityPointElimination Presupposition RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax ResultTypeFormation
  SourceSubstitution TermFormation TypedRenaming.
Import ListNotations.

Section Natural.
Context (g : nat) (A0 : ty) (a b u v x y l l' r r' lc rc : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition T := cell Eq g A u v.
Local Definition U := cell Eq g A x y.
Local Definition open_move m n :=
  equality_endpoint_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y) (var 0) (wk 1 m) (wk 1 n).
Local Definition open_change :=
  equality_endpoint_transport_comparison g (wk_ty 1 A0) (wk 1 a) (wk 1 b) (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y)
    (var 0) (wk 1 l) (wk 1 l') (wk 1 r) (wk 1 r') (wk 1 lc) (wk 1 rc).
Local Definition move m n t := equality_endpoint_transport g A u v x y t m n.
Local Definition change_at t := equality_endpoint_transport_comparison g A0 a b u v x y t l l' r r' lc rc.
Local Definition ap m n p q c := equality_endpoint_transport_path_change g A u v x y m n p q c.
Definition equality_endpoint_transport_naturality p q c :=
  constant_result_naturality g A A u v x y (open_move l r) (open_move l' r') open_change p q c.
Definition equality_endpoint_transport_naturality_type p q c :=
  eqT (cell Eq g U (move l r p) (move l' r' q))
    (target_transport g U (move l r p) (move l r q) (move l' r' q) (ap l r p q c) (change_at q))
    (target_transport g U (move l r p) (move l' r' p) (move l' r' q) (change_at p) (ap l' r' p q c)).

Local Lemma open_move_at m n t : (open_move m n)[! [t]] = move m n t.
Proof.
  unfold open_move,move. rewrite equality_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Local Lemma open_change_at t : open_change[! [t]] = change_at t.
Proof.
  unfold open_change,change_at. rewrite equality_endpoint_transport_comparison_substitution,
    EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem equality_endpoint_transport_naturality_typed Sigma Gamma p q c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma l' (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A y v)) ->
  derivable Sigma (j_tm Gamma r' (cell Eq g A y v)) ->
  derivable Sigma (j_tm Gamma lc (eqT (cell Eq g A x u) l l')) ->
  derivable Sigma (j_tm Gamma rc (eqT (cell Eq g A y v) r r')) ->
  derivable Sigma (j_tm Gamma p T) ->
  derivable Sigma (j_tm Gamma q T) ->
  derivable Sigma (j_tm Gamma c (eqT T p q)) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport_naturality p q c)
    (equality_endpoint_transport_naturality_type p q c)).
Proof.
  intros checked A_type u_type v_type x_type y_type l_type l'_type r_type r'_type lc_type rc_type p_type q_type c_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as T_type.
  assert (U_type : derivable Sigma (j_ty Gamma U)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (frame : derivable Sigma (j_ctx (T :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame u_type) as u_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame v_type) as v_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame x_type) as x_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame y_type) as y_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame l_type) as l_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame l'_type) as l'_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame r_type) as r_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame r'_type) as r'_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame lc_type) as lc_o.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame rc_type) as rc_o.
  pose proof (variable_derivable Sigma (T :: Gamma) 0 T frame eq_refl) as var_o.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u_o)) as A_o.
  assert (gap_o : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (F_o : derivable Sigma (j_tm (T :: Gamma) (open_move l r) (wk_ty 1 U))).
  { unfold open_move. eapply equality_endpoint_transport_typed; eassumption. }
  assert (G_o : derivable Sigma (j_tm (T :: Gamma) (open_move l' r') (wk_ty 1 U))).
  { unfold open_move. eapply equality_endpoint_transport_typed; eassumption. }
  assert (shift_cell : forall u v, sub_ty (fun i => var (1+i)) (cell Eq g A u v) =
    cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 v)).
  { intros s t. change (cell Eq g (sub_ty (fun i => var (1+i)) A) (sub (fun i => var (1+i)) s) (sub (fun i => var (1+i)) t) = cell Eq g (wk_ty 1 A) (wk 1 s) (wk 1 t)).
    unfold wk_ty. now rewrite ren_ty_as_sub, <- !wk_as_sub. }
  change (derivable Sigma (j_tm (T :: Gamma) (wk 1 lc) (wk_ty 1 (eqT (cell Eq g A x u) l l')))) in lc_o.
  change (derivable Sigma (j_tm (T :: Gamma) (wk 1 rc) (wk_ty 1 (eqT (cell Eq g A y v) r r')))) in rc_o.
  unfold wk_ty in lc_o,rc_o. rewrite !ren_ty_as_sub,!subst_eqT,!shift_cell, <- !wk_as_sub in lc_o,rc_o.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_o)) as right_span.
  change (derivable Sigma (j_ty (T :: Gamma) (cell Eq g (wk_ty 1 A) (wk 1 y) (wk 1 v)))) in right_span.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ right_span) in rc_o.
  assert (C_o : derivable Sigma (j_tm (T :: Gamma) open_change (eqT (wk_ty 1 U) (open_move l r) (open_move l' r')))).
  { unfold open_change,open_move. apply equality_endpoint_transport_comparison_typed; assumption. }
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ T_type) in c_type.
  pose proof (constant_result_naturality_typed g A A u v x y (open_move l r) (open_move l' r') open_change p
    Sigma Gamma q c checked T_type U_type p_type q_type c_type F_o G_o C_o) as natural.
  rewrite constant_result_naturality_type_expansion, !open_move_at, !open_change_at in natural.
  exact natural.
Qed.
End Natural.
