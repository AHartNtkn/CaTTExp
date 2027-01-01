(* Equality point elimination into a unary projected comparison pair.
   The common source, output and prescribed base may belong to the
   open point context. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields EqualityPathTransport
  EqualityPointElimination EqualityPointPairs Presupposition ReflexivityTemplate ResultTypeFormation
  UnaryPostWhiskSyntax.
Import ListNotations.

Section Action.
Context (left : bool) (A : ty) (u W X B p : tm) (fs : list (kind * tm * tm)) (base e r : tm).
Local Definition H := Hom (Some ([W],X)) 1 fs.
Local Definition C := ty_of H.
Local Definition E := [eq_point_type left 1 A u;A].
Local Definition E0 := eq_point_data 1 A u.
Local Definition R := diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom (fun i => var (1+i)) H) (wk 1 base) (var 0).

Definition projected_comparison_pair_action v h :=
  equality_point_pair left 1 A u C e R r 1 v h.

Theorem projected_comparison_pair_action_typed Sigma Gamma v h :
  definitions_ok Sigma ->
  fs <> [] ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq 1 A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq 1 A u v else cell Eq 1 A v u)) ->
  derivable Sigma (j_tm (E ++ Gamma) W star) ->
  derivable Sigma (j_tm (E ++ Gamma) X star) ->
  derivable Sigma (j_tm (E ++ Gamma) B star) ->
  derivable Sigma (j_tm (E ++ Gamma) p (mapT X B)) ->
  derivable Sigma (j_ty (E ++ Gamma) C) ->
  derivable Sigma (j_tm (E ++ Gamma) base (ty_of (unary_post_result_hom B p H))) ->
  derivable Sigma (j_tm Gamma e (C[^ E0])) ->
  derivable Sigma (j_tm Gamma r (R[^ e :: E0])) ->
  let (f,s) := projected_comparison_pair_action v h in
  derivable Sigma (j_tm Gamma f (C[^ [h;v]])) /\
  derivable Sigma (j_tm Gamma s (R[^ [f;h;v]])).
Proof.
  intros checked positive all At ut gap vt ht Wt Xt Bt pt Ct base_type et rt.
  pose proof (diagonal_compared_over_formed Sigma (E ++ Gamma) W X B p fs base
    checked all positive Wt Xt Bt pt Ct base_type) as Rt.
  assert (C_cells : derivable Sigma (j_side (s_cells C))).
  { unfold C,H. destruct fs as [|[[k l] m] prefix] using rev_ind; [contradiction|].
    change (derivable Sigma (j_side (s_cells (ty_of (with_face (Hom (Some ([W],X)) 1 prefix) k l m))))).
    rewrite reflexivity_type_add_face. eapply derive; [apply r_side|constructor]. discriminate. }
  assert (shape0 : exists T x y, C[^ E0] = cell Eq 1 T x y).
  { unfold C,H. destruct fs as [|[[k l] m] prefix] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ final]. pose proof (Forall_inv final) as kind. cbn in kind. subst k.
    change (Hom (Some ([W],X)) 1 (prefix ++ [(Eq,l,m)])) with
      (with_face (Hom (Some ([W],X)) 1 prefix) Eq l m).
    rewrite reflexivity_type_add_face. repeat eexists. }
  assert (gap0 : derivable Sigma (j_side (s_gap Eq 1 (C[^ E0])))).
  { destruct shape0 as (T & x & y & ->).
    eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (eq0 : forall x y, eqT (C[^ E0]) x y = cell Eq 1 (C[^ E0]) x y).
  { intros x y.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as C0_type.
    destruct shape0 as (T & l & w & shape). rewrite shape in C0_type |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ C0_type). }
  unfold projected_comparison_pair_action.
  exact (equality_point_pair_typed left 1 A u C e R r Sigma Gamma v h 1
    checked At ut gap vt ht Ct C_cells Rt ltac:(discriminate) et rt gap0 eq0).
Qed.
End Action.
