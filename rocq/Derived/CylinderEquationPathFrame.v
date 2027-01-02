(* Equality frames for paths between free-arrow binary maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedPullbackCylinder EqualityTelescopeFormation
  InverseResidualSubstitution PasteSubstitution Presupposition RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import EqualityMapCongruence.
Import ListNotations.

Definition cylinder_equation_path_type (outward : bool) T m n :=
  if outward then eqT T m n else eqT T n m.

Section Frame.
Context (outward : bool) (s : side) (W X m : tm).
Local Definition T := maps (cylinder_inputs s W) X.
Local Definition D := equality_path_frame outward 2 T m.
Local Definition carrier := maps (cylinder_inputs s (wk 2 W)) (wk 2 X).
Local Definition path := cylinder_equation_path_type outward carrier (wk 2 m) (var 1).

Local Lemma path_type w Y x y :
  cylinder_equation_path_type outward (maps (cylinder_inputs s w) Y) x y =
  equality_path_type outward 2 (maps (cylinder_inputs s w) Y) x y.
Proof. destruct outward, s; reflexivity. Qed.

Local Lemma path_gap : side_holds (s_gap Eq 2 T).
Proof. unfold T. destruct s; split; solve [discriminate|reflexivity]. Qed.

Theorem cylinder_equation_path_frame_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ m T) ->
  derivable Σ (j_ctx (D ++ Γ)) /\
  derivable Σ (j_tm (D ++ Γ) (wk 2 m) carrier) /\
  derivable Σ (j_tm (D ++ Γ) (var 1) carrier) /\
  derivable Σ (j_tm (D ++ Γ) (var 0) path).
Proof.
  intros registry mt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as formed.
  pose proof (equality_path_contraction Σ Γ outward 2 T m formed mt path_gap) as contract.
  destruct (equality_telescope_formation Σ Γ outward 2 T m _ _ registry contract) as [frame _].
  change (derivable Σ (j_ctx (D ++ Γ))) in frame.
  pose proof (weaken_typed_term_aligned Σ Γ D m T registry frame mt) as source.
  change (length D) with 2 in source.
  pose proof (variable_derivable Σ (D ++ Γ) 1 T frame eq_refl) as target.
  pose proof (variable_derivable Σ (D ++ Γ) 0
    (equality_path_type outward 2 (wk_ty 1 T) (wk 1 m) (var 0)) frame eq_refl) as edge.
  assert (edge_weakening : wk_ty 1 (equality_path_type outward 2 (wk_ty 1 T) (wk 1 m) (var 0)) =
    equality_path_type outward 2 (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 m)) (var 1)).
  { destruct outward; reflexivity. }
  rewrite edge_weakening, wk_ty_plus, wk_add in edge.
  change (wk_ty (1 + 1) T) with (wk_ty 2 T) in edge.
  assert (shape : wk_ty 2 T = carrier).
  { unfold T, carrier, wk_ty. rewrite ren_ty_as_sub, InverseResidualSubstitution.subst_maps.
    destruct s; cbn [cylinder_inputs cylinder_before cylinder_after app sub_args List.map];
      now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite shape in target, edge, source.
  unfold carrier in *. rewrite <- path_type in edge.
  exact (conj frame (conj source (conj target edge))).
Qed.

Definition cylinder_equation_path_motive F := eqT path F (var 0).

Lemma cylinder_equation_path_motive_at F n p :
  (cylinder_equation_path_motive F)[^ [p;n]] =
  eqT (cylinder_equation_path_type outward T m n) (F[! [p;n]]) p.
Proof.
  unfold cylinder_equation_path_motive, path, carrier, T, cylinder_equation_path_type.
  destruct outward.
  all: rewrite !subst_eqT, InverseResidualSubstitution.subst_maps.
  all: destruct s; cbn [cylinder_inputs cylinder_before cylinder_after app sub_args List.map].
  all: repeat rewrite (SourceSubstitution.subst_args_cancel_wk [p;n]); reflexivity.
Qed.

Definition cylinder_equation_path_elimination F center n p :=
  con (ordinary_motive (ePt outward 2 T m)) (cylinder_equation_path_motive F) center [p;n].

Theorem cylinder_equation_path_elimination_typed Σ Γ F center n p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ p (cylinder_equation_path_type outward T m n)) ->
  derivable Σ (j_tm (D ++ Γ) F path) ->
  derivable Σ (j_tm Γ center
    ((cylinder_equation_path_motive F)[^ equality_path_point 2 T m])) ->
  derivable Σ (j_tm Γ (cylinder_equation_path_elimination F center n p)
    (eqT (cylinder_equation_path_type outward T m n) (F[! [p;n]]) p)).
Proof.
  intros registry mt nt pt body center_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as formed.
  destruct (cylinder_equation_path_frame_typed Σ Γ registry mt) as (_ & _ & _ & edge).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry edge)) as path_formed.
  assert (motive_t : derivable Σ (j_ty (D ++ Γ) (cylinder_equation_path_motive F))).
  { unfold cylinder_equation_path_motive.
    exact (equality_type_formation_at_last_gap _ _ _ _ _ path_formed body edge). }
  assert (valid : side_holds (s_cells (cylinder_equation_path_motive F))).
  { unfold cylinder_equation_path_motive, path, cylinder_equation_path_type.
    destruct outward, s; discriminate. }
  unfold T in pt. rewrite path_type in pt.
  pose proof (equality_path_eliminate_typed Σ Γ outward 2 T m (cylinder_equation_path_motive F) center n p
    formed mt path_gap motive_t valid center_t nt pt) as result.
  now rewrite cylinder_equation_path_motive_at in result.
Qed.
End Frame.
