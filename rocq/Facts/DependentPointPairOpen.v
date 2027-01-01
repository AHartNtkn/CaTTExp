(* Open transport of a dependent projected pair in the equality-point context. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DependentPairEvaluation DependentPointPair DependentPointPairNaturality EqualityPointElimination PointMotiveNaturality
  EqualityPathTransport Presupposition RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation
  SignatureContextSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.

Section Open.
Context (g : nat) (A C R : ty) (x e r : tm).
Local Definition E := [eq_point_type true g A x;A].
Local Definition shift i := var (2+i).
Local Definition A' := wk_ty 2 A.
Local Definition C' := sub_ty (up_sub 1 shift) C.
Local Definition R' := sub_ty (up_sub 2 shift) R.
Definition dependent_point_pair_open :=
  dependent_point_pair g A' C' R' (wk 2 x) (wk 2 e) (wk 2 r) (var 1) (var 0).

Local Lemma drop p y n T :
  sub_ty (up_sub n (at_ [p;y])) (sub_ty (up_sub n shift) T) = T.
Proof.
  transitivity (sub_ty (up_sub n var) T).
  - apply sub_ty_comp, up_sub_comp. intro i.
    exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
  - apply sub_ty_identity, up_sub_identity. intro i; reflexivity.
Qed.

Lemma dependent_point_pair_open_at y p :
  (sub (at_ [p;y]) (fst dependent_point_pair_open), sub (at_ [p;y]) (snd dependent_point_pair_open)) =
  dependent_point_pair g A C R x e r y p.
Proof.
  unfold dependent_point_pair_open,A',C',R',wk_ty.
  rewrite dependent_point_pair_substitution, ren_ty_as_sub.
  assert (drop_A : sub_ty (at_ [p;y]) (sub_ty shift A) = A).
  { transitivity (sub_ty var A).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
    - apply sub_ty_identity. intro i; reflexivity. }
  fold shift. rewrite drop_A, !drop, !(SourceSubstitution.subst_args_cancel_wk [p;y]).
  reflexivity.
Qed.

Local Lemma shift_first t : C'[^ [wk 2 t]] = wk_ty 2 (C[^ [t]]).
Proof.
  unfold C',wk_ty,shift. rewrite ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 2 (at_ [t] i)) C).
  - apply sub_ty_comp. intros [|i]; [reflexivity|].
    change (sub (at_ [wk 2 t]) (up_sub 1 (fun j => var (2+j)) (1+i)) = wk 2 (at_ [t] (1+i))).
    rewrite up_sub_shift. destruct i; reflexivity.
  - symmetry. apply sub_ty_comp. intros i. now rewrite <- wk_as_sub.
Qed.

Local Lemma shift_over s t : R'[^ [wk 2 s;wk 2 t]] = wk_ty 2 (R[^ [s;t]]).
Proof.
  unfold R',wk_ty,shift. rewrite ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 2 (at_ [s;t] i)) R).
  - apply sub_ty_comp. intros [|[|i]]; [reflexivity|reflexivity|].
    change (sub (at_ [wk 2 s;wk 2 t]) (up_sub 2 (fun j => var (2+j)) (2+i)) = wk 2 (at_ [s;t] (2+i))).
    rewrite up_sub_shift. destruct i; reflexivity.
  - symmetry. apply sub_ty_comp. intros i. now rewrite <- wk_as_sub.
Qed.

Theorem dependent_point_pair_open_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  (exists T u v, A = cell Eq g T u v) ->
  (exists T u v, C[^ [x]] = cell Eq g T u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_tm (E ++ Gamma) (fst dependent_point_pair_open) (wk_ty 1 C)) /\
  derivable Sigma (j_tm (E ++ Gamma) (snd dependent_point_pair_open)
    ((sub_ty (up_sub 1 (fun i => var (1+i))) R)[^ [fst dependent_point_pair_open]])).
Proof.
  intros checked At Ct Rt xt et rt (S & a & b & A_shape) (T & u & v & C_shape) C_cells R_cells.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A))).
  { rewrite A_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (id_t : derivable Sigma (j_tm Gamma (refl (inverse_hom g A) x) (cell Eq g A x x))).
  { apply (ContractionReflexivity.refl_at_typed Sigma Gamma g A x x). apply ContractionReflexivityTyping.reflexivity_cell_formation;
      try assumption. exact (derivable_side_holds _ _ gap). }
  destruct (equality_point_argument_action Sigma Gamma true g A x x (refl (inverse_hom g A) x)
    checked At xt gap xt id_t) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (typed_renaming_weaken Sigma Gamma E frame) as ren.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma E t T checked frame typed) as weak.
  pose proof (weak _ _ xt) as xt'.
  pose proof (weak _ _ et) as et'.
  pose proof (weak _ _ rt) as rt'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 x) A')) in xt'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 e) (wk_ty 2 (C[^ [x]])))) in et'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 r) (wk_ty 2 (R[^ [e;x]])))) in rt'.
  rewrite <- shift_first in et'. rewrite <- shift_over in rt'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt')) as A'_t.
  pose proof (derivable_renaming_aligned Sigma checked _ Ct Gamma (E ++ Gamma) [A] (Nat.add 2)
    eq_refl ren) as C'_t.
  pose proof (derivable_renaming_aligned Sigma checked _ Rt Gamma (E ++ Gamma) [C;A] (Nat.add 2)
    eq_refl ren) as R'_t.
  unfold ren_prefix in C'_t,R'_t. cbn [sub_ctx length app] in C'_t,R'_t.
  rewrite !ren_ty_as_sub in C'_t,R'_t.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 2))) in C'_t.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 2 (Nat.add 2))) in R'_t.
  assert (A_shift : sub_ty shift A = A')
    by (unfold A',wk_ty,shift; now rewrite ren_ty_as_sub).
  fold shift in C'_t,R'_t.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)), A_shift in C'_t,R'_t.
  change (derivable Sigma (j_ty (A' :: E ++ Gamma) C')) in C'_t.
  change (derivable Sigma (j_ty (C' :: A' :: E ++ Gamma) R')) in R'_t.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as yt'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true g A x) frame eq_refl) as pt'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) A')) in yt'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 x)) (var 1)))) in pt'.
  rewrite wk_ty_plus,wk_add in pt'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0) (cell Eq g A' (wk 2 x) (var 1)))) in pt'.
  assert (A'_shape : A' = cell Eq g (wk_ty 2 S) (wk 2 a) (wk 2 b)).
  { unfold A'. rewrite A_shape. unfold wk_ty. now rewrite !ren_ty_as_sub, !wk_as_sub. }
  assert (C'_shape : C'[^ [wk 2 x]] = cell Eq g (wk_ty 2 T) (wk 2 u) (wk 2 v)).
  { rewrite shift_first, C_shape. unfold wk_ty. now rewrite !ren_ty_as_sub, !wk_as_sub. }
  assert (A'_gap : derivable Sigma (j_side (s_gap Eq g A'))).
  { rewrite A'_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C'_gap : derivable Sigma (j_side (s_gap Eq g (C'[^ [wk 2 x]])))).
  { rewrite C'_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C'_same : forall t u, eqT (C'[^ [wk 2 x]]) t u = cell Eq g (C'[^ [wk 2 x]]) t u).
  { intros. rewrite C'_shape in et' |- *. exact (formed_higher_equality_type _ _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked et'))). }
  assert (C'_cells : C' <> star) by (unfold C'; destruct C; [contradiction|discriminate|discriminate]).
  assert (R'_cells : R' <> star) by (unfold R'; destruct R; [contradiction|discriminate|discriminate]).
  destruct (dependent_point_pair_typed g A' C' R' (wk 2 x) (wk 2 e) (wk 2 r) Sigma (E ++ Gamma)
    (var 1) (var 0) checked A'_t C'_t R'_t xt' et' rt' yt' pt' A'_gap C'_gap C'_same C'_cells R'_cells)
    as [ef rf].
  fold dependent_point_pair_open in ef,rf.
  assert (first_shape : C'[^ [var 1]] = wk_ty 1 C).
  { unfold C',wk_ty,shift. rewrite ren_ty_as_sub. apply sub_ty_comp. intros [|i]; [reflexivity|].
    rewrite up_sub_shift. exact (SourceSubstitution.subst_args_cancel_wk [var 1] (var (2+i))). }
  assert (over_shape : forall t, R'[^ [t;var 1]] = ((sub_ty (up_sub 1 (fun i => var (1+i))) R)[^ [t]])).
  { intro t. unfold R',shift.
    transitivity (sub_ty (fun i => sub (at_ [t]) (up_sub 1 (fun j => var (1+j)) i)) R).
    - apply sub_ty_comp. intros [|[|i]]; [reflexivity|reflexivity|].
      rewrite !up_sub_shift. destruct i; reflexivity.
    - symmetry. apply sub_ty_comp. reflexivity. }
  rewrite first_shape in ef. rewrite over_shape in rf. exact (conj ef rf).
Qed.
End Open.

Section Natural.
Context (g : nat) (A0 C R : ty) (a b M x e r eta : tm).
Local Definition exact_A := cell Eq g A0 a b.
Local Definition exact_E := [eq_point_type true g exact_A x;exact_A].
Local Definition exact_pair := dependent_point_pair_open g exact_A C R x e r.
Local Definition eo := fst exact_pair.
Local Definition ro := snd exact_pair.
Local Definition eta0 := eta[! [r;e;x]].
Local Definition eta_E := (sub (up_sub 2 (fun i => var (1+i))) eta)[! [ro;eo]].

Definition dependent_point_pair_open_naturality y p :=
  dependent_point_pair_naturality g A0 C R a b M x e r eta eo ro y p.

Theorem dependent_point_pair_open_naturality_typed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma exact_A) ->
  derivable Sigma (j_ty (exact_A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: exact_A :: Gamma) R) ->
  derivable Sigma (j_tm (exact_A :: Gamma) M (wk_ty 1 exact_A)) ->
  derivable Sigma (j_tm (R :: C :: exact_A :: Gamma) eta (wk_ty 2 (eqT (wk_ty 1 exact_A) (var 0) M))) ->
  derivable Sigma (j_tm Gamma x exact_A) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma y exact_A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g exact_A x y)) ->
  (exists T u v, C[^ [x]] = cell Eq g T u v) ->
  (forall t, exists T u v, R[^ [t;x]] = cell Eq g T u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_tm Gamma (dependent_point_pair_open_naturality y p)
    (point_motive_naturality_type g A0 a b M x eta0 eta_E y p)).
Proof.
  intros checked At Ct Rt Mt eta_t xt et rt yt pt C_shape R_shape C_cells R_cells.
  destruct (dependent_point_pair_open_typed g exact_A C R x e r Sigma Gamma checked At Ct Rt xt et rt
    ltac:(exists A0,a,b; reflexivity) C_shape C_cells R_cells) as [eo_t ro_t].
  fold exact_pair eo ro in eo_t,ro_t.
  assert (oe_at : forall t q, eo[! [q;t]] = fst (dependent_point_pair g exact_A C R x e r t q)).
  { intros t q. exact (f_equal fst (dependent_point_pair_open_at g exact_A C R x e r t q)). }
  assert (or_at : forall t q, ro[! [q;t]] = snd (dependent_point_pair g exact_A C R x e r t q)).
  { intros t q. exact (f_equal snd (dependent_point_pair_open_at g exact_A C R x e r t q)). }
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g exact_A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (C_gap : derivable Sigma (j_side (s_gap Eq g (C[^ [x]])))).
  { destruct C_shape as (T & u & v & ->).
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (R_gap : forall t, derivable Sigma (j_side (s_gap Eq g ((dependent_pair_over_at_point R x)[^ [t]])))).
  { intro t. rewrite dependent_pair_over_at_point_type. destruct (R_shape t) as (T & u & v & ->).
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_same : forall u v, eqT (C[^ [x]]) u v = cell Eq g (C[^ [x]]) u v).
  { destruct C_shape as (T & u & v & same). rewrite same in et |- *.
    intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked et))). }
  assert (R_same : forall t,
    derivable Sigma (j_ty Gamma ((dependent_pair_over_at_point R x)[^ [t]])) ->
    forall u v, eqT ((dependent_pair_over_at_point R x)[^ [t]]) u v =
    cell Eq g ((dependent_pair_over_at_point R x)[^ [t]]) u v).
  { intros t typed. rewrite dependent_pair_over_at_point_type in typed |- *.
    destruct (R_shape t) as (T & u & v & same). rewrite same in typed |- *.
    intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ typed). }
  assert (R_refl : forall t z,
    derivable Sigma (j_tm Gamma z ((dependent_pair_over_at_point R x)[^ [t]])) ->
    derivable Sigma (j_tm Gamma (reflT ((dependent_pair_over_at_point R x)[^ [t]]) z)
      (eqT ((dependent_pair_over_at_point R x)[^ [t]]) z z))).
  { intros t z zt. rewrite dependent_pair_over_at_point_type in zt |- *.
    destruct (R_shape t) as (T & u & v & same). rewrite same in zt |- *.
    exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked zt)) zt). }
  set (id := refl (inverse_hom g exact_A) x).
  assert (id_t : derivable Sigma (j_tm Gamma id (cell Eq g exact_A x x))).
  { unfold id. apply (ContractionReflexivity.refl_at_typed Sigma Gamma g exact_A x x). apply ContractionReflexivityTyping.reflexivity_cell_formation;
      try assumption. exact (derivable_side_holds _ _ A_gap). }
  destruct (dependent_point_pair_typed g exact_A C R x e r Sigma Gamma x id checked At Ct Rt xt et rt xt id_t
    A_gap C_gap C_same C_cells R_cells) as [_ center_over_t].
  rewrite <- dependent_pair_over_at_point_type in rt,center_over_t.
  unfold dependent_point_pair_open_naturality.
  exact (dependent_point_pair_naturality_typed g A0 C R a b M x e r eta eo ro Sigma Gamma y p
    checked At Ct Rt Mt eta_t xt et ltac:(now rewrite dependent_pair_over_at_point_type in rt) yt pt
    eo_t ro_t oe_at or_at A_gap C_gap C_cells R_cells (R_gap _) (R_gap _) C_same
    (R_same _ (Logic.proj2 (term_presupposition _ _ _ _ checked rt)))
    (R_same _ (Logic.proj2 (term_presupposition _ _ _ _ checked center_over_t))) (R_refl _)).
Qed.
End Natural.
